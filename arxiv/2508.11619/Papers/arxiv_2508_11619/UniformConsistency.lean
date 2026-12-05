module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.Defs
public import PaperLib.Statistics.TimeSeries.BetaMixing
public import PaperLib.Statistics.TimeSeries.MixingMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Variance

/-!
# Uniform Empirical CDF Consistency and Log-Density ULLN (`arxiv-2508.11619`)

This module establishes the sound empirical process and uniform law of large numbers results for
`arXiv:2508.11619v1`:

1. `oracle_cdf_uniform_consistency`: uniform convergence in probability
   $\sup_{\|h\|=1,\, x \in \mathbb{R}} |\widetilde G_h(x) - G_h(x)| \to_P 0$ for the oracle
   empirical CDF on rotated latent factors $R_0 F_t$ under `Assumption 1`.
2. `thm4_1_eq4_6_sign_aligned` and `thm4_1_eq4_6_of_factor_consistency`: repaired `Theorem 4.1` eq.
   `(4.6)` (`MainScript-July.tex` L561–564), proving uniform consistency
   $\sup_{\|h\|=1,\, x \in \mathbb{R}} |\widehat G_h(x) - G_{S^\top h}(x)| \to_P 0$ from uniform
   factor consistency $\max_{t \le T} \|\widehat F_t - S R_0 F_t\| \to_P 0$.
3. `lemmaB6_part_i_eq1_pointwise`, `lemmaB6_part_i_eq1_pointwise_rot`, `lemmaB6_part_i_eq1_uniform`,
   and `lemmaB6_part_i_eq1_uniform_rot`: sound `Lemma B.6(i)` first display (`MainScript-July.tex`
   L1640–1642) via $L^1$ truncation, $\beta$-mixing variance LLN, and compact parameter nets.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Stationary Exponentially β-Mixing L¹ Law of Large Numbers -/

private lemma dist_sSup_lt_of_forall_le {α : Type*} {S : Set α} {f : α → ℝ} {b ε : ℝ}
    (hb : 0 ≤ b) (hbε : b < ε) (hnn : ∀ x ∈ S, 0 ≤ f x) (hle : ∀ x ∈ S, f x ≤ b) :
    dist (sSup {d : ℝ | ∃ x ∈ S, d = f x}) 0 < ε := by
  rw [Real.dist_eq, sub_zero]
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hbdd : BddAbove {d : ℝ | ∃ x ∈ S, d = f x} := ⟨b, fun d ⟨x, hx, hd⟩ ↦ hd ▸ hle x hx⟩
    rw [abs_of_nonneg ((hnn x₀ hx₀).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩))]
    exact (Real.sSup_le (s := {d : ℝ | ∃ x ∈ S, d = f x})
      (fun d ⟨x, hx, hd⟩ ↦ hd ▸ hle x hx) hb).trans_lt hbε
  · rw [show {d : ℝ | ∃ x ∈ S, d = f x} = ∅ from by
      ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x hx _; exact hne ⟨x, hx⟩, Real.sSup_empty, abs_zero]; linarith

private lemma dist_sSup₂_lt_of_forall_le {α β : Type*} {P : α → β → Prop} {f : α → β → ℝ}
    {b ε : ℝ} (hb : 0 ≤ b) (hbε : b < ε) (hnn : ∀ a b', P a b' → 0 ≤ f a b')
    (hle : ∀ a b', P a b' → f a b' ≤ b) :
    dist (sSup {d : ℝ | ∃ a b', P a b' ∧ d = f a b'}) 0 < ε := by
  rw [show {d : ℝ | ∃ a b', P a b' ∧ d = f a b'} =
    {d : ℝ | ∃ p ∈ ({p : α × β | P p.1 p.2}), d = f p.1 p.2} from by
      ext d; exact ⟨fun ⟨a, b', h, hd⟩ ↦ ⟨(a, b'), h, hd⟩, fun ⟨⟨a, b'⟩, h, hd⟩ ↦ ⟨a, b', h, hd⟩⟩]
  exact dist_sSup_lt_of_forall_le hb hbε (fun p hp ↦ hnn p.1 p.2 hp) (fun p hp ↦ hle p.1 p.2 hp)

private lemma tendstoInProb_zero_of_forall_lt {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {l : Filter ι} {X : ι → Ω → ℝ} (h0 : ∀ ε > 0, ∀ m ω, dist (X m ω) 0 < ε) :
    TendstoInProb μ X l (fun _ ↦ 0) := by
  rw [tendstoInProb_iff_measureReal]; intro ε hε
  simp_rw [show ∀ m, {ω | ε ≤ dist (X m ω) 0} = ∅ from fun m ↦
    Set.eq_empty_iff_forall_notMem.mpr fun ω ↦ (h0 ε hε m ω).not_ge,
    Measure.real, measure_empty, ENNReal.toReal_zero]; exact tendsto_const_nhds

private lemma tendsto_finset_sum_zero {ι α : Type*} {l : Filter ι} (s : Finset α)
    (f : α → ι → ℝ) (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 0)) :
    Tendsto (fun m ↦ ∑ a ∈ s, f a m) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private def truncLevel (M z : ℝ) : ℝ := max (-M) (min M z)

private lemma measurable_truncLevel (M : ℝ) : Measurable (truncLevel M) :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

private lemma abs_truncLevel_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |truncLevel M z| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_truncLevel_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |z - truncLevel M z| ≤ |z| := by
  dsimp only [truncLevel]; rcases le_total z M with hzM | hMz
  · rw [min_eq_right hzM]; rcases le_total (-M) z with hMz' | hzM'
    · rw [max_eq_right hMz', sub_self, abs_zero]; exact abs_nonneg z
    · rw [max_eq_left hzM', sub_neg_eq_add, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_left hMz, max_eq_right (by linarith : -M ≤ M), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith

private lemma tendsto_truncLevel_atTop (z : ℝ) :
    Tendsto (fun M : ℕ ↦ truncLevel (M : ℝ) z) atTop (𝓝 z) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop (Nat.ceil |z| + 1)).mono fun M hM ↦ ?_)
  have hzM : |z| ≤ (M : ℝ) :=
    (Nat.le_ceil |z|).trans (by exact_mod_cast (by omega : Nat.ceil |z| ≤ M))
  dsimp only [truncLevel]
  rw [min_eq_right ((le_abs_self z).trans hzM), max_eq_right (by linarith [neg_abs_le z])]

private def wProc {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K) (n : ℕ) (ω : Ω) :
    (Fin K → ℝ) × (ℕ → ℝ) := (M.F ((n : ℤ) + 1) ω, fun i : ℕ ↦ M.eps ((n : ℤ) + 1) i ω)

private lemma measurable_wProc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {M : ApproxFactorProcess Ω K} {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ}
    {gProj : (Fin K → ℝ) → ℝ → ℝ} {deltaEps : ℝ}
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) (n : ℕ) : Measurable (wProc M n) :=
  (hA1.F_meas _).prodMk (measurable_pi_iff.mpr fun i ↦ hA1.eps_meas _ i)

private lemma stationary_betaMixing_lln_of_bounded {Ω E ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace E] {W : ℕ → Ω → E}
    (hW_meas : ∀ n, Measurable (W n)) (hW_stat : IsStationaryProcess W μ)
    (hW_beta : ∃ rho betaConst : ℝ, 0 < rho ∧ rho < 1 ∧ 0 ≤ betaConst ∧
      ∀ l : ℕ, natProcessBetaMixing W μ l ≤ betaConst * rho ^ l)
    {l : Filter ι} {T : ι → ℕ} (hT_lim : Tendsto T l atTop)
    {ψ : E → ℝ} (hψ_meas : Measurable ψ) {B : ℝ} (hB : ∀ x : E, |ψ x| ≤ B) :
    TendstoInProb μ (fun m ω ↦ (T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω)) l
      (fun _ ↦ ∫ ω', ψ (W 0 ω') ∂μ) := by
  obtain ⟨rho, betaConst, hrho0, hrho1, hbeta0, hbeta⟩ := hW_beta
  let Y : ℕ → Ω → ℝ := fun n ω ↦ ψ (W n ω)
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ hψ_meas.comp (hW_meas n)
  have hY_stat : IsStationaryProcess Y μ := hW_stat.comp_measurable hψ_meas
  have hY0_Lp : MemLp (Y 0) (ENNReal.ofReal 3) μ := MemLp.of_bound
    (hY_meas 0).aestronglyMeasurable B (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hB _)
  have hY_sum : Summable fun k : ℕ ↦ (natProcessAlphaMixing Y μ k) ^ (1 - 2 / (3 : ℝ)) := by
    have hα_le : ∀ k : ℕ, natProcessAlphaMixing Y μ k ≤ betaConst * rho ^ k := fun k ↦
      natProcessAlphaMixing_le_iff.mpr fun t ↦ by
        have hcomp : ∀ s : ℕ, MeasurableSpace.comap (Y s) inferInstance ≤
            MeasurableSpace.comap (W s) inferInstance := fun s ↦ by
          rw [show Y s = ψ ∘ W s from rfl, ← MeasurableSpace.comap_comp]
          exact MeasurableSpace.comap_mono hψ_meas.comap_le
        have hpast : natPastSigma Y t ≤ natPastSigma W t := by
          rw [natPastSigma_def, natPastSigma_def]
          exact sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ (hcomp s).trans (le_sSup ⟨s, hs, rfl⟩)
        have hfut : natFutureSigma Y (t + k) ≤ natFutureSigma W (t + k) := by
          rw [natFutureSigma_def, natFutureSigma_def]
          exact sSup_le fun _ ⟨s, hs, hm⟩ ↦ hm ▸ (hcomp s).trans (le_sSup ⟨s, hs, rfl⟩)
        exact ((alphaMixing_mono hpast hfut).trans (alphaMixing_le_betaMixing
          (natPastSigma_le hW_meas t) (natFutureSigma_le hW_meas (t + k)))).trans
          ((betaMixing_natPastSigma_natFutureSigma_le W μ t k).trans (hbeta k))
    refine Summable.of_nonneg_of_le
      (fun k ↦ Real.rpow_nonneg (natProcessAlphaMixing_nonneg Y μ k) _) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one hrho0.le hrho1
        (by norm_num : (0 : ℝ) < 1 / 3))).mul_left (betaConst ^ (1 / 3 : ℝ)))
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
    calc (natProcessAlphaMixing Y μ k) ^ (1 / 3 : ℝ)
        ≤ (betaConst * rho ^ k) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (natProcessAlphaMixing_nonneg Y μ k) (hα_le k) (by norm_num)
      _ = betaConst ^ (1 / 3 : ℝ) * (rho ^ (1 / 3 : ℝ)) ^ k := by
          rw [Real.mul_rpow hbeta0 (pow_nonneg hrho0.le k), ← Real.rpow_natCast rho k,
            ← Real.rpow_mul hrho0.le, mul_comm (k : ℝ), Real.rpow_mul hrho0.le, Real.rpow_natCast]
  have hvar_lim := IsStationaryProcess.tendsto_variance_sum_range_div_of_alphaMixing hY_stat
    hY_meas (by norm_num : (2 : ℝ) < 3) hY0_Lp hY_sum
  rw [tendstoInProb_iff_measureReal]; intro ε hε
  let bound : ℕ → ℝ :=
    fun N ↦ ((Var[fun ω ↦ ∑ i ∈ Finset.range N, Y i ω; μ] / (N : ℝ)) * (N : ℝ)⁻¹) / ε ^ 2
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    simpa [bound] using
      (hvar_lim.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).div_const (ε ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbound_lim.comp hT_lim)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ?_)
  have hTpos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr hmT
  let S_m : Ω → ℝ := fun ω ↦ (T m : ℝ)⁻¹ * ∑ i ∈ Finset.range (T m), Y i ω
  have hS_meas : Measurable S_m :=
    (Finset.measurable_sum _ fun i _ ↦ hY_meas i).const_mul (T m : ℝ)⁻¹
  have hS_bd : ∀ ω : Ω, |S_m ω| ≤ B := fun ω ↦ by
    dsimp only [S_m]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact ((mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ hB (W i ω))) (inv_nonneg.mpr (Nat.cast_nonneg _)))).trans_eq
      (by simp [← mul_assoc, inv_mul_cancel₀ hTpos.ne'])
  have hS_int : Integrable S_m μ := Integrable.of_bound hS_meas.aestronglyMeasurable B
    (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact hS_bd ω)
  have hS_mean : ∫ ω, S_m ω ∂μ = ∫ ω', Y 0 ω' ∂μ := by
    dsimp only [S_m]; rw [integral_const_mul, integral_finsetSum _
      fun i _ ↦ (hY_stat.integrable_iff i).mpr (hY0_Lp.integrable (by norm_num))]
    simp_rw [hY_stat.integral_eq]; simp [← mul_assoc, inv_mul_cancel₀ hTpos.ne']
  have hcheb := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω ↦ sq_nonneg (S_m ω -
    ∫ ω', Y 0 ω' ∂μ))
    (Integrable.of_bound ((hS_int.sub (integrable_const _)).aestronglyMeasurable.pow 2)
      ((B + |∫ ω', Y 0 ω' ∂μ|) ^ 2) (ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_sq]; simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub (S_m ω) (∫ ω', Y 0 ω' ∂μ)).trans (add_le_add (hS_bd ω) le_rfl)) 2)) (ε ^ 2)
  have hvar_eq : ∫ ω, (S_m ω - ∫ ω', Y 0 ω' ∂μ) ^ 2 ∂μ =
      (Var[fun ω ↦ ∑ i ∈ Finset.range (T m), Y i ω; μ] / (T m : ℝ)) * (T m : ℝ)⁻¹ := by
    rw [← hS_mean, ← variance_eq_integral hS_meas.aemeasurable,
      show S_m = (T m : ℝ)⁻¹ • fun ω ↦ ∑ i ∈ Finset.range (T m), Y i ω from rfl, variance_smul]
    ring
  have hsub_set : {ω | ε ≤ dist ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω))
      (∫ ω', ψ (W 0 ω') ∂μ)} ⊆ {ω | ε ^ 2 ≤ (S_m ω - ∫ ω', Y 0 ω' ∂μ) ^ 2} := fun ω hω ↦ by
    change ε ≤ dist ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), Y t.1 ω) (∫ ω', Y 0 ω' ∂μ) at hω
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ Y t ω) (T m), Real.dist_eq] at hω
    change ε ^ 2 ≤ (S_m ω - ∫ ω', Y 0 ω' ∂μ) ^ 2
    rw [← sq_abs (S_m ω - ∫ ω', Y 0 ω' ∂μ)]; exact pow_le_pow_left₀ hε.le hω 2
  have hmul := (mul_le_mul_of_nonneg_left (measureReal_mono hsub_set) (sq_nonneg ε)).trans
    (hcheb.trans_eq hvar_eq)
  rw [mul_comm] at hmul; dsimp only [bound]; exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hmul

private lemma stationary_betaMixing_lln {Ω E ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace E] {W : ℕ → Ω → E}
    (hW_meas : ∀ n, Measurable (W n)) (hW_stat : IsStationaryProcess W μ)
    (hW_beta : ∃ rho betaConst : ℝ, 0 < rho ∧ rho < 1 ∧ 0 ≤ betaConst ∧
      ∀ l : ℕ, natProcessBetaMixing W μ l ≤ betaConst * rho ^ l)
    {l : Filter ι} {T : ι → ℕ} (hT_lim : Tendsto T l atTop)
    {ψ : E → ℝ} (hψ_meas : Measurable ψ) (hψ_int : Integrable (fun ω ↦ ψ (W 0 ω)) μ) :
    TendstoInProb μ (fun m ω ↦ (T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω)) l
      (fun _ ↦ ∫ ω', ψ (W 0 ω') ∂μ) := by
  have htail_lim : Tendsto (fun M : ℕ ↦
      ∫ ω, |ψ (W 0 ω) - truncLevel (M : ℝ) (ψ (W 0 ω))| ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |ψ (W 0 ω)|)
      (fun M ↦ (continuous_abs.measurable.comp ((hψ_meas.comp (hW_meas 0)).sub
        ((measurable_truncLevel M).comp (hψ_meas.comp (hW_meas 0))))).aestronglyMeasurable)
      hψ_int.abs (fun M ↦ ae_of_all μ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact abs_sub_truncLevel_le (Nat.cast_nonneg M) _)
      (ae_of_all μ fun ω ↦ by simpa [sub_self] using
        ((tendsto_const_nhds (x := ψ (W 0 ω))).sub (tendsto_truncLevel_atTop (ψ (W 0 ω)))).abs)
  rw [tendstoInProb_iff_measureReal]; intro ε hε; rw [Metric.tendsto_nhds]; intro δ hδ
  obtain ⟨M, hM_lt⟩ := (htail_lim.eventually (gt_mem_nhds
    (lt_min (by positivity : 0 < ε / 3) (by positivity : 0 < (ε / 3) * (δ / 2))))).exists
  let ψM : E → ℝ := fun x ↦ truncLevel (M : ℝ) (ψ x); let rM : E → ℝ := fun x ↦ ψ x - ψM x
  have hψM_meas : Measurable ψM := (measurable_truncLevel M).comp hψ_meas
  have hψM_int : Integrable (fun ω ↦ ψM (W 0 ω)) μ := Integrable.of_bound
    (hψM_meas.comp (hW_meas 0)).aestronglyMeasurable M
    (ae_of_all μ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_truncLevel_le (Nat.cast_nonneg M) _)
  have hrM_int : Integrable (fun ω ↦ rM (W 0 ω)) μ := hψ_int.sub hψM_int
  have hrM_stat : IsStationaryProcess (fun n ω ↦ rM (W n ω)) μ :=
    hW_stat.comp_measurable (hψ_meas.sub hψM_meas)
  have hlln_M_ev : ∀ᶠ m in l, μ.real {ω | ε / 3 ≤
      dist ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψM (W t.1 ω)) (∫ ω', ψM (W 0 ω') ∂μ)} < δ / 2 :=
    ((tendstoInProb_iff_measureReal _ _ _ _).mp
      (stationary_betaMixing_lln_of_bounded hW_meas hW_stat hW_beta hT_lim hψM_meas
        (fun x ↦ abs_truncLevel_le (Nat.cast_nonneg M) (ψ x))) (ε / 3)
      (by positivity)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hT_lim.eventually_ge_atTop 1, hlln_M_ev] with m hmT hm_trunc
  have hTpos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr hmT
  let avgRem : Ω → ℝ := fun ω ↦ |(T m : ℝ)⁻¹ * ∑ t : Fin (T m), rM (W t.1 ω)|
  have havgRem_int : Integrable avgRem μ := ((integrable_finsetSum Finset.univ fun t _ ↦
    (hrM_stat.integrable_iff t.1).mpr hrM_int).const_mul _).abs
  have havgRem_le : ∫ ω, avgRem ω ∂μ ≤ ∫ ω, |rM (W 0 ω)| ∂μ := by
    refine (integral_mono havgRem_int ((integrable_finsetSum (Finset.univ : Finset (Fin (T m)))
      fun t _ ↦ ((hrM_stat.integrable_iff t.1).mpr hrM_int).abs).const_mul (T m : ℝ)⁻¹)
      fun ω ↦ ?_).trans_eq ?_
    · dsimp only [avgRem]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin (T m)))
        fun t _ ↦ ((hrM_stat.integrable_iff t.1).mpr hrM_int).abs]
      simp_rw [(hrM_stat.comp_measurable continuous_abs.measurable).integral_eq]
      simp [← mul_assoc, inv_mul_cancel₀ hTpos.ne']
  have hm_rem : μ.real {ω | ε / 3 ≤ avgRem ω} < δ / 2 := lt_of_mul_lt_mul_left
    (lt_of_le_of_lt ((mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω ↦ abs_nonneg _) havgRem_int (ε / 3)).trans havgRem_le)
      (lt_of_lt_of_le hM_lt (min_le_right _ _))) (by positivity)
  have hexp_rem : |∫ ω', rM (W 0 ω') ∂μ| < ε / 3 :=
    (norm_integral_le_integral_norm (fun ω' ↦ rM (W 0 ω'))).trans_lt
      (by simpa [Real.norm_eq_abs] using lt_of_lt_of_le hM_lt (min_le_left _ _))
  have hexp_split : ∫ ω', ψ (W 0 ω') ∂μ = (∫ ω', ψM (W 0 ω') ∂μ) + ∫ ω', rM (W 0 ω') ∂μ := by
    rw [← integral_add hψM_int hrM_int]; congr 1 with ω; simp [rM]
  have hsub_union : {ω | ε ≤ dist ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω))
      (∫ ω', ψ (W 0 ω') ∂μ)} ⊆ {ω | ε / 3 ≤ dist ((T m : ℝ)⁻¹ *
        ∑ t : Fin (T m), ψM (W t.1 ω)) (∫ ω', ψM (W 0 ω') ∂μ)} ∪ {ω | ε / 3 ≤ avgRem ω} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot; rcases hnot with ⟨h1, h2⟩
    change ε ≤ dist ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω)) (∫ ω', ψ (W 0 ω') ∂μ) at hω
    rw [Real.dist_eq] at hω h1
    have hsum_split : (T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω) =
        ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψM (W t.1 ω)) +
          ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), rM (W t.1 ω)) := by
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 2; ext t; simp [rM]
    have htri : |(T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (W t.1 ω) - ∫ ω', ψ (W 0 ω') ∂μ| ≤
        |(T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψM (W t.1 ω) - ∫ ω', ψM (W 0 ω') ∂μ| + avgRem ω +
          |∫ ω', rM (W 0 ω') ∂μ| := by
      rw [hsum_split, hexp_split, show ∀ a b c d : ℝ,
        (a + b) - (c + d) = (a - c) + b - d from fun a b c d ↦ by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub_union).trans_lt
    ((measureReal_union_le _ _).trans_lt ((add_lt_add hm_trunc hm_rem).trans_eq (add_halves δ)))

/-! ### 2. Population Projected CDF and Uniform Regularity Bounds -/

/-- Population projected empirical distribution limit `G_h(x) = P(hᵀ R_0 F_1 ≤ x)`
(`MainScript-July.tex` L549–550). -/
def projCdf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (R0 : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ) (x : ℝ) : ℝ :=
  μ.real {ω | (∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * M.F 1 ω l) ≤ x}

theorem projCdf_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (M : ApproxFactorProcess Ω K) (R0 : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ) (x : ℝ) :
    projCdf μ M R0 h x =
      μ.real {ω | (∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * M.F 1 ω l) ≤ x} := (rfl)

private lemma abs_sum_mul_le_vecNorm {K : ℕ} (u v : Fin K → ℝ) :
    |∑ k : Fin K, u k * v k| ≤ vecNorm u * vecNorm v := by
  rw [← Real.sqrt_sq_eq_abs, vecNorm_apply, vecNorm_apply, vecSqNorm_apply, vecSqNorm_apply,
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v)

private lemma abs_sum_sub_sum_le {K : ℕ} (h₁ h₂ v : Fin K → ℝ) :
    |(∑ k : Fin K, h₁ k * v k) - (∑ k : Fin K, h₂ k * v k)| ≤
      vecNorm (fun k ↦ h₁ k - h₂ k) * vecNorm v := by
  rw [← Finset.sum_sub_distrib]; simp_rw [← sub_mul]; exact abs_sum_mul_le_vecNorm _ _

private lemma dot_mulVec_eq {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (h v : Fin K → ℝ) :
    (∑ k : Fin K, h k * ∑ j : Fin K, A k j * v j) = ∑ j : Fin K, (Aᵀ *ᵥ h) j * v j := by
  simp_rw [Finset.mul_sum, Matrix.mulVec_apply_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_apply]; ring

private lemma vecNorm_single_one {K : ℕ} (k : Fin K) : vecNorm (Pi.single k (1 : ℝ)) = 1 := by
  rw [vecNorm_apply, vecSqNorm_apply]
  have hsq : ∀ i : Fin K, (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i) ^ 2 =
      Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) i := fun i ↦ by by_cases hi : i = k <;> simp [hi]
  simp_rw [hsq]; simp

private lemma vecNorm_smul_inv_self {K : ℕ} {v : Fin K → ℝ} (hv : 0 < vecNorm v) :
    vecNorm (fun k ↦ (vecNorm v)⁻¹ * v k) = 1 := by
  have hsq : (vecNorm v) ^ 2 = vecSqNorm v := by
    rw [vecNorm_apply, vecSqNorm_apply]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i))
  rw [vecNorm_apply, vecSqNorm_apply]
  have hsum : ∑ k : Fin K, ((vecNorm v)⁻¹ * v k) ^ 2 = 1 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← vecSqNorm_apply, ← hsq, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hv.ne')
  rw [hsum, Real.sqrt_one]

private lemma exists_rot_norm_lower_bound {K : ℕ} (hK : 0 < K)
    {R0 : Matrix (Fin K) (Fin K) ℝ} (hR0 : IsUnit R0.det) :
    ∃ cMin : ℝ, 0 < cMin ∧ ∀ h : Fin K → ℝ, vecNorm h = 1 → cMin ≤ vecNorm (R0ᵀ *ᵥ h) := by
  have hu0_mem : (WithLp.toLp 2 (Pi.single ⟨0, hK⟩ (1 : ℝ))) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1 := by
    simp only [Metric.mem_sphere, dist_zero_right]
    rw [← vecNorm_eq_euclideanNorm]; exact vecNorm_single_one ⟨0, hK⟩
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin K) ↦ vecNorm (R0ᵀ *ᵥ u.ofLp)) := by
    simp_rw [vecNorm_apply, vecSqNorm_apply, Matrix.mulVec_apply_eq_sum]
    have hcoord : ∀ k : Fin K, Continuous (fun u : EuclideanSpace ℝ (Fin K) ↦ u.ofLp k) :=
      fun k ↦ PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k
    fun_prop
  obtain ⟨uMin, huMin_mem, huMin_isMin⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin K)) 1).exists_isMinOn ⟨_,
      hu0_mem⟩ hcont.continuousOn
  refine ⟨vecNorm (R0ᵀ *ᵥ uMin.ofLp), ?_, fun h hh ↦ huMin_isMin (by
    simp only [Metric.mem_sphere, dist_zero_right]; rwa [← vecNorm_eq_euclideanNorm])⟩
  by_contra hle
  have h0 : vecNorm (R0ᵀ *ᵥ uMin.ofLp) = 0 := le_antisymm (not_lt.mp hle) (vecNorm_nonneg _)
  have hsq0 : ∑ j : Fin K, (R0ᵀ *ᵥ uMin.ofLp) j ^ 2 = 0 := by
    rw [← vecSqNorm_apply, ← Real.sqrt_eq_zero (by rw [vecSqNorm_apply]; positivity),
      ← vecNorm_apply]; exact h0
  have hvec0 : R0ᵀ *ᵥ uMin.ofLp = 0 := by
    ext j; exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 j (Finset.mem_univ j))
  have hdet0 : IsUnit R0ᵀ.det := by simpa [Matrix.det_transpose] using hR0
  have hu0 : uMin.ofLp = 0 := by
    calc uMin.ofLp = (1 : Matrix (Fin K) (Fin K) ℝ) *ᵥ uMin.ofLp := (Matrix.one_mulVec _).symm
      _ = (R0ᵀ⁻¹ * R0ᵀ) *ᵥ uMin.ofLp := by rw [Matrix.nonsing_inv_mul R0ᵀ hdet0]
      _ = R0ᵀ⁻¹ *ᵥ (R0ᵀ *ᵥ uMin.ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hvec0, Matrix.mulVec_zero]
  have hnorm0 : ‖uMin‖ = 0 := by
    rw [← vecNorm_eq_euclideanNorm uMin.ofLp, hu0]; simp [vecNorm_apply, vecSqNorm_apply]
  simp only [Metric.mem_sphere, dist_zero_right] at huMin_mem; linarith

private lemma gProj_unif_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ}
    {M : ApproxFactorProcess Ω K} {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ}
    {gProj : (Fin K → ℝ) → ℝ → ℝ} {deltaEps : ℝ}
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ (u : Fin K → ℝ), vecNorm u = 1 → ∀ y : ℝ, gProj u y ≤ Mg := by
  obtain ⟨suppBound, hsupp⟩ := hA1.proj_supp_bounded; obtain ⟨derivBound, hderiv⟩ :=
    hA1.proj_deriv_bounded
  let Bsupp : ℝ := max suppBound 0 + 1; let Bderiv : ℝ := max derivBound 0
  have hBderiv_nn : 0 ≤ Bderiv := le_max_right _ _
  refine ⟨2 * Bsupp * Bderiv, by positivity, fun u hu y ↦ ?_⟩
  by_cases hy : y ∈ Set.Icc (-suppBound) suppBound
  · have hg_left : gProj u (-Bsupp) = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      linarith [(hsupp u hu hmem).1, le_max_left suppBound 0]
    have hcd : ContDiff ℝ 1 (gProj u) := (hderiv u hu).1
    have hle_y : -Bsupp ≤ y := by linarith [hy.1, le_max_left suppBound 0]
    have hy_le : y ≤ Bsupp := by linarith [hy.2, le_max_left suppBound 0]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Bsupp) (b := y)
      (fun z _ ↦ (hcd.differentiable one_ne_zero z).hasDerivAt)
      (hcd.continuous_deriv_one.intervalIntegrable (-Bsupp) y)
    rw [hg_left, sub_zero, intervalIntegral.integral_of_le hle_y] at hftc
    refine hftc ▸ ((setIntegral_mono_on (g := fun _ ↦ Bderiv)
      (hcd.continuous_deriv_one.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun z _ ↦ by
        by_cases hz : z ∈ tsupport (gProj u)
        · exact (le_abs_self _).trans (((hderiv u hu).2 z hz).trans (le_max_left _ _))
        · rw [deriv_of_notMem_tsupport hz]; exact hBderiv_nn).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle_y])).trans
      (mul_le_mul_of_nonneg_right (by linarith) hBderiv_nn)
  · rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hsupp u hu hmem)]; positivity

private lemma projCdf_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {K : ℕ} (M : ApproxFactorProcess Ω K) (R0 : Matrix (Fin K) (Fin K) ℝ)
    (h : Fin K → ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) : projCdf μ M R0 h x₁ ≤ projCdf μ M R0 h x₂ :=
  measureReal_mono fun _ hω ↦ hω.trans hx

private lemma projCdf_lipschitz {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K)
    {M : ApproxFactorProcess Ω K} {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ}
    {gProj : (Fin K → ℝ) → ℝ → ℝ} {deltaEps : ℝ}
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    {R0 : Matrix (Fin K) (Fin K) ℝ} (hR0 : IsUnit R0.det) :
    ∃ Lx : ℝ, 0 ≤ Lx ∧ ∀ (h : Fin K → ℝ), vecNorm h = 1 → ∀ x₁ x₂ : ℝ,
      |projCdf μ M R0 h x₁ - projCdf μ M R0 h x₂| ≤ Lx * |x₁ - x₂| := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ := exists_rot_norm_lower_bound hK hR0
  obtain ⟨Mg, hMg_nn, hMg⟩ := gProj_unif_bound hA1
  refine ⟨Mg / cMin, div_nonneg hMg_nn hcMin_pos.le, fun h hh x₁ x₂ ↦ ?_⟩
  have hle_case : ∀ a b : ℝ, a ≤ b →
      projCdf μ M R0 h b - projCdf μ M R0 h a ≤ (Mg / cMin) * (b - a) := fun a b hab ↦ by
    let v : Fin K → ℝ := R0ᵀ *ᵥ h
    have hv_pos : 0 < vecNorm v := lt_of_lt_of_le hcMin_pos (hcMin h hh)
    let r : ℝ := vecNorm v; let u : Fin K → ℝ := fun l ↦ r⁻¹ * v l
    have hu_unit : vecNorm u = 1 := vecNorm_smul_inv_self hv_pos
    let Z : Ω → ℝ := fun ω ↦ ∑ l : Fin K, u l * M.F 1 ω l
    have hZ_meas : Measurable Z :=
      Finset.measurable_sum _ fun l _ ↦ ((measurable_pi_apply l).comp (hA1.F_meas 1)).const_mul _
    have hset_eq : ∀ y : ℝ, {ω | (∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * M.F 1 ω l) ≤ y} =
        Z ⁻¹' Set.Iic (y / r) := fun y ↦ by
      ext ω; rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic,
        show (∑ k : Fin K, h k * ∑ l : Fin K, R0 k l * M.F 1 ω l) = r * Z ω from by
          rw [dot_mulVec_eq]; dsimp only [Z, u, v]; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hv_pos.ne', one_mul],
        mul_comm r (Z ω), le_div_iff₀ hv_pos]
    rw [projCdf_def, projCdf_def, hset_eq b, hset_eq a]
    have hab_r : a / r ≤ b / r := div_le_div_of_nonneg_right hab hv_pos.le
    rw [← measureReal_sdiff (Set.preimage_mono (Set.Iic_subset_Iic.mpr hab_r))
        (hZ_meas measurableSet_Iic),
      show Z ⁻¹' Set.Iic (b / r) \ Z ⁻¹' Set.Iic (a / r) = Z ⁻¹' Set.Ioc (a / r) (b / r) from by
        ext ω; simp [Set.mem_Ioc, and_comm],
      Measure.real, ← Measure.map_apply hZ_meas measurableSet_Ioc, hA1.proj_density_eq u hu_unit]
    have hint_g : IntegrableOn (fun y ↦ gProj u y) (Set.Ioc (a / r) (b / r)) volume :=
      IntegrableOn.of_bound measure_Ioc_lt_top
        ((hA1.proj_deriv_bounded.choose_spec u hu_unit).1.continuous.aestronglyMeasurable.restrict)
        Mg (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs,
            abs_of_nonneg (hA1.proj_density_nonneg u hu_unit y)]; exact hMg u hu_unit y)
    rw [withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_of_all _ fun y ↦ hA1.proj_density_nonneg u hu_unit y),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun y _ ↦
        hA1.proj_density_nonneg u hu_unit y)]
    refine (setIntegral_mono_on hint_g (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun y _ ↦ hMg u hu_unit y).trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab_r,
      show (b / r - a / r) * Mg = (Mg / r) * (b - a) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hMg_nn hcMin_pos (hcMin h hh))
      (sub_nonneg.mpr hab)
  rcases le_total x₁ x₂ with hx | hx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (projCdf_mono M R0 h hx)), abs_sub_comm x₁ x₂,
      abs_of_nonneg (sub_nonneg.mpr hx)]; exact hle_case x₁ x₂ hx
  · rw [abs_of_nonneg (sub_nonneg.mpr (projCdf_mono M R0 h hx)),
      abs_of_nonneg (sub_nonneg.mpr hx)]; exact hle_case x₂ x₁ hx

private lemma ae_rot_factor_vecNorm_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (R0 : Matrix (Fin K) (Fin K) ℝ) :
    ∃ MF : ℝ, 0 < MF ∧ ∀ᵐ ω ∂μ, ∀ n : ℕ, vecNorm (R0 *ᵥ M.F ((n : ℤ) + 1) ω) ≤ MF := by
  obtain ⟨suppBound, hsupp⟩ := hA1.proj_supp_bounded; let Bsupp : ℝ := max suppBound 0 + 1
  let MF : ℝ := Real.sqrt (∑ j : Fin K, ((∑ k : Fin K, |R0 j k|) * Bsupp) ^ 2) + 1
  have hcoord_null : ∀ (n : ℕ) (k : Fin K), μ {ω | Bsupp < |M.F ((n : ℤ) + 1) ω k|} = 0 := by
    intro n k; let ek : Fin K → ℝ := Pi.single k (1 : ℝ); have hek : vecNorm ek = 1 :=
      vecNorm_single_one k
    let Yk : ℕ → Ω → ℝ := fun m ω ↦ M.F ((m : ℤ) + 1) ω k
    have hYk_meas : ∀ m, Measurable (Yk m) :=
      fun m ↦ (measurable_pi_apply k).comp (hA1.F_meas ((m : ℤ) + 1))
    let Sout : Set ℝ := {y : ℝ | Bsupp < |y|}
    have hSout_meas : MeasurableSet Sout :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have h0_1 : μ {ω | Bsupp < |M.F 1 ω k|} = 0 := by
      have hmap := hA1.proj_density_eq ek hek
      have hek_dot : (fun ω ↦ ∑ j : Fin K, ek j * M.F 1 ω j) = fun ω ↦ M.F 1 ω k :=
        funext fun ω ↦ (Finset.sum_eq_single k (fun _ _ hj ↦ by
          simp only [ek, Pi.single_eq_of_ne hj, zero_mul])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans
            (by simp only [ek, Pi.single_eq_same, one_mul])
      rw [hek_dot] at hmap
      rw [show {ω | Bsupp < |M.F 1 ω k|} = Yk 0 ⁻¹' Sout from by ext ω; simp [Yk, Sout],
        ← Measure.map_apply (hYk_meas 0) hSout_meas,
        show Yk 0 = fun ω ↦ M.F 1 ω k from by ext ω; simp [Yk], hmap,
          withDensity_apply _ hSout_meas]
      refine setLIntegral_eq_zero hSout_meas fun y hy ↦ ?_
      have hy_not : y ∉ Set.Icc (-suppBound) suppBound := fun hyIcc ↦ by
        have habs : |y| ≤ max suppBound 0 :=
          abs_le.mpr ⟨by linarith [hyIcc.1, le_max_left suppBound 0],
            hyIcc.2.trans (le_max_left _ _)⟩
        have hyB : Bsupp < |y| := hy; linarith
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hy_not (hsupp ek hek hmem)]
    have hYk_stat : IsStationaryProcess Yk μ :=
      hA1.stationary.comp_measurable ((measurable_pi_apply k).comp measurable_fst)
    rw [show {ω | Bsupp < |M.F ((n : ℤ) + 1) ω k|} = Yk n ⁻¹' Sout from rfl,
      ← Measure.map_apply (hYk_meas n) hSout_meas, (hYk_stat.identDistrib_coord n).map_eq,
      Measure.map_apply (hYk_meas 0) hSout_meas,
      show Yk 0 ⁻¹' Sout = {ω | Bsupp < |M.F 1 ω k|} from (by ext ω; simp [Yk, Sout])]
    exact h0_1
  refine ⟨MF, by positivity, ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_)
    (measure_iUnion_null fun n ↦ measure_iUnion_null fun k ↦ hcoord_null n k))⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]; by_contra hnot; push Not at hnot; apply hω; intro n
  have hsq_le : vecSqNorm (R0 *ᵥ M.F ((n : ℤ) + 1) ω) ≤
      ∑ j : Fin K, ((∑ k : Fin K, |R0 j k|) * Bsupp) ^ 2 := by
    rw [vecSqNorm_apply]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq_abs, Matrix.mulVec_apply_eq_sum]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans ?_) 2
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hnot n k) (abs_nonneg _)
  exact (show vecNorm (R0 *ᵥ M.F ((n : ℤ) + 1) ω) ≤
    Real.sqrt (∑ j : Fin K, ((∑ k : Fin K, |R0 j k|) * Bsupp) ^ 2) from
      vecNorm_apply _ ▸ Real.sqrt_le_sqrt hsq_le).trans (by linarith)

/-! ### 3. Uniform Consistency of Oracle Empirical CDF -/

private def rotFMat {Ω : Type*} {K : ℕ} (M : ApproxFactorProcess Ω K)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (T : ℕ) (ω : Ω) : Matrix (Fin T) (Fin K) ℝ :=
  Matrix.of fun t k ↦ ∑ j, R0 k j * M.F ((t.1 : ℤ) + 1) ω j

private lemma tildeG_eq_hatG {T K : ℕ} (h : Fin K → ℝ) (F : Matrix (Fin T) (Fin K) ℝ) (x : ℝ) :
    tildeG h F x = hatG h F x := by rw [tildeG_def, hatG_def]

private lemma abs_tildeG_sub_projCdf_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T K : ℕ} (M : ApproxFactorProcess Ω K)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (F : Matrix (Fin T) (Fin K) ℝ) (h : Fin K → ℝ) (x : ℝ) :
    |tildeG h F x - projCdf μ M R0 h x| ≤ 1 := by
  rw [tildeG_def]
  have ha1 : 0 ≤ (T : ℝ)⁻¹ * ∑ t : Fin T, if (∑ k : Fin K, h k * F t k) ≤ x then (1 : ℝ) else 0 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have ha2 : (T : ℝ)⁻¹ * ∑ t : Fin T, (if (∑ k : Fin K, h k * F t k) ≤ x then (1 : ℝ) else 0) ≤
    1 := by
    by_cases hT : T = 0
    · simp [hT]
    · have hTp : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by
        split_ifs <;> norm_num) (inv_nonneg.mpr hTp.le)).trans_eq (by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hTp.ne'])
  have hb1 : 0 ≤ projCdf μ M R0 h x := measureReal_nonneg
  have hb2 : projCdf μ M R0 h x ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma empCdf_sandwich {T K : ℕ} (h₁ h₂ : Fin K → ℝ) (F₁ F₂ : Matrix (Fin T) (Fin K) ℝ)
    {x y δ : ℝ} (hxy : |x - y| ≤ δ)
    (hdiff : ∀ t : Fin T, |(∑ k : Fin K, h₁ k * F₁ t k) - (∑ k : Fin K, h₂ k * F₂ t k)| ≤ δ) :
    hatG h₂ F₂ (y - 2 * δ) ≤ hatG h₁ F₁ x ∧ hatG h₁ F₁ x ≤ hatG h₂ F₂ (y + 2 * δ) := by
  rw [hatG_def, hatG_def, hatG_def]
  constructor <;> refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg T))
  · split_ifs with hA hB hB
    · exact le_rfl
    · exfalso; exact hB (by linarith [(abs_le.mp (hdiff t)).2, (abs_le.mp hxy).1])
    · norm_num
    · exact le_rfl
  · split_ifs with hA hB hB
    · exact le_rfl
    · exfalso; exact hB (by linarith [(abs_le.mp (hdiff t)).1, (abs_le.mp hxy).2])
    · norm_num
    · exact le_rfl

private lemma measurable_rotProj_one {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (M : ApproxFactorProcess Ω K) (hF : Measurable (M.F 1))
    (R0 : Matrix (Fin K) (Fin K) ℝ) (u : Fin K → ℝ) :
    Measurable (fun ω ↦ ∑ k : Fin K, u k * ∑ j : Fin K, R0 k j * M.F 1 ω j) :=
  Finset.measurable_sum _ fun _ _ ↦ Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦
    Measurable.const_mul ((measurable_pi_apply j).comp hF) _) _

private lemma projCdf_ball_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {K : ℕ} (M : ApproxFactorProcess Ω K) (R0 : Matrix (Fin K) (Fin K) ℝ)
    {h₁ h₂ : Fin K → ℝ} {x₁ x₂ δ : ℝ} (hx : |x₁ - x₂| ≤ δ)
    (hdiff : ∀ᵐ ω ∂μ, |(∑ k : Fin K, h₁ k * ∑ j : Fin K, R0 k j * M.F 1 ω j) -
      (∑ k : Fin K, h₂ k * ∑ j : Fin K, R0 k j * M.F 1 ω j)| ≤ δ) :
    projCdf μ M R0 h₁ x₁ ≤ projCdf μ M R0 h₂ (x₂ + 2 * δ) := by
  rw [projCdf_def, projCdf_def, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hdiff] with ω hω hmem
  change (∑ k : Fin K, h₂ k * ∑ j : Fin K, R0 k j * M.F 1 ω j) ≤ x₂ + 2 * δ
  have hmem' : (∑ k : Fin K, h₁ k * ∑ j : Fin K, R0 k j * M.F 1 ω j) ≤ x₁ := hmem
  linarith [(abs_le.mp hω).1, (abs_le.mp hx).2]

/-- **Uniform Consistency of Oracle Empirical CDF** (`MainScript-July.tex` L549–550, Lemma B.3(ii)):
under `Assumption 1` and invertible `R_0`, the oracle empirical distribution function
`tildeG h (R_0 F) x` converges uniformly over `‖h‖ = 1` and `x ∈ ℝ` in probability to
`projCdf μ M R0 h x`. -/
theorem oracle_cdf_uniform_consistency {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (hR0 : IsUnit R0.det) :
    TendstoInProb μ (fun m ω ↦
      sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
        d = |tildeG (T := T m) h (fun t k ↦ ∑ j, R0 k j * M.F ((t.1 : ℤ) + 1) ω j) x -
              projCdf μ M R0 h x|}) l (fun _ ↦ 0) := by
  by_cases hK : K = 0
  · subst hK; refine tendstoInProb_zero_of_forall_lt fun ε hε m ω ↦ ?_
    have hempty : {d : ℝ | ∃ (h : Fin 0 → ℝ) (x : ℝ), vecNorm h = 1 ∧ d = |tildeG (T := T m) h
        (fun t k ↦ ∑ j, R0 k j * M.F ((t.1 : ℤ) + 1) ω j) x - projCdf μ M R0 h x|} = ∅ := by
      ext d; simp [vecNorm_apply, vecSqNorm_apply]
    rw [hempty, Real.sSup_empty, Real.dist_eq, sub_zero, abs_zero]; exact hε
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  obtain ⟨Lx, _, hLx⟩ := projCdf_lipschitz hK_pos hA1 hR0
  obtain ⟨MF, hMF_pos, hae_MF⟩ := ae_rot_factor_vecNorm_le hA1 R0
  rw [tendstoInProb_iff_measureReal]; intro ε hε
  let δ0 : ℝ := ε / (16 * (Lx + 1)); let η : ℝ := δ0 / MF
  obtain ⟨Sset, hS_sub, hS_fin, hS_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_sphere (0 : EuclideanSpace ℝ (Fin K)) 1)
      (by positivity : 0 < η)
  obtain ⟨Xset, _, hX_fin, hX_cov⟩ :=
    finite_cover_balls_of_compact (isCompact_Icc : IsCompact (Set.Icc (-MF - 1) (MF +
      1))) (by positivity : 0 < δ0)
  have hF1_ae : ∀ᵐ ω ∂μ, vecNorm (R0 *ᵥ M.F 1 ω) ≤ MF := hae_MF.mono fun ω hω ↦ by simpa using hω 0
  let gridEv : (EuclideanSpace ℝ (Fin K) × ℝ) → ℝ → ι → Set Ω := fun p y m ↦
    {ω | ε / 4 ≤ |tildeG p.1.ofLp (rotFMat M R0 (T m) ω) y - projCdf μ M R0 p.1.ofLp y|}
  have hgrid_tendsto : ∀ p : EuclideanSpace ℝ (Fin K) × ℝ, ∀ y : ℝ,
      Tendsto (fun m ↦ μ.real (gridEv p y m)) l (𝓝 0) := fun p y ↦ by
    let ψ : (Fin K → ℝ) × (ℕ → ℝ) → ℝ :=
      fun z ↦ if (∑ k : Fin K, p.1 k * ∑ j : Fin K, R0 k j * z.1 j) ≤ y then (1 : ℝ) else 0
    have hψ_meas : Measurable ψ := Measurable.ite (measurableSet_le
      (Finset.measurable_sum _ fun _ _ ↦ Measurable.const_mul (Finset.measurable_sum _ fun j _ ↦
        Measurable.const_mul ((measurable_pi_apply j).comp measurable_fst) _) _)
      measurable_const) measurable_const measurable_const
    refine ((tendstoInProb_iff_measureReal _ _ _ _).mp
      (stationary_betaMixing_lln_of_bounded (measurable_wProc hA1) hA1.stationary hA1.beta_mixing
        hT_lim hψ_meas (B := 1) (fun z ↦ by dsimp only [ψ]; split_ifs <;> norm_num))
      (ε / 4) (by positivity)).congr fun m ↦ ?_
    congr 1; ext ω; dsimp only [gridEv]; simp only [Set.mem_ofPred_eq]
    have hemp : ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), ψ (wProc M t.1 ω)) =
        tildeG p.1.ofLp (rotFMat M R0 (T m) ω) y := by rw [tildeG_def]; rfl
    have hexp : (∫ ω', ψ (wProc M 0 ω') ∂μ) = projCdf μ M R0 p.1.ofLp y := by
      rw [projCdf_def]
      let E : Set Ω := {ω' | (∑ k : Fin K, p.1 k * ∑ j : Fin K, R0 k j * M.F 1 ω' j) ≤ y}
      have hE_meas : MeasurableSet E :=
        measurableSet_le (measurable_rotProj_one M (hA1.F_meas 1) R0 p.1) measurable_const
      rw [show (fun ω' ↦ ψ (wProc M 0 ω')) = E.indicator (1 : Ω → ℝ) from by
        ext ω'; by_cases hω' : (∑ k : Fin K, p.1 k * ∑ j : Fin K, R0 k j * M.F 1 ω' j) ≤ y <;>
          simp [ψ, wProc, E, hω'], integral_indicator_one hE_meas]
    rw [Real.dist_eq, hemp, hexp]
  let gridPts : Finset (EuclideanSpace ℝ (Fin K) × ℝ) := hS_fin.toFinset ×ˢ hX_fin.toFinset
  have hsum_lim : Tendsto (fun m ↦ ∑ p ∈ gridPts, (μ.real (gridEv p (p.2 + 2 * δ0) m) +
      μ.real (gridEv p (p.2 - 2 * δ0) m))) l (𝓝 0) := tendsto_finset_sum_zero gridPts
    (fun p m ↦ μ.real (gridEv p (p.2 + 2 * δ0) m) + μ.real (gridEv p (p.2 - 2 * δ0) m))
    fun p _ ↦ by simpa only [add_zero] using
      (hgrid_tendsto p (p.2 + 2 * δ0)).add (hgrid_tendsto p (p.2 - 2 * δ0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ?_)
  have hTpos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr hmT
  have hsub_ev : {ω | ε ≤ dist (sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
      d = |tildeG h (rotFMat M R0 (T m) ω) x - projCdf μ M R0 h x|}) 0} ⊆
      {ω | ¬ ∀ n : ℕ, vecNorm (R0 *ᵥ M.F ((n : ℤ) + 1) ω) ≤ MF} ∪
      ⋃ p ∈ gridPts, (gridEv p (p.2 + 2 * δ0) m ∪ gridEv p (p.2 - 2 * δ0) m) := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists, not_and] at hnot
    rcases hnot with ⟨hgood_not, hgrid_not⟩
    have hgood : ∀ n : ℕ, vecNorm (R0 *ᵥ M.F ((n : ℤ) + 1) ω) ≤ MF := by
      by_contra hn; exact hgood_not hn
    refine (dist_sSup₂_lt_of_forall_le (by positivity) (by linarith : (3 / 4) * ε < ε)
      (fun _ _ _ ↦ abs_nonneg _) fun h x hh ↦ ?_).not_ge hω
    have hdot_le : ∀ (u : Fin K → ℝ) (n : ℕ),
        |∑ k : Fin K, u k * ∑ j : Fin K, R0 k j * M.F ((n : ℤ) + 1) ω j| ≤ vecNorm u * MF :=
      fun u n ↦ (abs_sum_mul_le_vecNorm u (R0 *ᵥ M.F ((n : ℤ) + 1) ω)).trans
        (mul_le_mul_of_nonneg_left (hgood n) (vecNorm_nonneg u))
    have hdot_ae : ∀ u : Fin K → ℝ,
        ∀ᵐ ω' ∂μ, |∑ k : Fin K, u k * ∑ j : Fin K, R0 k j * M.F 1 ω' j| ≤ vecNorm u * MF :=
      fun u ↦ hF1_ae.mono fun ω' hω' ↦
        (abs_sum_mul_le_vecNorm u _).trans (mul_le_mul_of_nonneg_left hω' (vecNorm_nonneg u))
    rcases le_or_gt x (-MF - 1) with hx_low | hx_nlow
    · have ht0 : tildeG h (rotFMat M R0 (T m) ω) x = 0 := by
        rw [tildeG_def, mul_eq_zero]; right
        refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right_iff.mpr fun hle ↦ ?_
        dsimp only [rotFMat, Matrix.of_apply] at hle
        have hbd := neg_le_of_abs_le (hdot_le h t.1); rw [hh, one_mul] at hbd; linarith
      have hp0 : projCdf μ M R0 h x = 0 := by
        rw [projCdf_def, measureReal_eq_zero_iff]
        refine measure_mono_null (fun ω' (hω' : _ ≤ x) ↦ ?_) (ae_iff.mp (hdot_ae h))
        change ¬ (|∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F 1 ω' j| ≤ vecNorm h * MF)
        rw [hh, one_mul]; push Not; linarith [neg_le_abs (∑ k : Fin K, h k * ∑ j : Fin K,
          R0 k j * M.F 1 ω' j)]
      rw [ht0, hp0, sub_zero, abs_zero]; linarith
    rcases le_or_gt (MF + 1) x with hx_high | hx_nhigh
    · have ht1 : tildeG h (rotFMat M R0 (T m) ω) x = 1 := by
        rw [tildeG_def, show (∑ t : Fin (T m), if (∑ k : Fin K, h k * rotFMat M R0 (T m) ω t k) ≤ x
          then (1 : ℝ) else 0) = (T m : ℝ) from (Finset.sum_congr rfl fun t _ ↦ ite_eq_left_iff.mpr
            fun hnl ↦ by
              dsimp only [rotFMat, Matrix.of_apply] at hnl
              have hbd := le_of_abs_le (hdot_le h t.1); rw [hh, one_mul] at hbd; linarith).trans
          (by simp), inv_mul_cancel₀ hTpos.ne']
      have hp1 : projCdf μ M R0 h x = 1 := by
        rw [projCdf_def, measureReal_def]
        have hcompl0 : μ {ω' | (∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F 1 ω' j) ≤ x}ᶜ = 0 := by
          refine measure_mono_null (fun ω' hω' ↦ ?_) (ae_iff.mp (hdot_ae h))
          change ¬ ((∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F 1 ω' j) ≤ x) at hω'
          rw [not_le] at hω'; change ¬ (|∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F 1 ω' j| ≤
            vecNorm h * MF)
          rw [hh, one_mul]; push Not; exact lt_of_lt_of_le (by linarith) (le_abs_self _)
        have h1 := measure_add_measure_compl (measurableSet_le
          (measurable_rotProj_one M (hA1.F_meas 1) R0 h)
            (measurable_const : Measurable fun _ : Ω ↦ x)) (μ := μ)
        rw [hcompl0, add_zero, measure_univ] at h1; rw [h1, ENNReal.toReal_one]
      rw [ht1, hp1, sub_self, abs_zero]; linarith
    obtain ⟨u0, hu0_set, hu0_ball⟩ := Set.mem_iUnion₂.mp (hS_cov (show
      WithLp.toLp 2 h ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin K)) 1 by
        simp only [Metric.mem_sphere, dist_zero_right]; rwa [← vecNorm_eq_euclideanNorm]))
    obtain ⟨x0, hx0_set, hx0_ball⟩ := Set.mem_iUnion₂.mp (hX_cov ⟨hx_nlow.le, hx_nhigh.le⟩)
    have hu0_unit : vecNorm u0.ofLp = 1 := by
      have hsp := hS_sub hu0_set; simp only [Metric.mem_sphere, dist_zero_right] at hsp
      rwa [vecNorm_eq_euclideanNorm]
    have hdist_u : vecNorm (fun k ↦ h k - u0 k) < η := by
      rw [Metric.mem_ball, EuclideanSpace.dist_eq] at hu0_ball
      simpa [vecNorm_apply, vecSqNorm_apply, Real.dist_eq] using hu0_ball
    have hdist_x : |x - x0| ≤ δ0 := (Metric.mem_ball.mp hx0_ball).le
    obtain ⟨ht_lb, ht_ub⟩ := empCdf_sandwich h u0.ofLp (rotFMat M R0 (T m) ω) (rotFMat M R0 (T m) ω)
      hdist_x fun t ↦ (abs_sum_sub_sum_le h u0.ofLp (R0 *ᵥ M.F ((t.1 : ℤ) + 1) ω)).trans
        ((mul_le_mul hdist_u.le (hgood t.1) (vecNorm_nonneg _) (by positivity)).trans_eq
          (div_mul_cancel₀ δ0 hMF_pos.ne'))
    have hae_diff : ∀ᵐ ω' ∂μ, |(∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F 1 ω' j) -
        (∑ k : Fin K, u0 k * ∑ j : Fin K, R0 k j * M.F 1 ω' j)| ≤ δ0 := hF1_ae.mono fun ω' hω' ↦
      (abs_sum_sub_sum_le h u0.ofLp (R0 *ᵥ M.F 1 ω')).trans
        ((mul_le_mul hdist_u.le hω' (vecNorm_nonneg _) (by positivity)).trans_eq
          (div_mul_cancel₀ δ0 hMF_pos.ne'))
    have hproj_ub : projCdf μ M R0 h x ≤ projCdf μ M R0 u0.ofLp (x0 + 2 * δ0) :=
      projCdf_ball_le M R0 hdist_x hae_diff
    have hproj_lb : projCdf μ M R0 u0.ofLp (x0 - 2 * δ0) ≤ projCdf μ M R0 h x := by
      simpa using projCdf_ball_le M R0 (h₁ := u0.ofLp) (h₂ := h) (x₁ := x0 - 2 * δ0)
        (x₂ := x - 2 * δ0) (δ := δ0)
        (by rw [show (x0 - 2 * δ0) - (x - 2 * δ0) = -(x - x0) by ring, abs_neg]; exact hdist_x)
        (hae_diff.mono fun ω' hω' ↦ by rw [abs_sub_comm]; exact hω')
    have hgrid_p := hgrid_not (u0, x0) (Finset.mem_product.mpr
      ⟨hS_fin.mem_toFinset.mpr hu0_set, hX_fin.mem_toFinset.mpr hx0_set⟩)
    have hp_plus : |hatG u0.ofLp (rotFMat M R0 (T m) ω) (x0 + 2 * δ0) -
        projCdf μ M R0 u0.ofLp (x0 + 2 * δ0)| < ε / 4 := by
      rw [← tildeG_eq_hatG]; exact not_le.mp hgrid_p.1
    have hp_minus : |hatG u0.ofLp (rotFMat M R0 (T m) ω) (x0 - 2 * δ0) -
        projCdf μ M R0 u0.ofLp (x0 - 2 * δ0)| < ε / 4 := by
      rw [← tildeG_eq_hatG]; exact not_le.mp hgrid_p.2
    have hlip_gap : projCdf μ M R0 u0.ofLp (x0 + 2 * δ0) -
        projCdf μ M R0 u0.ofLp (x0 - 2 * δ0) ≤ ε / 2 := by
      have h1 := (le_abs_self _).trans (hLx u0.ofLp hu0_unit (x0 + 2 * δ0) (x0 - 2 * δ0))
      rw [show (x0 + 2 * δ0) - (x0 - 2 * δ0) = 4 * δ0 by ring, abs_of_pos (by positivity),
        show Lx * (4 * δ0) = (Lx / (Lx + 1)) * (ε / 4) by
          dsimp only [δ0]; have hne : Lx + 1 ≠ 0 :=
            (by positivity : 0 < Lx + 1).ne'; field_simp; ring] at h1
      have hfr : Lx / (Lx + 1) ≤ 1 := (div_le_one (by positivity : 0 < Lx + 1)).mpr (by linarith)
      linarith [mul_le_of_le_one_left (by positivity : 0 ≤ ε / 4) hfr]
    rw [tildeG_eq_hatG, abs_le]
    exact ⟨by linarith [(abs_le.mp hp_minus.le).1], by linarith [(abs_le.mp hp_plus.le).2]⟩
  refine (measureReal_mono hsub_ev).trans ((measureReal_union_le _ _).trans ?_)
  rw [show μ.real {ω | ¬ ∀ n : ℕ, vecNorm (R0 *ᵥ M.F ((n : ℤ) + 1) ω) ≤ MF} = 0 from by
    rw [measureReal_def, ae_iff.mp hae_MF, ENNReal.toReal_zero], zero_add]
  exact (measureReal_biUnion_finset_le gridPts _).trans
    (Finset.sum_le_sum fun p _ ↦ measureReal_union_le _ _)

/-! ### 4. Repaired Theorem 4.1 eq. (4.6) -/

private lemma vecNorm_transpose_mulVec_eq {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q * Qᵀ = 1) (h : Fin K → ℝ) : vecNorm (Qᵀ *ᵥ h) = vecNorm h := by
  rw [vecNorm_apply, vecNorm_apply]; congr 1
  simp only [vecSqNorm_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply]
  calc ∑ j : Fin K, (∑ k : Fin K, Q k j * h k) ^ 2
      = ∑ j : Fin K, ∑ k : Fin K, ∑ k' : Fin K, h k * h k' * (Q k j * Q k' j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k' _ ↦ by ring
    _ = ∑ k : Fin K, ∑ k' : Fin K, h k * h k' * (Q * Qᵀ) k k' := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k' _ ↦ ?_
        rw [Matrix.mul_apply, Finset.mul_sum]; simp only [Matrix.transpose_apply]
    _ = ∑ k : Fin K, (h k) ^ 2 := by simp [hQ, Matrix.one_apply, sq]

private lemma le_fold_max_zero {α : Type*} (s : Finset α) (f : α → ℝ) (a : α) (ha : a ∈ s) :
    f a ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | @insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact le_max_left _ _
    · exact (ih ha').trans (le_max_right _ _)

/-- **Repaired `Theorem 4.1` eq. `(4.6)` with sign/orthogonal alignment** (`MainScript-July.tex`
L561–564): under `Assumption 1` and invertible `R_0`, if `max_{t ≤ T} ‖F̂_t - S R_0 F_t‖ →_P 0`
for orthogonal/sign `S` (`S Sᵀ = 1`), then `sup_{‖h‖=1, x ∈ ℝ} |Ĝ_h(x) - G_{Sᵀ h}(x)| →_P 0`. -/
theorem thm4_1_eq4_6_sign_aligned {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (hR0 : IsUnit R0.det)
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (S : ι → Ω → Matrix (Fin K) (Fin K) ℝ) (hS : ∀ m ω, S m ω * (S m ω)ᵀ = 1)
    (hFhat : TendstoInProb μ (fun m ω ↦
      (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
        vecNorm (fun k ↦ Fhat m ω t k - ∑ j, (S m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j))
      l (fun _ ↦ 0)) :
    TendstoInProb μ (fun m ω ↦
      sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
        d = |hatG h (Fhat m ω) x - projCdf μ M R0 ((S m ω)ᵀ *ᵥ h) x|}) l (fun _ ↦ 0) := by
  by_cases hK : K = 0
  · subst hK; refine tendstoInProb_zero_of_forall_lt fun ε hε m ω ↦ ?_
    have hempty : {d : ℝ | ∃ (h : Fin 0 → ℝ) (x : ℝ), vecNorm h = 1 ∧
        d = |hatG h (Fhat m ω) x - projCdf μ M R0 ((S m ω)ᵀ *ᵥ h) x|} = ∅ := by
      ext d; simp [vecNorm_apply, vecSqNorm_apply]
    rw [hempty, Real.sSup_empty, Real.dist_eq, sub_zero, abs_zero]; exact hε
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  obtain ⟨Lx, _, hLx⟩ := projCdf_lipschitz hK_pos hA1 hR0
  have horacle := (tendstoInProb_iff_measureReal _ _ _ _).mp
    (oracle_cdf_uniform_consistency μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1 R0 hR0)
  have hfactor := (tendstoInProb_iff_measureReal _ _ _ _).mp hFhat
  let oracleSup : ι → Ω → ℝ := fun m ω ↦ sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
    d = |tildeG (T := T m) h (fun t k ↦ ∑ j, R0 k j * M.F ((t.1 : ℤ) + 1) ω j) x -
      projCdf μ M R0 h x|}
  let errF : ι → Ω → ℝ := fun m ω ↦ (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
    vecNorm (fun k ↦ Fhat m ω t k - ∑ j, (S m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j)
  rw [tendstoInProb_iff_measureReal]; intro ε hε
  let δ : ℝ := ε / (4 * (Lx + 1)); have hδ_pos : 0 < δ := by positivity
  have hlim_sum : Tendsto (fun m ↦ μ.real {ω | ε / 2 ≤ dist (oracleSup m ω) 0} +
      μ.real {ω | δ ≤ dist (errF m ω) 0}) l (𝓝 0) := by
    simpa only [Real.dist_eq, sub_zero, add_zero] using
      (horacle (ε / 2) (by positivity)).add (hfactor δ hδ_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sum
    (fun _ ↦ measureReal_nonneg) fun m ↦ ?_
  have hsub : {ω | ε ≤ dist (sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
      d = |hatG h (Fhat m ω) x - projCdf μ M R0 ((S m ω)ᵀ *ᵥ h) x|}) 0} ⊆
      {ω | ε / 2 ≤ dist (oracleSup m ω) 0} ∪ {ω | δ ≤ dist (errF m ω) 0} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨hor_lt, herr_lt⟩
    have hor_bdd : BddAbove {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
        d = |tildeG h (rotFMat M R0 (T m) ω) x - projCdf μ M R0 h x|} :=
      ⟨1, by rintro d ⟨h, x, _, rfl⟩; exact abs_tildeG_sub_projCdf_le_one μ M R0 _ h x⟩
    have hor_nn : 0 ≤ oracleSup m ω := (abs_nonneg _).trans
      (le_csSup hor_bdd ⟨Pi.single ⟨0, hK_pos⟩ 1, 0, vecNorm_single_one ⟨0, hK_pos⟩, rfl⟩)
    have herr_nn : 0 ≤ errF m ω := by
      dsimp only [errF]; induction (Finset.univ : Finset (Fin (T m))) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hor_nn] at hor_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at herr_lt
    have hLx_δ : 2 * Lx * δ < ε / 2 := by
      have h1 : Lx / (Lx + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have hne : Lx + 1 ≠ 0 := (by positivity : 0 < Lx + 1).ne'
      rw [show 2 * Lx * δ = (Lx / (Lx + 1)) * (ε / 2) by dsimp only [δ]; field_simp; ring]
      exact (mul_lt_mul_of_pos_right h1 (by positivity)).trans_eq (one_mul _)
    refine (dist_sSup₂_lt_of_forall_le (by positivity) (by linarith : oracleSup m ω +
      2 * Lx * δ < ε)
      (fun _ _ _ ↦ abs_nonneg _) fun h x hh ↦ ?_).not_ge hω
    let h' : Fin K → ℝ := (S m ω)ᵀ *ᵥ h
    have hh' : vecNorm h' = 1 := (vecNorm_transpose_mulVec_eq (hS m ω) h).trans hh
    have hinner_eq : ∀ t : Fin (T m),
        (∑ k : Fin K, h k * ∑ j : Fin K, (S m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j) =
        ∑ r : Fin K, h' r * rotFMat M R0 (T m) ω t r := fun t ↦ by
      dsimp only [h', rotFMat, Matrix.of_apply]
      simp_rw [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨hhat_lb, hhat_ub⟩ := empCdf_sandwich h h' (Fhat m ω) (rotFMat M R0 (T m) ω)
      (show |x - x| ≤ δ by simpa using hδ_pos.le) fun t ↦ by
        rw [show (∑ k : Fin K, h k * Fhat m ω t k) -
          (∑ r : Fin K, h' r * rotFMat M R0 (T m) ω t r) =
          ∑ k : Fin K, h k * (Fhat m ω t k - ∑ j, (S m ω * R0) k j * M.F ((t.1 : ℤ) + 1) ω j) from
          by rw [← hinner_eq t,
            ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        refine (abs_sum_mul_le_vecNorm h _).trans ?_; rw [hh, one_mul]
        exact (le_fold_max_zero Finset.univ _ t (Finset.mem_univ t)).trans herr_lt.le
    have hor_plus : |hatG h' (rotFMat M R0 (T m) ω) (x + 2 * δ) -
        projCdf μ M R0 h' (x + 2 * δ)| ≤ oracleSup m ω := by
      rw [← tildeG_eq_hatG]; exact le_csSup hor_bdd ⟨h', x + 2 * δ, hh', rfl⟩
    have hor_minus : |hatG h' (rotFMat M R0 (T m) ω) (x - 2 * δ) -
        projCdf μ M R0 h' (x - 2 * δ)| ≤ oracleSup m ω := by
      rw [← tildeG_eq_hatG]; exact le_csSup hor_bdd ⟨h', x - 2 * δ, hh', rfl⟩
    have hlip_plus : |projCdf μ M R0 h' (x + 2 * δ) - projCdf μ M R0 h' x| ≤ 2 * Lx * δ := by
      simpa [abs_of_pos (by positivity : 0 < 2 * δ), mul_assoc, mul_left_comm] using
        hLx h' hh' (x + 2 * δ) x
    have hlip_minus : |projCdf μ M R0 h' (x - 2 * δ) - projCdf μ M R0 h' x| ≤ 2 * Lx * δ := by
      simpa [abs_of_pos hδ_pos, mul_assoc, mul_left_comm] using hLx h' hh' (x - 2 * δ) x
    rw [abs_le]; exact ⟨by linarith [(abs_le.mp hor_minus).1, (abs_le.mp hlip_minus).1],
      by linarith [(abs_le.mp hor_plus).2, (abs_le.mp hlip_plus).2]⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Repaired `Theorem 4.1` eq. `(4.6)`** (`MainScript-July.tex` L561–564): under `Assumption 1`
and invertible `R_0`, if `max_{t ≤ T} ‖F̂_t - R_0 F_t‖ →_P 0`, then
`sup_{‖h‖=1, x ∈ ℝ} |Ĝ_h(x) - G_h(x)| →_P 0`. -/
theorem thm4_1_eq4_6_of_factor_consistency {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (hR0 : IsUnit R0.det)
    (Fhat : ∀ m, Ω → Matrix (Fin (T m)) (Fin K) ℝ)
    (hFhat : TendstoInProb μ (fun m ω ↦
      (Finset.univ : Finset (Fin (T m))).fold max 0 fun t ↦
        vecNorm (fun k ↦ Fhat m ω t k - ∑ j, R0 k j * M.F ((t.1 : ℤ) + 1) ω j))
      l (fun _ ↦ 0)) :
    TendstoInProb μ (fun m ω ↦
      sSup {d : ℝ | ∃ (h : Fin K → ℝ) (x : ℝ), vecNorm h = 1 ∧
        d = |hatG h (Fhat m ω) x - projCdf μ M R0 h x|}) l (fun _ ↦ 0) := by
  simpa using thm4_1_eq4_6_sign_aligned μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1 R0 hR0
    Fhat (fun _ _ ↦ (1 : Matrix (Fin K) (Fin K) ℝ)) (fun _ _ ↦ by simp) (by simpa using hFhat)

/-! ### 5. Sound Lemma B.6(i) First Display -/

private def logProj {K : ℕ} (gProj : (Fin K → ℝ) → ℝ → ℝ) (h v : Fin K → ℝ) : ℝ :=
  Real.log (gProj h (∑ k : Fin K, h k * v k))

private lemma integrable_log_gProj_of_assumption1 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {K : ℕ}
    {M : ApproxFactorProcess Ω K} {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ}
    {gProj : (Fin K → ℝ) → ℝ → ℝ} {deltaEps : ℝ}
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    ∀ h : Fin K → ℝ, vecNorm h = 1 → Integrable (fun ω ↦ logProj gProj h (M.F 1 ω)) μ := by
  obtain ⟨logDelta, _, hdelta_pos, hlog⟩ := hA1.proj_log_moment; intro h hh
  have hZ_meas : Measurable (fun ω ↦ logProj gProj h (M.F 1 ω)) := Real.measurable_log.comp
    ((hA1.proj_deriv_bounded.choose_spec h hh).1.continuous.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦
        Measurable.const_mul ((measurable_pi_apply k).comp (hA1.F_meas 1)) _))
  have hdom : ∀ ω, ‖logProj gProj h (M.F 1 ω)‖ ≤
      1 + |logProj gProj h (M.F 1 ω)| ^ (1 + logDelta) := by
    intro ω; rw [Real.norm_eq_abs]; rcases le_or_gt |logProj gProj h (M.F 1 ω)| 1 with hle | hgt
    · linarith [Real.rpow_nonneg (abs_nonneg (logProj gProj h (M.F 1 ω))) (1 + logDelta)]
    · have hrp : |logProj gProj h (M.F 1 ω)| ≤ |logProj gProj h (M.F 1 ω)| ^ (1 + logDelta) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith : (1 : ℝ) ≤ 1 + logDelta)
      linarith
  exact Integrable.mono' ((integrable_const 1).add (hlog h hh).1)
    hZ_meas.aestronglyMeasurable (ae_of_all μ hdom)

/-- **Pointwise `Lemma B.6(i)` First Display** (`MainScript-July.tex` L1640–1642): for fixed
unit `h : Fin K → ℝ`, `T⁻¹ ∑_{t=1}^T log gProj(h, hᵀ F_t) →_P E[log gProj(h, hᵀ F_1)]`. -/
theorem lemmaB6_part_i_eq1_pointwise {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (h : Fin K → ℝ) (hh : vecNorm h = 1) :
    TendstoInProb μ (fun m ω ↦ (T m : ℝ)⁻¹ * ∑ t : Fin (T m),
        Real.log (gProj h (∑ k : Fin K, h k * M.F ((t.1 : ℤ) + 1) ω k))) l
      (fun _ ↦ ∫ ω', Real.log (gProj h (∑ k : Fin K, h k * M.F 1 ω' k)) ∂μ) := by
  have hψ_meas : Measurable (fun z : (Fin K → ℝ) × (ℕ → ℝ) ↦ logProj gProj h z.1) :=
    Real.measurable_log.comp ((hA1.proj_deriv_bounded.choose_spec h hh).1.continuous.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦
        Measurable.const_mul ((measurable_pi_apply k).comp measurable_fst) _))
  exact stationary_betaMixing_lln (measurable_wProc hA1) hA1.stationary hA1.beta_mixing hT_lim
    hψ_meas (integrable_log_gProj_of_assumption1 hA1 h hh)

/-- Rotated marginal projection density
`g_h(x) = ‖R_0ᵀ h‖⁻¹ gProj(‖R_0ᵀ h‖⁻¹ R_0ᵀ h, ‖R_0ᵀ h‖⁻¹ x)` (`MainScript-July.tex` L1640–1642). -/
def rotProjDensity {K : ℕ} (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ) (x : ℝ) : ℝ :=
  let v : Fin K → ℝ := R0ᵀ *ᵥ h; let r : ℝ := vecNorm v
  r⁻¹ * gProj (fun k ↦ r⁻¹ * v k) (r⁻¹ * x)

theorem rotProjDensity_def {K : ℕ} (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (h : Fin K → ℝ) (x : ℝ) :
    rotProjDensity gProj R0 h x =
      let v : Fin K → ℝ := R0ᵀ *ᵥ h; let r : ℝ := vecNorm v
      r⁻¹ * gProj (fun k ↦ r⁻¹ * v k) (r⁻¹ * x) := (rfl)

private lemma ae_gProj_ne_zero_all {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    {u : Fin K → ℝ} (hu : vecNorm u = 1) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, gProj u (∑ k : Fin K, u k * M.F ((t : ℤ) + 1) ω k) ≠ 0 := by
  let Y : ℕ → Ω → ℝ := fun t ω ↦ ∑ k : Fin K, u k * M.F ((t : ℤ) + 1) ω k
  have hY_meas : ∀ t : ℕ, Measurable (Y t) := fun t ↦
    Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp (hA1.F_meas _)).const_mul _
  let S₀ : Set ℝ := {x : ℝ | gProj u x = 0}
  have hS₀_meas : MeasurableSet S₀ :=
    (hA1.proj_deriv_bounded.choose_spec u hu).1.continuous.measurable (measurableSet_singleton 0)
  have h0 : μ (Y 0 ⁻¹' S₀) = 0 := by
    have hY0 : Y 0 = fun ω ↦ ∑ k : Fin K, u k * M.F 1 ω k := by ext ω; simp [Y]
    rw [← Measure.map_apply (hY_meas 0) hS₀_meas, hY0, hA1.proj_density_eq u hu,
      withDensity_apply _ hS₀_meas]
    exact setLIntegral_eq_zero hS₀_meas fun x hx ↦
      ENNReal.ofReal_eq_zero.mpr (le_of_eq (Set.mem_ofPred_eq.mp hx))
  have hY_stat : IsStationaryProcess Y μ := hA1.stationary.comp_measurable
    (Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp measurable_fst).const_mul _)
  refine ae_all_iff.mpr fun t ↦ ae_iff.mpr ?_
  rw [show {a | ¬gProj u (∑ k : Fin K, u k * M.F ((t : ℤ) + 1) a k) ≠ 0} = Y t ⁻¹' S₀ from by
    ext a; simp [Y, S₀], ← Measure.map_apply (hY_meas t) hS₀_meas,
    (hY_stat.identDistrib_coord t).map_eq, Measure.map_apply (hY_meas 0) hS₀_meas, h0]

private lemma rotProjDensity_log_ae_data {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K) {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ}
    {deltaEps : ℝ} (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    {R0 : Matrix (Fin K) (Fin K) ℝ} (hR0 : IsUnit R0.det) {h : Fin K → ℝ} (hh : vecNorm h = 1) :
    let r : ℝ := vecNorm (R0ᵀ *ᵥ h); let u : Fin K → ℝ := fun k ↦ r⁻¹ * (R0ᵀ *ᵥ h) k
    vecNorm u = 1 ∧ (∀ᵐ ω ∂μ, ∀ t : ℕ,
      Real.log (rotProjDensity gProj R0 h (∑ k, h k * ∑ j, R0 k j * M.F ((t : ℤ) + 1) ω j)) =
        Real.log r⁻¹ + logProj gProj u (M.F ((t : ℤ) + 1) ω)) ∧
    Integrable (fun ω ↦ Real.log (rotProjDensity gProj R0 h
      (∑ k, h k * ∑ j, R0 k j * M.F 1 ω j))) μ ∧
    ∫ ω', Real.log (rotProjDensity gProj R0 h (∑ k, h k * ∑ j, R0 k j * M.F 1 ω' j)) ∂μ =
      Real.log r⁻¹ + ∫ ω', logProj gProj u (M.F 1 ω') ∂μ := by
  obtain ⟨cMin, hcMin_pos, hcMin⟩ := exists_rot_norm_lower_bound hK hR0
  let r : ℝ := vecNorm (R0ᵀ *ᵥ h); let u : Fin K → ℝ := fun k ↦ r⁻¹ * (R0ᵀ *ᵥ h) k
  have hr_pos : 0 < r := lt_of_lt_of_le hcMin_pos (hcMin h hh)
  have hu : vecNorm u = 1 := vecNorm_smul_inv_self hr_pos
  have hae_eq : ∀ᵐ ω ∂μ, ∀ t : ℕ,
      Real.log (rotProjDensity gProj R0 h (∑ k, h k * ∑ j, R0 k j * M.F ((t : ℤ) + 1) ω j)) =
        Real.log r⁻¹ + logProj gProj u (M.F ((t : ℤ) + 1) ω) :=
    (ae_gProj_ne_zero_all hA1 hu).mono fun ω hω t ↦ by
      rw [rotProjDensity_def]; dsimp only [logProj]
      have harg : r⁻¹ * (∑ k, h k * ∑ j, R0 k j * M.F ((t : ℤ) + 1) ω j) =
          ∑ k, u k * M.F ((t : ℤ) + 1) ω k := by
        rw [dot_mulVec_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u]; ring
      rw [harg]; exact Real.log_mul (inv_ne_zero hr_pos.ne') (hω t)
  have hae_1 : ∀ᵐ ω ∂μ, Real.log (rotProjDensity gProj R0 h
      (∑ k, h k * ∑ j, R0 k j * M.F 1 ω j)) = Real.log r⁻¹ + logProj gProj u (M.F 1 ω) :=
    hae_eq.mono fun ω hω ↦ by simpa only [Nat.cast_zero, zero_add] using hω 0
  have hint_g := integrable_log_gProj_of_assumption1 hA1 u hu
  refine ⟨hu, hae_eq, ((integrable_const (Real.log r⁻¹)).add hint_g).congr
    (hae_1.mono fun _ h ↦ h.symm), ?_⟩
  rw [integral_congr_ae hae_1, integral_add (integrable_const _) hint_g,
    integral_const, probReal_univ, one_smul]

/-- **Rotated Pointwise `Lemma B.6(i)` First Display** (`MainScript-July.tex` L1640–1642): for
fixed unit `h : Fin K → ℝ` and invertible `R_0`, deriving `a.e.` nonvanishing of `gProj u (uᵀ F_t)`
from `hA1.proj_density_eq` and `hA1.stationary`, `T⁻¹ ∑_{t=1}^T log (rotProjDensity gProj R0 h
(hᵀ R_0 F_t)) →_P E[log (rotProjDensity gProj R0 h (hᵀ R_0 F_1))]`. -/
theorem lemmaB6_part_i_eq1_pointwise_rot {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (hR0 : IsUnit R0.det)
    (h : Fin K → ℝ) (hh : vecNorm h = 1) :
    TendstoInProb μ (fun m ω ↦ (T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (rotProjDensity gProj R0 h
        (∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F ((t.1 : ℤ) + 1) ω j))) l
      (fun _ ↦ ∫ ω', Real.log (rotProjDensity gProj R0 h
        (∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F 1 ω' j)) ∂μ) := by
  by_cases hK : K = 0
  · subst hK; simp [vecNorm_apply, vecSqNorm_apply] at hh
  obtain ⟨hu, hae_eq, _, hint_eq⟩ := rotProjDensity_log_ae_data (Nat.pos_of_ne_zero hK) hA1 hR0 hh
  have hpt := lemmaB6_part_i_eq1_pointwise μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1
    (fun k ↦ (vecNorm (R0ᵀ *ᵥ h))⁻¹ * (R0ᵀ *ᵥ h) k) hu
  rw [tendstoInProb_iff_measureReal] at hpt ⊢; intro ε hε
  refine (hpt ε hε).congr' ((hT_lim.eventually_ge_atTop 1).mono fun m hmT ↦ ?_)
  have hTpos : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr hmT
  refine measureReal_congr (hae_eq.mono fun ω hω ↦ ?_)
  have havg : (T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (rotProjDensity gProj R0 h
        (∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * M.F ((t.1 : ℤ) + 1) ω j)) =
      Real.log (vecNorm (R0ᵀ *ᵥ h))⁻¹ + (T m : ℝ)⁻¹ * ∑ t : Fin (T m),
        logProj gProj (fun k ↦ (vecNorm (R0ᵀ *ᵥ h))⁻¹ * (R0ᵀ *ᵥ h) k) (M.F ((t.1 : ℤ) + 1) ω) := by
    rw [Finset.sum_congr rfl fun t _ ↦ hω t.1, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_add, ← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul]
  simp only [Set.mem_ofPred_eq, Real.dist_eq, havg, hint_eq, add_sub_add_left_eq_sub]; rfl

private lemma continuousOn_gProj_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℕ} {M : ApproxFactorProcess Ω K}
    {SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ} {gProj : (Fin K → ℝ) → ℝ → ℝ} {deltaEps : ℝ}
    (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps) :
    ContinuousOn (fun p : (Fin K → ℝ) × ℝ ↦ gProj p.1 p.2)
      ({h : Fin K → ℝ | vecNorm h = 1} ×ˢ Set.univ) := by
  obtain ⟨derivBound, hderiv⟩ := hA1.proj_deriv_bounded
  let Bderiv : ℝ := max derivBound 0; have hBderiv_nn : 0 ≤ Bderiv := le_max_right _ _
  have hLip : ∀ u : Fin K → ℝ, vecNorm u = 1 → ∀ x y : ℝ,
      |gProj u x - gProj u y| ≤ Bderiv * |x - y| := fun u hu x y ↦ by
    have hL : LipschitzWith (⟨Bderiv, hBderiv_nn⟩ : NNReal) (gProj u) :=
      lipschitzWith_of_nnNorm_deriv_le ((hderiv u hu).1.differentiable one_ne_zero) fun z ↦ by
        change ‖deriv (gProj u) z‖ ≤ Bderiv; rw [Real.norm_eq_abs]
        by_cases hz : z ∈ tsupport (gProj u)
        · exact ((hderiv u hu).2 z hz).trans (le_max_left _ _)
        · rw [deriv_of_notMem_tsupport hz, abs_zero]; exact hBderiv_nn
    have hle := hL.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at hle; exact hle
  have hB1 : Bderiv / (Bderiv + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [Metric.continuousOn_iff]; rintro ⟨h, x⟩ ⟨hh, _⟩ ε hε; change vecNorm h = 1 at hh
  have h_unif_h : ∃ δ₁ > 0, ∀ h' : Fin K → ℝ, vecNorm h' = 1 →
      dist h' h < δ₁ → |gProj h' x - gProj h x| < ε / 2 := by
    by_contra hnot; push Not at hnot
    choose hn hhn hdist hge using fun n : ℕ ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
    have hn_lim : Tendsto hn atTop (𝓝 h) := tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
    let r : ℝ := ε / (8 * (Bderiv + 1)); have hr_pos : 0 < r := by positivity
    let I : Set ℝ := Set.Ioc (x - r) (x + r)
    have hI_int : ∀ u, vecNorm u = 1 → IntegrableOn (gProj u) I volume := fun u hu ↦
      (hderiv u hu).1.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have h_bdry : ∀ᵐ ω ∂μ, (∑ k : Fin K, h k * M.F 1 ω k) ≠ x - r ∧
        (∑ k : Fin K, h k * M.F 1 ω k) ≠ x + r := by
      let Z0 : Ω → ℝ := fun ω ↦ ∑ k : Fin K, h k * M.F 1 ω k
      have hZ0 : Measurable Z0 := Finset.measurable_sum _ fun k _ ↦
        ((measurable_pi_apply k).comp (hA1.F_meas 1)).const_mul _
      have hS : MeasurableSet ({x - r, x + r} : Set ℝ) := (measurableSet_singleton _).insert _
      rw [ae_iff, show {ω | ¬ (Z0 ω ≠ x - r ∧ Z0 ω ≠ x + r)} = Z0 ⁻¹' {x - r, x + r} from by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_insert_iff,
          Set.mem_singleton_iff]; tauto,
        ← Measure.map_apply hZ0 hS, hA1.proj_density_eq h hh, withDensity_apply _ hS,
        Measure.restrict_eq_zero.mpr ((Set.toFinite _).measure_zero volume), lintegral_zero_measure]
    have h_dct : Tendsto (fun n ↦ ∫ y in I, gProj (hn n) y ∂volume) atTop
        (𝓝 (∫ y in I, gProj h y ∂volume)) := by
      have hind_eq : ∀ u, vecNorm u = 1 → ∫ y in I, gProj u y ∂volume =
          ∫ ω, I.indicator (fun _ ↦ (1 : ℝ)) (∑ k : Fin K, u k * M.F 1 ω k) ∂μ := fun u hu ↦ by
        have hZm : Measurable (fun ω ↦ ∑ k : Fin K, u k * M.F 1 ω k) := Finset.measurable_sum _
          fun k _ ↦ ((measurable_pi_apply k).comp (hA1.F_meas 1)).const_mul _
        change ∫ y in I, gProj u y ∂volume =
          ∫ ω, ((fun ω ↦ ∑ k : Fin K, u k * M.F 1 ω k) ⁻¹' I).indicator (1 : Ω → ℝ) ω ∂μ
        rw [integral_indicator_one (hZm measurableSet_Ioc), measureReal_def,
          ← Measure.map_apply hZm measurableSet_Ioc, hA1.proj_density_eq u hu,
          withDensity_apply _ measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal
            (hI_int u hu) (ae_of_all _ fun y ↦ hA1.proj_density_nonneg u hu y),
          ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
            fun y _ ↦ hA1.proj_density_nonneg u hu y)]
      simp_rw [fun n ↦ hind_eq (hn n) (hhn n), hind_eq h hh]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦
        ((measurable_const.indicator measurableSet_Ioc).comp (Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp (hA1.F_meas 1)).const_mul _)).aestronglyMeasurable)
        (integrable_const 1) (fun _ ↦ .of_forall fun _ ↦ by
          rw [Set.indicator_apply]; split_ifs <;> norm_num) (h_bdry.mono fun ω hω ↦ ?_)
      have hzl : Tendsto (fun n ↦ ∑ k : Fin K, hn n k * M.F 1 ω k) atTop
          (𝓝 (∑ k : Fin K, h k * M.F 1 ω k)) := (by fun_prop : Continuous fun u : Fin K → ℝ ↦
            ∑ k : Fin K, u k * M.F 1 ω k).continuousAt.tendsto.comp hn_lim
      by_cases hz : (∑ k : Fin K, h k * M.F 1 ω k) ∈ I
      · exact tendsto_const_nhds.congr' ((hzl.eventually (isOpen_Ioo.mem_nhds
          ⟨hz.1, lt_of_le_of_ne hz.2 hω.2⟩)).mono fun n hnI ↦ by
            dsimp only
            rw [Set.indicator_of_mem hz,
              Set.indicator_of_mem (show (∑ k : Fin K, hn n k * M.F 1 ω k) ∈ I from
                ⟨hnI.1, hnI.2.le⟩)])
      · have hz' := hz; rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hz'
        have hev : ∀ᶠ n in atTop, (∑ k : Fin K, hn n k * M.F 1 ω k) ∉ I := by
          rcases hz' with hle | hgt
          · exact (hzl.eventually (isOpen_Iio.mem_nhds (lt_of_le_of_ne hle hω.1))).mono
              fun _ hlt hmem ↦ hlt.not_gt hmem.1
          · exact (hzl.eventually (isOpen_Ioi.mem_nhds hgt)).mono
              fun _ hgt' hmem ↦ hgt'.not_ge hmem.2
        exact tendsto_const_nhds.congr' (hev.mono fun n hnI ↦ by
          dsimp only; rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hnI])
    have h_diff_lb : ∀ n : ℕ, (ε / 4) * (2 * r) ≤
        |(∫ y in I, gProj (hn n) y ∂volume) - (∫ y in I, gProj h y ∂volume)| := fun n ↦ by
      rw [← integral_sub (hI_int (hn n) (hhn n)) (hI_int h hh)]
      let s : ℝ := if 0 ≤ gProj (hn n) x - gProj h x then 1 else -1
      have hsx : ε / 2 ≤ s * (gProj (hn n) x - gProj h x) := by
        dsimp only [s]; split_ifs with h0
        · simpa [abs_of_nonneg h0] using hge n
        · have := hge n; rw [abs_of_neg (not_le.mp h0)] at this; linarith
      have hB : 2 * Bderiv * r ≤ ε / 4 := by
        have heq : 2 * Bderiv * r = (Bderiv / (Bderiv + 1)) * (ε / 4) := by
          dsimp only [r]; field_simp [(by positivity : Bderiv + 1 ≠ 0)]; ring
        linarith [mul_le_mul_of_nonneg_right hB1 (by positivity : 0 ≤ ε / 4)]
      have hpt : ∀ y ∈ I, (ε / 4 : ℝ) ≤ s * (gProj (hn n) y - gProj h y) := fun y hy ↦ by
        have hyr : |y - x| ≤ r := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hosc : |(gProj (hn n) y - gProj h y) - (gProj (hn n) x - gProj h x)| ≤ ε / 4 := by
          calc |(gProj (hn n) y - gProj h y) - (gProj (hn n) x - gProj h x)|
              = |(gProj (hn n) y - gProj (hn n) x) - (gProj h y - gProj h x)| := by ring_nf
            _ ≤ Bderiv * |y - x| + Bderiv * |y - x| :=
                (abs_sub _ _).trans (add_le_add (hLip (hn n) (hhn n) y x) (hLip h hh y x))
            _ ≤ 2 * Bderiv * r := by nlinarith
            _ ≤ ε / 4 := hB
        have h1 : -(ε / 4) ≤ s * ((gProj (hn n) y - gProj h y) - (gProj (hn n) x - gProj h x)) := by
          dsimp only [s]; split_ifs <;> linarith [(abs_le.mp hosc).1, (abs_le.mp hosc).2]
        linarith [show s * (gProj (hn n) y - gProj h y) = s * (gProj (hn n) x - gProj h x) +
          s * ((gProj (hn n) y - gProj h y) - (gProj (hn n) x - gProj h x)) by ring]
      have hm := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (((hI_int (hn n) (hhn n)).sub (hI_int h hh)).const_mul s) measurableSet_Ioc hpt
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
        show x + r - (x - r) = 2 * r by ring, mul_comm, integral_const_mul] at hm
      exact hm.trans (by dsimp only [s]; split_ifs <;> [simpa using le_abs_self _;
        simpa using neg_le_abs _])
    obtain ⟨n, hn_lt⟩ := ((by simpa [sub_self, abs_zero] using
      (h_dct.sub (tendsto_const_nhds (x := ∫ y in I, gProj h y ∂volume))).abs :
      Tendsto (fun n ↦ |(∫ y in I, gProj (hn n) y ∂volume) - (∫ y in I, gProj h y ∂volume)|)
        atTop (𝓝 0)).eventually (gt_mem_nhds (by positivity : 0 < (ε / 4) * (2 * r)))).exists
    exact hn_lt.not_ge (h_diff_lb n)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := h_unif_h
  refine ⟨min δ₁ (ε / (2 * (Bderiv + 1))), lt_min hδ₁_pos (by positivity), ?_⟩
  rintro ⟨h', x'⟩ ⟨hh', _⟩ hdist; change vecNorm h' = 1 at hh'
  have hdx : |x' - x| < ε / (2 * (Bderiv + 1)) := by
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hB_lt : Bderiv * |x' - x| ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hdx.le hBderiv_nn).trans ((show Bderiv * (ε / (2 * (Bderiv + 1))) =
      (Bderiv / (Bderiv + 1)) * (ε / 2) by field_simp [(by positivity : Bderiv + 1 ≠ 0)]) ▸
      (mul_le_mul_of_nonneg_right hB1 (by positivity)).trans_eq (one_mul _))
  rw [Real.dist_eq]
  calc |gProj h' x' - gProj h x|
      ≤ |gProj h' x' - gProj h' x| + |gProj h' x - gProj h x| := by
        rw [show gProj h' x' - gProj h x = (gProj h' x' - gProj h' x) + (gProj h' x - gProj h x) by
          ring]; exact abs_add_le _ _
    _ < Bderiv * |x' - x| + ε / 2 := add_lt_add_of_le_of_lt (hLip h' hh' x' x)
        (hδ₁ h' hh' ((le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))))
    _ ≤ ε := by linarith

private lemma measurableSet_forall_ball_log_sub_le
    {PH : Type*} [PseudoMetricSpace PH] (ThetaH : Set PH) (θ₁ : PH) (δ : ℝ)
    {K : ℕ} (Hcol : PH → Fin K → ℝ) (hHcol : ∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1)
    (F : (Fin K → ℝ) → (Fin K → ℝ) → ℝ) (hF_nn : ∀ h, vecNorm h = 1 → ∀ v, 0 ≤ F h v)
    (hF_cont : ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ F p.1 p.2)
      ({h : Fin K → ℝ | vecNorm h = 1} ×ˢ Set.univ))
    (h₁ : Fin K → ℝ) (hh₁ : vecNorm h₁ = 1) (env : (Fin K → ℝ) → ℝ) (henv : Measurable env) :
    MeasurableSet {v : Fin K → ℝ | ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
      |Real.log (F (Hcol θ₂) v) - Real.log (F h₁ v)| ≤ env v} := by
  let U : Set (Fin K → ℝ) := Hcol '' {θ₂ ∈ ThetaH | dist θ₂ θ₁ < δ}
  have hU_sub : U ⊆ {h : Fin K → ℝ | vecNorm h = 1} :=
    fun u ⟨θ₂, ⟨hθ₂, _⟩, hEq⟩ ↦ hEq ▸ hHcol θ₂ hθ₂
  obtain ⟨D, hD_count, hD_sub, hU_clos⟩ := TopologicalSpace.exists_countable_dense_subset U
  have hD_unit : ∀ u ∈ D, vecNorm u = 1 := fun u hu ↦ hU_sub (hD_sub hu)
  have hset_eq : {v : Fin K → ℝ | ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
        |Real.log (F (Hcol θ₂) v) - Real.log (F h₁ v)| ≤ env v} =
      ⋂ u ∈ D, {v : Fin K → ℝ | |Real.log (F u v) - Real.log (F h₁ v)| ≤ env v} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_iInter]; constructor
    · intro hv u hu; obtain ⟨θ₂, ⟨hθ₂, hd⟩, rfl⟩ := hD_sub hu; exact hv θ₂ hθ₂ hd
    · intro hv θ₂ hθ₂ hd
      obtain ⟨d, hd_mem, hd_lim⟩ := mem_closure_iff_seq_limit.mp (hU_clos ⟨θ₂, ⟨hθ₂, hd⟩, rfl⟩)
      have hF_lim : Tendsto (fun n ↦ F (d n) v) atTop (𝓝 (F (Hcol θ₂) v)) :=
        (hF_cont.continuousWithinAt (x := (Hcol θ₂, v)) ⟨hHcol θ₂ hθ₂, trivial⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun n ↦ (d n, v))
            (by rw [nhds_prod_eq]; exact hd_lim.prodMk tendsto_const_nhds)
            (.of_forall fun n ↦ ⟨hD_unit (d n) (hd_mem n), trivial⟩))
      rcases lt_or_eq_of_le (hF_nn (Hcol θ₂) (hHcol θ₂ hθ₂) v) with hy_pos | hy_zero
      · exact le_of_tendsto (((Real.continuousAt_log hy_pos.ne').tendsto.comp hF_lim |>.sub
          tendsto_const_nhds).abs) (.of_forall fun n ↦ hv (d n) (hd_mem n))
      · by_cases hex0 : ∃ n, F (d n) v = 0
        · obtain ⟨n, hn0⟩ := hex0; rw [← hy_zero, ← hn0]; exact hv (d n) (hd_mem n)
        · push Not at hex0; exfalso
          obtain ⟨n, hn_lt⟩ := ((Real.tendsto_log_nhdsGT_zero.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hy_zero ▸ hF_lim)
              (.of_forall fun n ↦ lt_of_le_of_ne (hF_nn (d n) (hD_unit (d n) (hd_mem n)) v)
                (Ne.symm (hex0 n))))).eventually_lt_atBot (Real.log (F h₁ v) - env v - 1)).exists
          change Real.log (F (d n) v) < Real.log (F h₁ v) - env v - 1 at hn_lt
          linarith [(abs_le.mp (hv (d n) (hd_mem n))).1]
  rw [hset_eq]; refine MeasurableSet.biInter hD_count fun u hu ↦ measurableSet_le ?_ henv
  have hCont : ∀ w, vecNorm w = 1 → Continuous (fun v : Fin K → ℝ ↦ F w v) := fun w hw ↦
    hF_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hw, trivial⟩
  exact continuous_abs.measurable.comp ((Real.measurable_log.comp
    (hCont u (hD_unit u hu)).measurable).sub (Real.measurable_log.comp (hCont h₁ hh₁).measurable))

private lemma log_ulln_of_pointwise_and_equi {ι Ω PH : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    [PseudoMetricSpace PH] (ThetaH : Set PH) (hThetaH : IsCompact ThetaH)
    (Hcol : PH → Fin K → ℝ) (hHcol : ∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1)
    (F : (Fin K → ℝ) → (Fin K → ℝ) → ℝ) (hF_nn : ∀ h, vecNorm h = 1 → ∀ v, 0 ≤ F h v)
    (hF_cont : ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ F p.1 p.2)
      ({h : Fin K → ℝ | vecNorm h = 1} ×ˢ Set.univ))
    (hF_int : ∀ h, vecNorm h = 1 → Integrable (fun ω ↦ Real.log (F h (M.F 1 ω))) μ)
    (hF_point : ∀ h, vecNorm h = 1 → TendstoInProb μ
      (fun m ω ↦ (T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (F h (M.F ((t.1 : ℤ) + 1) ω))) l
      (fun _ ↦ ∫ ω', Real.log (F h (M.F 1 ω')) ∂μ))
    (hEqui : ∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH, ∃ env : (Fin K → ℝ) → ℝ,
      Measurable env ∧ Integrable (fun ω ↦ env (M.F 1 ω)) μ ∧ (∫ ω, env (M.F 1 ω) ∂μ) < ε ∧
      ∀ᵐ ω ∂μ, ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
        |Real.log (F (Hcol θ₂) (M.F 1 ω)) - Real.log (F (Hcol θ₁) (M.F 1 ω))| ≤ env (M.F 1 ω)) :
    TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH,
      d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (F (Hcol θ) (M.F ((t.1 : ℤ) + 1) ω)) -
        ∫ ω', Real.log (F (Hcol θ) (M.F 1 ω')) ∂μ|}) l (fun _ ↦ 0) := by
  rw [tendstoInProb_iff_measureReal]; intro ε hε
  obtain ⟨δ, hδ_pos, henv⟩ := hEqui (ε / 8) (by positivity)
  obtain ⟨Tset, hT_sub, hT_fin, hT_cov⟩ := finite_cover_balls_of_compact hThetaH hδ_pos
  let Tfin : Finset PH := hT_fin.toFinset
  choose env henv_meas henv_int henv_lt henv_ae using
    fun θ₁ : Tfin ↦ henv θ₁.1 (hT_sub (hT_fin.mem_toFinset.mp θ₁.2))
  have hae_all : ∀ᵐ ω ∂μ, ∀ (θ₁ : Tfin) (t : ℕ), ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁.1 < δ →
      |Real.log (F (Hcol θ₂) (M.F ((t : ℤ) + 1) ω)) -
        Real.log (F (Hcol θ₁.1) (M.F ((t : ℤ) + 1) ω))| ≤ env θ₁ (M.F ((t : ℤ) + 1) ω) :=
    ae_all_iff.mpr fun θ₁ ↦ ae_all_iff.mpr fun t ↦
      ((hA1.stationary.identDistrib_coord t).symm.comp measurable_fst).ae_snd
        (measurableSet_forall_ball_log_sub_le ThetaH θ₁.1 δ Hcol hHcol F hF_nn hF_cont
          (Hcol θ₁.1) (hHcol θ₁.1 (hT_sub (hT_fin.mem_toFinset.mp θ₁.2))) (env θ₁)
          (henv_meas θ₁)) (henv_ae θ₁)
  let evLog : Tfin → ι → Set Ω := fun θ₁ m ↦ {ω | ε / 4 ≤ |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
    Real.log (F (Hcol θ₁.1) (M.F ((t.1 : ℤ) + 1) ω)) -
      ∫ ω', Real.log (F (Hcol θ₁.1) (M.F 1 ω')) ∂μ|}
  let evEnv : Tfin → ι → Set Ω := fun θ₁ m ↦ {ω | ε / 4 ≤ |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
    env θ₁ (M.F ((t.1 : ℤ) + 1) ω) - ∫ ω', env θ₁ (M.F 1 ω') ∂μ|}
  have hsum_lim : Tendsto (fun m ↦ ∑ θ₁ : Tfin, (μ.real (evLog θ₁ m) + μ.real (evEnv θ₁ m)))
      l (𝓝 0) := tendsto_finset_sum_zero Finset.univ
    (fun θ₁ m ↦ μ.real (evLog θ₁ m) + μ.real (evEnv θ₁ m)) fun θ₁ _ ↦ by
      have h1 : Tendsto (fun m ↦ μ.real (evLog θ₁ m)) l (𝓝 0) :=
        ((tendstoInProb_iff_measureReal _ _ _ _).mp
          (hF_point (Hcol θ₁.1) (hHcol θ₁.1 (hT_sub (hT_fin.mem_toFinset.mp θ₁.2))))
          (ε / 4) (by positivity)).congr fun m ↦ by simp [evLog, Real.dist_eq]
      have h2 : Tendsto (fun m ↦ μ.real (evEnv θ₁ m)) l (𝓝 0) :=
        ((tendstoInProb_iff_measureReal _ _ _ _).mp
          (stationary_betaMixing_lln (measurable_wProc hA1) hA1.stationary hA1.beta_mixing hT_lim
            ((henv_meas θ₁).comp measurable_fst) (henv_int θ₁))
          (ε / 4) (by positivity)).congr fun m ↦ by simp [evEnv, wProc, Real.dist_eq]
      simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_lim
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((hT_lim.eventually_ge_atTop 1).mono fun m _ ↦ ?_)
  have hsub : {ω | ε ≤ dist (sSup {d : ℝ | ∃ θ ∈ ThetaH,
      d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (F (Hcol θ) (M.F ((t.1 : ℤ) + 1) ω)) -
        ∫ ω', Real.log (F (Hcol θ) (M.F 1 ω')) ∂μ|}) 0} ⊆
      {ω | ¬ ∀ (θ₁ : Tfin) (t : ℕ), ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁.1 < δ →
        |Real.log (F (Hcol θ₂) (M.F ((t : ℤ) + 1) ω)) -
          Real.log (F (Hcol θ₁.1) (M.F ((t : ℤ) + 1) ω))| ≤ env θ₁ (M.F ((t : ℤ) + 1) ω)} ∪
      ⋃ θ₁ : Tfin, (evLog θ₁ m ∪ evEnv θ₁ m) := by
    intro ω hω; by_contra hnot; dsimp only [evLog, evEnv] at hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    have hgood : ∀ (θ₁ : Tfin) (t : ℕ), ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁.1 < δ →
        |Real.log (F (Hcol θ₂) (M.F ((t : ℤ) + 1) ω)) -
          Real.log (F (Hcol θ₁.1) (M.F ((t : ℤ) + 1) ω))| ≤ env θ₁ (M.F ((t : ℤ) + 1) ω) := by
      by_contra hn; exact hnot.1 hn
    refine (dist_sSup_lt_of_forall_le (by positivity) (by linarith : (3 / 4) * ε < ε)
      (fun _ _ ↦ abs_nonneg _) fun θ hθ ↦ ?_).not_ge hω
    obtain ⟨θ₁, hθ₁_set, hθ₁_ball⟩ := Set.mem_iUnion₂.mp (hT_cov hθ)
    let θ₁' : Tfin := ⟨θ₁, hT_fin.mem_toFinset.mpr hθ₁_set⟩
    have hθ₁_mem : θ₁ ∈ ThetaH := hT_sub hθ₁_set
    have hlog_lt := not_le.mp (by simpa [Set.mem_ofPred_eq] using (hnot.2 θ₁').1)
    have henv_emp_lt := not_le.mp (by simpa [Set.mem_ofPred_eq] using (hnot.2 θ₁').2)
    have hemp_diff : |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
        (Real.log (F (Hcol θ) (M.F ((t.1 : ℤ) + 1) ω)) -
          Real.log (F (Hcol θ₁) (M.F ((t.1 : ℤ) + 1) ω)))| ≤
        (T m : ℝ)⁻¹ * ∑ t : Fin (T m), env θ₁' (M.F ((t.1 : ℤ) + 1) ω) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun t _ ↦ hgood θ₁' t.1 θ hθ (Metric.mem_ball.mp hθ₁_ball)))
        (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hexp_diff : |∫ ω', (Real.log (F (Hcol θ) (M.F 1 ω')) -
        Real.log (F (Hcol θ₁) (M.F 1 ω'))) ∂μ| < ε / 8 := by
      have hnorm := norm_integral_le_integral_norm
        (fun ω' ↦ Real.log (F (Hcol θ) (M.F 1 ω')) - Real.log (F (Hcol θ₁) (M.F 1 ω'))) (μ := μ)
      simp only [Real.norm_eq_abs] at hnorm
      exact hnorm.trans_lt ((integral_mono_ae ((hF_int (Hcol θ) (hHcol θ hθ)).sub
        (hF_int (Hcol θ₁) (hHcol θ₁ hθ₁_mem))).abs (henv_int θ₁')
        ((henv_ae θ₁').mono fun ω' hω' ↦ hω' θ hθ (Metric.mem_ball.mp hθ₁_ball))).trans_lt
        (henv_lt θ₁'))
    have hsplit : ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (F (Hcol θ) (M.F ((t.1 : ℤ) + 1) ω)) -
          ∫ ω', Real.log (F (Hcol θ) (M.F 1 ω')) ∂μ) =
        ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), Real.log (F (Hcol θ₁) (M.F ((t.1 : ℤ) + 1) ω)) -
          ∫ ω', Real.log (F (Hcol θ₁) (M.F 1 ω')) ∂μ) +
        ((T m : ℝ)⁻¹ * ∑ t : Fin (T m), (Real.log (F (Hcol θ) (M.F ((t.1 : ℤ) + 1) ω)) -
          Real.log (F (Hcol θ₁) (M.F ((t.1 : ℤ) + 1) ω)))) -
        ∫ ω', (Real.log (F (Hcol θ) (M.F 1 ω')) - Real.log (F (Hcol θ₁) (M.F 1 ω'))) ∂μ := by
      rw [Finset.sum_sub_distrib, mul_sub, integral_sub (hF_int (Hcol θ) (hHcol θ hθ))
        (hF_int (Hcol θ₁) (hHcol θ₁ hθ₁_mem))]; ring
    rw [hsplit]
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hlog_lt.le hemp_diff)) hexp_diff.le)).trans
      (by linarith [(abs_le.mp henv_emp_lt.le).2, henv_lt θ₁'])
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [show μ.real {ω | ¬ ∀ (θ₁ : Tfin) (t : ℕ), ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁.1 < δ →
    |Real.log (F (Hcol θ₂) (M.F ((t : ℤ) + 1) ω)) -
      Real.log (F (Hcol θ₁.1) (M.F ((t : ℤ) + 1) ω))| ≤ env θ₁ (M.F ((t : ℤ) + 1) ω)} = 0 from by
    rw [measureReal_def, ae_iff.mp hae_all, ENNReal.toReal_zero], zero_add,
    show (⋃ θ₁ : Tfin, evLog θ₁ m ∪ evEnv θ₁ m) =
      ⋃ θ₁ ∈ (Finset.univ : Finset Tfin), (evLog θ₁ m ∪ evEnv θ₁ m) from by simp]
  exact (measureReal_biUnion_finset_le Finset.univ _).trans
    (Finset.sum_le_sum fun θ₁ _ ↦ measureReal_union_le _ _)

/-- **Uniform `Lemma B.6(i)` First Display** (`MainScript-July.tex` L1640–1642): for any compact
parameter set `ThetaH : Set PH` and unit `Hcol : PH → Fin K → ℝ` with an a.s. local `L^1(F_1)`
equicontinuity envelope, `sup_{θ ∈ ThetaH} |T⁻¹ ∑ log gProj - E[log gProj]| →_P 0`. -/
theorem lemmaB6_part_i_eq1_uniform {ι Ω PH : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    [PseudoMetricSpace PH] (ThetaH : Set PH) (hThetaH : IsCompact ThetaH)
    (Hcol : PH → Fin K → ℝ) (hHcol : ∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1)
    (hEqui : ∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH, ∃ env : (Fin K → ℝ) → ℝ,
      Measurable env ∧ Integrable (fun ω ↦ env (M.F 1 ω)) μ ∧ (∫ ω, env (M.F 1 ω) ∂μ) < ε ∧
      ∀ᵐ ω ∂μ, ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
        |Real.log (gProj (Hcol θ₂) (∑ k : Fin K, Hcol θ₂ k * M.F 1 ω k)) -
          Real.log (gProj (Hcol θ₁) (∑ k : Fin K, Hcol θ₁ k * M.F 1 ω k))| ≤ env (M.F 1 ω)) :
    TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH,
      d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
        Real.log (gProj (Hcol θ) (∑ k : Fin K, Hcol θ k * M.F ((t.1 : ℤ) + 1) ω k)) -
        ∫ ω', Real.log (gProj (Hcol θ) (∑ k : Fin K, Hcol θ k * M.F 1 ω' k)) ∂μ|})
      l (fun _ ↦ 0) :=
  log_ulln_of_pointwise_and_equi μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1 ThetaH hThetaH
    Hcol hHcol (fun h v ↦ gProj h (∑ k : Fin K, h k * v k))
    (fun h hh _ ↦ hA1.proj_density_nonneg h hh _)
    ((continuousOn_gProj_pair hA1).comp (by fun_prop : Continuous fun p :
      (Fin K → ℝ) × (Fin K → ℝ) ↦ (p.1, ∑ k : Fin K, p.1 k * p.2 k)).continuousOn
      fun p hp ↦ ⟨hp.1, trivial⟩)
    (integrable_log_gProj_of_assumption1 hA1)
    (lemmaB6_part_i_eq1_pointwise μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1) hEqui

/-- **Rotated Uniform `Lemma B.6(i)` First Display** (`MainScript-July.tex` L1640–1642): for
`g_j(x; θ_H) = rotProjDensity gProj R0 (Hcol θ_H) x`, with no extra positivity hypothesis, uniform
convergence in probability over compact `ThetaH` follows from the rotated pointwise LLN. -/
theorem lemmaB6_part_i_eq1_uniform_rot {ι Ω PH : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (l : Filter ι) (T : ι → ℕ) (hT_lim : Tendsto T l atTop)
    {K : ℕ} (M : ApproxFactorProcess Ω K)
    (SigmaL SigmaF : Matrix (Fin K) (Fin K) ℝ) (gProj : (Fin K → ℝ) → ℝ → ℝ)
    (deltaEps : ℝ) (hA1 : Assumption1 μ M SigmaL SigmaF gProj deltaEps)
    (R0 : Matrix (Fin K) (Fin K) ℝ) (hR0 : IsUnit R0.det)
    [PseudoMetricSpace PH] (ThetaH : Set PH) (hThetaH : IsCompact ThetaH)
    (Hcol : PH → Fin K → ℝ) (hHcol : ∀ θ ∈ ThetaH, vecNorm (Hcol θ) = 1)
    (hEqui : ∀ ε > 0, ∃ δ > 0, ∀ θ₁ ∈ ThetaH, ∃ env : (Fin K → ℝ) → ℝ,
      Measurable env ∧ Integrable (fun ω ↦ env (M.F 1 ω)) μ ∧ (∫ ω, env (M.F 1 ω) ∂μ) < ε ∧
      ∀ᵐ ω ∂μ, ∀ θ₂ ∈ ThetaH, dist θ₂ θ₁ < δ →
        |Real.log (rotProjDensity gProj R0 (Hcol θ₂)
          (∑ k : Fin K, Hcol θ₂ k * ∑ j : Fin K, R0 k j * M.F 1 ω j)) -
         Real.log (rotProjDensity gProj R0 (Hcol θ₁)
          (∑ k : Fin K, Hcol θ₁ k * ∑ j : Fin K, R0 k j * M.F 1 ω j))| ≤ env (M.F 1 ω)) :
    TendstoInProb μ (fun m ω ↦ sSup {d : ℝ | ∃ θ ∈ ThetaH,
      d = |(T m : ℝ)⁻¹ * ∑ t : Fin (T m),
        Real.log (rotProjDensity gProj R0 (Hcol θ)
          (∑ k : Fin K, Hcol θ k * ∑ j : Fin K, R0 k j * M.F ((t.1 : ℤ) + 1) ω j)) -
        ∫ ω', Real.log (rotProjDensity gProj R0 (Hcol θ)
          (∑ k : Fin K, Hcol θ k * ∑ j : Fin K, R0 k j * M.F 1 ω' j)) ∂μ|})
      l (fun _ ↦ 0) := by
  by_cases hK : K = 0
  · subst hK; refine tendstoInProb_zero_of_forall_lt fun ε hε m ω ↦
      dist_sSup_lt_of_forall_le (by positivity) hε (fun _ _ ↦ abs_nonneg _) fun θ hθ ↦ ?_
    have := hHcol θ hθ; simp [vecNorm_apply, vecSqNorm_apply] at this
  have hK_pos : 0 < K := Nat.pos_of_ne_zero hK
  obtain ⟨cMin, hcMin_pos, hcMin⟩ := exists_rot_norm_lower_bound hK_pos hR0
  let r : (Fin K → ℝ) → ℝ := fun h ↦ vecNorm (R0ᵀ *ᵥ h)
  have hr_cont : Continuous r := by
    simp_rw [r, vecNorm_apply, vecSqNorm_apply, Matrix.mulVec_apply_eq_sum]; fun_prop
  have hinv_cont : ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦ (r p.1)⁻¹)
      ({h : Fin K → ℝ | vecNorm h = 1} ×ˢ Set.univ) :=
    (hr_cont.comp continuous_fst).continuousOn.inv₀ fun p hp ↦
      (lt_of_lt_of_le hcMin_pos (hcMin p.1 hp.1)).ne'
  have hq_cont : ContinuousOn (fun p : (Fin K → ℝ) × (Fin K → ℝ) ↦
        ((fun k ↦ (r p.1)⁻¹ * (R0ᵀ *ᵥ p.1) k),
         (r p.1)⁻¹ * ∑ k : Fin K, p.1 k * ∑ j : Fin K, R0 k j * p.2 j))
      ({h : Fin K → ℝ | vecNorm h = 1} ×ˢ Set.univ) :=
    (continuousOn_pi.mpr fun k ↦ hinv_cont.mul
      (by simp_rw [Matrix.mulVec_apply_eq_sum]; fun_prop)).prodMk (hinv_cont.mul (by fun_prop))
  exact log_ulln_of_pointwise_and_equi μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1
    ThetaH hThetaH Hcol hHcol
    (fun h v ↦ rotProjDensity gProj R0 h (∑ k : Fin K, h k * ∑ j : Fin K, R0 k j * v j))
    (fun h hh _ ↦ mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hcMin_pos (hcMin h hh)).le)
      (hA1.proj_density_nonneg _ (vecNorm_smul_inv_self (lt_of_lt_of_le hcMin_pos (hcMin h hh))) _))
    (ContinuousOn.congr (hinv_cont.mul ((continuousOn_gProj_pair hA1).comp hq_cont fun p hp ↦
      ⟨vecNorm_smul_inv_self (lt_of_lt_of_le hcMin_pos (hcMin p.1 hp.1)), trivial⟩))
      fun _ _ ↦ rfl)
    (fun h hh ↦ (rotProjDensity_log_ae_data hK_pos hA1 hR0 hh).2.2.1)
    (lemmaB6_part_i_eq1_pointwise_rot μ l T hT_lim M SigmaL SigmaF gProj deltaEps hA1 R0 hR0) hEqui

end Papers.arxiv_2508_11619
