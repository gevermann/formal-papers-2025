module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Michael A. Högele,
   Pauliina Ilmonen, Lauri Viitasaari, "Cut-off phenomenon and asymptotic mixing for
   multivariate general linear processes", arXiv:2502.07911, https://arxiv.org/abs/2502.07911v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Papers.arxiv_2502_07911.Defs
public import Papers.arxiv_2502_07911.ExamplesInhomogeneous
public import Papers.arxiv_2502_07911.MultivariateCutoff
public import Papers.arxiv_2502_07911.MultivariateWasserstein

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Probability.FunctionalLimit.Donsker
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2502_07911.DistanceProperties
import Papers.arxiv_2502_07911.HartmanGrobman
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Ex-Centric Integrated Ornstein–Uhlenbeck Process and Non-Constant Scale $\sigma_t = \sqrt{t}$

This module formalizes deterministic-integrand Brownian integration by parts and Subsection 4.7 of
`arXiv:2502.07911v1` under standard Lean axioms, establishing the stochastic Fubini identity, exact
Gaussian marginal laws, limiting variance and total variation / Wasserstein-$p$ convergence at the
diffusive scale $\sigma_t = \sqrt{t}$, multivariate `EuclideanSpace ℝ (Fin 1)` linear-process lift
and profile cut-off theorems (Theorems 3.2, 3.4, 3.5, and 3.6 at scale $\sigma_t = \sqrt{t}$), and
a concrete standard Brownian non-vacuity witness for the integrated Ornstein–Uhlenbeck process.

## Main declarations

- **Deterministic Brownian integration by parts**: `itoIntegral_deterministic_ibp`.
- **Subsection 4.7 (Integrated Ornstein–Uhlenbeck process)**: `integratedOUX`, `integratedOUY`,
  `integratedOUStochasticConv`, `integratedOUCenteredY`, `integratedOUZ`,
  `integratedOUY_ae_eq_stochasticFubini`, `integratedOUCenteredY_ae_eq_stochasticFubini`,
  `map_integratedOUStochasticConv_eq_gaussianReal`, `map_integratedOUY_eq_gaussianReal`,
  `map_integratedOUZ_eq_gaussianReal`, `tendsto_probTvDist_integratedOUStochasticConv_div_sqrt`,
  `tendsto_wassersteinDist_integratedOUStochasticConv_div_sqrt`, `tendsto_probTvDist_integratedOUZ`,
  `tendsto_wassersteinDist_integratedOUZ`, `integratedOUStochasticConvVec`,
  `integratedOUCenteredYVec`, `hasLinearProcessLaw_integratedOUCenteredYVec`,
  `integratedOU_window_cutoff_tv`, `hasProfileCutoff_integratedOU_tv`,
  `integratedOU_profile_cutoff_tv`, `integratedOU_window_cutoff_wasserstein`,
  `hasProfileCutoff_integratedOU_wasserstein`, `integratedOU_profile_cutoff_wasserstein`,
  `exists_integratedOU_cutoff_witness`.

## Source correspondence

In `foup_arxiv.tex` (`arXiv:2502.07911v1`), Subsection 4.7
(lines 829–869):
- Lines 835–839: `integratedOUX`, `integratedOUY`.
- Lines 840–846: `integratedOUStochasticConv`, `integratedOUY_ae_eq_stochasticFubini` (proved via
  `itoIntegral_deterministic_ibp` and deterministic 2D Fubini `integral_integral_swap`).
- Lines 847–869: `map_integratedOUY_eq_gaussianReal`, `integratedOUZ`,
  `map_integratedOUZ_eq_gaussianReal`, `tendsto_probTvDist_integratedOUZ`, and the centered
  linear-process lift `integratedOUCenteredYVec` with initial state `WithLp.toLp 2 ![-(x / lam)]`
  and non-constant scale $\sigma_t = \sqrt{t}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_07911

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal RealInnerProductSpace

/-! ### 1. Deterministic-Integrand Brownian Integration by Parts -/

section DeterministicIBP

private lemma sum_by_parts_range (u v : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, u j * (v (j + 1) - v j) =
      u n * v n - u 0 * v 0 - ∑ j ∈ Finset.range n, (u (j + 1) - u j) * v (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ, ih]
      ring

private lemma sum_integral_adjacent_uniform {f : ℝ → ℝ} (hf : Continuous f) (τ : ℕ → ℝ≥0) :
    ∀ k : ℕ, (∀ j ≤ k, j = 0 → τ 0 = 0) →
      ∑ j ∈ Finset.range k, ∫ r in (τ j : ℝ)..(τ (j + 1) : ℝ), f r =
        ∫ r in (0 : ℝ)..(τ k : ℝ), f r := by
  intro k h0
  induction k with
  | zero => simp [h0 0 le_rfl rfl]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih fun j hj h ↦ h0 j (hj.trans (Nat.le_succ k)) h]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma simpleHolding_uniform_tendsto_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} (hf : Continuous f) {t : ℝ} (ht : 0 < t) :
    let T : ℝ≥0 := t.toNNReal
    let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ (j : ℝ≥0) * (T / ((m : ℝ≥0) + 1))
    let a : ℕ → ℕ → Ω → ℝ := fun m j _ ↦ f (τ m j : ℝ)
    Tendsto (fun m ↦ eLpNorm
      (fun p : ℝ≥0 × Ω ↦
        TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - f (p.1 : ℝ)) 2
      ((TauCeti.Probability.timeMeasure T).prod P)) atTop (𝓝 0) := by
  intro T τ a
  set δ : ℕ → ℝ≥0 := fun m ↦ T / ((m : ℝ≥0) + 1)
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht.le
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht
  have hδ_pos (m : ℕ) : 0 < δ m := div_pos hT_pos (by positivity)
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (m + 1)) :=
    fun _ _ _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
  have hnull : ((TauCeti.Probability.timeMeasure T).prod P)
      ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, TauCeti.Probability.timeMeasure_def,
      Measure.restrict_apply measurableSet_Ioc.compl, Set.compl_inter_self, measure_empty, zero_mul]
  have hunif := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hf.continuousOn)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let ε' : ℝ≥0∞ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_fin : ε' ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  let Cvol : ℝ≥0∞ := (((TauCeti.Probability.timeMeasure T).prod P) univ) ^ (1 / (2 : ℝ))
  have hCvol_fin : Cvol ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  let η : ℝ := (ε' / (Cvol + 1)).toReal / 2
  have hη_pos : 0 < η := half_pos <| ENNReal.toReal_pos
    (ENNReal.div_pos hε'_pos.ne' (ENNReal.add_ne_top.mpr ⟨hCvol_fin, ENNReal.one_ne_top⟩)).ne'
    (ENNReal.div_ne_top hε'_fin (by simp))
  obtain ⟨r, hr_pos, hr⟩ := hunif η hη_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (t / r)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hmesh : (δ m : ℝ) < r := by
    dsimp [δ]; push_cast
    rw [hT_coe, div_lt_iff₀ (by positivity)]
    have htr : t < (M : ℝ) * r := (div_lt_iff₀ hr_pos).mp hM
    have hMm : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hm.trans (Nat.le_succ m))
    nlinarith
  have hbound : ∀ᵐ p ∂((TauCeti.Probability.timeMeasure T).prod P),
      ‖TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - f (p.1 : ℝ)‖ ≤ η := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨u, ω⟩ hp
    have hu : u ∈ Set.Ioc 0 T := by simpa using hp
    let k : ℕ := ⌈u / δ m⌉₊
    have hk_pos : 1 ≤ k := Nat.one_le_ceil_iff.mpr (div_pos hu.1 (hδ_pos m))
    have hk_le : k ≤ m + 1 := by
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ (hδ_pos m), Nat.cast_add, Nat.cast_one]
      simpa [δ, mul_div_cancel₀ T (by positivity : ((m : ℝ≥0) + 1) ≠ 0)] using hu.2
    let j : ℕ := k - 1
    have hj_lt : j < m + 1 := by omega
    have hceil := (Nat.ceil_eq_iff (by omega : k ≠ 0)).mp (rfl : ⌈u / δ m⌉₊ = k)
    have hu_mem : u ∈ Set.Ioc (τ m j) (τ m (j + 1)) := by
      refine ⟨?_, ?_⟩
      · simpa [τ, δ, j, k] using (lt_div_iff₀ (hδ_pos m)).mp hceil.1
      · have hjk : j + 1 = k := by omega
        simpa [τ, δ, hjk] using (div_le_iff₀ (hδ_pos m)).mp hceil.2
    rw [TauCeti.Finance.simpleHolding_of_mem_Ioc (hτ_mono m) hj_lt hu_mem ω]
    dsimp [a]
    have hτj_mem : (τ m j : ℝ) ∈ Icc (0 : ℝ) t :=
      ⟨(τ m j).coe_nonneg, hT_coe ▸ NNReal.coe_le_coe.mpr (hu_mem.1.le.trans hu.2)⟩
    have hu_Icc : (u : ℝ) ∈ Icc (0 : ℝ) t := ⟨u.coe_nonneg, hT_coe ▸ NNReal.coe_le_coe.mpr hu.2⟩
    have hdist : dist (τ m j : ℝ) (u : ℝ) < r := by
      rw [Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu_mem.1.le))]
      have hstep : (u : ℝ) - (τ m j : ℝ) ≤ (δ m : ℝ) := by
        have h2 : (u : ℝ) ≤ (τ m (j + 1) : ℝ) := NNReal.coe_le_coe.mpr hu_mem.2
        have hτ_succ : (τ m (j + 1) : ℝ) = (τ m j : ℝ) + (δ m : ℝ) := by
          dsimp [τ, δ]; push_cast; ring
        linarith
      exact hstep.trans_lt hmesh
    exact (hr _ hτj_mem _ hu_Icc hdist).le
  have hhold_meas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
      TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - f (p.1 : ℝ))
      ((TauCeti.Probability.timeMeasure T).prod P) := by
    have h1 : Measurable (fun p : ℝ≥0 × Ω ↦ ∑ j ∈ Finset.range (m + 1),
        (Set.Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ f (τ m j : ℝ)) p.1) :=
      Finset.measurable_sum _ fun j _ ↦
        (measurable_const.indicator measurableSet_Ioc).comp measurable_fst
    have h2 : Measurable (fun p : ℝ≥0 × Ω ↦ f (p.1 : ℝ)) :=
      hf.measurable.comp (NNReal.continuous_coe.measurable.comp measurable_fst)
    exact (h1.sub h2).aestronglyMeasurable.congr <| Eventually.of_forall fun p ↦ by
      simp [TauCeti.Finance.simpleHolding_def, a]
  have heLp := eLpNorm_le_of_ae_bound hhold_meas (p := 2) hbound
  simp only [ENNReal.toReal_ofNat] at heLp
  have hη_enn : ENNReal.ofReal η ≤ ε' / (Cvol + 1) := by
    dsimp [η]
    rw [ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_toReal (ENNReal.div_ne_top hε'_fin (by simp)), ENNReal.ofReal_ofNat]
    exact ENNReal.half_le_self
  calc eLpNorm (fun p ↦ TauCeti.Finance.simpleHolding (τ m) (m + 1) (a m) p.1 p.2 - f (p.1 : ℝ))
        2 ((TauCeti.Probability.timeMeasure T).prod P)
      ≤ ((TauCeti.Probability.timeMeasure T).prod P univ) ^ (2 : ℝ)⁻¹ * ENNReal.ofReal η := heLp
    _ = ENNReal.ofReal η * Cvol := by rw [mul_comm]; simp [Cvol, one_div]
    _ ≤ (ε' / (Cvol + 1)) * (Cvol + 1) := mul_le_mul' hη_enn le_self_add
    _ ≤ ε := by
        rw [ENNReal.div_mul_cancel (by simp)
          (ENNReal.add_ne_top.mpr ⟨hCvol_fin, ENNReal.one_ne_top⟩)]
        exact min_le_left _ _

private lemma tendsto_riemann_stieltjes_c1 {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    let T : ℝ≥0 := t.toNNReal
    let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ (j : ℝ≥0) * (T / ((m : ℝ≥0) + 1))
    Tendsto (fun m ↦ ∑ j ∈ Finset.range (m + 1),
        (f (τ m (j + 1) : ℝ) - f (τ m j : ℝ)) * g (τ m (j + 1) : ℝ))
      atTop (𝓝 (∫ r in (0 : ℝ)..t, deriv f r * g r)) := by
  intro T τ
  set δ : ℕ → ℝ≥0 := fun m ↦ T / ((m : ℝ≥0) + 1)
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht.le
  have hT_pos : 0 < T := Real.toNNReal_pos.mpr ht
  have hδ_pos (m : ℕ) : 0 < δ m := div_pos hT_pos (by positivity)
  have hτ_end (m : ℕ) : (τ m (m + 1) : ℝ) = t := by
    have hτ' : τ m (m + 1) = T := by
      dsimp [τ, δ]; rw [← Nat.cast_add_one]; exact mul_div_cancel₀ T (by positivity)
    rw [hτ', hT_coe]
  have hdiff : Differentiable ℝ f := hf.differentiable_one
  have hderiv_cont : Continuous (deriv f) := hf.continuous_deriv_one
  have hfg_cont : Continuous (fun x : ℝ ↦ deriv f x * g x) := hderiv_cont.mul hg
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) t)
    hderiv_cont.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) t)
    hg.continuousOn
  set Mf' : ℝ := max Mf 1
  set Mg' : ℝ := max Mg 1
  have hMf'_pos : 0 < Mf' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMg'_pos : 0 < Mg' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hunif_f := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hderiv_cont.continuousOn)
  have hunif_g := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) t) hg.continuousOn)
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hunif_g (η / (4 * t * Mf')) (by positivity)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := hunif_f (η / (4 * t * Mg')) (by positivity)
  set r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  obtain ⟨M, hM⟩ := exists_nat_gt (t / r)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hmesh : (δ m : ℝ) < r := by
    dsimp [δ]; push_cast
    rw [hT_coe, div_lt_iff₀ (by positivity)]
    have htr : t < (M : ℝ) * r := (div_lt_iff₀ hr_pos).mp hM
    have hMm : (M : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hm.trans (Nat.le_succ m))
    nlinarith
  have hτ_le (j : ℕ) (hj : j ≤ m + 1) : (τ m j : ℝ) ≤ t := by
    rw [← hτ_end m]
    exact NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) zero_le)
  have hsplit : ∫ x in (0 : ℝ)..t, deriv f x * g x =
      ∑ j ∈ Finset.range (m + 1), ∫ x in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv f x * g x := by
    have h := sum_integral_adjacent_uniform hfg_cont (τ m) (m + 1) (fun _ _ _ ↦ by simp [τ])
    rw [h, hτ_end m]
  have hmvt (j : ℕ) : ∃ c ∈ Ioo (τ m j : ℝ) (τ m (j + 1) : ℝ),
      deriv f c = (f (τ m (j + 1) : ℝ) - f (τ m j : ℝ)) /
        ((τ m (j + 1) : ℝ) - (τ m j : ℝ)) := by
    have hab : (τ m j : ℝ) < (τ m (j + 1) : ℝ) := by
      have : (τ m (j + 1) : ℝ) - (τ m j : ℝ) = (δ m : ℝ) := by dsimp [τ, δ]; push_cast; ring
      linarith [show (0 : ℝ) < (δ m : ℝ) from hδ_pos m]
    exact exists_deriv_eq_slope f hab hdiff.continuous.continuousOn hdiff.differentiableOn
  choose c hc_mem hc_eq using hmvt
  have hterm (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      |(f (τ m (j + 1) : ℝ) - f (τ m j : ℝ)) * g (τ m (j + 1) : ℝ) -
        ∫ x in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv f x * g x| ≤
        (δ m : ℝ) * (η / (2 * t)) := by
    rw [Finset.mem_range] at hj
    set aj : ℝ := (τ m j : ℝ)
    set bj : ℝ := (τ m (j + 1) : ℝ)
    have hsub_len : bj - aj = (δ m : ℝ) := by dsimp [aj, bj, τ, δ]; push_cast; ring
    have hlen_pos : 0 < bj - aj := hsub_len ▸ hδ_pos m
    have haj_le : aj ≤ bj := sub_nonneg.mp hlen_pos.le
    have hslope : (f bj - f aj) * g bj = ∫ _ in aj..bj, deriv f (c j) * g bj := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hc_eq j]
      change _ = (bj - aj) * ((f bj - f aj) / (bj - aj) * g bj)
      rw [← mul_assoc, mul_div_cancel₀ _ hlen_pos.ne']
    have hint_diff : (f bj - f aj) * g bj - ∫ x in aj..bj, deriv f x * g x =
        ∫ x in aj..bj, (deriv f (c j) * g bj - deriv f x * g x) := by
      rw [hslope, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hfg_cont.intervalIntegrable aj bj)]
    rw [hint_diff, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm (E := ℝ) haj_le).trans ?_
    have hpt : ∀ x ∈ Icc aj bj,
        ‖deriv f (c j) * g bj - deriv f x * g x‖ ≤ η / (2 * t) := fun x hx ↦ by
      have haj0 : 0 ≤ aj := (τ m j).coe_nonneg
      have hbj_t : bj ≤ t := hτ_le (j + 1) (Nat.succ_le_of_lt hj)
      have hcj_Icc : c j ∈ Icc 0 t :=
        ⟨haj0.trans (hc_mem j).1.le, (hc_mem j).2.le.trans hbj_t⟩
      have hbj_Icc : bj ∈ Icc 0 t := ⟨haj0.trans haj_le, hbj_t⟩
      have hx_Icc : x ∈ Icc 0 t := ⟨haj0.trans hx.1, hx.2.trans hbj_t⟩
      have hdc : dist (c j) x < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(hc_mem j).1, hx.2, hsub_len, hmesh],
          by linarith [(hc_mem j).2, hx.1, hsub_len, hmesh]⟩
      have hdb : dist bj x < r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1, hsub_len, hmesh]
      have hf_bnd : |deriv f (c j)| ≤ Mf' := (hMf (c j) hcj_Icc).trans (le_max_left _ _)
      have hg_bnd : |g x| ≤ Mg' := (hMg x hx_Icc).trans (le_max_left _ _)
      have hdg : |g bj - g x| < η / (4 * t * Mf') :=
        hr₁ bj hbj_Icc x hx_Icc (hdb.trans_le (min_le_left _ _))
      have hdf : |deriv f (c j) - deriv f x| < η / (4 * t * Mg') :=
        hr₂ (c j) hcj_Icc x hx_Icc (hdc.trans_le (min_le_right _ _))
      rw [Real.norm_eq_abs,
        show deriv f (c j) * g bj - deriv f x * g x =
          deriv f (c j) * (g bj - g x) + (deriv f (c j) - deriv f x) * g x by ring]
      have h1 : |deriv f (c j) * (g bj - g x)| ≤ η / (4 * t) := by
        rw [abs_mul]
        exact (mul_le_mul hf_bnd hdg.le (abs_nonneg _) hMf'_pos.le).trans_eq
          (by field_simp [hMf'_pos.ne', ht.ne'])
      have h2 : |(deriv f (c j) - deriv f x) * g x| ≤ η / (4 * t) := by
        rw [abs_mul]
        exact (mul_le_mul hdf.le hg_bnd (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp [hMg'_pos.ne', ht.ne'])
      have hhalf : η / (4 * t) + η / (4 * t) = η / (2 * t) := by ring
      linarith [abs_add_le (deriv f (c j) * (g bj - g x)) ((deriv f (c j) - deriv f x) * g x),
        hhalf]
    have hdiff_cont : Continuous (fun x : ℝ ↦ ‖deriv f (c j) * g bj - deriv f x * g x‖) :=
      (continuous_const.sub hfg_cont).norm
    have hmono := intervalIntegral.integral_mono_on (μ := volume) haj_le
      (hdiff_cont.intervalIntegrable aj bj) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, hsub_len] at hmono
    exact hmono
  rw [Real.dist_eq, hsplit, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ j ∈ Finset.range (m + 1),
      ((f (τ m (j + 1) : ℝ) - f (τ m j : ℝ)) * g (τ m (j + 1) : ℝ) -
        ∫ x in (τ m j : ℝ)..(τ m (j + 1) : ℝ), deriv f x * g x)| ≤
      ∑ j ∈ Finset.range (m + 1), (δ m : ℝ) * (η / (2 * t)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hsum_eq : ∑ j ∈ Finset.range (m + 1), (δ m : ℝ) * (η / (2 * t)) = η / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp [δ]; push_cast; rw [hT_coe]
    field_simp [ht.ne', (show (m : ℝ) + 1 ≠ 0 by positivity)]
  linarith

/-- Deterministic-integrand Brownian integration by parts: for any `C^1` function
$f : \mathbb{R} \to \mathbb{R}$ and $t \ge 0$,
$\int_0^t f(r)\,\mathrm{d}B_r = f(t) B_t - \int_0^t f'(r) B_r\,\mathrm{d}r$ almost surely. -/
theorem itoIntegral_deterministic_ibp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {t : ℝ} (ht : 0 ≤ t) :
    hW.itoIntegral (fun r _ ↦ f (r : ℝ)) t.toNNReal =ᵐ[P] fun ω ↦
      f t * B t.toNNReal ω - ∫ r in (0 : ℝ)..t, deriv f r * B r.toNNReal ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun r _ ↦ f (r : ℝ)
  have hH : TauCeti.BrownianIntegrable ℱ P H :=
    brownianIntegrable_of_continuous_det hW hf.continuous
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [Real.toNNReal_zero, intervalIntegral.integral_same, sub_zero]
    filter_upwards [hW.itoIntegral_zero_ae_eq hc hH, hW.eval_zero_ae_eq_zero] with ω hI hB0
    simp [H, hI, hB0]
  set T : ℝ≥0 := t.toNNReal
  have hT_coe : (T : ℝ) = t := Real.coe_toNNReal t ht
  let τ : ℕ → ℕ → ℝ≥0 := fun m j ↦ (j : ℝ≥0) * (T / ((m : ℝ≥0) + 1))
  let a : ℕ → ℕ → Ω → ℝ := fun m j _ ↦ f (τ m j : ℝ)
  have hτ_mono (m : ℕ) : MonotoneOn (τ m) (Set.Iic (m + 1)) :=
    fun _ _ _ _ hij ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) zero_le
  have hτ_end (m : ℕ) : τ m (m + 1) = T := by
    dsimp [τ]; rw [← Nat.cast_add_one]; exact mul_div_cancel₀ T (by positivity)
  have ha_meas (m j : ℕ) (_ : j < m + 1) : StronglyMeasurable[ℱ (τ m j)] (a m j) :=
    stronglyMeasurable_const
  have ha_lp (m j : ℕ) (_ : j < m + 1) : MemLp (a m j) 2 P := memLp_const _
  let G : ℕ → Ω → ℝ := fun m ↦ TauCeti.Finance.simpleGains (τ m) (m + 1) (a m) B T
  let I_T : Ω → ℝ := hW.itoIntegral H T
  have hG_lim : Tendsto (fun m ↦ eLpNorm (G m - I_T) 2 P) atTop (𝓝 0) :=
    (hW.isBrownianItoIntegral_itoIntegral hc hH).tendsto_simpleGains
      T (fun m ↦ m + 1) τ a hτ_mono ha_meas ha_lp
      (simpleHolding_uniform_tendsto_eLpNorm hf.continuous ht_pos)
  obtain ⟨ns, hns, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hG_lim).exists_seq_tendsto_ae
  filter_upwards [hc, hW.eval_zero_ae_eq_zero, hns_ae] with ω hω_cont hB0 hω_lim
  have hG_eq (m : ℕ) : G m ω = f t * B T ω -
      ∑ j ∈ Finset.range (m + 1),
        (f (τ m (j + 1) : ℝ) - f (τ m j : ℝ)) * B (τ m (j + 1)) ω := by
    dsimp [G]
    rw [← hτ_end m, TauCeti.Finance.simpleGains_apply_eq_sum (hτ_mono m) le_rfl B ω, hτ_end m]
    dsimp only [a]
    have hs := sum_by_parts_range (fun j ↦ f (τ m j : ℝ)) (fun j ↦ B (τ m j) ω) (m + 1)
    have hτ0 : τ m 0 = 0 := by simp [τ]
    rw [hτ_end m, hT_coe, hτ0, hB0, mul_zero, sub_zero] at hs
    exact hs
  have hg_cont : Continuous (fun r : ℝ ↦ B r.toNNReal ω) :=
    hω_cont.comp continuous_real_toNNReal
  have hsum_lim : Tendsto (fun m ↦ f t * B T ω -
      ∑ j ∈ Finset.range (m + 1),
        (f (τ m (j + 1) : ℝ) - f (τ m j : ℝ)) * B (τ m (j + 1)) ω) atTop
      (𝓝 (f t * B T ω - ∫ r in (0 : ℝ)..t, deriv f r * B r.toNNReal ω)) := by
    refine tendsto_const_nhds.sub
      ((tendsto_riemann_stieltjes_c1 hf hg_cont ht_pos).congr fun m ↦ ?_)
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.toNNReal_coe]
  have hG_lim_rhs : Tendsto (fun k ↦ G (ns k) ω) atTop
      (𝓝 (f t * B T ω - ∫ r in (0 : ℝ)..t, deriv f r * B r.toNNReal ω)) := by
    simpa only [Function.comp_def, hG_eq] using hsum_lim.comp hns.tendsto_atTop
  exact tendsto_nhds_unique hω_lim hG_lim_rhs

end DeterministicIBP

/-! ### 2. Integrated Ornstein–Uhlenbeck Process and Stochastic Fubini Identity -/

section IntegratedOU

/-- Ornstein–Uhlenbeck process $X^\varepsilon_s(x) = e^{-\lambda s} x
+ \varepsilon e^{-\lambda s} \int_0^s e^{\lambda r}\,\mathrm{d}B_r$ driving the integrated
Ornstein–Uhlenbeck system (`foup_arxiv.tex`, line 837). -/
def integratedOUX {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x s : ℝ) (ω : Ω) : ℝ :=
  Real.exp (-lam * s) * x +
    ε * (Real.exp (-lam * s) *
      hW.itoIntegral (fun r _ ↦ Real.exp (lam * (r : ℝ))) s.toNNReal ω)

theorem integratedOUX_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x s : ℝ) (ω : Ω) :
    integratedOUX hW lam ε x s ω =
      Real.exp (-lam * s) * x +
        ε * (Real.exp (-lam * s) *
          hW.itoIntegral (fun r _ ↦ Real.exp (lam * (r : ℝ))) s.toNNReal ω) := by rfl

/-- Integrated Ornstein–Uhlenbeck process $Y^\varepsilon_t(x, y) = y
+ \int_0^t X^\varepsilon_s(x)\,\mathrm{d}s$ (`foup_arxiv.tex`, line 835). -/
def integratedOUY {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x y t : ℝ) (ω : Ω) : ℝ :=
  y + ∫ s in (0 : ℝ)..t, integratedOUX hW lam ε x s ω

theorem integratedOUY_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x y t : ℝ) (ω : Ω) :
    integratedOUY hW lam ε x y t ω =
      y + ∫ s in (0 : ℝ)..t, integratedOUX hW lam ε x s ω := by rfl

/-- Integrated Ornstein–Uhlenbeck stochastic convolution
$S^{\mathrm{int}}_t = \lambda^{-1} \int_0^t (1 - e^{-\lambda(t-r)})\,\mathrm{d}B_r$
(`foup_arxiv.tex`, line 844). -/
def integratedOUStochasticConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam t : ℝ) (ω : Ω) : ℝ :=
  lam⁻¹ * hW.itoIntegral (fun r _ ↦ 1 - Real.exp (-lam * (t - (r : ℝ)))) t.toNNReal ω

theorem integratedOUStochasticConv_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam t : ℝ) (ω : Ω) :
    integratedOUStochasticConv hW lam t ω =
      lam⁻¹ * hW.itoIntegral (fun r _ ↦ 1 - Real.exp (-lam * (t - (r : ℝ)))) t.toNNReal ω := by
  rfl

/-- Centered integrated Ornstein–Uhlenbeck process $Y^\varepsilon_t(x, y) - (y + x/\lambda)$
(`foup_arxiv.tex`, lines 855, 869). -/
def integratedOUCenteredY {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x y t : ℝ) (ω : Ω) : ℝ :=
  integratedOUY hW lam ε x y t ω - (y + x / lam)

theorem integratedOUCenteredY_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x y t : ℝ) (ω : Ω) :
    integratedOUCenteredY hW lam ε x y t ω =
      integratedOUY hW lam ε x y t ω - (y + x / lam) := by rfl

/-- Diffusively rescaled integrated Ornstein–Uhlenbeck process
$Z^\varepsilon_t(x, y) = \frac{Y^\varepsilon_t(x, y) - (y + x/\lambda)}{\sqrt{t}}$
(`foup_arxiv.tex`, line 855). -/
def integratedOUZ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x y t : ℝ) (ω : Ω) : ℝ :=
  integratedOUCenteredY hW lam ε x y t ω / Real.sqrt t

theorem integratedOUZ_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam ε x y t : ℝ) (ω : Ω) :
    integratedOUZ hW lam ε x y t ω =
      integratedOUCenteredY hW lam ε x y t ω / Real.sqrt t := by rfl

private lemma integral_exp_neg_mul_eq (lam a b : ℝ) (hlam : lam ≠ 0) :
    ∫ s in a..b, Real.exp (-lam * s) = (Real.exp (-lam * a) - Real.exp (-lam * b)) / lam := by
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u : ℝ ↦ -(Real.exp (-lam * u) / lam)) (Real.exp (-lam * s)) s :=
    fun s _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      refine ((h1.exp.div_const lam).neg).congr_deriv ?_
      field_simp [hlam]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * s)).intervalIntegrable a b)]
  ring

private lemma integral_exp_neg_mul_sub_eq (lam r t : ℝ) (hlam : lam ≠ 0) :
    ∫ s in r..t, Real.exp (-lam * (s - r)) = lam⁻¹ * (1 - Real.exp (-lam * (t - r))) := by
  have hd : ∀ s ∈ uIcc r t,
      HasDerivAt (fun u : ℝ ↦ -(lam⁻¹ * Real.exp (-lam * (u - r))))
        (Real.exp (-lam * (s - r))) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -lam * (u - r)) (-lam) s := by
      simpa using ((hasDerivAt_id s).sub_const r).const_mul (-lam)
    refine ((h1.exp.const_mul lam⁻¹).neg).congr_deriv ?_
    field_simp [hlam]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-lam * (s - r))).intervalIntegrable r t)]
  rw [sub_self, mul_zero, Real.exp_zero]
  ring

private lemma f1_contDiff (lam : ℝ) : ContDiff ℝ 1 (fun r : ℝ ↦ Real.exp (lam * r)) :=
  (contDiff_const.mul contDiff_id).exp

private lemma f1_deriv (lam r : ℝ) :
    deriv (fun u : ℝ ↦ Real.exp (lam * u)) r = lam * Real.exp (lam * r) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ lam * u) lam r := by
    simpa using (hasDerivAt_id r).const_mul lam
  exact (h1.exp.congr_deriv (by ring)).deriv

private lemma f2_contDiff (lam t : ℝ) :
    ContDiff ℝ 1 (fun r : ℝ ↦ 1 - Real.exp (-lam * (t - r))) :=
  contDiff_const.sub (contDiff_const.mul (contDiff_const.sub contDiff_id)).exp

private lemma f2_deriv (lam t r : ℝ) :
    deriv (fun u : ℝ ↦ 1 - Real.exp (-lam * (t - u))) r = -lam * Real.exp (-lam * (t - r)) := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -lam * (t - u)) lam r := by
    have hsub : HasDerivAt (fun u : ℝ ↦ t - u) (-1) r := by
      simpa using (hasDerivAt_id r).const_sub t
    simpa using hsub.const_mul (-lam)
  exact ((h1.exp.const_sub 1).congr_deriv (by ring)).deriv

private lemma double_integral_kernel_swap (lam : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {t : ℝ} (ht : 0 ≤ t) (hlam : lam ≠ 0) :
    ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * g r =
      lam⁻¹ * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * (t - r))) * g r := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-lam * (p.1 - p.2)) * g p.2
  have hG_cont : Continuous G :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.sub continuous_snd))).mul
      (hg.comp continuous_snd)
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 ≤ p.1 then G p else 0
  have hF_int : Integrable F (μ.prod μ) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) t ×ˢ Icc (0 : ℝ) t) hG_cont.continuousOn
    have hF_meas : Measurable F :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst) hG_cont.measurable
        measurable_const
    have hnull : (μ.prod μ) (((Ioc 0 t) ×ˢ (Ioc 0 t))ᶜ) = 0 := by
      rw [compl_prod_eq_union]
      refine measure_union_null ?_ ?_ <;>
        simp [μ, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl]
    refine Integrable.of_bound hF_meas.aestronglyMeasurable (max C 0) ?_
    filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
    have hp_Ioc : p ∈ Ioc 0 t ×ˢ Ioc 0 t := by simpa using hp
    have hp_Icc : p ∈ Icc 0 t ×ˢ Icc 0 t :=
      ⟨Ioc_subset_Icc_self hp_Ioc.1, Ioc_subset_Icc_self hp_Ioc.2⟩
    dsimp only [F]
    split_ifs
    · exact (hC p hp_Icc).trans (le_max_left _ _)
    · simp
  have hLHS : ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * g r =
      ∫ s, ∫ r, F (s, r) ∂μ ∂μ := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.1.le]
    have heq : (Ioc 0 t ∩ Iic s) = Ioc 0 s :=
      ext fun r ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hs.2⟩, h.2⟩⟩
    have hset : ∫ r, F (s, r) ∂μ = ∫ r in Ioc 0 t, (Iic s).indicator (fun r ↦ G (s, r)) r :=
      integral_congr_ae (Eventually.of_forall fun r ↦ by simp [F, indicator])
    rw [hset, setIntegral_indicator measurableSet_Iic, heq]
  have hRHS : ∫ r, ∫ s, F (s, r) ∂μ ∂μ =
      lam⁻¹ * ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * (t - r))) * g r := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have heq : (Ioc 0 t ∩ Ici r) = Icc r t :=
      ext fun s ↦ ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hr.1.trans_le h.1, h.2⟩, h.1⟩⟩
    have hset : ∫ s, F (s, r) ∂μ = ∫ s in Ioc 0 t, (Ici r).indicator (fun s ↦ G (s, r)) s :=
      integral_congr_ae (Eventually.of_forall fun s ↦ by simp [F, indicator])
    rw [hset, setIntegral_indicator measurableSet_Ici, heq, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hr.2]
    simp_rw [G, intervalIntegral.integral_mul_const, integral_exp_neg_mul_sub_eq lam r t hlam]
    ring
  rw [hLHS, MeasureTheory.integral_integral_swap hF_int, hRHS]

/-- Pathwise stochastic Fubini identity for the integrated Ornstein–Uhlenbeck process: for $\lambda
\neq 0$, $\varepsilon \in \mathbb{R}$, $x, y \in \mathbb{R}$, and $t \ge 0$,
$Y^\varepsilon_t(x, y) - (y + x/\lambda) = -\lambda^{-1} e^{-\lambda t} x
+ \varepsilon S^{\mathrm{int}}_t$ almost surely (`foup_arxiv.tex`, lines 840–846). -/
theorem integratedOUCenteredY_ae_eq_stochasticFubini {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    integratedOUCenteredY hW lam ε x y t =ᵐ[P] fun ω ↦
      -(lam⁻¹ * Real.exp (-lam * t) * x) + ε * integratedOUStochasticConv hW lam t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let f₁ : ℝ → ℝ := fun r ↦ Real.exp (lam * r)
  let H₁ : ℝ≥0 → Ω → ℝ := fun r _ ↦ f₁ (r : ℝ)
  have hH₁ : TauCeti.BrownianIntegrable ℱ P H₁ :=
    brownianIntegrable_of_continuous_det hW (f1_contDiff lam).continuous
  have hI₁_cont := hW.ae_continuous_itoIntegral hc hH₁
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂P, hW.itoIntegral H₁ (max (q : ℝ) 0).toNNReal ω =
      f₁ (max (q : ℝ) 0) * B (max (q : ℝ) 0).toNNReal ω -
        ∫ r in (0 : ℝ)..(max (q : ℝ) 0), deriv f₁ r * B r.toNNReal ω := fun q ↦
    itoIntegral_deterministic_ibp hW hc (f1_contDiff lam) (le_max_right (q : ℝ) 0)
  have hq_all : ∀ᵐ ω ∂P, ∀ q : ℚ, hW.itoIntegral H₁ (max (q : ℝ) 0).toNNReal ω =
      f₁ (max (q : ℝ) 0) * B (max (q : ℝ) 0).toNNReal ω -
        ∫ r in (0 : ℝ)..(max (q : ℝ) 0), deriv f₁ r * B r.toNNReal ω :=
    ae_all_iff.mpr hq
  let f₂ : ℝ → ℝ := fun r ↦ 1 - Real.exp (-lam * (t - r))
  have hibp2 := itoIntegral_deterministic_ibp hW hc (f2_contDiff lam t) ht
  filter_upwards [hc, hI₁_cont, hq_all, hibp2] with ω hB_cont hI₁_ω hq_ω hibp2_ω
  have hg_cont : Continuous (fun r : ℝ ↦ B r.toNNReal ω) :=
    hB_cont.comp continuous_real_toNNReal
  have hL_cont : Continuous (fun s : ℝ ↦ hW.itoIntegral H₁ s.toNNReal ω) :=
    hI₁_ω.comp continuous_real_toNNReal
  have hR_cont : Continuous (fun s : ℝ ↦ f₁ (max s 0) * B s.toNNReal ω -
      ∫ r in (0 : ℝ)..(max s 0), deriv f₁ r * B r.toNNReal ω) := by
    have hmax : Continuous (fun s : ℝ ↦ max s 0) := continuous_id.max continuous_const
    have hint_cont : Continuous (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, deriv f₁ r * B r.toNNReal ω) := by
      rw [continuous_iff_continuousAt]
      intro u
      have hfd : Continuous (fun r : ℝ ↦ deriv f₁ r * B r.toNNReal ω) :=
        ((f1_contDiff lam).continuous_deriv_one).mul hg_cont
      exact (intervalIntegral.integral_hasDerivAt_right (hfd.intervalIntegrable 0 u)
        (hfd.stronglyMeasurableAtFilter _ _) hfd.continuousAt).continuousAt
    exact (((f1_contDiff lam).continuous.comp hmax).mul hg_cont).sub (hint_cont.comp hmax)
  have hmax_nn (s : ℝ) : (max s 0).toNNReal = s.toNNReal := by
    by_cases hs : 0 ≤ s
    · rw [max_eq_left hs]
    · rw [max_eq_right (le_of_not_ge hs), Real.toNNReal_zero,
        Real.toNNReal_of_nonpos (le_of_not_ge hs)]
  have heq_all : ∀ s : ℝ, hW.itoIntegral H₁ s.toNNReal ω =
      f₁ (max s 0) * B s.toNNReal ω -
        ∫ r in (0 : ℝ)..(max s 0), deriv f₁ r * B r.toNNReal ω := fun s ↦ by
    refine congrFun (Rat.denseRange_cast.equalizer hL_cont hR_cont (funext fun q ↦ ?_)) s
    simpa only [Function.comp_apply, hmax_nn] using hq_ω q
  have hI₁_eq (s : ℝ) (hs : 0 ≤ s) : hW.itoIntegral H₁ s.toNNReal ω =
      Real.exp (lam * s) * B s.toNNReal ω -
        lam * ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * B r.toNNReal ω := by
    have h := heq_all s
    rw [max_eq_left hs] at h
    rw [h]; dsimp only [f₁]
    simp_rw [f1_deriv lam, mul_assoc]
    rw [intervalIntegral.integral_const_mul]
  have hX_eq : EqOn (fun s ↦ integratedOUX hW lam ε x s ω)
      (fun s ↦ Real.exp (-lam * s) * x + ε * B s.toNNReal ω -
        (ε * lam) * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * B r.toNNReal ω)
      (Icc 0 t) := fun s hs ↦ by
    dsimp only; rw [integratedOUX_def]
    change Real.exp (-lam * s) * x + ε * (Real.exp (-lam * s) * hW.itoIntegral H₁ s.toNNReal ω) = _
    rw [hI₁_eq s hs.1]
    have h1 : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp (-lam * s) * ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * B r.toNNReal ω =
        ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * B r.toNNReal ω := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    calc Real.exp (-lam * s) * x + ε * (Real.exp (-lam * s) * (Real.exp (lam * s) * B s.toNNReal ω -
          lam * ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * B r.toNNReal ω))
        = Real.exp (-lam * s) * x + ε * ((Real.exp (-lam * s) * Real.exp (lam * s)) *
            B s.toNNReal ω - lam * (Real.exp (-lam * s) *
              ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * B r.toNNReal ω)) := by ring
      _ = Real.exp (-lam * s) * x + ε * B s.toNNReal ω -
            (ε * lam) * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * B r.toNNReal ω := by
          rw [h1, h3]; ring
  have hint_cong : ∫ s in (0 : ℝ)..t, integratedOUX hW lam ε x s ω =
      ∫ s in (0 : ℝ)..t, (Real.exp (-lam * s) * x + ε * B s.toNNReal ω -
        (ε * lam) * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * B r.toNNReal ω) :=
    intervalIntegral.integral_congr (fun s hs ↦ hX_eq (uIcc_of_le ht ▸ hs))
  have h1_int : IntervalIntegrable (fun s ↦ Real.exp (-lam * s) * x) volume 0 t :=
    (by fun_prop : Continuous fun s ↦ Real.exp (-lam * s) * x).intervalIntegrable 0 t
  have h2_int : IntervalIntegrable (fun s ↦ ε * B s.toNNReal ω) volume 0 t :=
    (continuous_const.mul hg_cont).intervalIntegrable 0 t
  have h3_cont : Continuous (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s,
      Real.exp (-lam * (s - r)) * B r.toNNReal ω) := by
    have hfactor (s : ℝ) : (∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * B r.toNNReal ω) =
        Real.exp (-lam * s) * ∫ r in (0 : ℝ)..s, Real.exp (lam * r) * B r.toNNReal ω := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    simp_rw [hfactor]
    refine (by fun_prop : Continuous fun s ↦ Real.exp (-lam * s)).mul ?_
    rw [continuous_iff_continuousAt]
    intro s
    have hfd : Continuous (fun r : ℝ ↦ Real.exp (lam * r) * B r.toNNReal ω) :=
      (by fun_prop : Continuous fun r ↦ Real.exp (lam * r)).mul hg_cont
    exact (intervalIntegral.integral_hasDerivAt_right (hfd.intervalIntegrable 0 s)
      (hfd.stronglyMeasurableAtFilter _ _) hfd.continuousAt).continuousAt
  have h3_int : IntervalIntegrable
      (fun s ↦ (ε * lam) * ∫ r in (0 : ℝ)..s, Real.exp (-lam * (s - r)) * B r.toNNReal ω)
      volume 0 t :=
    (continuous_const.mul h3_cont).intervalIntegrable 0 t
  have hsplit_int : ∫ s in (0 : ℝ)..t, integratedOUX hW lam ε x s ω =
      (∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * x) +
        (∫ s in (0 : ℝ)..t, ε * B s.toNNReal ω) -
        (ε * lam) * ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
          Real.exp (-lam * (s - r)) * B r.toNNReal ω := by
    rw [hint_cong, intervalIntegral.integral_sub (h1_int.add h2_int) h3_int,
      intervalIntegral.integral_add h1_int h2_int]
    simp_rw [intervalIntegral.integral_const_mul]
  have hterm1 : ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) * x =
      x / lam - lam⁻¹ * Real.exp (-lam * t) * x := by
    rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_eq lam 0 t hlam, mul_zero,
      Real.exp_zero]
    field_simp [hlam]
  have hswap := double_integral_kernel_swap lam hg_cont ht hlam
  have hS_eq : integratedOUStochasticConv hW lam t ω =
      ∫ r in (0 : ℝ)..t, Real.exp (-lam * (t - r)) * B r.toNNReal ω := by
    rw [integratedOUStochasticConv_def]
    change lam⁻¹ * hW.itoIntegral (fun r _ ↦ f₂ (r : ℝ)) t.toNNReal ω = _
    rw [hibp2_ω]
    change lam⁻¹ * (f₂ t * B t.toNNReal ω - ∫ r in (0 : ℝ)..t, deriv f₂ r * B r.toNNReal ω) = _
    have hf₂t : f₂ t = 0 := by simp [f₂]
    rw [hf₂t, zero_mul, zero_sub]
    dsimp only [f₂]
    simp_rw [f2_deriv lam t, mul_assoc, intervalIntegral.integral_const_mul]
    field_simp [hlam]
  have hterm3 : (ε * lam) * ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s,
      Real.exp (-lam * (s - r)) * B r.toNNReal ω =
      (∫ s in (0 : ℝ)..t, ε * B s.toNNReal ω) - ε * integratedOUStochasticConv hW lam t ω := by
    rw [hswap, show (ε * lam) * (lam⁻¹ * ∫ r in (0 : ℝ)..t,
        (1 - Real.exp (-lam * (t - r))) * B r.toNNReal ω) =
        ε * ∫ r in (0 : ℝ)..t, (B r.toNNReal ω - Real.exp (-lam * (t - r)) * B r.toNNReal ω) by
      rw [← mul_assoc, mul_assoc ε lam lam⁻¹, mul_inv_cancel₀ hlam, mul_one]
      congr 1; refine intervalIntegral.integral_congr fun r _ ↦ by ring]
    have hfg2 : Continuous (fun r : ℝ ↦ Real.exp (-lam * (t - r)) * B r.toNNReal ω) :=
      (by fun_prop : Continuous fun r ↦ Real.exp (-lam * (t - r))).mul hg_cont
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 t)
      (hfg2.intervalIntegrable 0 t), mul_sub, intervalIntegral.integral_const_mul, hS_eq]
  rw [integratedOUCenteredY_def, integratedOUY_def, hsplit_int, hterm1, hterm3]
  ring

/-- Pathwise stochastic Fubini identity for $Y^\varepsilon_t(x, y)$:
$Y^\varepsilon_t(x, y) = y + \lambda^{-1}(1 - e^{-\lambda t})x + \varepsilon S^{\mathrm{int}}_t$
almost surely (`foup_arxiv.tex`, lines 840–846). -/
theorem integratedOUY_ae_eq_stochasticFubini {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    integratedOUY hW lam ε x y t =ᵐ[P] fun ω ↦
      y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x + ε * integratedOUStochasticConv hW lam t ω := by
  filter_upwards [integratedOUCenteredY_ae_eq_stochasticFubini hW hc hlam ε x y ht] with ω hω
  rw [integratedOUCenteredY_def] at hω
  have hmean : (y + x / lam) - lam⁻¹ * Real.exp (-lam * t) * x =
      y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x := by
    field_simp [hlam]; ring
  linarith

end IntegratedOU

/-! ### 3. Exact Gaussian Laws and Limiting Scale $\sigma_t = \sqrt{t}$ Mixing -/

section IntegratedOULaws

private lemma integral_one_sub_exp_sq (lam t : ℝ) (hlam : lam ≠ 0) :
    ∫ r in (0 : ℝ)..t, (1 - Real.exp (-lam * (t - r))) ^ 2 =
      t - (2 / lam) * (1 - Real.exp (-lam * t)) +
        (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t)) := by
  have hd : ∀ r ∈ uIcc 0 t,
      HasDerivAt (fun u : ℝ ↦
          u - (2 / lam) * Real.exp (-lam * (t - u)) +
            (1 / (2 * lam)) * Real.exp (-2 * lam * (t - u)))
        ((1 - Real.exp (-lam * (t - r))) ^ 2) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ -lam * (t - u)) lam r := by
      simpa using ((hasDerivAt_id r).const_sub t).const_mul (-lam)
    have h2 : HasDerivAt (fun u : ℝ ↦ -2 * lam * (t - u)) (2 * lam) r := by
      simpa using ((hasDerivAt_id r).const_sub t).const_mul (-2 * lam)
    refine (((hasDerivAt_id r).sub (h1.exp.const_mul (2 / lam))).add
      (h2.exp.const_mul (1 / (2 * lam)))).congr_deriv ?_
    have hexp2 : Real.exp (-2 * lam * (t - r)) = Real.exp (-lam * (t - r)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp2]
    field_simp [hlam]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun r ↦ (1 - Real.exp (-lam * (t - r))) ^ 2).intervalIntegrable
      0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  ring

private lemma aemeasurable_integratedOUStochasticConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) (lam t : ℝ) :
    AEMeasurable (integratedOUStochasticConv hW lam t) P := by
  have hh : Continuous (fun r : ℝ ↦ 1 - Real.exp (-lam * (t - r))) := by fun_prop
  have hH := brownianIntegrable_of_continuous_det hW hh
  exact ((hW.memLp_itoIntegral hc hH t.toNNReal).aestronglyMeasurable.aemeasurable).const_mul lam⁻¹

private lemma aemeasurable_integratedOUCenteredY {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    AEMeasurable (integratedOUCenteredY hW lam ε x y t) P := by
  have hS := aemeasurable_integratedOUStochasticConv hW hc lam t
  have hrhs : AEMeasurable (fun ω ↦
      -(lam⁻¹ * Real.exp (-lam * t) * x) + ε * integratedOUStochasticConv hW lam t ω) P :=
    aemeasurable_const.add (hS.const_mul ε)
  exact hrhs.congr (integratedOUCenteredY_ae_eq_stochasticFubini hW hc hlam ε x y ht).symm

/-- Exact Gaussian law of the integrated OU stochastic convolution $S^{\mathrm{int}}_t$ for
$t \ge 0$ (`foup_arxiv.tex`, lines 844–853). -/
theorem map_integratedOUStochasticConv_eq_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P.map (integratedOUStochasticConv hW lam t) =
      gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2 *
        (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
          (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))))) := by
  let h : ℝ → ℝ := fun r ↦ 1 - Real.exp (-lam * (t - r))
  have hh : Continuous h := by fun_prop
  have hH := brownianIntegrable_of_continuous_det hW hh
  have hm : AEMeasurable (hW.itoIntegral (fun r _ ↦ h (r : ℝ)) t.toNNReal) P :=
    (hW.memLp_itoIntegral hc hH t.toNNReal).aestronglyMeasurable.aemeasurable
  have hcomp : integratedOUStochasticConv hW lam t =
      (fun y : ℝ ↦ lam⁻¹ * y) ∘ hW.itoIntegral (fun r _ ↦ h (r : ℝ)) t.toNNReal := by
    ext ω; rw [integratedOUStochasticConv_def]; rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hm,
    hasLaw_itoIntegral_deterministic hW hc hh ht, gaussianReal_map_const_mul, mul_zero]
  congr 1; apply NNReal.eq
  have hint_nn : 0 ≤ ∫ r in (0 : ℝ)..t, (h r) ^ 2 :=
    intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hint_nn,
    integral_one_sub_exp_sq lam t hlam]
  have hint_eq : ∫ r in (0 : ℝ)..t, (h r) ^ 2 =
      t - (2 / lam) * (1 - Real.exp (-lam * t)) +
        (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t)) :=
    integral_one_sub_exp_sq lam t hlam
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg lam⁻¹) (hint_eq ▸ hint_nn))]

/-- Exact Gaussian marginal law of the integrated Ornstein–Uhlenbeck process $Y^\varepsilon_t(x, y)$
for $t \ge 0$ (`foup_arxiv.tex`, lines 849–853). -/
theorem map_integratedOUY_eq_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.map (integratedOUY hW lam ε x y t) =
      gaussianReal (y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x)
        (Real.toNNReal (ε ^ 2 / lam ^ 2 *
          (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
            (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))))) := by
  have hm := aemeasurable_integratedOUStochasticConv hW hc lam t
  have hae := integratedOUY_ae_eq_stochasticFubini hW hc hlam ε x y ht
  let μ₀ : ℝ := y + lam⁻¹ * (1 - Real.exp (-lam * t)) * x
  rw [Measure.map_congr hae]
  have hcomp : (fun ω ↦ μ₀ + ε * integratedOUStochasticConv hW lam t ω) =
      (fun z : ℝ ↦ μ₀ + ε * z) ∘ integratedOUStochasticConv hW lam t := rfl
  have haff : Measurable (fun z : ℝ ↦ μ₀ + ε * z) := by fun_prop
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable haff.aemeasurable hm,
    map_integratedOUStochasticConv_eq_gaussianReal hW hc hlam ht,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
  congr 1; apply NNReal.eq
  have hint_nn : 0 ≤ lam⁻¹ ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
      (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))) := by
    rw [← integral_one_sub_exp_sq lam t hlam]
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _)
  have heq : ε ^ 2 / lam ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
      (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))) =
      ε ^ 2 * (lam⁻¹ ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
        (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t)))) := by ring
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hint_nn, heq,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hint_nn)]

/-- Exact Gaussian marginal law of the diffusively rescaled process
$Z^\varepsilon_t = (Y^\varepsilon_t - (y + x/\lambda)) / \sqrt{t}$ for $t > 0$
(`foup_arxiv.tex`, lines 859–863). -/
theorem map_integratedOUZ_eq_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    (ε x y : ℝ) {t : ℝ} (ht : 0 < t) :
    P.map (integratedOUZ hW lam ε x y t) =
      gaussianReal (-(x * Real.exp (-lam * t) / (lam * Real.sqrt t)))
        (Real.toNNReal (ε ^ 2 / lam ^ 2 *
          (1 - (2 / (lam * t)) * (1 - Real.exp (-lam * t)) +
            (1 / (2 * lam * t)) * (1 - Real.exp (-2 * lam * t))))) := by
  have hm := aemeasurable_integratedOUStochasticConv hW hc lam t
  have hae : integratedOUZ hW lam ε x y t =ᵐ[P] fun ω ↦
      -(x * Real.exp (-lam * t) / (lam * Real.sqrt t)) +
        (ε / Real.sqrt t) * integratedOUStochasticConv hW lam t ω := by
    filter_upwards [integratedOUCenteredY_ae_eq_stochasticFubini hW hc hlam ε x y ht.le] with ω hω
    rw [integratedOUZ_def, hω]
    ring
  rw [Measure.map_congr hae]
  have hcomp : (fun ω ↦ -(x * Real.exp (-lam * t) / (lam * Real.sqrt t)) +
        (ε / Real.sqrt t) * integratedOUStochasticConv hW lam t ω) =
      (fun z : ℝ ↦ -(x * Real.exp (-lam * t) / (lam * Real.sqrt t)) + (ε / Real.sqrt t) * z) ∘
        integratedOUStochasticConv hW lam t := rfl
  have haff : Measurable (fun z : ℝ ↦
      -(x * Real.exp (-lam * t) / (lam * Real.sqrt t)) + (ε / Real.sqrt t) * z) := by fun_prop
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable haff.aemeasurable hm,
    map_integratedOUStochasticConv_eq_gaussianReal hW hc hlam ht.le,
    TauCeti.Probability.gaussianReal_map_const_add_const_mul, mul_zero, add_zero]
  congr 1; apply NNReal.eq
  have hint_nn : 0 ≤ lam⁻¹ ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
      (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))) := by
    rw [← integral_one_sub_exp_sq lam t hlam]
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _)
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hvar_eq : (ε / Real.sqrt t) ^ 2 * (lam⁻¹ ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
      (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t)))) =
      ε ^ 2 / lam ^ 2 * (1 - (2 / (lam * t)) * (1 - Real.exp (-lam * t)) +
        (1 / (2 * lam * t)) * (1 - Real.exp (-2 * lam * t))) := by
    rw [div_pow, hsq]
    field_simp [hlam, ht.ne']
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hint_nn, ← hvar_eq,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hint_nn)]

private lemma tendsto_integratedOU_scaled_var_factor {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦
      1 - (2 / (lam * t)) * (1 - Real.exp (-lam * t)) +
        (1 / (2 * lam * t)) * (1 - Real.exp (-2 * lam * t))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-lam * t)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
    simpa using tendsto_const_nhds.sub hexp
  have h2 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * lam * t)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * lam * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using tendsto_const_nhds.sub hexp
  have hdiv1 : Tendsto (fun t : ℝ ↦ 2 / (lam * t)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hlam)).const_mul 2
  have hdiv2 : Tendsto (fun t : ℝ ↦ 1 / (2 * lam * t)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def, id_eq] using
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * lam))
  simpa using (tendsto_const_nhds.sub (hdiv1.mul h1)).add (hdiv2.mul h2)

private lemma map_integratedOUStochasticConv_div_sqrt_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    P.map (fun ω ↦ (Real.sqrt t)⁻¹ * integratedOUStochasticConv hW lam t ω) =
      gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2 *
        (1 - (2 / (lam * t)) * (1 - Real.exp (-lam * t)) +
          (1 / (2 * lam * t)) * (1 - Real.exp (-2 * lam * t))))) := by
  have hm := aemeasurable_integratedOUStochasticConv hW hc lam t
  have hcomp : (fun ω ↦ (Real.sqrt t)⁻¹ * integratedOUStochasticConv hW lam t ω) =
      (fun z : ℝ ↦ (Real.sqrt t)⁻¹ * z) ∘ integratedOUStochasticConv hW lam t := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hm,
    map_integratedOUStochasticConv_eq_gaussianReal hW hc hlam ht.le,
    gaussianReal_map_const_mul, mul_zero]
  congr 1; apply NNReal.eq
  have hint_nn : 0 ≤ lam⁻¹ ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
      (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t))) := by
    rw [← integral_one_sub_exp_sq lam t hlam]
    exact mul_nonneg (sq_nonneg _) (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ sq_nonneg _)
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hvar_eq : ((Real.sqrt t)⁻¹) ^ 2 * (lam⁻¹ ^ 2 * (t - (2 / lam) * (1 - Real.exp (-lam * t)) +
      (1 / (2 * lam)) * (1 - Real.exp (-2 * lam * t)))) =
      lam⁻¹ ^ 2 * (1 - (2 / (lam * t)) * (1 - Real.exp (-lam * t)) +
        (1 / (2 * lam * t)) * (1 - Real.exp (-2 * lam * t))) := by
    rw [inv_pow, hsq]
    field_simp [hlam, ht.ne']
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ hint_nn, ← hvar_eq,
    Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hint_nn)]

/-- Total variation convergence $(\sqrt{t})^{-1} S^{\mathrm{int}}_t \to \mathcal{N}(0,
\lambda^{-2})$ as $t \to +\infty$ for $\lambda > 0$ (`foup_arxiv.tex`, lines 865–869). -/
theorem tendsto_probTvDist_integratedOUStochasticConv_div_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ probTvDist
        (P.map fun ω ↦ (Real.sqrt t)⁻¹ * integratedOUStochasticConv hW lam t ω)
        (gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2)))) atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp
    ((tendsto_integratedOU_scaled_var_factor hlam).const_mul (lam⁻¹ ^ 2))
  simp only [mul_one] at hv
  have hv₀ : Real.toNNReal (lam⁻¹ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  refine (tendsto_probTvDist_gaussianReal (tendsto_const_nhds (x := (0 : ℝ))) hv hv₀).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_integratedOUStochasticConv_div_sqrt_eq hW hc hlam.ne' ht]

/-- Wasserstein-$p$ convergence $(\sqrt{t})^{-1} S^{\mathrm{int}}_t \to \mathcal{N}(0,
\lambda^{-2})$ as $t \to +\infty$ for $p \ge 1$ and $\lambda > 0$
(`foup_arxiv.tex`, lines 865–869). -/
theorem tendsto_wassersteinDist_integratedOUStochasticConv_div_sqrt
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    Tendsto (fun t ↦ wassersteinDist p
        (P.map fun ω ↦ (Real.sqrt t)⁻¹ * integratedOUStochasticConv hW lam t ω)
        (gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2)))) atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp
    ((tendsto_integratedOU_scaled_var_factor hlam).const_mul (lam⁻¹ ^ 2))
  simp only [mul_one] at hv
  refine (tendsto_wassersteinDist_gaussianReal hp
    (tendsto_const_nhds (x := (0 : ℝ))) hv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_integratedOUStochasticConv_div_sqrt_eq hW hc hlam.ne' ht]

private lemma tendsto_integratedOUZ_mean {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ -(x * Real.exp (-lam * t) / (lam * Real.sqrt t))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))
  have hsqrt_inv : Tendsto (fun t : ℝ ↦ (lam * Real.sqrt t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.const_mul_atTop hlam)
  simpa [div_eq_mul_inv] using ((hexp.const_mul x).mul hsqrt_inv).neg

/-- Fixed-$\varepsilon$ total variation convergence $Z^\varepsilon_t \to \mathcal{N}(0,
\varepsilon^2 / \lambda^2)$ as $t \to +\infty$ for $\lambda > 0$ and $\varepsilon \ne 0$
(`foup_arxiv.tex`, lines 865–869). -/
theorem tendsto_probTvDist_integratedOUZ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam ε : ℝ} (hlam : 0 < lam) (hε : ε ≠ 0)
    (x y : ℝ) :
    Tendsto (fun t ↦ probTvDist (P.map (integratedOUZ hW lam ε x y t))
        (gaussianReal 0 (Real.toNNReal (ε ^ 2 / lam ^ 2)))) atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp
    ((tendsto_integratedOU_scaled_var_factor hlam).const_mul (ε ^ 2 / lam ^ 2))
  simp only [mul_one] at hv
  have hv₀ : Real.toNNReal (ε ^ 2 / lam ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  refine (tendsto_probTvDist_gaussianReal (tendsto_integratedOUZ_mean hlam x) hv hv₀).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_integratedOUZ_eq_gaussianReal hW hc hlam.ne' ε x y ht]

/-- Fixed-$\varepsilon$ Wasserstein-$p$ convergence $Z^\varepsilon_t \to \mathcal{N}(0,
\varepsilon^2 / \lambda^2)$ as $t \to +\infty$ for $p \ge 1$ and $\lambda > 0$
(`foup_arxiv.tex`, lines 865–869). -/
theorem tendsto_wassersteinDist_integratedOUZ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    (ε x y : ℝ) :
    Tendsto (fun t ↦ wassersteinDist p (P.map (integratedOUZ hW lam ε x y t))
        (gaussianReal 0 (Real.toNNReal (ε ^ 2 / lam ^ 2)))) atTop (𝓝 0) := by
  have hv := (continuous_real_toNNReal.tendsto _).comp
    ((tendsto_integratedOU_scaled_var_factor hlam).const_mul (ε ^ 2 / lam ^ 2))
  simp only [mul_one] at hv
  refine (tendsto_wassersteinDist_gaussianReal hp (tendsto_integratedOUZ_mean hlam x) hv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp only [Function.comp_apply]
  rw [map_integratedOUZ_eq_gaussianReal hW hc hlam.ne' ε x y ht]

end IntegratedOULaws

/-! ### 4. Linear-Process Lift and Profile Cut-Off at Scale $\sigma_t = \sqrt{t}$ -/

section IntegratedOUCutoff

/-- Lift of the integrated OU stochastic convolution $S^{\mathrm{int}}_t$ to
`EuclideanSpace ℝ (Fin 1)`. -/
def integratedOUStochasticConvVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![integratedOUStochasticConv hW lam t ω]

theorem integratedOUStochasticConvVec_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam t : ℝ) (ω : Ω) :
    integratedOUStochasticConvVec hW lam t ω =
      WithLp.toLp 2 ![integratedOUStochasticConv hW lam t ω] := by rfl

/-- Lift of the centered integrated OU process $Y^\varepsilon_t(x, y) - (y + x/\lambda)$ to
`EuclideanSpace ℝ (Fin 1)`. -/
def integratedOUCenteredYVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam x y ε t : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![integratedOUCenteredY hW lam ε x y t ω]

theorem integratedOUCenteredYVec_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (lam x y ε t : ℝ) (ω : Ω) :
    integratedOUCenteredYVec hW lam x y ε t ω =
      WithLp.toLp 2 ![integratedOUCenteredY hW lam ε x y t ω] := by rfl

/-- The lifted centered integrated OU process $Y^\varepsilon_t(x, y) - (y + x/\lambda)$ satisfies
`HasLinearProcessLaw` on `EuclideanSpace ℝ (Fin 1)` with drift matrix $\Lambda = \lambda I_1$,
initial state $-(x/\lambda)$, and noise $S^{\mathrm{int}}_t$ (`foup_arxiv.tex`, line 869). -/
theorem hasLinearProcessLaw_integratedOUCenteredYVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0) (x y : ℝ) :
    HasLinearProcessLaw (lam • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (WithLp.toLp 2 ![-(x / lam)])
      P (integratedOUCenteredYVec hW lam x y) P (integratedOUStochasticConvVec hW lam) := by
  rw [hasLinearProcessLaw_iff]
  intro ε _ t ht
  refine Measure.map_congr ?_
  filter_upwards [integratedOUCenteredY_ae_eq_stochasticFubini hW hc hlam ε x y ht] with ω hω
  ext i; fin_cases i
  simp only [integratedOUCenteredYVec_def, integratedOUStochasticConvVec_def,
    linearDriftFlow_smul_one_fin_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_fin_one]
  rw [hω]
  ring

private lemma aemeasurable_integratedOUStochasticConvVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) (lam t : ℝ) :
    AEMeasurable (integratedOUStochasticConvVec hW lam t) P :=
  (euclideanOneEquiv.continuous.measurable.comp_aemeasurable
    (aemeasurable_integratedOUStochasticConv hW hc lam t)).congr <|
    Eventually.of_forall fun ω ↦ by
      rw [integratedOUStochasticConvVec_def, Function.comp_apply, euclideanOneEquiv_apply]

private lemma aemeasurable_integratedOUCenteredYVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : lam ≠ 0)
    (x y ε t : ℝ) (ht : 0 ≤ t) :
    AEMeasurable (integratedOUCenteredYVec hW lam x y ε t) P :=
  (euclideanOneEquiv.continuous.measurable.comp_aemeasurable
    (aemeasurable_integratedOUCenteredY hW hc hlam ε x y ht)).congr <|
    Eventually.of_forall fun ω ↦ by
      rw [integratedOUCenteredYVec_def, Function.comp_apply, euclideanOneEquiv_apply]

private lemma aemeasurable_toLp_singleton (PZ : Measure ℝ) :
    AEMeasurable (fun y : ℝ ↦ WithLp.toLp 2 ![y]) PZ :=
  (euclideanOneEquiv.continuous.measurable.aemeasurable).congr
    (Eventually.of_forall euclideanOneEquiv_apply)

private lemma memLp_integratedOUStochasticConvVec {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hlam : lam ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (integratedOUStochasticConvVec hW lam t) (ENNReal.ofReal p) P := by
  rw [show integratedOUStochasticConvVec hW lam t =
      fun ω ↦ WithLp.toLp 2 ![integratedOUStochasticConv hW lam t ω] from
    funext fun ω ↦ integratedOUStochasticConvVec_def hW lam t ω]
  exact memLp_toLp_of_map_eq_gaussianReal (aemeasurable_integratedOUStochasticConv hW hc lam t)
    (map_integratedOUStochasticConv_eq_gaussianReal hW hc hlam ht)

private lemma tendsto_rvTvDist_integratedOUStochasticConvVec
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun t ↦ rvTvDist P (fun ω ↦ (Real.sqrt t)⁻¹ •
        integratedOUStochasticConvVec hW lam t ω)
      (gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2)))
      (fun y : ℝ ↦ WithLp.toLp 2 ![y])) atTop (𝓝 0) := by
  refine (tendsto_probTvDist_integratedOUStochasticConv_div_sqrt hW hc hlam).congr fun t ↦ ?_
  have hsm : (fun ω ↦ (Real.sqrt t)⁻¹ • integratedOUStochasticConvVec hW lam t ω) =
      fun ω ↦ WithLp.toLp 2 ![(Real.sqrt t)⁻¹ * integratedOUStochasticConv hW lam t ω] := by
    ext ω i; fin_cases i; simp [integratedOUStochasticConvVec_def]
  rw [hsm]
  have heq := rvTvDist_euclideanOne_eq P
    ((aemeasurable_integratedOUStochasticConv hW hc lam t).const_mul (Real.sqrt t)⁻¹)
    (gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2))) aemeasurable_id
  simp only [id_eq, Measure.map_id] at heq
  exact heq.symm

private lemma tendsto_rvWassersteinDist_integratedOUStochasticConvVec
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam) :
    Tendsto (fun t ↦ rvWassersteinDist p P (fun ω ↦ (Real.sqrt t)⁻¹ •
        integratedOUStochasticConvVec hW lam t ω)
      (gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2)))
      (fun y : ℝ ↦ WithLp.toLp 2 ![y])) atTop (𝓝 0) := by
  refine (tendsto_wassersteinDist_integratedOUStochasticConv_div_sqrt hW hc hp hlam).congr
    fun t ↦ ?_
  have hsm : (fun ω ↦ (Real.sqrt t)⁻¹ • integratedOUStochasticConvVec hW lam t ω) =
      fun ω ↦ WithLp.toLp 2 ![(Real.sqrt t)⁻¹ * integratedOUStochasticConv hW lam t ω] := by
    ext ω i; fin_cases i; simp [integratedOUStochasticConvVec_def]
  rw [hsm]
  have heq := rvWassersteinDist_euclideanOne_eq p P
    ((aemeasurable_integratedOUStochasticConv hW hc lam t).const_mul (Real.sqrt t)⁻¹)
    (gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2))) aemeasurable_id
  simp only [id_eq, Measure.map_id] at heq
  exact heq.symm

/-- Instantiation of Theorem 3.2 (`window_cutoff_tv`) for the centered integrated OU process lifted
to `EuclideanSpace ℝ (Fin 1)` with non-constant scale $\sigma_t = \sqrt{t}$
(`foup_arxiv.tex`, line 869). -/
theorem integratedOU_window_cutoff_tv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
    let PZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2))
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
          (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
          (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
          (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
          (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvTvDist PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateTvDiscrepancy P
      (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
      (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot (𝓝 1) ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateTvDiscrepancy P
      (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
      (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Λ xVec PZ Z
  have hΛ : (-Λ).IsHurwitzStable := isHurwitzStable_neg_smul_one_fin_one hlam
  have hxVec : xVec ≠ 0 := toLp_singleton_ne_zero (neg_ne_zero.mpr (div_ne_zero hx hlam.ne'))
  have hv₀ : Real.toNNReal (lam⁻¹ ^ 2) ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  exact window_cutoff_tv hΛ hxVec
    (fun _ _ _ ht ↦ aemeasurable_integratedOUCenteredYVec hW hc hlam.ne' x y _ _ ht)
    (fun t _ ↦ aemeasurable_integratedOUStochasticConvVec hW hc lam t)
    (aemeasurable_toLp_singleton PZ) (map_gaussianReal_euclideanOne_ac hv₀)
    isAsymptoticCutoffScale_sqrt (hasLinearProcessLaw_integratedOUCenteredYVec hW hc hlam.ne' x y)
    (tendsto_rvTvDist_integratedOUStochasticConvVec hW hc hlam) hw_pos hw

/-- Abstract `HasProfileCutoff` instantiation (Theorem 3.4 with asymptotic diameter `1`) for the
centered integrated OU process lifted to `EuclideanSpace ℝ (Fin 1)` with scale $\sigma_t = \sqrt{t}$
at cut-off time $t^{\mathsf{cut}}_\varepsilon = \lambda^{-1}(\ln(1/\varepsilon)
- \ln \sqrt{\lambda^{-1}\ln(1/\varepsilon)})$. -/
theorem hasProfileCutoff_integratedOU_tv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let v₀ : ℝ≥0 := Real.toNNReal (lam⁻¹ ^ 2)
    HasProfileCutoff
      (multivariateTvDiscrepancy P (integratedOUCenteredYVec hW lam x y)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt)
      (cutoffTime lam 1 Real.sqrt) wF
      (fun r ↦ probTvDist (gaussianReal (Real.exp (-lam * r * w) * (-(x / lam))) v₀)
        (gaussianReal 0 v₀))
      1 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro v₀
  let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
  let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
  have hΛ : (-Λ).IsHurwitzStable := isHurwitzStable_neg_smul_one_fin_one hlam
  have hxVec : xVec ≠ 0 := toLp_singleton_ne_zero (neg_ne_zero.mpr (div_ne_zero hx hlam.ne'))
  have hv₀ : v₀ ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hxVec
  rw [show Λ 0 0 = lam by simp [Λ]] at hrate
  have hmain := hasProfileCutoff_multivariate_tv hΛ hxVec
    (fun _ _ _ ht ↦ aemeasurable_integratedOUCenteredYVec hW hc hlam.ne' x y _ _ ht)
    (fun t _ ↦ aemeasurable_integratedOUStochasticConvVec hW hc lam t)
    (aemeasurable_toLp_singleton (gaussianReal 0 v₀)) (map_gaussianReal_euclideanOne_ac hv₀)
    isAsymptoticCutoffScale_sqrt (hasLinearProcessLaw_integratedOUCenteredYVec hW hc hlam.ne' x y)
    (tendsto_rvTvDist_integratedOUStochasticConvVec hW hc hlam) hw_pos hw
    (homega ▸ mem_singleton xVec) (fun ρ _ v₁ hv₁ v₂ hv₂ ↦ by
      rw [homega, mem_singleton_iff] at hv₁ hv₂; subst hv₁; subst hv₂; rfl)
  have htcut : multivariateCutoffTime Λ xVec Real.sqrt = cutoffTime lam 1 Real.sqrt :=
    funext fun ε ↦ by rw [multivariateCutoffTime_def, hrate, hsize]
  have hcurve : (fun r ↦ rvTvDist (gaussianReal 0 v₀) (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 -
        (hartmanSize Λ xVec : ℤ)) * Real.exp (-hartmanRate Λ xVec * r * w)) • xVec +
        WithLp.toLp 2 ![ω]) (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y])) =
      fun r ↦ probTvDist (gaussianReal (Real.exp (-lam * r * w) * (-(x / lam))) v₀)
        (gaussianReal 0 v₀) :=
    funext fun r ↦ by
      rw [hrate, hsize]
      simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
      exact rvTvDist_euclideanOne_shift_gaussianReal (Real.exp (-lam * r * w)) (-(x / lam)) v₀
  rwa [htcut, hcurve] at hmain

/-- Instantiation of Theorem 3.4 (`profile_cutoff_tv_iff`) for the centered integrated OU process
lifted to `EuclideanSpace ℝ (Fin 1)` with scale $\sigma_t = \sqrt{t}$
(`foup_arxiv.tex`, line 869). -/
theorem integratedOU_profile_cutoff_tv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {lam : ℝ} (hlam : 0 < lam)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let v₀ : ℝ≥0 := Real.toNNReal (lam⁻¹ ^ 2)
    Tendsto (fun ε ↦ multivariateTvDiscrepancy P (integratedOUCenteredYVec hW lam x y)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt ε
        (cutoffTime lam 1 Real.sqrt ε + r * wF ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (probTvDist (gaussianReal (Real.exp (-lam * r * w) * (-(x / lam))) v₀)
        (gaussianReal 0 v₀))) :=
  let h := hasProfileCutoff_integratedOU_tv hW hc hlam hx y hw_pos hw
  (hasProfileCutoff_iff.mp h).2.2.2.2.2.2.1 r

/-- Instantiation of Theorem 3.5 (`window_cutoff_wasserstein`) for the centered integrated OU
process lifted to `EuclideanSpace ℝ (Fin 1)` with non-constant scale $\sigma_t = \sqrt{t}$ for all
$p \ge 1$ (`foup_arxiv.tex`, line 869). -/
theorem integratedOU_window_cutoff_wasserstein {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
    let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
    let PZ : Measure ℝ := gaussianReal 0 (Real.toNNReal (lam⁻¹ ^ 2))
    let Z : ℝ → EuclideanSpace ℝ (Fin 1) := fun y ↦ WithLp.toLp 2 ![y]
    (∀ r : ℝ,
      (∃ vCheck ∈ hartmanOmegaSet Λ xVec,
        Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
          (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
          (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vCheck + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vCheck‖) ∧
      (∃ vHat ∈ hartmanOmegaSet Λ xVec,
        Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
          (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
          (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ)) =
          rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
              Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z ∧
        rvWassersteinDist p PZ (fun ω ↦ ((hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w)) • vHat + Z ω) PZ Z =
          (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
            Real.exp (-hartmanRate Λ xVec * r * w) * ‖vHat‖)) ∧
    Tendsto (fun r : ℝ ↦ Filter.liminf (fun ε ↦ multivariateWpDiscrepancy p P
      (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
      (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atBot atTop ∧
    Tendsto (fun r : ℝ ↦ Filter.limsup (fun ε ↦ multivariateWpDiscrepancy p P
      (integratedOUCenteredYVec hW lam x y) PZ Z Real.sqrt ε
      (multivariateCutoffTime Λ xVec Real.sqrt ε + r * wF ε)) (𝓝[>] (0 : ℝ))) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro Λ xVec PZ Z
  have hΛ : (-Λ).IsHurwitzStable := isHurwitzStable_neg_smul_one_fin_one hlam
  have hxVec : xVec ≠ 0 := toLp_singleton_ne_zero (neg_ne_zero.mpr (div_ne_zero hx hlam.ne'))
  exact window_cutoff_wasserstein hp hΛ hxVec
    (fun _ _ _ ht ↦ aemeasurable_integratedOUCenteredYVec hW hc hlam.ne' x y _ _ ht)
    (fun _ ht ↦ memLp_integratedOUStochasticConvVec hW hc hlam.ne' ht)
    (memLp_toLp_of_map_eq_gaussianReal (aemeasurable_id (μ := PZ)) Measure.map_id)
    isAsymptoticCutoffScale_sqrt (hasLinearProcessLaw_integratedOUCenteredYVec hW hc hlam.ne' x y)
    (tendsto_rvWassersteinDist_integratedOUStochasticConvVec hW hc hp hlam) hw_pos hw

/-- Abstract `HasProfileCutoff` instantiation (Theorem 3.6 with asymptotic diameter `⊤`) in
Wasserstein-$p$ distance ($p \ge 1$) for the centered integrated OU process lifted to
`EuclideanSpace ℝ (Fin 1)` with scale $\sigma_t = \sqrt{t}$. -/
theorem hasProfileCutoff_integratedOU_wasserstein {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) :
    let v₀ : ℝ≥0 := Real.toNNReal (lam⁻¹ ^ 2)
    HasProfileCutoff
      (multivariateWpDiscrepancy p P (integratedOUCenteredYVec hW lam x y)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt)
      (cutoffTime lam 1 Real.sqrt) wF
      (fun r ↦ Real.exp (-lam * r * w) * (|x| / lam)) ⊤ := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro v₀
  let Λ : Matrix (Fin 1) (Fin 1) ℝ := lam • 1
  let xVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(x / lam)]
  have hΛ : (-Λ).IsHurwitzStable := isHurwitzStable_neg_smul_one_fin_one hlam
  have hxVec : xVec ≠ 0 := toLp_singleton_ne_zero (neg_ne_zero.mpr (div_ne_zero hx hlam.ne'))
  obtain ⟨hrate, hsize, homega⟩ := hartmanParameters_dim_one hΛ hxVec
  rw [show Λ 0 0 = lam by simp [Λ]] at hrate
  have hmain := hasProfileCutoff_multivariate_wasserstein hp hΛ hxVec
    (fun _ _ _ ht ↦ aemeasurable_integratedOUCenteredYVec hW hc hlam.ne' x y _ _ ht)
    (fun _ ht ↦ memLp_integratedOUStochasticConvVec hW hc hlam.ne' ht)
    (memLp_toLp_of_map_eq_gaussianReal (aemeasurable_id (μ := gaussianReal 0 v₀)) Measure.map_id)
    isAsymptoticCutoffScale_sqrt (hasLinearProcessLaw_integratedOUCenteredYVec hW hc hlam.ne' x y)
    (tendsto_rvWassersteinDist_integratedOUStochasticConvVec hW hc hp hlam) hw_pos hw
    (homega ▸ mem_singleton xVec) (fun v₁ hv₁ v₂ hv₂ ↦ by
      rw [homega, mem_singleton_iff] at hv₁ hv₂; subst hv₁; subst hv₂; rfl)
  have htcut : multivariateCutoffTime Λ xVec Real.sqrt = cutoffTime lam 1 Real.sqrt :=
    funext fun ε ↦ by rw [multivariateCutoffTime_def, hrate, hsize]
  have hx_norm : ‖xVec‖ = |x| / lam := by
    rw [show xVec = WithLp.toLp 2 ![-(x / lam)] from rfl, norm_toLp_singleton, abs_neg, abs_div,
      abs_of_pos hlam]
  have hcurve : (fun r ↦ (hartmanRate Λ xVec) ^ (1 - (hartmanSize Λ xVec : ℤ)) *
        Real.exp (-hartmanRate Λ xVec * r * w) * ‖xVec‖) =
      fun r ↦ Real.exp (-lam * r * w) * (|x| / lam) := funext fun r ↦ by
    rw [hrate, hsize, hx_norm]
    simp only [Nat.cast_one, sub_self, zpow_zero, one_mul]
  rwa [htcut, hcurve] at hmain

/-- Instantiation of Theorem 3.6 (`profile_cutoff_wasserstein_iff`) for the centered integrated OU
process lifted to `EuclideanSpace ℝ (Fin 1)` with scale $\sigma_t = \sqrt{t}$ and $p \ge 1$
(`foup_arxiv.tex`, line 869). -/
theorem integratedOU_profile_cutoff_wasserstein {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ B s ω)) {p lam : ℝ} (hp : 1 ≤ p) (hlam : 0 < lam)
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) {wF : ℝ → ℝ} {w : ℝ} (hw_pos : 0 < w)
    (hw : Tendsto wF (𝓝[>] (0 : ℝ)) (𝓝 w)) (r : ℝ) :
    let v₀ : ℝ≥0 := Real.toNNReal (lam⁻¹ ^ 2)
    Tendsto (fun ε ↦ multivariateWpDiscrepancy p P (integratedOUCenteredYVec hW lam x y)
        (gaussianReal 0 v₀) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt ε
        (cutoffTime lam 1 Real.sqrt ε + r * wF ε))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.exp (-lam * r * w) * (|x| / lam))) :=
  let h := hasProfileCutoff_integratedOU_wasserstein hW hc hp hlam hx y hw_pos hw
  (hasProfileCutoff_iff.mp h).2.2.2.2.2.2.1 r

/-- Concrete non-vacuity witness on standard filtered Brownian motion (`gluedWienerProcess` on
`stdWienerInfinitePi`) with $\lambda = 1$, $x = 1$, $y = 2$, and non-constant scale
$\sigma_t = \sqrt{t}$, jointly satisfying `IsFilteredPreBrownianReal`, pathwise continuity, the
stochastic Fubini identity, `HasLinearProcessLaw` with initial state `WithLp.toLp 2 ![-1]`,
total variation and Wasserstein-$2$ mixing of $(\sqrt{t})^{-1} S^{\mathrm{int}}_t$, and
`HasProfileCutoff` in both total variation and Wasserstein-$p$ ($p \ge 1$). -/
theorem exists_integratedOU_cutoff_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
      (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ B P),
      (∀ ω, Continuous (fun s ↦ B s ω)) ∧
      (∀ ε : ℝ, ∀ t ≥ 0, integratedOUCenteredY hW 1 ε 1 2 t =ᵐ[P] fun ω ↦
        -(Real.exp (-t)) + ε * integratedOUStochasticConv hW 1 t ω) ∧
      HasLinearProcessLaw (1 : Matrix (Fin 1) (Fin 1) ℝ) (WithLp.toLp 2 ![-1])
        P (integratedOUCenteredYVec hW 1 1 2) P (integratedOUStochasticConvVec hW 1) ∧
      Tendsto (fun t ↦ probTvDist
          (P.map fun ω ↦ (Real.sqrt t)⁻¹ * integratedOUStochasticConv hW 1 t ω)
          (gaussianReal 0 1)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ wassersteinDist 2
          (P.map fun ω ↦ (Real.sqrt t)⁻¹ * integratedOUStochasticConv hW 1 t ω)
          (gaussianReal 0 1)) atTop (𝓝 0) ∧
      HasProfileCutoff
        (multivariateTvDiscrepancy P (integratedOUCenteredYVec hW 1 1 2)
          (gaussianReal 0 1) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt)
        (cutoffTime 1 1 Real.sqrt) (fun _ ↦ 1)
        (fun r ↦ probTvDist (gaussianReal (-Real.exp (-r)) 1) (gaussianReal 0 1)) 1 ∧
      (∀ p : ℝ, 1 ≤ p → HasProfileCutoff
        (multivariateWpDiscrepancy p P (integratedOUCenteredYVec hW 1 1 2)
          (gaussianReal 0 1) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt)
        (cutoffTime 1 1 Real.sqrt) (fun _ ↦ 1) (fun r ↦ Real.exp (-r)) ⊤) := by
  let hmeas : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  let ℱ := Filtration.natural gluedWienerProcess hmeas
  let hW : TauCeti.Probability.IsFilteredPreBrownianReal
      ℱ gluedWienerProcess stdWienerInfinitePi :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hc_g : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun s ↦ gluedWienerProcess s ω) :=
    Eventually.of_forall continuous_gluedWienerProcess
  have hFubini : ∀ ε : ℝ, ∀ t ≥ 0, integratedOUCenteredY hW 1 ε 1 2 t =ᵐ[stdWienerInfinitePi]
      fun ω ↦ -(Real.exp (-t)) + ε * integratedOUStochasticConv hW 1 t ω := fun ε t ht ↦ by
    simpa [inv_one, one_mul, neg_mul] using
      integratedOUCenteredY_ae_eq_stochasticFubini hW hc_g one_ne_zero ε 1 2 ht
  have hLaw := hasLinearProcessLaw_integratedOUCenteredYVec hW hc_g one_ne_zero 1 2
  simp only [one_smul, div_one] at hLaw
  have hS_tv := tendsto_probTvDist_integratedOUStochasticConv_div_sqrt hW hc_g one_pos
  have hS_wp :=
    tendsto_wassersteinDist_integratedOUStochasticConv_div_sqrt hW hc_g one_le_two one_pos
  have hprof := hasProfileCutoff_integratedOU_tv hW hc_g one_pos one_ne_zero 2 one_pos
    tendsto_const_nhds
  have hprof_wp : ∀ p : ℝ, 1 ≤ p → HasProfileCutoff
      (multivariateWpDiscrepancy p stdWienerInfinitePi (integratedOUCenteredYVec hW 1 1 2)
        (gaussianReal 0 1) (fun y : ℝ ↦ WithLp.toLp 2 ![y]) Real.sqrt)
      (cutoffTime 1 1 Real.sqrt) (fun _ ↦ 1) (fun r ↦ Real.exp (-r)) ⊤ := fun p hp ↦ by
    have hwp := hasProfileCutoff_integratedOU_wasserstein hW hc_g hp one_pos one_ne_zero 2 one_pos
      tendsto_const_nhds
    simpa [inv_one, one_pow, mul_one, neg_mul, abs_one, div_one] using hwp
  simp only [inv_one, one_pow, Real.toNNReal_one, div_one, neg_mul, one_mul, mul_one,
    mul_neg] at hS_tv hS_wp hprof
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance, ℱ,
    gluedWienerProcess, hW, continuous_gluedWienerProcess, hFubini, hLaw, hS_tv, hS_wp, hprof,
    hprof_wp⟩

end IntegratedOUCutoff

end Papers.arxiv_2502_07911

end
