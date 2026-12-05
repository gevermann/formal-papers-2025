module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Biffis, Cristina Di Girolami,
   Salvatore Federico, Fausto Gozzi, "High risk aversion Merton's problem without transversality
   conditions", arXiv:2508.02596, https://arxiv.org/abs/2508.02596. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02596.HJBEquation
public import TauCeti.Probability.Process.HittingTime

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic

/-!
# Stopped Itô and Ball-Exit Verification Utilities (`arXiv:2508.02596`, Section 3)

Shared stochastic-calculus utilities used across the HJB verification arguments in Section 3
(`\label{SolvesHJB}` and Subsection `\ref{sub:ver}`):
1. `integrable_and_integral_localItoIntegral_eq_zero`: integrability and zero expectation of
   `BrownianIntegrable` local Itô integrals at deterministic times `t : ℝ≥0`.
2. `exitTimeBall`, `exitTimeBall_isStoppingTime`, `exitTimeBall_pos`, `exitTimeBall_mem_Icc`:
   bounded exit time $\tau^h = \inf\{s \ge 0 : |X_s - x| \ge \varepsilon\} \wedge h$ from
   $(x - \varepsilon, x + \varepsilon)$ and path confinement up to $\tau^h$.
3. `ito_stopped_discount_identity`: stopped discounted Itô identity for
   $e^{-\rho s} \varphi(X_s)$ on $[0, \tau]$ for $C^2((0, \infty))$ test functions $\varphi$.
4. `contMod`, `contMod_continuous`, `contMod_adapted`, `contMod_ae_eq`,
   `measurable_untopA_of_isStoppingTime`, `nnvolume_stoppingHorizonSet_eq`: continuous modification
   on complete filtrations and stopping-horizon measurability/volume identities.

## Main declarations

* `Papers.«arxiv-2508.02596».integrable_and_integral_localItoIntegral_eq_zero`
* `Papers.«arxiv-2508.02596».exitTimeBall`
* `Papers.«arxiv-2508.02596».ito_stopped_discount_identity`
* `Papers.«arxiv-2508.02596».contMod`
* `Papers.«arxiv-2508.02596».measurable_untopA_of_isStoppingTime`
* `Papers.«arxiv-2508.02596».nnvolume_stoppingHorizonSet_eq`

## Source correspondence

* `2025-07-31_FINAL2.tex` (`arXiv:2508.02596`, Section 3,
  Subsections 3.3–3.4): localization and stopped Itô identities used in Proposition 3.3
  (`\label{SolvesHJB}`) and Subsection `\ref{sub:ver}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2508_02596

section VerificationTools

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Expectation of a stopped/bounded `BrownianIntegrable` local Itô integral vanishes. -/
theorem integrable_and_integral_localItoIntegral_eq_zero
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (t : ℝ≥0) :
    Integrable (hW.localItoIntegral H t) P ∧ ∫ ω, hW.localItoIntegral H t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have heq := (hW.localItoIntegral_eq_itoIntegral_indist hcW hH).ae_eq_eval t
  have hmart := hW.martingale_itoIntegral hcW hH
  refine ⟨(hmart.integrable t).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, ← integral_condExp (ℱ.le 0),
    integral_congr_ae (hmart.condExp_ae_eq zero_le),
    integral_congr_ae (hW.itoIntegral_zero_ae_eq hcW hH)]
  simp

/-- Truncated exit time `τ^h = inf {s ≥ 0 : |X_s - x| ≥ ε} ∧ h` from `(x - ε, x + ε)`. -/
def exitTimeBall (X : ℝ≥0 → Ω → ℝ) (x ε : ℝ) (h : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  min (hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω) (h : WithTop ℝ≥0)

/-- `exitTimeBall X x ε h` is bounded above by `h`. -/
theorem exitTimeBall_le_horizon (X : ℝ≥0 → Ω → ℝ) (x ε : ℝ) (h : ℝ≥0) (ω : Ω) :
    exitTimeBall X x ε h ω ≤ (h : WithTop ℝ≥0) :=
  min_le_right _ _

/-- Definitional unfolding of `exitTimeBall`. -/
theorem exitTimeBall_def (X : ℝ≥0 → Ω → ℝ) (x ε : ℝ) (h : ℝ≥0) (ω : Ω) :
    exitTimeBall X x ε h ω = min (hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω) (h : WithTop ℝ≥0) := by
  dsimp only [exitTimeBall]

/-- `exitTimeBall X x ε h` is an `ℱ`-stopping time whenever `X` is adapted with everywhere
continuous paths. -/
theorem exitTimeBall_isStoppingTime {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ ω, Continuous (fun t ↦ X t ω))
    (x ε : ℝ) (h : ℝ≥0) :
    IsStoppingTime ℱ (exitTimeBall X x ε h) :=
  (hX_ad.isStoppingTime_hittingAfter_compl_of_isOpen hX_cont isOpen_Ioo 0).min
    (isStoppingTime_const ℱ h)

/-- Strictly positive exit time `0 < exitTimeBall X x ε h ω` when `X 0 ω = x`, `ε > 0`, `h > 0`. -/
theorem exitTimeBall_pos {X : ℝ≥0 → Ω → ℝ} {x ε : ℝ} {h : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω = x) (hε : 0 < ε) (hh : 0 < h) :
    (0 : WithTop ℝ≥0) < exitTimeBall X x ε h ω := by
  have hmem0 : X 0 ω ∈ Ioo (x - ε) (x + ε) := by rw [h0]; exact ⟨by linarith, by linarith⟩
  have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ≥0), X s ω ∈ Ioo (x - ε) (x + ε) :=
    hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hmem0)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr_pos, hr⟩ := hnhds
  let s₀ : ℝ≥0 := ⟨min (r / 2) ((h : ℝ) / 2), by positivity⟩
  have hs₀_pos : 0 < s₀ := by
    change (0 : ℝ) < min (r / 2) ((h : ℝ) / 2)
    exact lt_min (half_pos hr_pos) (half_pos (NNReal.coe_pos.mpr hh))
  have hs₀_le : (s₀ : WithTop ℝ≥0) ≤ exitTimeBall X x ε h ω := by
    have hs₀_le_h : s₀ ≤ h := by
      rw [← NNReal.coe_le_coe]
      change min (r / 2) ((h : ℝ) / 2) ≤ (h : ℝ)
      linarith [min_le_right (r / 2) ((h : ℝ) / 2), half_le_self (NNReal.coe_nonneg h)]
    refine le_min ?_ (WithTop.coe_le_coe.mpr hs₀_le_h)
    rw [hittingAfter_def]
    dsimp only
    split_ifs with hex
    · rw [WithTop.coe_le_coe]
      refine le_csInf hex fun u hu ↦ by_contra fun hlt ↦ ?_
      push Not at hlt
      have hu_dist : dist u 0 < r := by
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg u.coe_nonneg]
        have hu_le : (u : ℝ) ≤ min (r / 2) ((h : ℝ) / 2) := NNReal.coe_le_coe.mpr hlt.le
        linarith [min_le_left (r / 2) ((h : ℝ) / 2)]
      exact hu.2 (hr hu_dist)
    · exact le_top
  exact lt_of_lt_of_le (WithTop.coe_pos.mpr hs₀_pos) hs₀_le

/-- Before and at `exitTimeBall X x ε h ω`, the continuous trajectory stays in `[x - ε, x + ε]`. -/
theorem exitTimeBall_mem_Icc {X : ℝ≥0 → Ω → ℝ} {x ε : ℝ} {h : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) (h0 : X 0 ω = x) (hε : 0 < ε) (hh : 0 < h)
    {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ exitTimeBall X x ε h ω) :
    X s ω ∈ Icc (x - ε) (x + ε) := by
  have hs_hit : (s : WithTop ℝ≥0) ≤ hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω :=
    hs.trans (min_le_left _ _)
  rcases lt_or_eq_of_le hs_hit with hlt | heq
  · have hnot : X s ω ∉ (Ioo (x - ε) (x + ε))ᶜ :=
      MeasureTheory.notMem_of_lt_hittingAfter hlt zero_le
    exact Ioo_subset_Icc_self (Classical.not_not.mp hnot)
  · have hpos : (0 : ℝ≥0) < s := by
      have h0_lt : (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := by
        rw [heq]
        exact lt_of_lt_of_le (exitTimeBall_pos hc h0 hε hh) (min_le_left _ _)
      exact WithTop.coe_pos.mp h0_lt
    let u : ℕ → ℝ≥0 := fun n ↦ ⟨(s : ℝ) * (1 - 1 / ((n : ℝ) + 2)), by
      have h1 : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      exact mul_nonneg s.coe_nonneg h1⟩
    have hu_lt (n : ℕ) : u n < s := by
      rw [← NNReal.coe_lt_coe]
      change (s : ℝ) * (1 - 1 / ((n : ℝ) + 2)) < (s : ℝ)
      have hs_pos : (0 : ℝ) < s := NNReal.coe_pos.mpr hpos
      have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    have hu_tendsto : Tendsto u atTop (𝓝 s) := by
      have h1 : Tendsto (fun n : ℕ ↦ (s : ℝ) * (1 - 1 / ((n : ℝ) + 2)))
          atTop (𝓝 ((s : ℝ) * (1 - 0))) := by
        refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
        have h2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun n ↦ ?_
        push_cast; ring
      have h_u_eq : (fun n : ℕ ↦ (u n : ℝ)) =
          fun n : ℕ ↦ (s : ℝ) * (1 - 1 / ((n : ℝ) + 2)) := rfl
      have h1' : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop (𝓝 (s : ℝ)) := by
        rw [h_u_eq]
        simpa only [sub_zero, mul_one] using h1
      exact NNReal.tendsto_coe.mp h1'
    refine isClosed_Icc.mem_of_tendsto (hc.continuousAt.tendsto.comp hu_tendsto)
      (Eventually.of_forall fun n ↦ ?_)
    have hu_hit : (u n : WithTop ℝ≥0) < hittingAfter X (Ioo (x - ε) (x + ε))ᶜ 0 ω :=
      heq ▸ WithTop.coe_lt_coe.mpr (hu_lt n)
    exact Ioo_subset_Icc_self (Classical.not_not.mp
      (MeasureTheory.notMem_of_lt_hittingAfter hu_hit zero_le))

/-- Stopped discounted Itô identity for `e^{-ρ s} φ(X_s)` on `[0, τ]` when `X` stays inside
`[x - ε, x + ε] ⊆ (0, ∞)` up to the bounded stopping time `τ ≤ h`. -/
theorem ito_stopped_discount_identity {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {p : MertonParams} {x ε : ℝ} (hεx : ε < x)
    {c π X : ℝ≥0 → Ω → ℝ} (hX : IsWealthProcess ℱ W P p.r p.σ p.lam x c π X)
    (hπ : IsLocL2Control ℱ P π) {h : ℝ≥0} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (hτ_le : ∀ ω, τ ω ≤ (h : WithTop ℝ≥0))
    {φ : ℝ → ℝ} (hφ_c2 : ContDiffOn ℝ 2 φ (Ioi 0)) (hφ_meas : Measurable φ)
    (hX_mem : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Icc (x - ε) (x + ε)) :
    ∃ H : ℝ≥0 → Ω → ℝ, BrownianIntegrable ℱ P H ∧
      ∀ᵐ ω ∂P,
        Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) * φ (stoppedValue X τ ω) =
          φ x +
            (∫ s in stoppingHorizonSet (τ ω),
              Real.exp (-p.ρ * (s : ℝ)) *
                (-p.ρ * φ (X s ω) +
                  (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                    (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2))
              ∂nnvolume) +
            hX.2.isFilteredPreBrownian.localItoIntegral H h ω := by
  have := (hX.2.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hXU : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω → X s ω ∈ Ioi 0 :=
    hX_mem.mono fun _ hω s hs ↦ lt_of_lt_of_le (sub_pos.mpr hεx) (hω s hs).1
  have hstop := hX.2.stoppedProcess_comp_contDiffOn hτ isOpen_Ioi hφ_c2 hφ_meas hXU
  have hdisc := (itoProcess_exp_mul hstop (-p.ρ)).stoppedProcess hτ
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then
    Real.exp (-p.ρ * (s : ℝ)) *
      (if (s : WithTop ℝ≥0) ≤ τ ω then deriv φ (X s ω) * (p.σ * π s ω) else 0)
    else 0
  have hK_sub : Icc (x - ε) (x + ε) ⊆ Ioi (0 : ℝ) :=
    fun _ hy ↦ lt_of_lt_of_le (sub_pos.mpr hεx) hy.1
  have hdφ_cont : ContinuousOn (deriv φ) (Icc (x - ε) (x + ε)) :=
    (hφ_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).mono hK_sub
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ_cont
  let M : ℝ := Real.exp (|p.ρ| * (h : ℝ)) * max C₁ 0 * |p.σ|
  have hM_nn : 0 ≤ M := by positivity
  have hH_bi : BrownianIntegrable ℱ P H := by
    refine ⟨hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable, fun R ↦ ?_⟩
    have hae_bound : ∀ᵐ q : ℝ≥0 × Ω ∂((Measure.comap NNReal.toReal
        (volume.restrict (Ioc 0 (R : ℝ)))).prod P),
        ‖Function.uncurry H q‖ ≤ ‖(M • Function.uncurry π) q‖ := by
      have hae_ω : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ‖H s ω‖ ≤ ‖M * π s ω‖ := by
        filter_upwards [hX_mem] with ω hω s
        dsimp only [H]
        split_ifs with hs
        · simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (le_max_right C₁ 0), abs_abs, M]
          have hs_h : (s : ℝ) ≤ (h : ℝ) :=
            NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp (hs.trans (hτ_le ω)))
          have hexp : Real.exp (-p.ρ * (s : ℝ)) ≤ Real.exp (|p.ρ| * (h : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            calc -p.ρ * (s : ℝ) ≤ |-p.ρ| * (s : ℝ) :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) s.coe_nonneg
              _ = |p.ρ| * (s : ℝ) := by rw [abs_neg]
              _ ≤ |p.ρ| * (h : ℝ) :=
                  mul_le_mul_of_nonneg_left hs_h (abs_nonneg _)
          have hd_le : |deriv φ (X s ω)| ≤ max C₁ 0 :=
            (Real.norm_eq_abs _ ▸ hC₁ (X s ω) (hω s hs)).trans (le_max_left _ _)
          have h1 : Real.exp (-p.ρ * (s : ℝ)) * (|deriv φ (X s ω)| * (|p.σ| * |π s ω|)) ≤
              Real.exp (|p.ρ| * (h : ℝ)) * (max C₁ 0 * (|p.σ| * |π s ω|)) :=
            mul_le_mul hexp
              (mul_le_mul_of_nonneg_right hd_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
              (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
              (Real.exp_pos _).le
          calc Real.exp (-p.ρ * (s : ℝ)) * (|deriv φ (X s ω)| * (|p.σ| * |π s ω|))
              ≤ Real.exp (|p.ρ| * (h : ℝ)) * (max C₁ 0 * (|p.σ| * |π s ω|)) := h1
            _ = Real.exp (|p.ρ| * (h : ℝ)) * max C₁ 0 * |p.σ| * |π s ω| := by ring
        · simp only [Real.norm_eq_abs, abs_zero, abs_mul]
          positivity
      rw [Measure.ae_prod_iff_ae_ae (by
        have hmH : Measurable (Function.uncurry H) :=
          (hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
            ℱ.predictable_le_prod).measurable
        have hmπ : Measurable (Function.uncurry π) :=
          (hπ.1.mono ℱ.predictable_le_prod).measurable
        exact measurableSet_le hmH.norm (hmπ.const_smul M).norm)]
      exact Eventually.of_forall fun s ↦ hae_ω.mono fun ω hω ↦ hω s
    exact ((hπ.2 R).const_mul M).mono
      ((hdisc.locallyBrownianIntegrable_diff.isStronglyPredictable.mono
        ℱ.predictable_le_prod).measurable.aestronglyMeasurable) hae_bound
  refine ⟨H, hH_bi, ?_⟩
  filter_upwards [hdisc.eq_indist, hX.1] with ω hω hX0
  have hωh := hω h
  have hge_h : τ ω ≤ (h : WithTop ℝ≥0) := hτ_le ω
  have hstop_h : stoppedProcess
      (fun (s : ℝ≥0) ω' ↦ Real.exp (-p.ρ * (s : ℝ)) *
        stoppedProcess (fun u ω'' ↦ φ (X u ω'')) τ s ω') τ h ω =
      Real.exp (-p.ρ * ((τ ω).untopA : ℝ)) * φ (stoppedValue X τ ω) := by
    rw [stoppedProcess_eq_of_ge hge_h]
    have hle_self : (((τ ω).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by
      have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hge_h (WithTop.coe_lt_top h))
      rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
    rw [stoppedProcess_eq_of_le hle_self]
    rfl
  have hstop_0 : stoppedProcess
      (fun (s : ℝ≥0) ω' ↦ Real.exp (-p.ρ * (s : ℝ)) *
        stoppedProcess (fun u ω'' ↦ φ (X u ω'')) τ s ω') τ 0 ω = φ x := by
    have h0_le : ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := by simp
    rw [stoppedProcess_eq_of_le h0_le, stoppedProcess_eq_of_le h0_le, hX0]
    simp
  have hint_eq : (∫ s in Ioc 0 h,
        (if (s : WithTop ℝ≥0) ≤ τ ω then
          Real.exp (-p.ρ * (s : ℝ)) *
            (-p.ρ * stoppedProcess (fun u ω'' ↦ φ (X u ω'')) τ s ω +
              if (s : WithTop ℝ≥0) ≤ τ ω then
                deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
                  (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2
              else 0)
        else 0) ∂nnvolume) =
      ∫ s in stoppingHorizonSet (τ ω),
        Real.exp (-p.ρ * (s : ℝ)) *
          (-p.ρ * φ (X s ω) +
            (deriv φ (X s ω) * (p.r * X s ω + p.σ * p.lam * π s ω - c s ω) +
              (1 / 2) * deriv (deriv φ) (X s ω) * (p.σ * π s ω) ^ 2))
        ∂nnvolume := by
    have hsub : stoppingHorizonSet (τ ω) ⊆ Ioc 0 h := by
      intro s hs
      exact ⟨WithTop.coe_pos.mp hs.1, WithTop.coe_le_coe.mp (hs.2.trans (hτ_le ω))⟩
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator (measurableSet_stoppingHorizonSet (τ ω))]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    by_cases hs0 : 0 < s
    · by_cases hsτ : (s : WithTop ℝ≥0) ≤ τ ω
      · have hs_mem : s ∈ stoppingHorizonSet (τ ω) := ⟨WithTop.coe_pos.mpr hs0, hsτ⟩
        have hs_ioc : s ∈ Ioc 0 h := hsub hs_mem
        rw [Set.indicator_of_mem hs_ioc, Set.indicator_of_mem hs_mem,
          ite_eq_left hsτ, ite_eq_left hsτ, stoppedProcess_eq_of_le hsτ]
      · have hs_nmem : s ∉ stoppingHorizonSet (τ ω) := fun hmem ↦ hsτ hmem.2
        rw [Set.indicator_of_notMem hs_nmem]
        by_cases hs_ioc : s ∈ Ioc 0 h
        · rw [Set.indicator_of_mem hs_ioc, ite_eq_right hsτ]
        · rw [Set.indicator_of_notMem hs_ioc]
    · have hs_eq0 : s = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hs0)
      subst hs_eq0
      rw [Set.indicator_of_notMem
            (show (0 : ℝ≥0) ∉ stoppingHorizonSet (τ ω) from fun hm ↦ lt_irrefl _ hm.1),
        Set.indicator_of_notMem
            (show (0 : ℝ≥0) ∉ Ioc 0 h from fun hm ↦ lt_irrefl _ hm.1)]
  rw [hstop_h, hstop_0, hint_eq] at hωh
  exact hωh

/-- Everywhere-continuous modification of an a.s.-continuous process on a complete filtration. -/
def contMod (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  @ite _ (Continuous (fun s ↦ X s ω)) (Classical.propDecidable _) (X t ω) x

/-- Every sample path of `contMod X x` is continuous. -/
theorem contMod_continuous (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (ω : Ω) :
    Continuous (fun t ↦ contMod X x t ω) := by
  classical
  by_cases hc : Continuous (fun s ↦ X s ω)
  · simp [contMod, hc]
  · simpa [contMod, hc] using continuous_const

/-- `contMod X x` is `ℱ`-adapted when `ℱ` is `P`-complete and `X` is a.s. continuous. -/
theorem contMod_adapted {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    [ℱ.IsComplete P] (x : ℝ) :
    Adapted ℱ (contMod X x) := by
  classical
  intro t
  let S : Set Ω := {ω | Continuous (fun s ↦ X s ω)}
  have hS_ae : S =ᵐ[P] Set.univ := Filter.eventuallyEqSet_univ.mpr hX_cont
  have hS_meas : MeasurableSet[ℱ t] S :=
    Filtration.IsComplete.measurableSet_of_ae_eq (𝓕 := ℱ) (μ := P) (i := t)
      MeasurableSet.univ hS_ae
  have heq : contMod X x t = S.indicator (X t) + Sᶜ.indicator (fun _ ↦ x) := by
    ext ω
    by_cases hω : ω ∈ S
    · have hc : Continuous (fun s ↦ X s ω) := hω
      simp [contMod, hω, hc]
    · have hc : ¬ Continuous (fun s ↦ X s ω) := hω
      simp [contMod, hω, hc]
  rw [heq]
  exact ((hX_ad t).indicator hS_meas).add (measurable_const.indicator hS_meas.compl)

/-- `contMod X x` is `P`-indistinguishable from `X`. -/
theorem contMod_ae_eq {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω)) (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, contMod X x t ω = X t ω := by
  classical
  exact hX_cont.mono fun _ hc t ↦ ite_eq_left hc

/-- Measurability of `(τ ω).untopA` for a bounded stopping time `τ ≤ h`. -/
theorem measurable_untopA_of_isStoppingTime {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) {h : ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ (h : WithTop ℝ≥0)) :
    Measurable (fun ω ↦ (τ ω).untopA) := by
  have hτ_meas : Measurable[ℱ h] τ := by
    refine measurable_of_Iic fun a ↦ ?_
    cases a with
    | top =>
      change MeasurableSet[ℱ h] {ω | τ ω ≤ (⊤ : WithTop ℝ≥0)}
      have hemp : {ω | τ ω ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by ext ω; simp
      rw [hemp]; exact MeasurableSet.univ
    | coe a =>
      change MeasurableSet[ℱ h] {ω | τ ω ≤ (a : WithTop ℝ≥0)}
      by_cases hah : a ≤ h
      · exact ℱ.mono hah _ (hτ a)
      · have heq : {ω | τ ω ≤ (a : WithTop ℝ≥0)} = {ω | τ ω ≤ (h : WithTop ℝ≥0)} := by
          ext ω
          exact ⟨fun hle ↦ hτ_le ω, fun hle ↦ hle.trans (WithTop.coe_le_coe.mpr (le_of_not_ge hah))⟩
        rw [heq]; exact hτ h
  let g : WithTop ℝ≥0 → ℝ≥0 := fun y ↦ if hy : y = ⊤ then 0 else y.untop hy
  have hg : Measurable g := by
    refine measurable_of_Iic fun r ↦ ?_
    change MeasurableSet {y : WithTop ℝ≥0 | g y ≤ r}
    have hset : {y : WithTop ℝ≥0 | g y ≤ r} = Set.Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
      ext y
      cases y with
      | top => simp [g]
      | coe y =>
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, WithTop.coe_le_coe,
          Set.mem_singleton_iff, g]
        rw [dite_eq_right (fun h ↦ False.elim (WithTop.coe_ne_top h)), WithTop.untop_coe]
        exact ⟨fun hle ↦ Or.inl hle,
          fun hor ↦ hor.elim id (fun ht ↦ False.elim (WithTop.coe_ne_top ht))⟩
    rw [hset]
    exact measurableSet_Iic.union (measurableSet_singleton ⊤)
  have heq_fn : (fun ω ↦ (τ ω).untopA) = g ∘ τ := by
    ext ω
    have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (hτ_le ω) (WithTop.coe_lt_top h))
    simp [g, hfin, WithTop.untopA_eq_untop hfin]
  rw [heq_fn]
  exact (hg.comp hτ_meas).mono (ℱ.le h) le_rfl

/-- `nnvolume` of `stoppingHorizonSet (τ ω)` equals `ENNReal.ofReal ((τ ω).untopA : ℝ)` when
`τ ω ≤ h`. -/
theorem nnvolume_stoppingHorizonSet_eq {τ : Ω → WithTop ℝ≥0} {h : ℝ≥0} (ω : Ω)
    (hτ_le : τ ω ≤ (h : WithTop ℝ≥0)) :
    nnvolume (stoppingHorizonSet (τ ω)) = ENNReal.ofReal ((τ ω).untopA : ℝ) := by
  have hfin : τ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hτ_le (WithTop.coe_lt_top h))
  let u : ℝ≥0 := (τ ω).untopA
  have hu : (u : WithTop ℝ≥0) = τ ω := by
    dsimp only [u]; rw [WithTop.untopA_eq_untop hfin, WithTop.coe_untop]
  have heq : stoppingHorizonSet (τ ω) = Ioc 0 u := by
    ext s
    rw [stoppingHorizonSet_def]
    simp only [Set.mem_ofPred_eq, mem_Ioc, ← hu, ← WithTop.coe_zero,
      WithTop.coe_lt_coe, WithTop.coe_le_coe]
  rw [heq, nnvolume_def, Measure.comap_apply NNReal.toReal NNReal.coe_injective
    (fun s hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs) _
    measurableSet_Ioc]
  have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc 0 u = Ioc (0 : ℝ) (u : ℝ) := by
    ext y; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩
    · rintro ⟨hy0, hyu⟩; exact ⟨⟨y, hy0.le⟩, ⟨hy0, hyu⟩, rfl⟩
  rw [himg, Real.volume_Ioc, sub_zero]

end VerificationTools

end Papers.arxiv_2508_02596
