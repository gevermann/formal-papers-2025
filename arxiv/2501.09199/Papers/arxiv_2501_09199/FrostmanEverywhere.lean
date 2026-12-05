module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martinez-Finkelshtein, Evgenii A.
   Rakhmanov, "Weighted equilibrium and the flow of derivatives of polynomials",
   arXiv:2501.09199, https://arxiv.org/abs/2501.09199. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_09199.PotentialBarriers
public import Papers.arxiv_2501_09199.WeightedEquilibrium

import PaperLib.Analysis.Complex.LogarithmicPotential.NodalAsymptotics
import PaperLib.Analysis.Complex.LogarithmicPotential.Subharmonic

/-!
# Pointwise Frostman Equilibrium Conditions and Global Potential Continuity

Pointwise Frostman lower bound `eqConstant τ φ ≤ U^λ(x) + φ(x)` everywhere on `deltaSet = [-1, 1]`,
equality everywhere on `supp(λ)`, and global continuity of `logPotential (weightedEquilibriumMeasure
τ φ)` on `ℂ` for any continuous admissible external field `φ` (`IsContinuousField φ`) and `τ > 0`.

## Main declarations

* `Papers.arxiv_2501_09199.eqConstant_le_extLogPotential_add_field_on_deltaSet`:
  everywhere Frostman variational lower bound (`\eqref{eqCondition}`).
* `Papers.arxiv_2501_09199.extLogPotential_weightedEquilibrium_add_field_eq_on_support`:
  everywhere Frostman equality on `supp(λ)` (`\eqref{eqCondition}`).
* `Papers.arxiv_2501_09199.continuous_logPotential_weightedEquilibrium`:
  global continuity of `logPotential (weightedEquilibriumMeasure τ φ)` on `ℂ` and equality with
  `extLogPotential`.

## Source correspondence

Formalizes `\eqref{eqCondition}` (`main.tex:224-229`) of `main.tex`
under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set TauCeti Topology
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2501_09199

private lemma joukowskyOuterRadius_ge_norm (w : ℂ) : ‖w‖ ≤ Complex.joukowskyOuterRadius w := by
  rw [Complex.joukowskyOuterRadius_def]
  have h1 : 2 * ‖w‖ ≤ ‖w + 1‖ + ‖w - 1‖ := by
    calc 2 * ‖w‖ = ‖(w + 1) + (w - 1)‖ := by
          rw [show (w + 1) + (w - 1) = (2 : ℂ) * w by ring, norm_mul, Complex.norm_ofNat]
      _ ≤ ‖w + 1‖ + ‖w - 1‖ := norm_add_le _ _
  linarith [Real.sqrt_nonneg (((‖w + 1‖ + ‖w - 1‖) / 2) ^ 2 - 1)]

private lemma neg_mul_log_four_le_extLogPotential_of_ball {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ deltaSetᶜ = 0) {z : ℂ} (hz : ‖z‖ ≤ 4) :
    ((-(μ.real Set.univ * Real.log 5) : ℝ) : EReal) ≤ extLogPotential μ z := by
  have hnorm_pos : (0 : ℝ) < 5 := by norm_num
  have hbd : ∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂(μ.map Complex.ofReal) ≤
      ENNReal.ofReal (Real.log 5) * μ Set.univ := by
    rw [lintegral_map (by fun_prop) Complex.measurable_ofReal]
    calc ∫⁻ t : ℝ, ENNReal.ofReal (log⁺ ‖z - (t : ℂ)‖) ∂μ
        ≤ ∫⁻ _t : ℝ, ENNReal.ofReal (Real.log 5) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [mem_ae_iff.2 hμ] with t ht
          have ht1 : ‖(t : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
            exact (mem_deltaSet_iff t).1 ht
          have h5 : ‖z - (t : ℂ)‖ ≤ 5 :=
            (norm_sub_le z (t : ℂ)).trans (by linarith)
          exact ENNReal.ofReal_le_ofReal
            ((Real.posLog_le_posLog (by linarith [norm_nonneg (z - (t : ℂ))]) h5).trans_eq
              (Real.posLog_eq_log (by rw [abs_of_pos hnorm_pos]; norm_num)))
      _ = ENNReal.ofReal (Real.log 5) * μ Set.univ := lintegral_const _
  have hprod : ENNReal.ofReal (Real.log 5) * μ Set.univ =
      ENNReal.ofReal (μ.real Set.univ * Real.log 5) := by
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ _), mul_comm]
  have hcoe : ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂(μ.map Complex.ofReal) : ℝ≥0∞) : EReal) ≤
      ((μ.real Set.univ * Real.log 5 : ℝ) : EReal) :=
    (EReal.coe_ennreal_le_coe_ennreal_iff.2 (hbd.trans_eq hprod)).trans_eq
      (by rw [EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg measureReal_nonneg
        (Real.log_nonneg (by norm_num)))])
  rw [extLogPotential_def, extLogPotentialℂ_def]
  calc -((μ.real Set.univ * Real.log 5 : ℝ) : EReal)
      = (0 : EReal) - ((μ.real Set.univ * Real.log 5 : ℝ) : EReal) := by simp
    _ ≤ ((∫⁻ w, extLogPosKernel z w ∂(μ.map Complex.ofReal) : ℝ≥0∞) : EReal) -
          ((∫⁻ w, ENNReal.ofReal (log⁺ ‖z - w‖) ∂(μ.map Complex.ofReal) : ℝ≥0∞) : EReal) :=
        EReal.sub_le_sub (EReal.coe_ennreal_nonneg _) hcoe

private lemma logPotential_sub_log_two_div_eq {c δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    logPotential (rescaledArcsineMeasure c δ) z - Real.log (2 / δ) =
      -Real.log (Complex.joukowskyOuterRadius ((z - (c : ℂ)) / (δ : ℂ))) := by
  rw [logPotential_rescaledArcsineMeasure c hδ z, logPotential_equilibriumArcsineMeasure_eq,
    Real.log_div two_ne_zero hδ.ne']
  ring

private lemma add_mul_extLogPotential_nonneg {μ η : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure η] (hμ : μ deltaSetᶜ = 0) (hη : η deltaSetᶜ = 0) {θ : ℝ} (hθ : 0 < θ)
    (z : ℂ) :
    extLogPotential (μ + ENNReal.ofReal θ • η) z =
      extLogPotential μ z + ((θ : ℝ) : EReal) * extLogPotential η z := by
  have : IsFiniteMeasure (ENNReal.ofReal θ • η) :=
    ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hθη : (ENNReal.ofReal θ • η) deltaSetᶜ = 0 := by simp [hη]
  rw [extLogPotential_add_of_compact isCompact_deltaSet hμ hθη,
    show ENNReal.ofReal θ • η = ((Real.toNNReal θ : ℝ≥0) : ℝ≥0∞) • η from rfl,
    extLogPotential_smul_of_compact isCompact_deltaSet hη (Real.toNNReal θ),
    EReal.coe_nnreal_eq_coe_real, Real.coe_toNNReal θ hθ.le]

private lemma ereal_coe_mul_le_mul {θ a : ℝ} (hθ : 0 < θ) {x : EReal} (hx : (a : EReal) ≤ x) :
    ((θ * a : ℝ) : EReal) ≤ (θ : EReal) * x := by
  rcases eq_or_ne x ⊤ with rfl | hntop
  · rw [EReal.coe_mul_top_of_pos hθ]; exact le_top
  · have hbot : x ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe a) hx).ne'
    rw [← EReal.coe_toReal hntop hbot, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    rw [← EReal.coe_toReal hntop hbot, EReal.coe_le_coe_iff] at hx
    exact mul_le_mul_of_nonneg_left hx hθ.le

/-- **Everywhere Frostman equilibrium lower bound** (`\eqref{eqCondition}`): when `φ` is continuous
on `Δ = [-1, 1]` (`IsContinuousField φ`) and `τ > 0`, `eqConstant τ φ ≤ U^λ(x) + φ(x)` holds at
every point `x ∈ deltaSet`. -/
theorem eqConstant_le_extLogPotential_add_field_on_deltaSet {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsContinuousField φ) {x₀ : ℝ} (hx₀ : x₀ ∈ deltaSet) :
    (eqConstant τ φ : EReal) ≤
      extLogPotential (weightedEquilibriumMeasure τ φ) (x₀ : ℂ) + φ x₀ := by
  set eqm := weightedEquilibriumMeasure τ φ
  set m := eqConstant τ φ
  obtain ⟨hφ_cont, hφ_bot, _⟩ := (isContinuousField_iff φ).1 hφ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ.isAdmissibleField
  obtain ⟨_, heqm_m, heqm_univ, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  have heqm_real : eqm.real Set.univ = τ := heqm_supp.measureReal_univ
  have hbot_l₀ : ⊥ < extLogPotential eqm (x₀ : ℂ) :=
    bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x₀ : ℂ)
  have hbot_φ₀ : ⊥ < φ x₀ := hφ_bot x₀ hx₀
  by_contra hlt; push Not at hlt
  have htop_φ₀ : φ x₀ ≠ ⊤ := fun h ↦ by
    rw [h, EReal.add_top_of_ne_bot hbot_l₀.ne'] at hlt
    exact (lt_irrefl (⊤ : EReal)) (hlt.trans_le le_top)
  have htop_l₀ : extLogPotential eqm (x₀ : ℂ) ≠ ⊤ := fun h ↦ by
    rw [h, EReal.top_add_of_ne_bot hbot_φ₀.ne'] at hlt
    exact (lt_irrefl (⊤ : EReal)) (hlt.trans_le le_top)
  set p₀ : ℝ := (φ x₀).toReal
  set q₀ : ℝ := (extLogPotential eqm (x₀ : ℂ)).toReal
  have hp₀ : φ x₀ = (p₀ : EReal) := (EReal.coe_toReal htop_φ₀ hbot_φ₀.ne').symm
  have hq₀ : extLogPotential eqm (x₀ : ℂ) = (q₀ : EReal) :=
    (EReal.coe_toReal htop_l₀ hbot_l₀.ne').symm
  have hlt_real : q₀ + p₀ < m := by
    rw [hq₀, hp₀, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt; exact hlt
  let ε : ℝ := (m - (q₀ + p₀)) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hcont_x₀ := (hφ_cont x₀ hx₀).eventually
    (Iio_mem_nhds (by rw [hp₀, EReal.coe_lt_coe_iff]; linarith : φ x₀ < ((p₀ + ε : ℝ) : EReal)))
  obtain ⟨r, hr, hball_φ⟩ := Metric.mem_nhdsWithin_iff.1 hcont_x₀
  let r₁ : ℝ := min r (1 / 2)
  have hr₁ : 0 < r₁ := lt_min hr (by norm_num)
  have h_ex_ab : ∃ a₀ b₀ : ℝ, a₀ < b₀ ∧ x₀ ∈ Set.Icc a₀ b₀ ∧ Set.Icc a₀ b₀ ⊆ deltaSet ∧
      ∀ y ∈ Set.Icc a₀ b₀, φ y < ((p₀ + ε : ℝ) : EReal) := by
    rcases le_or_gt x₀ 0 with hx0 | hx0
    · refine ⟨x₀, x₀ + r₁ / 2, by linarith, ⟨le_rfl, by linarith⟩, ?_, ?_⟩
      · intro y hy; rw [mem_deltaSet_iff]
        exact ⟨((mem_deltaSet_iff x₀).1 hx₀).1.trans hy.1,
          hy.2.trans (by linarith [min_le_right r (1 / 2 : ℝ)])⟩
      · intro y hy
        refine hball_φ ⟨?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
          have : r₁ ≤ r := min_le_left r (1 / 2)
          linarith [hy.2]
        · rw [mem_deltaSet_iff]
          exact ⟨((mem_deltaSet_iff x₀).1 hx₀).1.trans hy.1,
            hy.2.trans (by linarith [min_le_right r (1 / 2 : ℝ)])⟩
    · refine ⟨x₀ - r₁ / 2, x₀, by linarith, ⟨by linarith, le_rfl⟩, ?_, ?_⟩
      · intro y hy; rw [mem_deltaSet_iff]
        exact ⟨by linarith [hy.1, min_le_right r (1 / 2 : ℝ)],
          hy.2.trans ((mem_deltaSet_iff x₀).1 hx₀).2⟩
      · intro y hy
        refine hball_φ ⟨?_, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hy.2])]
          have : r₁ ≤ r := min_le_left r (1 / 2)
          linarith [hy.1]
        · rw [mem_deltaSet_iff]
          exact ⟨by linarith [hy.1, min_le_right r (1 / 2 : ℝ)],
            hy.2.trans ((mem_deltaSet_iff x₀).1 hx₀).2⟩
  obtain ⟨a₀, b₀, hab, hx₀_I, hI_delta, hI_φ⟩ := h_ex_ab
  let c₀ : ℝ := (a₀ + b₀) / 2
  let δ₀ : ℝ := (b₀ - a₀) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.2 hab)
  have hδ₀_le : δ₀ ≤ 1 := by
    have ha_d := (mem_deltaSet_iff a₀).1 (hI_delta ⟨le_rfl, hab.le⟩)
    have hb_d := (mem_deltaSet_iff b₀).1 (hI_delta ⟨hab.le, le_rfl⟩)
    dsimp [δ₀]; linarith
  have hc₀_abs : |c₀| ≤ 1 := by
    have ha_d := (mem_deltaSet_iff a₀).1 (hI_delta ⟨le_rfl, hab.le⟩)
    have hb_d := (mem_deltaSet_iff b₀).1 (hI_delta ⟨hab.le, le_rfl⟩)
    exact abs_le.2 ⟨by dsimp [c₀]; linarith, by dsimp [c₀]; linarith⟩
  let I₀ : Set ℝ := Set.Icc a₀ b₀
  let ω₀ : Measure ℝ := rescaledArcsineMeasure c₀ δ₀
  have hω₀_supp : ω₀ I₀ᶜ = 0 := by
    have hca : c₀ - δ₀ = a₀ := by dsimp [c₀, δ₀]; ring
    have hcb : c₀ + δ₀ = b₀ := by dsimp [c₀, δ₀]; ring
    simpa [ω₀, I₀, hca, hcb] using rescaledArcsineMeasure_compl_Icc c₀ hδ₀.le
  let b : ℂ → ℝ := fun z ↦ logPotential ω₀ z - Real.log (2 / δ₀)
  have hb_cont : Continuous b :=
    (continuous_logPotential_rescaledArcsineMeasure c₀ hδ₀).sub continuous_const
  have hb_harm : HarmonicOnNhd b (Complex.ofReal '' I₀)ᶜ :=
    (harmonicOnNhd_logPotential_compl isCompact_Icc hω₀_supp).sub (harmonicOnNhd_const _)
  have hb_zero {x : ℝ} (hx : x ∈ I₀) : b (x : ℂ) = 0 := by
    rw [show b (x : ℂ) = logPotential ω₀ (x : ℂ) - Real.log (2 / δ₀) from rfl,
      logPotential_rescaledArcsineMeasure c₀ hδ₀ (x : ℂ), ← Complex.ofReal_sub,
      ← Complex.ofReal_div]
    have hmem : (x - c₀) / δ₀ ∈ Set.Icc (-1 : ℝ) 1 := by
      refine ⟨(le_div_iff₀ hδ₀).2 ?_, (div_le_one hδ₀).2 ?_⟩ <;>
        [dsimp [c₀, δ₀]; dsimp [c₀, δ₀]] <;> linarith [hx.1, hx.2]
    rw [logPotential_equilibriumArcsineMeasure_of_mem_Icc hmem, Real.log_div two_ne_zero hδ₀.ne']
    ring
  have hb_sph {z : ℂ} (hz : 2.5 ≤ ‖z‖) : b z ≤ -Real.log 1.5 := by
    have hnorm_sub : 1.5 ≤ ‖z - (c₀ : ℂ)‖ := by
      have hc1 : ‖(c₀ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hc₀_abs
      linarith [norm_sub_norm_le z (c₀ : ℂ)]
    have hnorm_div : 1.5 ≤ ‖(z - (c₀ : ℂ)) / (δ₀ : ℂ)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ₀]
      calc (1.5 : ℝ) ≤ 1.5 / δ₀ := le_div_self (by norm_num) hδ₀ hδ₀_le
        _ ≤ ‖z - (c₀ : ℂ)‖ / δ₀ := div_le_div_of_nonneg_right hnorm_sub hδ₀.le
    have hj := hnorm_div.trans (joukowskyOuterRadius_ge_norm _)
    rw [show b z = logPotential ω₀ z - Real.log (2 / δ₀) from rfl,
      logPotential_sub_log_two_div_eq hδ₀ z]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1.5) hj]
  let A : ℝ := (max (m - p₀ - ε + τ * Real.log 5) 0 + 1) / Real.log 1.5
  have hlog15 : 0 < Real.log 1.5 := Real.log_pos (by norm_num)
  have hA : 0 < A := by positivity
  let f : ℂ → ℝ := fun z ↦ (m - p₀ - ε) + A * b z
  have hf_cont : Continuous f := continuous_const.add (continuous_const.mul hb_cont)
  let U : Set ℂ := Metric.ball (0 : ℂ) 3 \ (Complex.ofReal '' I₀)
  have hU_open : IsOpen U :=
    isOpen_ball.sdiff (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset Set.sdiff_subset
  have hU_conn : IsPreconnected U :=
    isPreconnected_ball_sdiff_ofReal (by norm_num) hI_delta
  have hf_harm : HarmonicOnNhd f U :=
    (harmonicOnNhd_const _).add
      ((hb_harm.mono fun z (hz : z ∈ Metric.ball (0 : ℂ) 3 \ (Complex.ofReal '' I₀)) ↦
        hz.2).const_smul (c := A))
  obtain ⟨K, hKc, hKsub, hcap, hcov⟩ :=
    exists_compact_seq_zeroCap_le_weightedEquilibrium hτ hφ.isAdmissibleField
  obtain ⟨η, hη_m, hη_compl, hη_univ, hη_top, hη_lb⟩ :=
    exists_evansBarrier_of_compact_seq hKc hKsub hcap
  have hθ_ineq (θ : ℝ) (hθ : 0 < θ) : ∀ z ∈ U,
      (f z : EReal) - extLogPotential (eqm + ENNReal.ofReal θ • η) z ≤
        ((θ * Real.log 4 : ℝ) : EReal) := by
    let μθ : Measure ℝ := eqm + ENNReal.ofReal θ • η
    have : IsFiniteMeasure (ENNReal.ofReal θ • η) :=
      ⟨by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hμθ_compl : μθ deltaSetᶜ = 0 := by simp [μθ, heqm_compl, hη_compl]
    have hμθ_eq (z : ℂ) :
        extLogPotential μθ z = extLogPotential eqm z + ((θ : ℝ) : EReal) * extLogPotential η z :=
      add_mul_extLogPotential_nonneg heqm_compl hη_compl hθ z
    refine harmonic_sub_extLogPotential_le_of_frontier_le hU_open hU_bdd hU_conn hf_harm
      hμθ_compl (C := θ * Real.log 4) fun ξ hξ δ hδ ↦ ?_
    have hξ_mem : ξ ∈ frontier (Metric.ball (0 : ℂ) 3) ∪ (Complex.ofReal '' I₀) := by
      have hsub := frontier_inter_subset (Metric.ball (0 : ℂ) 3) (Complex.ofReal '' I₀)ᶜ
      rw [frontier_compl] at hsub
      rcases hsub hξ with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.frontier_subset h2)
    rcases hξ_mem with hξ_sph | ⟨x, hxI, rfl⟩
    · have hξ3 : ‖ξ‖ = 3 := by
        simpa [frontier_ball (0 : ℂ) (by norm_num : (3 : ℝ) ≠ 0), mem_sphere_zero_iff_norm]
          using hξ_sph
      have hnbd : Metric.ball ξ (1 / 2) ∈ 𝓝 ξ := ball_mem_nhds ξ (by norm_num)
      refine ⟨Metric.ball ξ (1 / 2), hnbd, fun z ⟨hzV, hzU⟩ ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hzV
      have hz_norm_lo : 2.5 ≤ ‖z‖ := by
        linarith [norm_sub_norm_le ξ z, norm_sub_rev ξ z]
      have hz3 : ‖z‖ < 3 := by simpa [U, Metric.mem_ball, dist_zero_right] using hzU.1
      have hz_norm_hi : ‖z‖ ≤ 4 := by linarith
      have hfz : f z ≤ -(τ * Real.log 5) := by
        have hle_b := hb_sph hz_norm_lo
        have hmul_b : A * b z ≤ A * (-Real.log 1.5) := mul_le_mul_of_nonneg_left hle_b hA.le
        have hA_cancel : A * (-Real.log 1.5) = -(max (m - p₀ - ε + τ * Real.log 5) 0 + 1) := by
          dsimp [A]; field_simp [hlog15.ne']
        dsimp [f]
        linarith [le_max_left (m - p₀ - ε + τ * Real.log 5) 0]
      have heqm_z : ((-(τ * Real.log 5) : ℝ) : EReal) ≤ extLogPotential eqm z := by
        simpa [heqm_real] using neg_mul_log_four_le_extLogPotential_of_ball heqm_compl hz_norm_hi
      have hη_z : ((-Real.log 4 : ℝ) : EReal) ≤ extLogPotential η z := by
        have h1 := hη_lb z
        have hlog_bd : Real.log (‖z‖ + 1) ≤ Real.log 4 :=
          Real.log_le_log (by positivity) (by linarith)
        exact ((EReal.coe_le_coe_iff.2 (neg_le_neg hlog_bd)).trans h1)
      have hμθ_lb : ((-(τ * Real.log 5) - θ * Real.log 4 : ℝ) : EReal) ≤
          extLogPotential μθ z := by
        rw [hμθ_eq z, sub_eq_add_neg, EReal.coe_add]
        refine add_le_add heqm_z ?_
        rw [show (-(θ * Real.log 4) : ℝ) = θ * (-Real.log 4) by ring]
        exact ereal_coe_mul_le_mul hθ hη_z
      have hsub_le : (f z : EReal) - extLogPotential μθ z ≤ ((θ * Real.log 4 : ℝ) : EReal) := by
        have hf_e : (f z : EReal) ≤ ((-(τ * Real.log 5) : ℝ) : EReal) :=
          EReal.coe_le_coe_iff.2 hfz
        calc (f z : EReal) - extLogPotential μθ z
            ≤ ((-(τ * Real.log 5) : ℝ) : EReal) -
                ((-(τ * Real.log 5) - θ * Real.log 4 : ℝ) : EReal) :=
              EReal.sub_le_sub hf_e hμθ_lb
          _ = ((θ * Real.log 4 : ℝ) : EReal) := by rw [← EReal.coe_sub]; congr 1; ring
      exact hsub_le.trans (EReal.coe_le_coe_iff.2 (by linarith))
    · have hf_ev : ∀ᶠ z in 𝓝 (x : ℂ), f z < f (x : ℂ) + δ / 2 :=
        hf_cont.continuousAt.tendsto (Iio_mem_nhds (by linarith))
      have hbot_eqm : ⊥ < extLogPotential eqm (x : ℂ) :=
        bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)
      have hη_x : ((-Real.log 4 : ℝ) : EReal) ≤ extLogPotential η (x : ℂ) := by
        have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact (mem_deltaSet_iff x).1 (hI_delta hxI)
        have hlog_bd : Real.log (‖(x : ℂ)‖ + 1) ≤ Real.log 4 :=
          Real.log_le_log (by positivity) (by linarith)
        exact (EReal.coe_le_coe_iff.2 (neg_le_neg hlog_bd)).trans (hη_lb (x : ℂ))
      have hlsc_μθ := lowerSemicontinuous_extLogPotential isCompact_deltaSet hμθ_compl
      have hlt_μθ : ((f (x : ℂ) - θ * Real.log 4 - δ / 2 : ℝ) : EReal) <
          extLogPotential μθ (x : ℂ) := by
        by_cases hK_mem : x ∈ ⋃ n : ℕ, K n
        · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hK_mem
          have htop : extLogPotential μθ (x : ℂ) = ⊤ := by
            rw [hμθ_eq (x : ℂ), hη_top n x hn, EReal.coe_mul_top_of_pos hθ,
              EReal.add_top_of_ne_bot hbot_eqm.ne']
          rw [htop]
          exact EReal.coe_lt_top _
        · have hx_ge : (m : EReal) ≤ extLogPotential eqm (x : ℂ) + φ x := by
            by_contra hnot; push Not at hnot
            apply hK_mem
            rw [hcov]
            exact ⟨hI_delta hxI, hnot⟩
          have hfx_eq : f (x : ℂ) = m - p₀ - ε := by
            dsimp [f]; rw [hb_zero hxI, mul_zero, add_zero]
          have heqm_lb : ((f (x : ℂ) : ℝ) : EReal) ≤ extLogPotential eqm (x : ℂ) := by
            rcases eq_or_ne (extLogPotential eqm (x : ℂ)) ⊤ with htop | hntop
            · rw [htop]; exact le_top
            · have hφ_lt := hI_φ x hxI
              have hφ_bot := (hφ_bot x (hI_delta hxI)).ne'
              set q := (extLogPotential eqm (x : ℂ)).toReal
              set p := (φ x).toReal
              have hq : extLogPotential eqm (x : ℂ) = (q : EReal) :=
                (EReal.coe_toReal hntop hbot_eqm.ne').symm
              have hp : φ x = (p : EReal) :=
                (EReal.coe_toReal (hφ_lt.trans (EReal.coe_lt_top _)).ne hφ_bot).symm
              rw [hq, hp, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx_ge
              rw [hp, EReal.coe_lt_coe_iff] at hφ_lt
              rw [hq, EReal.coe_le_coe_iff, hfx_eq]
              linarith
          have hlb_μθ : ((f (x : ℂ) - θ * Real.log 4 : ℝ) : EReal) ≤
              extLogPotential μθ (x : ℂ) := by
            rw [hμθ_eq (x : ℂ), sub_eq_add_neg, EReal.coe_add]
            refine add_le_add heqm_lb ?_
            rw [show (-(θ * Real.log 4) : ℝ) = θ * (-Real.log 4) by ring]
            exact ereal_coe_mul_le_mul hθ hη_x
          exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans_le hlb_μθ
      have hμθ_ev := hlsc_μθ (x : ℂ) ((f (x : ℂ) - θ * Real.log 4 - δ / 2 : ℝ) : EReal) hlt_μθ
      obtain ⟨V, hV, hV_sub⟩ := (hf_ev.and hμθ_ev).exists_mem
      refine ⟨V, hV, fun z ⟨hzV, _⟩ ↦ ?_⟩
      obtain ⟨hfz, hμz⟩ := hV_sub z hzV
      have hbot_z : ⊥ < extLogPotential μθ z :=
        bot_lt_extLogPotential_of_compact isCompact_deltaSet hμθ_compl z
      rcases eq_or_ne (extLogPotential μθ z) ⊤ with htop | hntop
      · rw [htop]; simp
      · set v := (extLogPotential μθ z).toReal
        have hv : extLogPotential μθ z = (v : EReal) := (EReal.coe_toReal hntop hbot_z.ne').symm
        change ((f (x : ℂ) - θ * Real.log 4 - δ / 2 : ℝ) : EReal) < extLogPotential μθ z at hμz
        rw [hv, EReal.coe_lt_coe_iff] at hμz
        rw [hv, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
  obtain ⟨r₂, hr₂_pos, hr₂_cont⟩ := Metric.continuousAt_iff.1 hf_cont.continuousAt ε hε
  let r₃ : ℝ := min r₂ (1 / 2)
  have hr₃_pos : 0 < r₃ := lt_min hr₂_pos (by norm_num)
  have hB_sub : Metric.ball (x₀ : ℂ) r₃ ⊆ Metric.ball (0 : ℂ) 3 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hx1 : ‖(x₀ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact (mem_deltaSet_iff x₀).1 hx₀
    have htri := norm_sub_norm_le z (x₀ : ℂ)
    have hr3_le : r₃ ≤ 1 / 2 := min_le_right r₂ (1 / 2 : ℝ)
    linarith
  have hB_ae_U : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball (x₀ : ℂ) r₃)), z ∈ U := by
    have him : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball (x₀ : ℂ) r₃)), z.im ≠ 0 := by
      refine ae_restrict_of_ae ?_
      have hpre : Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ ({0} : Set ℝ)) =
          {z : ℂ | z.im = 0} := by ext z; simp
      have hnull : volume {z : ℂ | z.im = 0} = 0 := by
        rw [← hpre, Complex.volume_preserving_equiv_real_prod.measure_preimage
          (MeasurableSet.univ.prod (measurableSet_singleton 0)).nullMeasurableSet,
          Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]
      rwa [ae_iff, show {z : ℂ | ¬ z.im ≠ 0} = {z : ℂ | z.im = 0} by ext; simp]
    filter_upwards [ae_restrict_mem measurableSet_ball, him] with z hz hzim
    refine ⟨hB_sub hz, fun ⟨t, _, heq⟩ ↦ hzim (by rw [← heq]; simp)⟩
  have hae_le : ∀ᵐ z : ℂ ∂(volume.restrict (Metric.ball (x₀ : ℂ) r₃)),
      f z ≤ logPotential eqm z := by
    filter_upwards [hB_ae_U,
      ae_extLogPotential_lt_top_ball heqm_compl (z₀ := (x₀ : ℂ)) (r := r₃),
      ae_extLogPotential_lt_top_ball hη_compl (z₀ := (x₀ : ℂ)) (r := r₃)] with z hzU hlt_e hlt_η
    obtain ⟨_, _, heq_e⟩ :=
      extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet heqm_compl hlt_e
    obtain ⟨_, _, heq_η⟩ :=
      extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet hη_compl hlt_η
    have hbd_k (k : ℕ) :
        f z ≤ logPotential eqm z + ((k : ℝ) + 1)⁻¹ * (logPotential η z + Real.log 4) := by
      have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hineq := hθ_ineq ((k : ℝ) + 1)⁻¹ hk_pos z hzU
      rw [add_mul_extLogPotential_nonneg heqm_compl hη_compl hk_pos z, heq_e, heq_η,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hineq
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ logPotential eqm z +
        ((k : ℝ) + 1)⁻¹ * (logPotential η z + Real.log 4)) atTop (𝓝 (logPotential eqm z)) := by
      have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
          tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := logPotential eqm z)).add
        (h0.mul tendsto_const_nhds)
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbd_k
  have hint_f : IntegrableOn f (Metric.ball (x₀ : ℂ) r₃) volume :=
    (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall (x₀ : ℂ) r₃)).mono_set
      Metric.ball_subset_closedBall
  have hint_e : IntegrableOn (logPotential eqm) (Metric.ball (x₀ : ℂ) r₃) volume :=
    integrableOn_logPotential_ball heqm_compl
  have hpos_vol : 0 < volume.real (Metric.ball (x₀ : ℂ) r₃) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hr₃_pos).ne' measure_ball_lt_top.ne
  have havg_le : ⨍ z in Metric.ball (x₀ : ℂ) r₃, f z ∂volume ≤
      ⨍ z in Metric.ball (x₀ : ℂ) r₃, logPotential eqm z ∂volume := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hint_f hint_e hae_le) (by positivity)
  have hpot_avg := setAverage_ball_logPotential_le heqm_compl hr₃_pos (z₀ := (x₀ : ℂ))
  obtain ⟨_, _, heq_x₀⟩ :=
    extLogPotential_eq_coe_logPotential_of_lt_top isCompact_deltaSet heqm_compl
      (by rw [hq₀]; exact EReal.coe_lt_top q₀)
  rw [heq_x₀, EReal.coe_le_coe_iff] at hpot_avg
  have havg_f : m - p₀ - 2 * ε ≤ ⨍ z in Metric.ball (x₀ : ℂ) r₃, f z ∂volume := by
    rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hpos_vol]
    have hconst : ∫ _z in Metric.ball (x₀ : ℂ) r₃, (m - p₀ - 2 * ε) ∂volume =
        volume.real (Metric.ball (x₀ : ℂ) r₃) * (m - p₀ - 2 * ε) := by
      rw [setIntegral_const, smul_eq_mul]
    rw [← hconst]
    have hint_c : IntegrableOn (fun _z : ℂ ↦ m - p₀ - 2 * ε) (Metric.ball (x₀ : ℂ) r₃) volume :=
      (continuousOn_const.integrableOn_compact (isCompact_closedBall (x₀ : ℂ) r₃)).mono_set
        Metric.ball_subset_closedBall
    refine integral_mono_ae hint_c hint_f ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz' : dist z (x₀ : ℂ) < r₂ :=
      lt_of_lt_of_le (Metric.mem_ball.1 hz) (min_le_left r₂ (1 / 2))
    have hdist : |f z - f (x₀ : ℂ)| < ε := hr₂_cont hz'
    have hfx₀ : f (x₀ : ℂ) = m - p₀ - ε := by
      dsimp [f]; rw [hb_zero hx₀_I, mul_zero, add_zero]
    linarith [(abs_lt.1 hdist).1]
  have hq₀_eq : logPotential eqm (x₀ : ℂ) = q₀ := by
    rw [← EReal.coe_eq_coe_iff, ← heq_x₀, hq₀]
  rw [hq₀_eq] at hpot_avg
  dsimp only [ε] at havg_f hlt_real
  linarith

/-- Equality holds everywhere on `(weightedEquilibriumMeasure τ φ).support` for continuous fields:
`U^λ(x) + φ(x) = eqConstant τ φ`. -/
theorem extLogPotential_weightedEquilibrium_add_field_eq_on_support {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsContinuousField φ) :
    ∀ x ∈ (weightedEquilibriumMeasure τ φ).support,
      extLogPotential (weightedEquilibriumMeasure τ φ) (x : ℂ) + φ x =
        (eqConstant τ φ : EReal) := fun x hx ↦
  le_antisymm
    (extLogPotential_weightedEquilibrium_add_field_le_on_support hτ hφ.isAdmissibleField x hx)
    (eqConstant_le_extLogPotential_add_field_on_deltaSet hτ hφ
      ((isMassSupported_weightedEquilibriumMeasure hτ hφ.isAdmissibleField).support_subset
        isClosed_deltaSet hx))

/-- **Global continuity of the equilibrium potential**: for `τ > 0` and `IsContinuousField φ`,
`logPotential (weightedEquilibriumMeasure τ φ)` is continuous everywhere on `ℂ` and equals
`extLogPotential` everywhere. -/
theorem continuous_logPotential_weightedEquilibrium {τ : ℝ} (hτ : 0 < τ)
    {φ : ℝ → EReal} (hφ : IsContinuousField φ) :
    Continuous (logPotential (weightedEquilibriumMeasure τ φ)) ∧
      ∀ z : ℂ, extLogPotential (weightedEquilibriumMeasure τ φ) z =
        (logPotential (weightedEquilibriumMeasure τ φ) z : EReal) := by
  set eqm := weightedEquilibriumMeasure τ φ
  obtain ⟨hφ_cont, hφ_bot, _⟩ := (isContinuousField_iff φ).1 hφ
  have heqm_supp := isMassSupported_weightedEquilibriumMeasure hτ hφ.isAdmissibleField
  obtain ⟨_, _, _, heqm_compl⟩ := (isMassSupported_iff τ eqm deltaSet).1 heqm_supp
  let S : Set ℝ := eqm.support
  have hS_sub : S ⊆ deltaSet := heqm_supp.support_subset isClosed_deltaSet
  have hS_comp : IsCompact S :=
    isCompact_deltaSet.of_isClosed_subset Measure.isClosed_support hS_sub
  have hS_supp : eqm Sᶜ = 0 := Measure.measure_compl_support
  have hfin_on_S : ∀ x ∈ S, extLogPotential eqm (x : ℂ) < ⊤ ∧ φ x < ⊤ := fun x hx ↦ by
    have heq := extLogPotential_weightedEquilibrium_add_field_eq_on_support hτ hφ x hx
    have hbot_l := (bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)).ne'
    have hbot_φ := (hφ_bot x (hS_sub hx)).ne'
    refine ⟨?_, ?_⟩
    · by_contra hnot
      have htop : extLogPotential eqm (x : ℂ) = ⊤ := top_le_iff.1 (not_lt.1 hnot)
      rw [htop, EReal.top_add_of_ne_bot hbot_φ] at heq
      exact EReal.top_ne_coe _ heq
    · by_contra hnot
      have htop : φ x = ⊤ := top_le_iff.1 (not_lt.1 hnot)
      rw [htop, EReal.add_top_of_ne_bot hbot_l] at heq
      exact EReal.top_ne_coe _ heq
  have hcont_φ : ContinuousOn (fun x : ℝ ↦ (φ x).toReal) S := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set p : ℝ := (φ x).toReal
    have hp : φ x = (p : EReal) :=
      (EReal.coe_toReal (hfin_on_S x hx).2.ne (hφ_bot x (hS_sub hx)).ne').symm
    have hlo : ∀ᶠ y in 𝓝[deltaSet] x, ((p - ε : ℝ) : EReal) < φ y :=
      (hφ_cont x (hS_sub hx)).eventually (Ioi_mem_nhds (by
        rw [hp, EReal.coe_lt_coe_iff]; linarith : ((p - ε : ℝ) : EReal) < φ x))
    have hhi : ∀ᶠ y in 𝓝[deltaSet] x, φ y < ((p + ε : ℝ) : EReal) :=
      (hφ_cont x (hS_sub hx)).eventually (Iio_mem_nhds (by
        rw [hp, EReal.coe_lt_coe_iff]; linarith : φ x < ((p + ε : ℝ) : EReal)))
    have hmem := (nhdsWithin_mono x hS_sub) (hlo.and hhi)
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    refine ⟨δ, hδ, fun y hyS hy_dist ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hδ_sub ⟨hy_dist, hyS⟩
    have hy_eq : φ y = ((φ y).toReal : EReal) :=
      (EReal.coe_toReal (hfin_on_S y hyS).2.ne (hφ_bot y (hS_sub hyS)).ne').symm
    rw [hy_eq, EReal.coe_lt_coe_iff] at h1 h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have heq_on : Set.EqOn (fun x : ℝ ↦ (extLogPotential eqm (x : ℂ)).toReal)
      (fun x : ℝ ↦ eqConstant τ φ - (φ x).toReal) S := fun x hx ↦ by
    have hsum := extLogPotential_weightedEquilibrium_add_field_eq_on_support hτ hφ x hx
    have hbot_l := (bot_lt_extLogPotential_of_compact isCompact_deltaSet heqm_compl (x : ℂ)).ne'
    have hbot_φ := (hφ_bot x (hS_sub hx)).ne'
    rw [← EReal.coe_toReal (hfin_on_S x hx).1.ne hbot_l,
      ← EReal.coe_toReal (hfin_on_S x hx).2.ne hbot_φ, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at hsum
    linarith
  have hcont_pot : ContinuousOn (fun x : ℝ ↦ (extLogPotential eqm (x : ℂ)).toReal) S :=
    (continuousOn_const.sub hcont_φ).congr heq_on
  exact continuous_logPotential_of_continuousOn_support hS_comp hS_sub hS_supp
    (fun x hx ↦ (hfin_on_S x hx).1) hcont_pot

end Papers.arxiv_2501_09199
