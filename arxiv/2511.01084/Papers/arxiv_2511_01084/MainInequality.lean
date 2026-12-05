module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Gjokaj, David Kalaj, Djordjije
   Vujadinovic, "On generalized M. Riesz conjugate function theorem for harmonic mappings",
   arXiv:2511.01084, https://arxiv.org/abs/2511.01084. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.QuasiRadialLimit
public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2511_01084.Defs
public import Papers.arxiv_2511_01084.HardyBoundary

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Papers.arxiv_2511_01084.PointwiseMain
import Papers.arxiv_2511_01084.Subharmonic

/-!
# Main Generalized M. Riesz Inequality, Non-Attainment, and Corollaries

This module proves the main inequality and equality non-attainment of Theorem 1.1, the generalized
argument condition and counterexample of Remark 1.2, the special cases of Kalaj (`c = 1`) and
Verbitsky (`g = h, c = 1`), and the analytic/co-analytic Fourier projection reformulation from
Gjokaj–Kalaj–Vujadinovic (`arXiv:2511.01084`).

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2511_01084

open Real Complex Set Metric Filter MeasureTheory
open scoped Topology ENNReal

public section

/-! ### Main inequality on circles and Hardy space membership -/

/-- Circle-mean form of Theorem 1.1 under the generalized argument condition of Remark 1.2
(`KVGJ.tex:408-414`): for `p ≥ 2`, `c > 0`, holomorphic `g, h` on `Metric.ball 0 1` satisfying
`SatisfiesAngleCond p (g 0 * h 0)`, and `r ∈ (0, 1)`, the weighted circle mean is bounded by
`a_const p c ^ p` times the `p`-th radial mean of `g + star ∘ h`. -/
theorem theorem_kao_circle_of_angleCond {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) {g h : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hang : SatisfiesAngleCond p (g 0 * h 0)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ θ, (‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 +
        c * ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ≤
      a_const p c ^ p * Complex.DiskHardySpace.radialMean p (fun z ↦ g z + star (h z)) r := by
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hcg := continuous_radialSlice hg.continuousOn hr.1.le hr.2
  have hch := continuous_radialSlice hh.continuousOn hr.1.le hr.2
  have hint_lhs : Integrable
      (fun θ ↦ (‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 +
        c * ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2)) μ :=
    integrable_of_continuous_circle
      (((hcg.norm.pow 2).add (continuous_const.mul (hch.norm.pow 2))).rpow_const
        (fun _ ↦ Or.inr (by linarith)))
  have hint_sum : Integrable
      (fun θ ↦ a_const p c ^ p *
        ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
          star (h ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p) μ :=
    integrable_of_continuous_circle
      (continuous_const.mul
        ((hcg.add (continuous_star.comp hch)).norm.rpow_const (fun _ ↦ Or.inr (by linarith))))
  have hint_G : Integrable
      (fun θ ↦ b_const p c *
        G_kernel p (g ((r : ℂ) * PolydiscHardyCore.circleChar θ))
          (h ((r : ℂ) * PolydiscHardyCore.circleChar θ))) μ := by
    refine integrable_of_continuous_circle (continuous_const.mul ?_)
    have heq : (fun θ ↦ G_kernel p (g ((r : ℂ) * PolydiscHardyCore.circleChar θ))
        (h ((r : ℂ) * PolydiscHardyCore.circleChar θ))) =
      fun θ ↦ Psi p (g ((r : ℂ) * PolydiscHardyCore.circleChar θ) *
        h ((r : ℂ) * PolydiscHardyCore.circleChar θ)) := funext fun θ ↦ G_kernel_def p _ _
    rw [heq]
    exact (continuous_Psi hp).comp (hcg.mul hch)
  have hmono :
      ∫ θ, (‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 +
          c * ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2) ∂μ ≤
        ∫ θ, (a_const p c ^ p *
          ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
            star (h ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p -
          b_const p c *
            G_kernel p (g ((r : ℂ) * PolydiscHardyCore.circleChar θ))
              (h ((r : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ :=
    integral_mono hint_lhs (hint_sum.sub hint_G) fun θ ↦ lemma_medium hp hc _ _
  rw [integral_sub hint_sum hint_G, integral_const_mul, integral_const_mul] at hmono
  have hrm : Complex.DiskHardySpace.radialMean p (fun z ↦ g z + star (h z)) r =
      ∫ θ, ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ) +
        star (h ((r : ℂ) * PolydiscHardyCore.circleChar θ))‖ ^ p ∂μ :=
    Complex.DiskHardySpace.radialMean_def p (fun z ↦ g z + star (h z)) r
  rw [← hrm, integral_unitCircleMeasure_eq_circleAverage
    (fun z ↦ G_kernel p (g z) (h z)) r] at hmono
  have hG_nonneg : 0 ≤ Real.circleAverage (fun z ↦ G_kernel p (g z) (h z)) 0 r := by
    have h0 : 0 ≤ G_kernel p (g 0) (h 0) := by
      rw [G_kernel_def]
      exact Psi_nonneg_of_satisfiesAngleCond hp hang
    exact h0.trans (G_kernel_zero_le_circleAverage hp hg hh hr.1 hr.2)
  have hb_pos : 0 < b_const p c := b_const_pos_of_ge_two hp hc
  linarith [mul_nonneg hb_pos.le hG_nonneg]

/-- If `f = g + star ∘ h` belongs to the harmonic Hardy space `MemHarmonicHardySpace p g h`
with `p ≥ 2` and `SatisfiesAngleCond p (g 0 * h 0)`, then both analytic parts `g` and `h`
belong to the holomorphic Hardy space `H^p`. -/
theorem satisfiesHardyBound_of_memHarmonicHardySpace {p : ℝ} (hp : 2 ≤ p) {g h : ℂ → ℂ}
    (hf : MemHarmonicHardySpace p g h) (hang : SatisfiesAngleCond p (g 0 * h 0)) :
    Complex.DiskHardySpace.SatisfiesHardyBound p g ∧
      Complex.DiskHardySpace.SatisfiesHardyBound p h := by
  obtain ⟨hg, hh, M, hM⟩ := (memHarmonicHardySpace_iff p g h).mp hf
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hcircle : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Complex.DiskHardySpace.radialMean p g r ≤ a_const p 1 ^ p * M ∧
      Complex.DiskHardySpace.radialMean p h r ≤ a_const p 1 ^ p * M := by
    intro r hr
    have hcg := continuous_radialSlice hg.continuousOn hr.1.le hr.2
    have hch := continuous_radialSlice hh.continuousOn hr.1.le hr.2
    have hint_g : Integrable
        (fun θ ↦ ‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) μ :=
      integrable_of_continuous_circle (hcg.norm.rpow_const (fun _ ↦ Or.inr (by linarith)))
    have hint_h : Integrable
        (fun θ ↦ ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p) μ :=
      integrable_of_continuous_circle (hch.norm.rpow_const (fun _ ↦ Or.inr (by linarith)))
    have hint_w : Integrable
        (fun θ ↦ (‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 +
          1 * ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2)) μ :=
      integrable_of_continuous_circle
        (((hcg.norm.pow 2).add (continuous_const.mul (hch.norm.pow 2))).rpow_const
          (fun _ ↦ Or.inr (by linarith)))
    have hkao := theorem_kao_circle_of_angleCond hp zero_lt_one hg hh hang hr
    have hMr := hM r ⟨hr.1.le, hr.2⟩
    have ha_nonneg : 0 ≤ a_const p 1 ^ p :=
      Real.rpow_nonneg (a_const_pos hp zero_lt_one).le p
    have hbound :
        ∫ θ, (‖g ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2 +
            1 * ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2) ∂μ ≤
          a_const p 1 ^ p * M :=
      hkao.trans (mul_le_mul_of_nonneg_left hMr ha_nonneg)
    constructor
    · rw [Complex.DiskHardySpace.radialMean_def]
      exact (integral_mono hint_g hint_w fun θ ↦
        norm_rpow_le_weighted_sq_rpow_left hp zero_lt_one _ _).trans hbound
    · rw [Complex.DiskHardySpace.radialMean_def]
      refine (integral_mono hint_h hint_w fun θ ↦ ?_).trans hbound
      have hpow : ‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ p =
          (‖h ((r : ℂ) * PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [hpow, one_mul]
      exact Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
  constructor
  · refine ⟨max (‖g 0‖ ^ p) (a_const p 1 ^ p * M), fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [Complex.DiskHardySpace.radialMean_def]
      simp only [Complex.ofReal_zero, zero_mul, integral_const, probReal_univ, one_smul]
      exact le_max_left _ _
    · exact (hcircle r ⟨hr0, hr.2⟩).1.trans (le_max_right _ _)
  · refine ⟨max (‖h 0‖ ^ p) (a_const p 1 ^ p * M), fun r hr ↦ ?_⟩
    rcases eq_or_lt_of_le hr.1 with rfl | hr0
    · rw [Complex.DiskHardySpace.radialMean_def]
      simp only [Complex.ofReal_zero, zero_mul, integral_const, probReal_univ, one_smul]
      exact le_max_left _ _
    · exact (hcircle r ⟨hr0, hr.2⟩).2.trans (le_max_right _ _)

/-! ### Boundary `L^p(T)` inequalities (Theorem 1.1 and Remark 1.2) -/

/-- The `p`-th power boundary `L^p(T)` inequality under the generalized argument condition of
Remark 1.2 (`KVGJ.tex:300-312`). -/
theorem theorem_kao_boundary_rpow_of_angleCond {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    (gH hH : Complex.DiskHardySpace p) (hang : SatisfiesAngleCond p (gH 0 * hH 0)) :
    (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ≤
      a_const p c ^ p *
        ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set rseq : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  set F : ℂ → ℂ → ℝ := fun z w ↦ (‖z‖ ^ 2 + c * ‖w‖ ^ 2) ^ (p / 2)
  have hF_nonneg : ∀ z w : ℂ, 0 ≤ F z w := fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hF_cont : Continuous (fun zw : ℂ × ℂ ↦ F zw.1 zw.2) :=
    (((continuous_norm.comp continuous_fst).pow 2).add
      (continuous_const.mul ((continuous_norm.comp continuous_snd).pow 2))).rpow_const
      (fun _ ↦ Or.inr (by linarith))
  have hfatou :
      ∫⁻ θ, ENNReal.ofReal (F (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ)) ∂μ ≤
        liminf (fun n : ℕ ↦
          ∫⁻ θ, ENNReal.ofReal (F (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ) atTop := by
    have hae_eq :
        (fun θ ↦ ENNReal.ofReal (F (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ))) =ᵐ[μ]
        (fun θ ↦ liminf (fun n : ℕ ↦
          ENNReal.ofReal (F (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
            (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)))) atTop) := by
      filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit gH,
        Complex.DiskHardySpace.ae_tendsto_radialLimit hH] with θ hgθ hhθ
      have hpair : Tendsto
          (fun n : ℕ ↦ (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ),
            hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ)))
          atTop
          (𝓝 (Complex.DiskHardySpace.radialLimit gH θ,
            Complex.DiskHardySpace.radialLimit hH θ)) :=
        (hgθ.comp tendsto_seq_nhdsLT_one).prodMk_nhds (hhθ.comp tendsto_seq_nhdsLT_one)
      exact ((ENNReal.continuous_ofReal.tendsto _).comp
        ((hF_cont.tendsto _).comp hpair)).liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    refine lintegral_liminf_le' fun n ↦ ?_
    have hr := seq_mem_Ioo n
    exact (ENNReal.continuous_ofReal.comp
      (hF_cont.comp ((continuous_radialSlice gH.continuousOn hr.1.le hr.2).prodMk
        (continuous_radialSlice hH.continuousOn hr.1.le hr.2)))).aemeasurable
  have hupper : ∀ n : ℕ,
      ∫⁻ θ, ENNReal.ofReal (F (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ ≤
        ENNReal.ofReal (a_const p c ^ p *
          Complex.DiskHardySpace.radialMean p (fun z ↦ gH z + star (hH z)) (rseq n)) := by
    intro n
    have hr := seq_mem_Ioo n
    have hint_n : Integrable
        (fun θ ↦ F (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
          (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) μ :=
      integrable_of_continuous_circle
        (hF_cont.comp ((continuous_radialSlice gH.continuousOn hr.1.le hr.2).prodMk
          (continuous_radialSlice hH.continuousOn hr.1.le hr.2)))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_n
      (Filter.Eventually.of_forall fun _ ↦ hF_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal
      (theorem_kao_circle_of_angleCond hp hc gH.differentiableOn hH.differentiableOn hang hr)
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (a_const p c ^ p *
        Complex.DiskHardySpace.radialMean p (fun z ↦ gH z + star (hH z)) (rseq n)))
      atTop
      (𝓝 (ENNReal.ofReal (a_const p c ^ p *
        ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p ∂μ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      (((tendsto_radialMean_add_star hp gH hH).comp tendsto_seq_nhdsLT_one).const_mul _)
  have hofReal_le :
      ENNReal.ofReal (∫ θ, F (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ) ∂μ) ≤
        ENNReal.ofReal (a_const p c ^ p *
          ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
            star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_weighted_sq_radialLimit hp hc gH hH)
      (Filter.Eventually.of_forall fun _ ↦ hF_nonneg _ _)]
    calc
      ∫⁻ θ, ENNReal.ofReal (F (Complex.DiskHardySpace.radialLimit gH θ)
          (Complex.DiskHardySpace.radialLimit hH θ)) ∂μ
        ≤ liminf (fun n : ℕ ↦
            ∫⁻ θ, ENNReal.ofReal (F (gH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))
              (hH ((rseq n : ℂ) * PolydiscHardyCore.circleChar θ))) ∂μ) atTop := hfatou
      _ ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (a_const p c ^ p *
            Complex.DiskHardySpace.radialMean p (fun z ↦ gH z + star (hH z)) (rseq n))) atTop :=
          liminf_le_liminf (Filter.Eventually.of_forall hupper)
      _ = ENNReal.ofReal (a_const p c ^ p *
            ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
              star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p ∂μ) :=
          hlim_rhs.liminf_eq
  have hrhs_nonneg : 0 ≤ a_const p c ^ p *
      ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
        star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p ∂μ :=
    mul_nonneg (Real.rpow_nonneg (a_const_pos hp hc).le p)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nonneg).mp hofReal_le

/-- Remark 1.2 (`KVGJ.tex:300-312`): boundary `L^p(T)` generalized M. Riesz inequality under the
extended argument condition `SatisfiesAngleCond p (gH 0 * hH 0)`. -/
theorem theorem_kao_boundary_of_angleCond {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    (gH hH : Complex.DiskHardySpace p) (hang : SatisfiesAngleCond p (gH 0 * hH 0)) :
    (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) ≤
      a_const p c *
        (∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < a_const p c := a_const_pos hp hc
  have hlhs_nonneg : 0 ≤ ∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
      c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
      ∂PolydiscHardyCore.unitCircleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hrhs_nonneg : 0 ≤ ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
      star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
      ∂PolydiscHardyCore.unitCircleMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hrpow := Real.rpow_le_rpow hlhs_nonneg
    (theorem_kao_boundary_rpow_of_angleCond hp hc gH hH hang) (one_div_nonneg.mpr hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg ha0.le p) hrhs_nonneg,
    ← Real.rpow_mul ha0.le, mul_one_div_cancel hp0.ne', Real.rpow_one] at hrpow
  exact hrpow

/-- Theorem 1.1 (`KVGJ.tex:291-297`) for `gH, hH : Complex.DiskHardySpace p` with
`(gH 0 * hH 0).re = 0`. -/
theorem theorem_kao_ineq_diskHardy {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    (gH hH : Complex.DiskHardySpace p) (hre : (gH 0 * hH 0).re = 0) :
    (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) ≤
      a_const p c *
        (∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) :=
  theorem_kao_boundary_of_angleCond hp hc gH hH (satisfiesAngleCond_of_re_eq_zero hp hre)

/-- Theorem 1.1 (`KVGJ.tex:291-297`, eq. (1.9)) stated directly for a harmonic Hardy function
`f = g + star ∘ h` with `MemHarmonicHardySpace p g h` and `(g 0 * h 0).re = 0`. -/
theorem theorem_kao_ineq {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c) {g h : ℂ → ℂ}
    (hf : MemHarmonicHardySpace p g h) (hre : (g 0 * h 0).re = 0) :
    let hf' := (memHarmonicHardySpace_iff p g h).mp hf
    let hbounds := satisfiesHardyBound_of_memHarmonicHardySpace hp hf
      (satisfiesAngleCond_of_re_eq_zero hp hre)
    let gH := Complex.DiskHardySpace.mkOfDifferentiableOn g hf'.1 hbounds.1
    let hH := Complex.DiskHardySpace.mkOfDifferentiableOn h hf'.2.1 hbounds.2
    (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) ≤
      a_const p c *
        (∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
  intro hf' hbounds gH hH
  have hre' : (gH 0 * hH 0).re = 0 := by
    have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hf'.1 hbounds.1 h0,
      Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem hf'.2.1 hbounds.2 h0]
    exact hre
  exact theorem_kao_ineq_diskHardy hp hc gH hH hre'

/-! ### Non-attainment of equality for all `p > 2` (Theorem 1.1) -/

/-- Theorem 1.1 (`KVGJ.tex:298`): for `p > 2`, `c > 0`, and `gH, hH : Complex.DiskHardySpace p`
with `(gH 0 * hH 0).re = 0`, equality in the boundary `L^p(T)` inequality holds only when
`gH` and `hH` vanish identically on the unit disk. -/
theorem theorem_kao_no_equality {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (gH hH : Complex.DiskHardySpace p) (hre : (gH 0 * hH 0).re = 0)
    (heq : (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) =
      a_const p c *
        (∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p)) :
    (∀ z ∈ Metric.ball (0 : ℂ) 1, gH z = 0) ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, hH z = 0) := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hp0 : 0 < p := by linarith
  have ha0 : 0 < a_const p c := a_const_pos hp.le hc
  have hb0 : 0 < b_const p c := b_const_pos hp hc
  set g_bdy := Complex.DiskHardySpace.radialLimit gH
  set h_bdy := Complex.DiskHardySpace.radialLimit hH
  have hlhs_nonneg : 0 ≤ ∫ θ, (‖g_bdy θ‖ ^ 2 + c * ‖h_bdy θ‖ ^ 2) ^ (p / 2) ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
  have hrhs_nonneg : 0 ≤ ∫ θ, ‖g_bdy θ + star (h_bdy θ)‖ ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have heq_p :
      ∫ θ, (‖g_bdy θ‖ ^ 2 + c * ‖h_bdy θ‖ ^ 2) ^ (p / 2) ∂μ =
        a_const p c ^ p * ∫ θ, ‖g_bdy θ + star (h_bdy θ)‖ ^ p ∂μ := by
    have hpow := congrArg (fun x : ℝ ↦ x ^ p) heq
    rw [← Real.rpow_mul hlhs_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow ha0.le (Real.rpow_nonneg hrhs_nonneg _),
      ← Real.rpow_mul hrhs_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact hpow
  have hG_int_nonneg : 0 ≤ ∫ θ, G_kernel p (g_bdy θ) (h_bdy θ) ∂μ := by
    have h0 : 0 ≤ G_kernel p (gH 0) (hH 0) := by
      rw [G_kernel_def]
      exact Psi_nonneg_of_satisfiesAngleCond hp.le (satisfiesAngleCond_of_re_eq_zero hp.le hre)
    exact h0.trans (G_kernel_zero_le_integral_radialLimit hp.le gH hH)
  set D : AddCircle (1 : ℝ) → ℝ := fun θ ↦
    a_const p c ^ p * ‖g_bdy θ + star (h_bdy θ)‖ ^ p -
      b_const p c * G_kernel p (g_bdy θ) (h_bdy θ) -
      (‖g_bdy θ‖ ^ 2 + c * ‖h_bdy θ‖ ^ 2) ^ (p / 2)
  have hD_nonneg : ∀ θ, 0 ≤ D θ := fun θ ↦ by
    simp only [D]
    linarith [lemma_medium hp.le hc (g_bdy θ) (h_bdy θ)]
  have hint1 : Integrable (fun θ ↦ a_const p c ^ p * ‖g_bdy θ + star (h_bdy θ)‖ ^ p) μ :=
    (integrable_norm_add_star_radialLimit_rpow hp.le gH hH).const_mul _
  have hint2 : Integrable (fun θ ↦ b_const p c * G_kernel p (g_bdy θ) (h_bdy θ)) μ :=
    (integrable_G_kernel_radialLimit hp.le gH hH).const_mul _
  have hint12 : Integrable
      (fun θ ↦ a_const p c ^ p * ‖g_bdy θ + star (h_bdy θ)‖ ^ p -
        b_const p c * G_kernel p (g_bdy θ) (h_bdy θ)) μ :=
    hint1.sub hint2
  have hint3 : Integrable (fun θ ↦ (‖g_bdy θ‖ ^ 2 + c * ‖h_bdy θ‖ ^ 2) ^ (p / 2)) μ :=
    integrable_weighted_sq_radialLimit hp.le hc gH hH
  have hD_int : Integrable D μ := hint12.sub hint3
  have hD_int_zero : ∫ θ, D θ ∂μ = 0 := by
    have hle : ∫ θ, D θ ∂μ ≤ 0 := by
      simp only [D]
      rw [integral_sub hint12 hint3, integral_sub hint1 hint2,
        integral_const_mul, integral_const_mul]
      nlinarith [heq_p, mul_nonneg hb0.le hG_int_nonneg]
    exact le_antisymm hle (integral_nonneg hD_nonneg)
  have hD_ae : D =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hD_nonneg hD_int).mp hD_int_zero
  have hae_eq : ∀ᵐ θ ∂μ,
      (g_bdy θ = 0 ∧ h_bdy θ = 0) ∨
        (g_bdy θ ≠ 0 ∧ h_bdy θ ≠ 0 ∧ ‖g_bdy θ‖ = R_const p c * ‖h_bdy θ‖ ∧
          |Complex.arg (g_bdy θ * h_bdy θ)| = Real.pi - Real.pi / p) := by
    filter_upwards [hD_ae] with θ hθ
    simp only [Pi.zero_apply, D] at hθ
    exact (lemma_medium_eq_iff hp hc (g_bdy θ) (h_bdy θ)).mp (by linarith)
  have hae_neg_re : ∀ᵐ θ ∂μ,
      (-(g_bdy θ * h_bdy θ)).re = Real.cos (Real.pi / p) * ‖g_bdy θ * h_bdy θ‖ := by
    filter_upwards [hae_eq] with θ hθ
    rcases hθ with ⟨hg0, hh0⟩ | ⟨hg0, hh0, _, harg⟩
    · simp [hg0, hh0]
    · set w := g_bdy θ * h_bdy θ
      have hw : w ≠ 0 := mul_ne_zero hg0 hh0
      have hre_w : w.re = ‖w‖ * Real.cos (Complex.arg w) := by
        have hcos := Complex.cos_arg hw
        have hnorm : ‖w‖ ≠ 0 := (norm_pos_iff.mpr hw).ne'
        rw [hcos, mul_div_cancel₀ _ hnorm]
      rw [Complex.neg_re, hre_w, ← Real.cos_abs, harg, Real.cos_pi_sub]
      ring
  have hprod_int : Integrable (fun θ ↦ g_bdy θ * h_bdy θ) μ := by
    have h2q : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      exact ENNReal.ofReal_le_ofReal hp.le
    exact ((Complex.DiskHardySpace.memLp_radialLimit gH).mono_exponent h2q).integrable_mul
      ((Complex.DiskHardySpace.memLp_radialLimit hH).mono_exponent h2q)
  have hint_neg_re : ∫ θ, (-(g_bdy θ * h_bdy θ)).re ∂μ = 0 := by
    have hcomm : (∫ θ, g_bdy θ * h_bdy θ ∂μ).re = ∫ θ, (g_bdy θ * h_bdy θ).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hprod_int).symm
    have hmean := integral_radialLimit_mul_eq_zero_eval hp.le gH hH
    have h1 : ∫ θ, (g_bdy θ * h_bdy θ).re ∂μ = 0 := by
      rw [← hcomm, hmean]
      exact hre
    have h2 : ∫ θ, (-(g_bdy θ * h_bdy θ)).re ∂μ = -(∫ θ, (g_bdy θ * h_bdy θ).re ∂μ) := by
      simp only [Complex.neg_re, integral_neg]
    rw [h2, h1, neg_zero]
  have hcos_pos : 0 < Real.cos (Real.pi / p) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hp0], ?_⟩
    rw [div_lt_div_iff₀ hp0 (by norm_num)]
    nlinarith [Real.pi_pos]
  have hint_norm_zero : ∫ θ, ‖g_bdy θ * h_bdy θ‖ ∂μ = 0 := by
    have h1 : Real.cos (Real.pi / p) * ∫ θ, ‖g_bdy θ * h_bdy θ‖ ∂μ = 0 := by
      rw [← integral_const_mul, ← integral_congr_ae hae_neg_re, hint_neg_re]
    exact (mul_eq_zero.mp h1).resolve_left hcos_pos.ne'
  have hae_mul_zero : ∀ᵐ θ ∂μ, g_bdy θ * h_bdy θ = 0 := by
    have hnorm_ae :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hprod_int.norm).mp hint_norm_zero
    filter_upwards [hnorm_ae] with θ hθ
    exact norm_eq_zero.mp hθ
  have hae_both_zero : ∀ᵐ θ ∂μ, g_bdy θ = 0 ∧ h_bdy θ = 0 := by
    filter_upwards [hae_eq, hae_mul_zero] with θ hθ hmul
    rcases hθ with h0 | ⟨hg0, hh0, _, _⟩
    · exact h0
    · exact absurd hmul (mul_ne_zero hg0 hh0)
  have hg_zero : gH = 0 := by
    have hnorm_p : ‖gH‖ ^ p = 0 := by
      rw [Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit gH]
      have hcongr : (fun θ ↦ ‖g_bdy θ‖ ^ p) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_both_zero] with θ hθ
        rw [hθ.1, norm_zero, Real.zero_rpow hp0.ne']
      rw [integral_congr_ae hcongr, integral_zero]
    have hnorm : ‖gH‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖gH‖ := lt_of_le_of_ne (norm_nonneg gH) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hnorm_p
    exact norm_eq_zero.mp hnorm
  have hh_zero : hH = 0 := by
    have hnorm_p : ‖hH‖ ^ p = 0 := by
      rw [Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit hH]
      have hcongr : (fun θ ↦ ‖h_bdy θ‖ ^ p) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae_both_zero] with θ hθ
        rw [hθ.2, norm_zero, Real.zero_rpow hp0.ne']
      rw [integral_congr_ae hcongr, integral_zero]
    have hnorm : ‖hH‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖hH‖ := lt_of_le_of_ne (norm_nonneg hH) (Ne.symm hne)
      exact (Real.rpow_pos_of_pos hpos p).ne' hnorm_p
    exact norm_eq_zero.mp hnorm
  exact ⟨fun z _ ↦ by rw [hg_zero]; simp, fun z _ ↦ by rw [hh_zero]; simp⟩

/-! ### Remark 1.2 counterexample and Kalaj / Verbitsky corollaries -/

/-- Remark 1.2 (`KVGJ.tex:313-315`): dropping the generalized argument condition causes the main
inequality to fail for `p > 2`, `c = 1`, and constant functions `g = h = exp (i s)` with
`s ∈ (π (p - 1) / (2 p), π / 2]`. -/
theorem remark_angleCond_counterexample {p s : ℝ} (hp : 2 < p)
    (hs : s ∈ Set.Ioc (Real.pi * (p - 1) / (2 * p)) (Real.pi / 2)) :
    let g : ℂ → ℂ := fun _ ↦ Complex.exp ((s : ℂ) * Complex.I)
    let h : ℂ → ℂ := fun _ ↦ Complex.exp ((s : ℂ) * Complex.I)
    a_const p 1 *
        (∫ θ, ‖g (PolydiscHardyCore.circleChar θ) +
            star (h (PolydiscHardyCore.circleChar θ))‖ ^ p
            ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) <
      (∫ θ, (‖g (PolydiscHardyCore.circleChar θ)‖ ^ 2 +
          1 * ‖h (PolydiscHardyCore.circleChar θ)‖ ^ 2) ^ (p / 2)
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
  intro g h
  have hp0 : 0 < p := by linarith
  have hnorm_e : ‖Complex.exp ((s : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I s
  have hcos_nonneg : 0 ≤ Real.cos s := by
    apply Real.cos_nonneg_of_mem_Icc
    have hlo : 0 < Real.pi * (p - 1) / (2 * p) := by
      have : 0 < p - 1 := by linarith
      positivity
    exact ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
  have hnorm_sum :
      ‖Complex.exp ((s : ℂ) * Complex.I) + star (Complex.exp ((s : ℂ) * Complex.I))‖ =
        2 * Real.cos s := by
    have hadd : Complex.exp ((s : ℂ) * Complex.I) + star (Complex.exp ((s : ℂ) * Complex.I)) =
        ((2 * Real.cos s : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.add_conj, Complex.exp_ofReal_mul_I_re]
    rw [hadd, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * p)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hcos_lt_sin : Real.cos s < Real.sin (Real.pi / (2 * p)) := by
    have hsin_eq : Real.sin (Real.pi / (2 * p)) = Real.cos (Real.pi * (p - 1) / (2 * p)) := by
      rw [← Real.cos_pi_div_two_sub]
      congr 1; field_simp
    rw [hsin_eq]
    have hlo0 : 0 ≤ Real.pi * (p - 1) / (2 * p) := by
      have : 0 < p - 1 := by linarith
      positivity
    exact Real.strictAntiOn_cos ⟨hlo0, by linarith [hs.1, hs.2, Real.pi_pos]⟩
      ⟨by linarith [hs.1], by linarith [hs.2, Real.pi_pos]⟩ hs.1
  simp only [g, h, hnorm_e, hnorm_sum, integral_const, probReal_univ, one_smul]
  have h1 : ((1 : ℝ) ^ 2 + 1 * (1 : ℝ) ^ 2) ^ (p / 2) = (2 : ℝ) ^ (p / 2) := by norm_num
  rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 2 * Real.cos s),
    mul_one_div_cancel hp0.ne', Real.rpow_one, a_const_one hp.le]
  have h2half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := by
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 2
        = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (2 : ℝ) ^ (-(1 / 2 : ℝ) + 1) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (1 / 2 : ℝ) := by congr 1; ring
  have hexp : p / 2 * (1 / p) = 1 / 2 := by field_simp
  rw [hexp]
  have hmul : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sin (Real.pi / (2 * p)))⁻¹ * (2 * Real.cos s) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (Real.cos s * (Real.sin (Real.pi / (2 * p)))⁻¹) := by
    linear_combination (Real.sin (Real.pi / (2 * p)))⁻¹ * Real.cos s * h2half
  rw [hmul]
  have hfrac_lt : Real.cos s * (Real.sin (Real.pi / (2 * p)))⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hsin_pos]
    exact hcos_lt_sin
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

/-- Remark 1.2 (`KVGJ.tex:318`): for `c = 1`, Theorem 1.1 recovers Kalaj's sharp inequality
(1.5) with constant `(Real.sqrt 2 * Real.sin (Real.pi / (2 * p)))⁻¹`. -/
theorem corollary_kalaj_c_eq_one {p : ℝ} (hp : 2 ≤ p)
    (gH hH : Complex.DiskHardySpace p) (hang : SatisfiesAngleCond p (gH 0 * hH 0)) :
    (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) ≤
      (Real.sqrt 2 * Real.sin (Real.pi / (2 * p)))⁻¹ *
        (∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p
          ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
  have h := theorem_kao_boundary_of_angleCond hp zero_lt_one gH hH hang
  simp only [one_mul] at h
  rw [a_const_one hp] at h
  have hconst : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.sin (Real.pi / (2 * p)))⁻¹ =
      (Real.sqrt 2 * Real.sin (Real.pi / (2 * p)))⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow, mul_inv]
  rwa [hconst] at h

/-- Remark 1.2 (`KVGJ.tex:318`): specializing to `c = 1` recovers Verbitsky's sharp inequality
(1.3) for any `F : Complex.DiskHardySpace p` (`p ≥ 2`) with `(F 0).im = 0`. -/
theorem corollary_verbitsky_g_eq_h {p : ℝ} (hp : 2 ≤ p)
    (F : Complex.DiskHardySpace p) (him : (F 0).im = 0) :
    ‖F‖ ≤ (Real.sin (Real.pi / (2 * p)))⁻¹ *
      (∫ θ, |(Complex.DiskHardySpace.radialLimit F θ).re| ^ p
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  set μ := PolydiscHardyCore.unitCircleMeasure
  set a : ℂ := F 0
  have ha_star : star a = a := by
    rw [Complex.star_def]
    exact Complex.ext rfl (by simp [a, him])
  set constA : Complex.DiskHardySpace p := a • Complex.DiskHardySpace.monomial p 0
  set gH : Complex.DiskHardySpace p := ((2 : ℂ)⁻¹) • (F + constA)
  set hH : Complex.DiskHardySpace p := ((2 : ℂ)⁻¹) • (F - constA)
  have hconstA_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, constA z = a := fun z hz ↦ by
    simp only [constA, Complex.DiskHardySpace.smul_apply,
      Complex.DiskHardySpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one]
  have hh0 : hH 0 = 0 := by
    simp only [hH, Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.sub_apply,
      hconstA_mem 0 (Metric.mem_ball_self zero_lt_one), a, sub_self, mul_zero]
  have hang : SatisfiesAngleCond p (gH 0 * hH 0) := by
    rw [hh0, mul_zero]
    exact satisfiesAngleCond_of_re_eq_zero hp Complex.zero_re
  have hae_g : Complex.DiskHardySpace.radialLimit gH =ᵐ[μ]
      fun θ ↦ (2 : ℂ)⁻¹ * (Complex.DiskHardySpace.radialLimit F θ + a) := by
    filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit F] with θ hθ
    refine Complex.DiskHardySpace.radialLimit_eq_of_tendsto ?_
    have hlim : Tendsto (fun r : ℝ ↦ (2 : ℂ)⁻¹ * (F ((r : ℂ) * PolydiscHardyCore.circleChar θ) + a))
        (𝓝[<] (1 : ℝ))
        (𝓝 ((2 : ℂ)⁻¹ * (Complex.DiskHardySpace.radialLimit F θ + a))) :=
      (hθ.add tendsto_const_nhds).const_mul (2 : ℂ)⁻¹
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [gH, Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.add_apply,
      hconstA_mem _ (mul_circleChar_mem_ball hr.1 hr.2 θ)]
  have hae_h : Complex.DiskHardySpace.radialLimit hH =ᵐ[μ]
      fun θ ↦ (2 : ℂ)⁻¹ * (Complex.DiskHardySpace.radialLimit F θ - a) := by
    filter_upwards [Complex.DiskHardySpace.ae_tendsto_radialLimit F] with θ hθ
    refine Complex.DiskHardySpace.radialLimit_eq_of_tendsto ?_
    have hlim : Tendsto (fun r : ℝ ↦ (2 : ℂ)⁻¹ * (F ((r : ℂ) * PolydiscHardyCore.circleChar θ) - a))
        (𝓝[<] (1 : ℝ))
        (𝓝 ((2 : ℂ)⁻¹ * (Complex.DiskHardySpace.radialLimit F θ - a))) :=
      (hθ.sub tendsto_const_nhds).const_mul (2 : ℂ)⁻¹
    refine hlim.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [hH, Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.sub_apply,
      hconstA_mem _ (mul_circleChar_mem_ball hr.1 hr.2 θ)]
  have hsum_eq :
      ∫ θ, ‖Complex.DiskHardySpace.radialLimit gH θ +
          star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ p ∂μ =
        ∫ θ, |(Complex.DiskHardySpace.radialLimit F θ).re| ^ p ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hae_g, hae_h] with θ hgθ hhθ
    rw [hgθ, hhθ, star_mul', star_sub, ha_star]
    have hinv_star : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      simp
    rw [hinv_star]
    have hre_id : (2 : ℂ)⁻¹ * (Complex.DiskHardySpace.radialLimit F θ + a) +
        (2 : ℂ)⁻¹ * (star (Complex.DiskHardySpace.radialLimit F θ) - a) =
        ((Complex.DiskHardySpace.radialLimit F θ).re : ℂ) := by
      have hadd := Complex.add_conj (Complex.DiskHardySpace.radialLimit F θ)
      rw [← Complex.star_def] at hadd
      push_cast at hadd
      linear_combination (2 : ℂ)⁻¹ * hadd
    rw [hre_id, Complex.norm_real, Real.norm_eq_abs]
  have hlb :
      (Real.sqrt 2)⁻¹ * ‖F‖ ≤
        (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
            ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2) ∂μ) ^ (1 / p) := by
    have hp0 : 0 < p := by linarith
    have hint_F : Integrable
        (fun θ ↦ (2 : ℝ) ^ (-(p / 2)) * ‖Complex.DiskHardySpace.radialLimit F θ‖ ^ p) μ :=
      (Complex.DiskHardySpace.integrable_norm_radialLimit_rpow F).const_mul _
    have hint_w : Integrable
        (fun θ ↦ (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
          ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2)) μ := by
      simpa only [one_mul] using integrable_weighted_sq_radialLimit hp zero_lt_one gH hH
    have hmono :
        ∫ θ, (2 : ℝ) ^ (-(p / 2)) * ‖Complex.DiskHardySpace.radialLimit F θ‖ ^ p ∂μ ≤
          ∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
            ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2) ^ (p / 2) ∂μ := by
      refine integral_mono_ae hint_F hint_w ?_
      filter_upwards [hae_g, hae_h] with θ hgθ hhθ
      set w := Complex.DiskHardySpace.radialLimit F θ
      have hsq : ‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
          ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2 =
          (1 / 2 : ℝ) * (‖w‖ ^ 2 + ‖a‖ ^ 2) := by
        rw [hgθ, hhθ, norm_mul, norm_mul]
        have h2inv : ‖(2 : ℂ)⁻¹‖ = 1 / 2 := by norm_num
        rw [h2inv]
        have hlaw := parallelogram_law_with_norm (𝕜 := ℝ) w a
        have hlaw' : ‖w + a‖ ^ 2 + ‖w - a‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
          linarith [sq ‖w + a‖, sq ‖w - a‖, sq ‖w‖, sq ‖a‖]
        linarith [mul_pow (1 / 2 : ℝ) ‖w + a‖ 2, mul_pow (1 / 2 : ℝ) ‖w - a‖ 2]
      have hge : (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤
          ‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
            ‖Complex.DiskHardySpace.radialLimit hH θ‖ ^ 2 := by
        rw [hsq]; nlinarith [sq_nonneg ‖a‖]
      have hlhs_eq : (2 : ℝ) ^ (-(p / 2)) * ‖w‖ ^ p = ((1 / 2 : ℝ) * ‖w‖ ^ 2) ^ (p / 2) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), one_div, Real.inv_rpow (by norm_num),
          ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ‖w‖ 2,
          ← Real.rpow_mul (norm_nonneg w)]
        congr 2; push_cast; ring
      rw [hlhs_eq]
      exact Real.rpow_le_rpow (by positivity) hge (by linarith)
    rw [integral_const_mul, ← Complex.DiskHardySpace.norm_rpow_eq_integral_radialLimit F] at hmono
    have hrpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg F) p))
      hmono (one_div_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (norm_nonneg F) p),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (norm_nonneg F),
      mul_one_div_cancel hp0.ne', Real.rpow_one,
      show -(p / 2) * (1 / p) = -(1 / 2 : ℝ) by field_simp,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow] at hrpow
    exact hrpow
  have hkalaj := corollary_kalaj_c_eq_one hp gH hH hang
  rw [hsum_eq, mul_inv] at hkalaj
  have hle := hlb.trans hkalaj
  have hsqrt2 : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  rw [mul_assoc] at hle
  exact le_of_mul_le_mul_left hle hsqrt2

/-! ### Analytic / co-analytic Fourier projection reformulation (`KVGJ.tex:273-289`) -/

/-- Fourier projection reformulation (`KVGJ.tex:273-289`): for `p ≥ 2`, `c > 0`, and
`gH, hH : Complex.DiskHardySpace p` with `hH 0 = 0`, the boundary function
`f_bdy θ = radialLimit gH θ + star (radialLimit hH θ)` has `radialLimit gH` as its analytic
projection (`k ≥ 0`) and `star ∘ radialLimit hH` as its co-analytic projection (`k < 0`),
satisfying the sharp projection inequality with constant `a_const p c`. -/
theorem theorem_kao_fourier_projections {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    (gH hH : Complex.DiskHardySpace p) (hh0 : hH 0 = 0) :
    let f_bdy : AddCircle (1 : ℝ) → ℂ := fun θ ↦
      Complex.DiskHardySpace.radialLimit gH θ +
        star (Complex.DiskHardySpace.radialLimit hH θ)
    (∀ k : ℕ, fourierCoeff f_bdy (k : ℤ) =
        fourierCoeff (Complex.DiskHardySpace.radialLimit gH) (k : ℤ)) ∧
    (∀ k : ℕ, fourierCoeff (Complex.DiskHardySpace.radialLimit gH) (-(k + 1 : ℤ)) = 0) ∧
    (∀ k : ℕ, fourierCoeff f_bdy (-(k + 1 : ℤ)) =
        fourierCoeff (fun θ ↦ star (Complex.DiskHardySpace.radialLimit hH θ)) (-(k + 1 : ℤ))) ∧
    (∀ k : ℕ, fourierCoeff (fun θ ↦ star (Complex.DiskHardySpace.radialLimit hH θ)) (k : ℤ) = 0) ∧
    (∫ θ, (‖Complex.DiskHardySpace.radialLimit gH θ‖ ^ 2 +
        c * ‖star (Complex.DiskHardySpace.radialLimit hH θ)‖ ^ 2) ^ (p / 2)
        ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) ≤
      a_const p c *
        (∫ θ, ‖f_bdy θ‖ ^ p ∂PolydiscHardyCore.unitCircleMeasure) ^ (1 / p) := by
  let _ : Fact (0 < p) := ⟨by linarith⟩
  let _ : Fact (1 ≤ p) := ⟨by linarith⟩
  intro f_bdy
  set μ := PolydiscHardyCore.unitCircleMeasure
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p :=
    ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (by linarith)
  have hg_int : Integrable (Complex.DiskHardySpace.radialLimit gH) μ :=
    (Complex.DiskHardySpace.memLp_radialLimit gH).integrable hq1
  have hh_star_int : Integrable (fun θ ↦ star (Complex.DiskHardySpace.radialLimit hH θ)) μ :=
    (memLp_star_radialLimit hH).integrable hq1
  have hg_neg : ∀ k : ℕ,
      fourierCoeff (Complex.DiskHardySpace.radialLimit gH) (-(k + 1 : ℤ)) = 0 := fun k ↦
    fourierCoeff_radialLimit_neg gH (by omega)
  have hh_nonneg : ∀ k : ℕ,
      fourierCoeff (fun θ ↦ star (Complex.DiskHardySpace.radialLimit hH θ)) (k : ℤ) = 0 := by
    intro k
    rw [fourierCoeff_star]
    cases k with
    | zero =>
      have h0 : fourierCoeff (Complex.DiskHardySpace.radialLimit hH) 0 = 0 := by
        rw [fourierCoeff_congr_ae (Complex.DiskHardySpace.radialLimit_ae_eq_boundaryLp p hH) 0,
          show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl,
          Complex.DiskHardySpace.fourierCoeff_boundaryLp_nat p 0 hH,
          Complex.DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv]
        simp [hh0]
      simp [h0]
    | succ m =>
      have hneg : fourierCoeff (Complex.DiskHardySpace.radialLimit hH) (-((m + 1 : ℕ) : ℤ)) = 0 :=
        fourierCoeff_radialLimit_neg hH (by omega)
      rw [show -((m.succ : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by rfl, hneg, star_zero]
  refine ⟨?_, hg_neg, ?_, hh_nonneg, ?_⟩
  · intro k
    rw [fourierCoeff_add_of_integrable hg_int hh_star_int (k : ℤ), hh_nonneg k, add_zero]
  · intro k
    rw [fourierCoeff_add_of_integrable hg_int hh_star_int (-(k + 1 : ℤ)), hg_neg k, zero_add]
  · have hre : (gH 0 * hH 0).re = 0 := by rw [hh0, mul_zero, Complex.zero_re]
    have h := theorem_kao_ineq_diskHardy hp hc gH hH hre
    simpa only [norm_star] using h

end

end Papers.arxiv_2511_01084
