module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Snježana Maksimović, "Asymptotic results
   for the distributional fractional Stockwell and fractional wavelet transforms",
   arXiv:2509.17909v1, https://arxiv.org/abs/2509.17909. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_17909/README.md.
-/

public import Papers.arxiv_2509_17909.FractionalStockwell
public import Papers.arxiv_2509_17909.SchwartzYSpaces

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Fractional Stockwell Estimates and Distributional Reconstruction

This module proves synthesis-window existence, `ySpace` test-function seminorm estimates, rapid
decay of the Lizorkin synthesis pairing, and distributional reconstruction for the fractional
Stockwell transform (`arXiv:2509.17909v1`, Section 3.1–3.2) under standard Lean axioms.

## Main declarations

* `fourierSymmCLM_modulateCLM`, `exists_synthesisWindow_of_ne_zero`: Fourier-modulation intertwining
  and existence of an admissible synthesis window `ψ` with `M_{csc α} ψ ∈ 𝓢₀(ℝ)` and
  `frstAdmissibilityConst g ψ (frftCsc α) ≠ 0` for any nonzero `g ∈ 𝓢(ℝ, ℂ)` when `sin α ≠ 0`.
* `seminorm_modulateCLM_le`, `continuous_modulateCLM_prod`: Schwartz seminorm bounds and joint
  continuity of `modulateCLM`.
* `frstTestSchwartz_seminorm_bound`, `stockwellTestSchwartz_seminorm_bound`,
  `continuousOn_frstTestSchwartz`, `continuousOn_stockwellTestSchwartz`: polynomial `(x, ξ, ξ⁻¹)`
  seminorm bounds and continuity of the Stockwell/FRST test kernels on `ySpace`.
* `norm_lizorkin_synth_pairing_le`: rapid `(1 + |x|)^{-p} (|ξ| + |ξ|⁻¹)^{-q}` decay of the
  Lizorkin synthesis pairing `∫ t, φ(t) ψ(ξ(t - x)) exp(i c₂ ξ t) dt`.
* `frst_dist_reconstruction`, `frst_dist_reconstruction_of_ne_zero`: distributional fractional
  Stockwell reconstruction on `φ ∈ chirpLizorkinSubmodule (-α)` for every `f : 𝓢'(ℝ, ℂ)`.

## Source correspondence

* `Asymptotic_results_FRST_and_FRWT.tex` (`arXiv:2509.17909v1`),
  Section 3.1 (`\eqref{reconstructionf}`, lines 199–226) and Section 3.2 (Theorem 3.2 proof).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_17909

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform LineDeriv NNReal RealInnerProductSpace SchwartzMap
  Topology

/-! ### 1. Synthesis-window existence and `modulateCLM` estimates -/

/-- Intertwining of symmetric Fourier transform with modulation:
`ℱ(M_a φ)(w) = ℱ φ (w - a)`. -/
theorem fourierSymmCLM_modulateCLM (a : ℝ) (φ : 𝓢(ℝ, ℂ)) (w : ℝ) :
    fourierSymmCLM (modulateCLM a φ) w = fourierSymmCLM φ (w - a) := by
  simp only [fourierSymmCLM_apply, fourierSymm_def, modulateCLM_apply, modulateFun_apply]
  congr 1; refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
  calc Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) * φ t *
        Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ))
      = φ t * (Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) := by ring
    _ = φ t * Complex.exp (-Complex.I * (t : ℂ) * ((w - a : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Existence of an admissible synthesis window `ψ` for any nonzero Schwartz window `g` when
`sin α ≠ 0`: `modulateCLM (frftCsc α) ψ ∈ SchwartzMap.lizorkinSubmodule ℝ` and
`frstAdmissibilityConst g ψ (frftCsc α) ≠ 0`. -/
theorem exists_synthesisWindow_of_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      modulateCLM (frftCsc α) ψ ∈ SchwartzMap.lizorkinSubmodule ℝ ∧
        frstAdmissibilityConst g ψ (frftCsc α) ≠ 0 := by
  let c₂ : ℝ := frftCsc α
  have hc₂ : c₂ ≠ 0 := frftCsc_ne_zero hsin
  have hc₂_abs : 0 < |c₂| := abs_pos.mpr hc₂
  have hg_hat_ne : fourierSymmCLM g ≠ 0 := fun h0 ↦ hg <| by
    simpa using congrArg fourierSymmInvCLM h0
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : ℝ, fourierSymmCLM g η₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hg_hat_ne (by ext η; exact hall η)
  obtain ⟨η₁, hη₁_ne, hη₁⟩ : ∃ η₁ : ℝ, η₁ ≠ -c₂ ∧ fourierSymmCLM g η₁ ≠ 0 := by
    by_cases h : η₀ = -c₂
    · subst h
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        (fourierSymmCLM g).continuous.continuousAt (‖fourierSymmCLM g (-c₂)‖ / 2)
        (half_pos (norm_pos_iff.mpr hη₀))
      refine ⟨-c₂ + δ / 2, by linarith, fun h0 ↦ ?_⟩
      have hdist : dist (-c₂ + δ / 2) (-c₂) < δ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]; linarith
      have hbd := hδ hdist; rw [h0, dist_zero_left] at hbd; linarith [norm_pos_iff.mpr hη₀]
    · exact ⟨η₀, h, hη₀⟩
  let r : ℝ := |η₁ + c₂| / 2
  have hr_pos : 0 < r := half_pos (abs_pos.mpr (by intro h; apply hη₁_ne; linarith))
  let b : ContDiffBump η₁ := ⟨r / 2, r, half_pos hr_pos, by linarith⟩
  let bS : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  let ψ : 𝓢(ℝ, ℂ) :=
    fourierSymmInvCLM (SchwartzMap.smulLeftCLM ℂ (bS : ℝ → ℂ) (fourierSymmCLM g))
  have hψ_hat (u : ℝ) : fourierSymmCLM ψ u = (b u : ℂ) * fourierSymmCLM g u := by
    dsimp [ψ]; rw [fourierSymmCLM_fourierSymmInvCLM,
      SchwartzMap.smulLeftCLM_apply_apply bS.hasTemperateGrowth, smul_eq_mul]; rfl
  refine ⟨ψ, ?_, ?_⟩
  · rw [mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule, SchwartzMap.psiSubmodule_def]
    refine SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open_superset
      (U := Metric.ball (0 : ℝ) r) Metric.isOpen_ball (by simp [hr_pos]) fun w hw ↦ ?_
    rw [fourierSymmCLM_modulateCLM, hψ_hat]
    have hw_abs : |w| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hw
    have hdist : b.rOut ≤ dist (w - c₂) η₁ := by
      dsimp [b]; rw [Real.dist_eq]
      have htri : |η₁ + c₂| ≤ |w - c₂ - η₁| + |w| := by
        calc |η₁ + c₂| = |-(w - c₂ - η₁) + w| := by congr 1; ring
          _ ≤ |-(w - c₂ - η₁)| + |w| := abs_add_le _ _
          _ = |w - c₂ - η₁| + |w| := by rw [abs_neg]
      linarith [show |η₁ + c₂| = 2 * r by dsimp [r]; ring]
    rw [b.zero_of_le_dist hdist, Complex.ofReal_zero, zero_mul]
  · let F_real : ℝ → ℝ := fun w ↦
      b (c₂ * (w - 1)) * ‖fourierSymm g (c₂ * (w - 1))‖ ^ 2 / |w|
    have hvan_zero : ∀ w ∈ Metric.ball (0 : ℝ) (r / |c₂|), F_real w = 0 := fun w hw ↦ by
      have hw_abs : |w| < r / |c₂| := by simpa [Metric.mem_ball, Real.dist_eq] using hw
      have hcw : |c₂ * w| < r := by rw [abs_mul]; exact (lt_div_iff₀' hc₂_abs).mp hw_abs
      have hdist : b.rOut ≤ dist (c₂ * (w - 1)) η₁ := by
        dsimp [b]; rw [Real.dist_eq]
        have htri : |η₁ + c₂| ≤ |c₂ * w| + |c₂ * (w - 1) - η₁| := by
          calc |η₁ + c₂| = |c₂ * w + -(c₂ * (w - 1) - η₁)| := by congr 1; ring
            _ ≤ |c₂ * w| + |-(c₂ * (w - 1) - η₁)| := abs_add_le _ _
            _ = |c₂ * w| + |c₂ * (w - 1) - η₁| := by rw [abs_neg]
        linarith [show |η₁ + c₂| = 2 * r by dsimp [r]; ring]
      simp [F_real, b.zero_of_le_dist hdist]
    have hcont : Continuous F_real := by
      rw [continuous_iff_continuousAt]; intro w
      by_cases hw0 : w = 0
      · subst hw0
        have hev : F_real =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hr_pos hc₂_abs)] with y hy
          exact hvan_zero y hy
        exact hev.continuousAt.congr (by simp)
      · have h_fg : Continuous (fun u : ℝ ↦
            b (c₂ * (u - 1)) * ‖fourierSymmCLM g (c₂ * (u - 1))‖ ^ 2) :=
          (b.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
            (((fourierSymmCLM g).continuous.comp
              (continuous_const.mul (continuous_id.sub continuous_const))).norm.pow 2)
        rw [show F_real = fun u : ℝ ↦
            (b (c₂ * (u - 1)) * ‖fourierSymmCLM g (c₂ * (u - 1))‖ ^ 2) / |u| by
          ext u; simp [F_real]]
        exact h_fg.continuousAt.div continuous_abs.continuousAt (abs_ne_zero.mpr hw0)
    let w₀ : ℝ := η₁ / c₂ + 1
    have hsupp : Function.support F_real ⊆ Metric.closedBall w₀ (r / |c₂|) := by
      intro w hw; by_contra hnot; rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hnot
      have hdist : b.rOut ≤ dist (c₂ * (w - 1)) η₁ := by
        dsimp [b]; rw [Real.dist_eq, show c₂ * (w - 1) - η₁ = c₂ * (w - w₀) by
          dsimp [w₀]; field_simp [hc₂]; ring, abs_mul]
        exact ((div_lt_iff₀' hc₂_abs).mp hnot).le
      exact hw (by simp [F_real, b.zero_of_le_dist hdist])
    have hint_real : Integrable F_real volume :=
      hcont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall w₀ (r / |c₂|)) hsupp)
    have hw₀_pos : 0 < F_real w₀ := by
      have hc_w₀ : c₂ * (w₀ - 1) = η₁ := by dsimp [w₀]; field_simp [hc₂]; ring
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hη₁_ne <| by
        have := congrArg (fun z ↦ c₂ * (z - 1)) h0; rw [hc_w₀] at this
        simpa [mul_neg, mul_one] using this
      dsimp [F_real]
      rw [hc_w₀, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)), one_mul]
      exact div_pos (by rw [← fourierSymmCLM_apply]; exact sq_pos_of_pos (norm_pos_iff.mpr hη₁))
        (abs_pos.mpr hw₀_ne)
    have hint_pos : 0 < ∫ w : ℝ, F_real w := by
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg
        (fun w ↦ div_nonneg (mul_nonneg b.nonneg (sq_nonneg _)) (abs_nonneg w)) hint_real]
      exact lt_of_lt_of_le ((isOpen_lt continuous_const hcont).measure_pos volume ⟨w₀, hw₀_pos⟩)
        (measure_mono fun _ hw ↦ hw.ne')
    have hadm_eq : frstAdmissibilityConst g ψ c₂ = ((∫ w : ℝ, F_real w : ℝ) : ℂ) := by
      rw [frstAdmissibilityConst_def, show (fun w : ℝ ↦ fourierSymm ψ (c₂ * (w - 1)) *
          star (fourierSymm g (c₂ * (w - 1))) / ((|w| : ℝ) : ℂ)) =
          fun w : ℝ ↦ (F_real w : ℂ) from funext fun w ↦ by
            rw [← fourierSymmCLM_apply, hψ_hat, fourierSymmCLM_apply, mul_assoc,
              Complex.star_def, Complex.mul_conj']
            simp only [F_real]; push_cast; rfl]
      have hcc := Complex.ofRealCLM.integral_comp_comm hint_real
      simpa [Complex.ofRealCLM_apply] using hcc
    rw [hadm_eq]; exact Complex.ofReal_ne_zero.mpr hint_pos.ne'

/-- Explicit Schwartz seminorm bound for `modulateCLM a φ`. -/
theorem seminorm_modulateCLM_le (k n : ℕ) (a : ℝ) (φ : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k n (modulateCLM a φ) ≤
      (2 ^ n : ℝ) * (1 + |a|) ^ n *
        ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
  refine SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity) fun t ↦ ?_
  have hfun : (⇑(modulateCLM a φ) : ℝ → ℂ) =
      (fun s : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (s : ℂ))) * (φ : ℝ → ℂ) := by
    ext s; simp [modulateCLM_apply, modulateFun_apply]
  rw [hfun, iteratedDeriv_mul ((hasTemperateGrowth_modulate a).1.contDiffAt.of_le (by simp))
    ((φ.smooth n).contDiffAt)]
  have hderiv : ∀ j : ℕ, ∀ s : ℝ,
      iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) s =
        (Complex.I * (a : ℂ)) ^ j * Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) := by
    intro j; induction j with
    | zero => intro s; simp
    | succ j ih =>
      intro s; rw [iteratedDeriv_succ, funext ih]
      have hd : HasDerivAt (fun u : ℝ ↦ (Complex.I * (a : ℂ)) ^ j *
            Complex.exp (Complex.I * (a : ℂ) * (u : ℂ)))
          ((Complex.I * (a : ℂ)) ^ j *
            (Complex.exp (Complex.I * (a : ℂ) * (s : ℂ)) * (Complex.I * (a : ℂ) * 1))) s :=
        (((by simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal :
          HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 s).const_mul (Complex.I * (a : ℂ))).cexp).const_mul
          _
      rw [hd.deriv, pow_succ]; ring
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      |t| ^ k * ‖((n.choose j : ℕ) : ℂ) *
        iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) t *
        iteratedDeriv (n - j) φ t‖ ≤
        (n.choose j : ℝ) * (1 + |a|) ^ n *
          ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [norm_mul, norm_mul, Complex.norm_natCast, hderiv j t, norm_mul, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      show Complex.I * (a : ℂ) * (t : ℂ) = Complex.I * ((a * t : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    have hpow : |a| ^ j ≤ (1 + |a|) ^ n :=
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg a]) j).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg a]) hj_le)
    have hφ_le : |t| ^ k * ‖iteratedDeriv (n - j) φ t‖ ≤
        (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ :=
      (φ.le_seminorm' ℂ k (n - j) t).trans (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ)
        (Finset.mem_Iic.mpr (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.sub_le n j⟩)) φ)
    calc |t| ^ k * ((n.choose j : ℝ) * |a| ^ j * ‖iteratedDeriv (n - j) φ t‖)
        = (n.choose j : ℝ) * |a| ^ j * (|t| ^ k * ‖iteratedDeriv (n - j) φ t‖) := by ring
      _ ≤ (n.choose j : ℝ) * (1 + |a|) ^ n *
          ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by gcongr
  calc ∑ j ∈ Finset.range (n + 1), |t| ^ k * ‖((n.choose j : ℕ) : ℂ) *
          iteratedDeriv j (fun u : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (u : ℂ))) t *
          iteratedDeriv (n - j) φ t‖
      ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (1 + |a|) ^ n *
          ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) * (1 + |a|) ^ n *
          ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
    _ = (2 ^ n : ℝ) * (1 + |a|) ^ n *
          ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
        have hsum : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = (2 ^ n : ℝ) := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum]

/-- Joint continuity of modulation `(a, φ) ↦ modulateCLM a φ` on `ℝ × 𝓢(ℝ, ℂ)`. -/
theorem continuous_modulateCLM_prod :
    Continuous (fun q : ℝ × 𝓢(ℝ, ℂ) ↦ modulateCLM q.1 q.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨a₀, φ₀⟩
  rw [ContinuousAt, (schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ (modulateCLM a₀ φ₀)]
  rintro ⟨k, n⟩ ε hε
  let J : Finset (ℕ × ℕ) := Finset.Iic (k, n)
  let q : Seminorm ℂ 𝓢(ℝ, ℂ) := J.sup (schwartzSeminormFamily ℂ ℝ ℂ)
  have hq_cont : Continuous ⇑q := (schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm J
  let M : ℝ := (2 ^ n : ℝ) * (2 + |a₀|) ^ n + 1
  have hM_pos : 0 < M := by positivity
  have hφ : ∀ᶠ p : ℝ × 𝓢(ℝ, ℂ) in 𝓝 (a₀, φ₀), q (p.2 - φ₀) < ε / (2 * M) := by
    have ht1 : Tendsto (fun φ : 𝓢(ℝ, ℂ) ↦ φ - φ₀) (𝓝 φ₀) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right φ₀).tendsto φ₀
    have ht : Tendsto (fun φ : 𝓢(ℝ, ℂ) ↦ q (φ - φ₀)) (𝓝 φ₀) (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (hq_cont.tendsto 0).comp ht1
    exact (continuousAt_snd (p := (a₀, φ₀))).eventually
      ((tendsto_order.mp ht).2 (ε / (2 * M)) (div_pos hε (by positivity)))
  have ha1 : ∀ᶠ p : ℝ × 𝓢(ℝ, ℂ) in 𝓝 (a₀, φ₀), |p.1 - a₀| < 1 := by
    have ht1 : Tendsto (fun a : ℝ ↦ a - a₀) (𝓝 a₀) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right a₀).tendsto a₀
    have ht : Tendsto (fun a : ℝ ↦ |a - a₀|) (𝓝 a₀) (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp ht1
    exact (continuousAt_fst (p := (a₀, φ₀))).eventually ((tendsto_order.mp ht).2 1 one_pos)
  have ha2 : ∀ᶠ p : ℝ × 𝓢(ℝ, ℂ) in 𝓝 (a₀, φ₀),
      q (modulateCLM (p.1 - a₀) φ₀ - φ₀) < ε / (2 * M) := by
    have ha0 : Tendsto (fun a : ℝ ↦ a - a₀) (𝓝 a₀) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right a₀).tendsto a₀
    have hm : Tendsto (fun a : ℝ ↦ modulateCLM (a - a₀) φ₀ - φ₀) (𝓝 a₀) (𝓝 0) := by
      simpa only [Function.comp_def, sub_self] using
        ((tendsto_modulateCLM_zero φ₀).comp ha0).sub_const φ₀
    have ht : Tendsto (fun a : ℝ ↦ q (modulateCLM (a - a₀) φ₀ - φ₀)) (𝓝 a₀) (𝓝 0) := by
      simpa only [Function.comp_def, map_zero] using (hq_cont.tendsto 0).comp hm
    exact (continuousAt_fst (p := (a₀, φ₀))).eventually
      ((tendsto_order.mp ht).2 (ε / (2 * M)) (div_pos hε (by positivity)))
  filter_upwards [hφ, ha1, ha2] with ⟨a, φ⟩ hqφ ha_lt hqa
  have hsplit : modulateCLM a φ - modulateCLM a₀ φ₀ =
      modulateCLM a (φ - φ₀) + modulateCLM a₀ (modulateCLM (a - a₀) φ₀ - φ₀) := by
    ext t; simp only [sub_apply, add_apply, modulateCLM_apply, modulateFun_apply]
    have hexp : Complex.exp (Complex.I * (a : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * (a₀ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * ((a - a₀ : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  have ha_le : 1 + |a| ≤ 2 + |a₀| := by linarith [abs_sub_abs_le_abs_sub a a₀]
  have ha₀_le : 1 + |a₀| ≤ 2 + |a₀| := by linarith
  have h1 : SchwartzMap.seminorm ℂ k n (modulateCLM a (φ - φ₀)) < ε / 2 := by
    have hb := (seminorm_modulateCLM_le k n a (φ - φ₀)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ha_le n) (by positivity)) (apply_nonneg q _))
    calc SchwartzMap.seminorm ℂ k n (modulateCLM a (φ - φ₀))
        ≤ M * q (φ - φ₀) :=
          hb.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (apply_nonneg q _))
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hqφ hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  have h2 : SchwartzMap.seminorm ℂ k n (modulateCLM a₀ (modulateCLM (a - a₀) φ₀ - φ₀)) <
      ε / 2 := by
    have hb := (seminorm_modulateCLM_le k n a₀ (modulateCLM (a - a₀) φ₀ - φ₀)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ha₀_le n) (by positivity)) (apply_nonneg q _))
    calc SchwartzMap.seminorm ℂ k n (modulateCLM a₀ (modulateCLM (a - a₀) φ₀ - φ₀))
        ≤ M * q (modulateCLM (a - a₀) φ₀ - φ₀) :=
          hb.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (apply_nonneg q _))
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hqa hM_pos
      _ = ε / 2 := by field_simp [hM_pos.ne']
  rw [hsplit]
  have hadd := map_add_le_add (SchwartzMap.seminorm ℂ k n) (modulateCLM a (φ - φ₀))
    (modulateCLM a₀ (modulateCLM (a - a₀) φ₀ - φ₀))
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  linarith

/-! ### 2. `frstTestSchwartz` seminorm bounds and continuity on `ySpace` -/

private theorem seminorm_compSubConst_dilate_le (h : 𝓢(ℝ, ℂ)) (k n : ℕ) (x : ℝ) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    SchwartzMap.seminorm ℂ k n (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ h)) ≤
      (2 ^ k * ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) h)) *
        (1 + |x|) ^ k * (1 + |ξ|) ^ n * (1 + |ξ|⁻¹) ^ k := by
  refine SchwartzMap.seminorm_le_bound' ℂ k n _ (by positivity) fun t ↦ ?_
  have hfun : (⇑(SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ h)) : ℝ → ℂ) =
      fun s : ℝ ↦ (fun y : ℝ ↦ h (ξ * y)) (s - x) := by
    ext s; simp [SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply]
  have hsh : iteratedDeriv n (fun s : ℝ ↦ (fun y : ℝ ↦ h (ξ * y)) (s - x)) t =
      iteratedDeriv n (fun y : ℝ ↦ h (ξ * y)) (t - x) := by
    simpa using congrFun (iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ h (ξ * y)) x) t
  have hdc : iteratedDeriv n (fun y : ℝ ↦ h (ξ * y)) (t - x) =
      ξ ^ n • iteratedDeriv n h (ξ * (t - x)) := by
    simpa using congrFun (iteratedDeriv_comp_const_smul (n := n) (h.smooth n) ξ) (t - x)
  rw [hfun, hsh, hdc, norm_smul, norm_pow, Real.norm_eq_abs]
  have ht_le : |t| ≤ (1 + |x|) * (1 + |ξ|⁻¹) * (1 + |ξ * (t - x)|) := by
    have htri : |t| ≤ |x| + |ξ|⁻¹ * |ξ * (t - x)| := by
      have heq : t = x + ξ⁻¹ * (ξ * (t - x)) := by field_simp [hξ]; ring
      calc |t| = |x + ξ⁻¹ * (ξ * (t - x))| := congrArg abs heq
        _ ≤ |x| + |ξ⁻¹ * (ξ * (t - x))| := abs_add_le _ _
        _ = |x| + |ξ|⁻¹ * |ξ * (t - x)| := by rw [abs_mul, abs_inv]
    have hx_p : 0 ≤ |x| * (|ξ|⁻¹ * |ξ * (t - x)|) := by positivity
    have hxi_p : 0 ≤ |ξ|⁻¹ := inv_nonneg.mpr (abs_nonneg ξ)
    have hxt_p : 0 ≤ |ξ * (t - x)| := abs_nonneg _
    have hs1 : |x| + |ξ|⁻¹ * |ξ * (t - x)| ≤ (1 + |x|) * (1 + |ξ|⁻¹ * |ξ * (t - x)|) := by
      linarith [show (1 + |x|) * (1 + |ξ|⁻¹ * |ξ * (t - x)|) =
        1 + |x| + |ξ|⁻¹ * |ξ * (t - x)| + |x| * (|ξ|⁻¹ * |ξ * (t - x)|) by ring]
    have hs2 : 1 + |ξ|⁻¹ * |ξ * (t - x)| ≤ (1 + |ξ|⁻¹) * (1 + |ξ * (t - x)|) := by
      linarith [show (1 + |ξ|⁻¹) * (1 + |ξ * (t - x)|) =
        1 + |ξ|⁻¹ + |ξ * (t - x)| + |ξ|⁻¹ * |ξ * (t - x)| by ring]
    calc |t| ≤ |x| + |ξ|⁻¹ * |ξ * (t - x)| := htri
      _ ≤ (1 + |x|) * (1 + |ξ|⁻¹ * |ξ * (t - x)|) := hs1
      _ ≤ (1 + |x|) * ((1 + |ξ|⁻¹) * (1 + |ξ * (t - x)|)) := by gcongr
      _ = (1 + |x|) * (1 + |ξ|⁻¹) * (1 + |ξ * (t - x)|) := by ring
  have htk : |t| ^ k ≤ (1 + |x|) ^ k * (1 + |ξ|⁻¹) ^ k * (1 + |ξ * (t - x)|) ^ k := by
    calc |t| ^ k ≤ ((1 + |x|) * (1 + |ξ|⁻¹) * (1 + |ξ * (t - x)|)) ^ k :=
          pow_le_pow_left₀ (abs_nonneg t) ht_le k
      _ = _ := by rw [mul_pow, mul_pow]
  have hξn : |ξ| ^ n ≤ (1 + |ξ|) ^ n := pow_le_pow_left₀ (abs_nonneg ξ) (by linarith) n
  have hh_le : (1 + |ξ * (t - x)|) ^ k * ‖iteratedDeriv n h (ξ * (t - x))‖ ≤
      2 ^ k * ((Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) h) := by
    have h0 := h.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, n)) le_rfl le_rfl (ξ * (t - x))
    have hsup_eq : ((Finset.Iic (k, n)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) h =
        (Finset.Iic (k, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) h :=
      congrArg (fun S : Seminorm ℂ 𝓢(ℝ, ℂ) ↦ S h) (Finset.sup_congr rfl fun m _ ↦
        (SchwartzMap.schwartzSeminormFamily_apply ℂ ℝ ℂ m.1 m.2).symm)
    rw [hsup_eq] at h0
    simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using h0
  calc |t| ^ k * (|ξ| ^ n * ‖iteratedDeriv n h (ξ * (t - x))‖)
      ≤ ((1 + |x|) ^ k * (1 + |ξ|⁻¹) ^ k * (1 + |ξ * (t - x)|) ^ k) *
          ((1 + |ξ|) ^ n * ‖iteratedDeriv n h (ξ * (t - x))‖) := by gcongr
    _ = ((1 + |ξ * (t - x)|) ^ k * ‖iteratedDeriv n h (ξ * (t - x))‖) *
          (1 + |x|) ^ k * (1 + |ξ|) ^ n * (1 + |ξ|⁻¹) ^ k := by ring
    _ ≤ _ := by gcongr

private theorem frstTestSchwartz_eq_of_ne_zero (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) {ξ : ℝ}
    (hξ : ξ ≠ 0) :
    frstTestSchwartz α g x ξ =
      (((‖ξ‖ : ℝ) : ℂ) * frftConst α * chirpFun (frftCot α) ξ) •
        chirpCLM (frftCot α)
          (modulateCLM (-ξ * frftCsc α)
            (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz g)))) := by
  ext t
  simp only [frstTestSchwartz_apply, frstKernel_def, frftKernel_def, smul_apply, smul_eq_mul,
    chirpCLM_apply, modulateCLM_apply, modulateFun_apply, SchwartzMap.compSubConstCLM_apply,
    dilateCLM_apply, dilateFun_apply, conjSchwartz_apply, Real.norm_eq_abs, chirpFun_apply]
  have hexp : Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
      (Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
        Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I *
        (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc ((|ξ| : ℝ) : ℂ) * star (g (ξ * (t - x))) * (frftConst α *
        Complex.exp (Complex.I *
          (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ)))
      = ((|ξ| : ℝ) : ℂ) * star (g (ξ * (t - x))) * (frftConst α *
          (Complex.exp (Complex.I * (frftCot α : ℂ) * (ξ : ℂ) ^ 2 / 2) *
            (Complex.exp (Complex.I * (frftCot α : ℂ) * (t : ℂ) ^ 2 / 2) *
              Complex.exp (Complex.I * ((-ξ * frftCsc α : ℝ) : ℂ) * (t : ℂ))))) := by rw [hexp]
    _ = _ := by ring

private theorem frstTestSchwartz_zero_snd (α : ℝ) (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    frstTestSchwartz α g x 0 = 0 := by
  ext t; simp [frstTestSchwartz_apply, frstKernel_def]

/-- Polynomial seminorm bound for `frstTestSchwartz α g x ξ` on `ySpace`. -/
theorem frstTestSchwartz_seminorm_bound (α : ℝ) (g : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ (a b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, ξ ≠ 0 →
      SchwartzMap.seminorm ℂ k n (frstTestSchwartz α g x ξ) ≤
        C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d := by
  let q_kn : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    (schwartzSeminormFamily ℂ ℝ ℂ (k, n)).comp (chirpCLM (frftCot α)).toLinearMap
  have hq_cont : Continuous ⇑q_kn :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp
      (chirpCLM (frftCot α)).continuous
  obtain ⟨I, C₀, _, hC₀⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) q_kn hq_cont
  let K : ℕ := I.sup Prod.fst
  let N : ℕ := I.sup Prod.snd
  let H : ℝ := 2 ^ K * ((Finset.Iic (K, N)).sup (schwartzSeminormFamily ℂ ℝ ℂ) (conjSchwartz g))
  let C : ℝ := ‖frftConst α‖ * (C₀ : ℝ) * (2 ^ N : ℝ) * (1 + |frftCsc α|) ^ N * H
  refine ⟨K, 2 * N + 1, K, C, by positivity, fun x ξ hξ ↦ ?_⟩
  rw [frstTestSchwartz_eq_of_ne_zero α g x hξ, map_smul_eq_mul, norm_mul, norm_mul,
    Complex.norm_real, norm_norm, Real.norm_eq_abs, norm_chirpFun, mul_one]
  let ψ0 : 𝓢(ℝ, ℂ) :=
    modulateCLM (-ξ * frftCsc α)
      (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz g)))
  have hsup : (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ0 ≤
      (2 ^ N : ℝ) * (1 + |frftCsc α|) ^ N * H * (1 + |x|) ^ K * (1 + |ξ|) ^ (2 * N) *
        (1 + |ξ|⁻¹) ^ K := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k', n'⟩ hkn ↦ ?_
    have hk' : k' ≤ K := Finset.le_sup (f := Prod.fst) hkn
    have hn' : n' ≤ N := Finset.le_sup (f := Prod.snd) hkn
    have h1a : 1 + |-ξ * frftCsc α| ≤ (1 + |frftCsc α|) * (1 + |ξ|) := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg ξ, abs_nonneg (frftCsc α)]
    have hpow_a : (1 + |-ξ * frftCsc α|) ^ n' ≤ (1 + |frftCsc α|) ^ N * (1 + |ξ|) ^ N :=
      (pow_le_pow_left₀ (by positivity) h1a n').trans
        ((pow_le_pow_right₀ (by nlinarith [abs_nonneg ξ, abs_nonneg (frftCsc α)]) hn').trans_eq
          (mul_pow _ _ _))
    have hcomp_sup : (Finset.Iic (k', n')).sup (schwartzSeminormFamily ℂ ℝ ℂ)
        (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz g))) ≤
        H * (1 + |x|) ^ K * (1 + |ξ|) ^ N * (1 + |ξ|⁻¹) ^ K := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun ⟨k'', n''⟩ hk''n'' ↦ ?_
      rw [Finset.mem_Iic, Prod.mk_le_mk] at hk''n''
      have hIic : Finset.Iic (k'', n'') ⊆ Finset.Iic (K, N) := fun p hp ↦
        Finset.mem_Iic.mpr ⟨(Finset.mem_Iic.mp hp).1.trans (hk''n''.1.trans hk'),
          (Finset.mem_Iic.mp hp).2.trans (hk''n''.2.trans hn')⟩
      have hsup_g : (Finset.Iic (k'', n'')).sup (schwartzSeminormFamily ℂ ℝ ℂ) (conjSchwartz g) ≤
          (Finset.Iic (K, N)).sup (schwartzSeminormFamily ℂ ℝ ℂ) (conjSchwartz g) :=
        Seminorm.le_def.mp (Finset.sup_mono hIic) _
      have h2k : (2 : ℝ) ^ k'' ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (hk''n''.1.trans hk')
      have hx_le : (1 + |x|) ^ k'' ≤ (1 + |x|) ^ K :=
        pow_le_pow_right₀ (by linarith [abs_nonneg x]) (hk''n''.1.trans hk')
      have hxi_le : (1 + |ξ|) ^ n'' ≤ (1 + |ξ|) ^ N :=
        pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) (hk''n''.2.trans hn')
      have hxi_inv_le : (1 + |ξ|⁻¹) ^ k'' ≤ (1 + |ξ|⁻¹) ^ K :=
        pow_le_pow_right₀ (by linarith [inv_nonneg.mpr (abs_nonneg ξ)]) (hk''n''.1.trans hk')
      exact (seminorm_compSubConst_dilate_le (conjSchwartz g) k'' n'' x hξ).trans
        (by dsimp [H]; gcongr)
    have h2n : (2 : ℝ) ^ n' ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hn'
    calc SchwartzMap.seminorm ℂ k' n' ψ0
        ≤ (2 ^ n' : ℝ) * (1 + |-ξ * frftCsc α|) ^ n' *
            (Finset.Iic (k', n')).sup (schwartzSeminormFamily ℂ ℝ ℂ)
              (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ (conjSchwartz g))) :=
          seminorm_modulateCLM_le k' n' (-ξ * frftCsc α) _
      _ ≤ (2 ^ N : ℝ) * ((1 + |frftCsc α|) ^ N * (1 + |ξ|) ^ N) *
            (H * (1 + |x|) ^ K * (1 + |ξ|) ^ N * (1 + |ξ|⁻¹) ^ K) := by gcongr
      _ = (2 ^ N : ℝ) * (1 + |frftCsc α|) ^ N * H * (1 + |x|) ^ K * (1 + |ξ|) ^ (2 * N) *
            (1 + |ξ|⁻¹) ^ K := by rw [two_mul, pow_add]; ring
  have h1 : SchwartzMap.seminorm ℂ k n (chirpCLM (frftCot α) ψ0) ≤
      (C₀ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ0 := by
    have hle := Seminorm.le_def.mp hC₀ ψ0
    simpa only [q_kn, Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
      NNReal.smul_def, smul_eq_mul, SchwartzMap.schwartzSeminormFamily_apply] using hle
  have h1' : SchwartzMap.seminorm ℂ k n (chirpCLM (frftCot α) ψ0) ≤
      (C₀ : ℝ) * ((2 ^ N : ℝ) * (1 + |frftCsc α|) ^ N * H * (1 + |x|) ^ K *
        (1 + |ξ|) ^ (2 * N) * (1 + |ξ|⁻¹) ^ K) :=
    h1.trans (mul_le_mul_of_nonneg_left hsup C₀.2)
  have hxi1 : |ξ| ≤ 1 + |ξ| := by linarith
  calc |ξ| * ‖frftConst α‖ * SchwartzMap.seminorm ℂ k n (chirpCLM (frftCot α) ψ0)
      ≤ (1 + |ξ|) * ‖frftConst α‖ * ((C₀ : ℝ) *
          ((2 ^ N : ℝ) * (1 + |frftCsc α|) ^ N * H * (1 + |x|) ^ K * (1 + |ξ|) ^ (2 * N) *
            (1 + |ξ|⁻¹) ^ K)) := by gcongr
    _ = C * (1 + |x|) ^ K * (1 + |ξ|) ^ (2 * N + 1) * (1 + |ξ|⁻¹) ^ K := by
        dsimp [C]; rw [pow_succ]; ring

/-- Polynomial seminorm bound for `stockwellTestSchwartz g x ξ` on `ySpace`. -/
theorem stockwellTestSchwartz_seminorm_bound (g : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ∃ (a b d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x ξ : ℝ, ξ ≠ 0 →
      SchwartzMap.seminorm ℂ k n (stockwellTestSchwartz g x ξ) ≤
        C * (1 + |x|) ^ a * (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d := by
  simp_rw [stockwellTestSchwartz_eq_frstTestSchwartz]
  exact frstTestSchwartz_seminorm_bound (Real.pi / 2) g k n

private theorem continuousOn_compSubConst_dilate (h : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      if hξ : p.2 = 0 then (0 : 𝓢(ℝ, ℂ))
      else SchwartzMap.compSubConstCLM ℂ p.1 (dilateCLM p.2 hξ h)) ySpace := by
  let F : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    if hξ : p.2 = 0 then 0 else SchwartzMap.compSubConstCLM ℂ p.1 (dilateCLM p.2 hξ h)
  have hy_eq : ySpace = {p : ℝ × ℝ | p.2 ≠ 0} := Set.ext mem_ySpace_iff
  have hy_open : IsOpen ySpace := by
    rw [hy_eq]; exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  rw [hy_open.continuousOn_iff]; intro ⟨x₀, ξ₀⟩ hξ₀_mem
  have hξ₀ : ξ₀ ≠ 0 := (mem_ySpace_iff (x₀, ξ₀)).mp hξ₀_mem
  rw [ContinuousAt, (schwartz_withSeminorms ℂ ℝ ℂ).tendsto_nhds _ (F (x₀, ξ₀))]
  rintro ⟨k, n⟩ ε hε
  let δ₁ : ℝ := min 1 (|ξ₀| / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min one_pos (half_pos (abs_pos.mpr hξ₀))
  let M : ℝ := (2 ^ (k + 1) * ((Finset.Iic (k + 1, n)).sup (schwartzSeminormFamily ℂ ℝ ℂ) h)) *
    (1 + (|x₀| + 1)) ^ (k + 1) * (1 + (|ξ₀| + 1)) ^ n * (1 + 2 / |ξ₀|) ^ (k + 1)
  have hM_nonneg : 0 ≤ M := by positivity
  let R : ℝ := max 1 (4 * (M + 1) / ε)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let G : (ℝ × ℝ) × ℝ → ℂ := fun qt ↦ qt.1.2 ^ n * iteratedDeriv n h (qt.1.2 * (qt.2 - qt.1.1))
  have hG_cont : Continuous G :=
    ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst)).pow n).mul
      (((h.smooth n).continuous_iteratedDeriv' n).comp
        ((continuous_snd.comp continuous_fst).mul
          (continuous_snd.sub (continuous_fst.comp continuous_fst))))
  have hG_uc : UniformContinuousOn G (Metric.closedBall (x₀, ξ₀) δ₁ ×ˢ Icc (-R) R) :=
    ((isCompact_closedBall (x₀, ξ₀) δ₁).prod isCompact_Icc).uniformContinuousOn_of_continuous
      hG_cont.continuousOn
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuousOn_iff.mp hG_uc
    (ε / (2 * (1 + R) ^ k)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (x₀, ξ₀) (lt_min hδ₁_pos hδ₂_pos)] with q hq
  have hq1 : q ∈ Metric.closedBall (x₀, ξ₀) δ₁ :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hq)
  have hq2 : dist q (x₀, ξ₀) < δ₂ := lt_of_lt_of_le (Metric.mem_ball.mp hq) (min_le_right _ _)
  have hball_bd (p : ℝ × ℝ) (hp : p ∈ Metric.closedBall (x₀, ξ₀) δ₁) :
      p.2 ≠ 0 ∧ |p.1| ≤ |x₀| + 1 ∧ |p.2| ≤ |ξ₀| + 1 ∧ |p.2|⁻¹ ≤ 2 / |ξ₀| := by
    have hd := Metric.mem_closedBall.mp hp
    have hd1 : |p.1 - x₀| ≤ 1 := by
      simpa [Real.dist_eq] using (le_max_left (dist p.1 x₀) (dist p.2 ξ₀)).trans
        (hd.trans (min_le_left _ _))
    have hd2 : |p.2 - ξ₀| ≤ |ξ₀| / 2 := by
      simpa [Real.dist_eq] using (le_max_right (dist p.1 x₀) (dist p.2 ξ₀)).trans
        (hd.trans (min_le_right _ _))
    have hd2_1 : |p.2 - ξ₀| ≤ 1 := by
      simpa [Real.dist_eq] using (le_max_right (dist p.1 x₀) (dist p.2 ξ₀)).trans
        (hd.trans (min_le_left _ _))
    have hlo : |ξ₀| / 2 ≤ |p.2| := by linarith [abs_sub_abs_le_abs_sub ξ₀ p.2, abs_sub_comm ξ₀ p.2]
    have hp2_ne : p.2 ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hlo; linarith [abs_pos.mpr hξ₀]
    refine ⟨hp2_ne, by linarith [abs_sub_abs_le_abs_sub p.1 x₀],
      by linarith [abs_sub_abs_le_abs_sub p.2 ξ₀], ?_⟩
    rw [← one_div, div_le_iff₀ (abs_pos.mpr hp2_ne)]
    calc 1 = (2 / |ξ₀|) * (|ξ₀| / 2) := by field_simp [abs_ne_zero.mpr hξ₀]
      _ ≤ (2 / |ξ₀|) * |p.2| := by gcongr
  obtain ⟨hq_ne, _, _, _⟩ := hball_bd q hq1
  have hF_deriv (p : ℝ × ℝ) {hp : p.2 ≠ 0} (t : ℝ) :
      iteratedDeriv n (F p) t = G (p, t) := by
    have hfun : (F p : ℝ → ℂ) = fun s : ℝ ↦ (fun y : ℝ ↦ h (p.2 * y)) (s - p.1) := by
      ext s; simp [F, hp, SchwartzMap.compSubConstCLM_apply, dilateCLM_apply, dilateFun_apply]
    have hsh := congrFun (iteratedDeriv_comp_sub_const n (fun y : ℝ ↦ h (p.2 * y)) p.1) t
    have hdc := congrFun (iteratedDeriv_comp_const_smul (n := n) (h.smooth n) p.2) (t - p.1)
    rw [hfun, hsh, hdc, Complex.real_smul, Complex.ofReal_pow]
  have htail (p : ℝ × ℝ) (hp : p.2 ≠ 0) (hpm : p ∈ Metric.closedBall (x₀, ξ₀) δ₁)
      {t : ℝ} (ht : R < |t|) : |t| ^ k * ‖iteratedDeriv n (F p) t‖ ≤ ε / 4 := by
    obtain ⟨_, hx, hxi, hinv⟩ := hball_bd p hpm
    have hsemi : SchwartzMap.seminorm ℂ (k + 1) n (F p) ≤ M := by
      simp only [F, hp, ↓reduceDIte]
      refine (seminorm_compSubConst_dilate_le h (k + 1) n p.1 hp).trans ?_
      dsimp [M]; gcongr
    have h1 : |t| ^ (k + 1) * ‖iteratedDeriv n (F p) t‖ ≤ M :=
      ((F p).le_seminorm' ℂ (k + 1) n t).trans hsemi
    have ht_pos : 0 < |t| := lt_trans hR_pos ht
    have hMR : M / R ≤ ε / 4 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num)]
      have h4R : 4 * (M + 1) / ε ≤ R := le_max_right _ _
      have := (div_le_iff₀ hε).mp h4R
      linarith
    calc |t| ^ k * ‖iteratedDeriv n (F p) t‖
        = (|t| ^ (k + 1) * ‖iteratedDeriv n (F p) t‖) / |t| := by
          rw [pow_succ]; field_simp [ht_pos.ne']
      _ ≤ M / R := by gcongr
      _ ≤ ε / 4 := hMR
  rw [SchwartzMap.schwartzSeminormFamily_apply]
  refine (SchwartzMap.seminorm_le_bound' ℂ k n (F q - F (x₀, ξ₀)) (half_pos hε).le
      fun t ↦ ?_).trans_lt (half_lt_self hε)
  have hsub_d : iteratedDeriv n (⇑(F q - F (x₀, ξ₀))) t =
      iteratedDeriv n (F q) t - iteratedDeriv n (F (x₀, ξ₀)) t := by
    change iteratedDeriv n ((F q : ℝ → ℂ) - (F (x₀, ξ₀) : ℝ → ℂ)) t = _
    exact iteratedDeriv_sub ((F q).smooth n).contDiffAt ((F (x₀, ξ₀)).smooth n).contDiffAt
  rw [hsub_d]
  by_cases ht : |t| ≤ R
  · have ht_mem : t ∈ Icc (-R) R := abs_le.mp ht
    have hd_pair : dist (q, t) ((x₀, ξ₀), t) < δ₂ := by
      simpa [Prod.dist_eq] using hq2
    have hG_lt := hδ₂ (q, t) ⟨hq1, ht_mem⟩ ((x₀, ξ₀), t)
      ⟨Metric.mem_closedBall_self hδ₁_pos.le, ht_mem⟩ hd_pair
    rw [dist_eq_norm, ← hF_deriv q (hp := hq_ne) t, ← hF_deriv (x₀, ξ₀) (hp := hξ₀) t] at hG_lt
    have htk : |t| ^ k ≤ (1 + R) ^ k := pow_le_pow_left₀ (abs_nonneg t) (by linarith) k
    calc |t| ^ k * ‖iteratedDeriv n (F q) t - iteratedDeriv n (F (x₀, ξ₀)) t‖
        ≤ (1 + R) ^ k * (ε / (2 * (1 + R) ^ k)) := by gcongr
      _ = ε / 2 := by field_simp [(by positivity : (1 + R) ^ k ≠ 0)]
  · have hlt : R < |t| := lt_of_not_ge ht
    have h1 := htail q hq_ne hq1 hlt
    have h2 := htail (x₀, ξ₀) hξ₀ (Metric.mem_closedBall_self hδ₁_pos.le) hlt
    calc |t| ^ k * ‖iteratedDeriv n (F q) t - iteratedDeriv n (F (x₀, ξ₀)) t‖
        ≤ |t| ^ k * (‖iteratedDeriv n (F q) t‖ + ‖iteratedDeriv n (F (x₀, ξ₀)) t‖) := by
          gcongr; exact norm_sub_le _ _
      _ = |t| ^ k * ‖iteratedDeriv n (F q) t‖ + |t| ^ k * ‖iteratedDeriv n (F (x₀, ξ₀)) t‖ := by
          ring
      _ ≤ ε / 4 + ε / 4 := add_le_add h1 h2
      _ = ε / 2 := by ring

/-- Continuity of `(x, ξ) ↦ frstTestSchwartz α g x ξ` from `ySpace` to `𝓢(ℝ, ℂ)`. -/
theorem continuousOn_frstTestSchwartz (α : ℝ) (g : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ frstTestSchwartz α g p.1 p.2) ySpace := by
  let S : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    (((‖p.2‖ : ℝ) : ℂ) * frftConst α * chirpFun (frftCot α) p.2) •
      chirpCLM (frftCot α)
        (modulateCLM (-p.2 * frftCsc α)
          (if hξ : p.2 = 0 then 0 else SchwartzMap.compSubConstCLM ℂ p.1
            (dilateCLM p.2 hξ (conjSchwartz g))))
  have hS : ContinuousOn S ySpace := by
    have hc_sc : Continuous (fun p : ℝ × ℝ ↦
        (((‖p.2‖ : ℝ) : ℂ) * frftConst α * chirpFun (frftCot α) p.2)) :=
      ((Complex.continuous_ofReal.comp continuous_snd.norm).mul continuous_const).mul
        ((hasTemperateGrowth_chirpFun (frftCot α)).1.continuous.comp continuous_snd)
    have hc_mod : ContinuousOn (fun p : ℝ × ℝ ↦
        modulateCLM (-p.2 * frftCsc α)
          (if hξ : p.2 = 0 then 0 else SchwartzMap.compSubConstCLM ℂ p.1
            (dilateCLM p.2 hξ (conjSchwartz g)))) ySpace :=
      continuous_modulateCLM_prod.comp_continuousOn
        (((continuous_snd.neg.mul continuous_const).continuousOn).prodMk
          (continuousOn_compSubConst_dilate (conjSchwartz g)))
    exact hc_sc.continuousOn.smul ((chirpCLM (frftCot α)).continuous.comp_continuousOn hc_mod)
  refine hS.congr fun p hp ↦ ?_
  have hp0 : p.2 ≠ 0 := (mem_ySpace_iff p).mp hp
  simp [S, hp0, frstTestSchwartz_eq_of_ne_zero α g p.1 hp0]

/-- Continuity of `(x, ξ) ↦ stockwellTestSchwartz g x ξ` from `ySpace` to `𝓢(ℝ, ℂ)`. -/
theorem continuousOn_stockwellTestSchwartz (g : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ stockwellTestSchwartz g p.1 p.2) ySpace := by
  simp_rw [stockwellTestSchwartz_eq_frstTestSchwartz]
  exact continuousOn_frstTestSchwartz (Real.pi / 2) g

/-! ### 3. Rapid decay of the Lizorkin synthesis pairing -/

private theorem integrable_iteratedDeriv_schwartz (S : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Integrable (iteratedDeriv m (S : ℝ → ℂ)) volume := by
  have hfun : iteratedDeriv m (S : ℝ → ℂ) =
      fun w : ℝ ↦ (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ m) S) w :=
    funext fun w ↦ (iterate_lineDerivOp_one_apply S m w).symm
  rw [hfun]
  exact (((LineDeriv.lineDerivOpCLM ℂ 𝓢(ℝ, ℂ) (1 : ℝ)) ^ m) S).integrable (μ := volume)

private theorem rpow_neg_natCast_mul_add_inv_le {a : ℝ} (ha0 : 0 < a) (hcond : 1 ≤ a ∨ a < 1)
    (q : ℕ) :
    (if 1 ≤ a then a ^ (-(q : ℝ)) else a ^ (q : ℝ)) ≤
      (2 ^ q : ℝ) * (a + a⁻¹) ^ (-(q : ℝ)) := by
  have hsum_pos : 0 < a + a⁻¹ := by positivity
  rw [Real.rpow_neg hsum_pos.le, Real.rpow_natCast]
  rcases hcond with h1 | hlt1
  · simp only [h1, ↓reduceIte, Real.rpow_neg ha0.le, Real.rpow_natCast]
    calc (a ^ q)⁻¹ = ((2 * a) ^ q)⁻¹ * (2 ^ q : ℝ) := by rw [mul_pow]; field_simp [ha0.ne']
      _ ≤ ((a + a⁻¹) ^ q)⁻¹ * (2 ^ q : ℝ) := by gcongr; linarith [inv_le_one_of_one_le₀ h1]
      _ = (2 ^ q : ℝ) * ((a + a⁻¹) ^ q)⁻¹ := mul_comm _ _
  · have hnot : ¬ (1 ≤ a) := not_le.mpr hlt1
    simp only [hnot, ↓reduceIte, Real.rpow_natCast]
    have ha_le : a ≤ a⁻¹ := by
      rw [← one_div, le_div_iff₀ ha0]; nlinarith [sq_nonneg a]
    have hpow : (a + a⁻¹) ^ q ≤ (2 * a⁻¹) ^ q := pow_le_pow_left₀ hsum_pos.le (by linarith) q
    rw [mul_pow, inv_pow] at hpow
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hsum_pos q)]
    have h1 : a ^ q * (a + a⁻¹) ^ q ≤ a ^ q * ((2 ^ q : ℝ) * (a ^ q)⁻¹) := by gcongr
    calc a ^ q * (a + a⁻¹) ^ q ≤ a ^ q * ((2 ^ q : ℝ) * (a ^ q)⁻¹) := h1
      _ = (2 ^ q : ℝ) := by field_simp [ha0.ne']

/-- Rapid-decay `(x, ξ, ξ⁻¹)` estimate for the Lizorkin synthesis pairing
`∫ t, φ(t) * ψ(ξ(t - x)) * exp(i c₂ ξ t) dt` when `modulateCLM c₂ ψ ∈ 𝓢₀(ℝ)` and `φ ∈ 𝓢₀(ℝ)`. -/
theorem norm_lizorkin_synth_pairing_le {c₂ : ℝ} {ψ : 𝓢(ℝ, ℂ)}
    (hψ : modulateCLM c₂ ψ ∈ SchwartzMap.lizorkinSubmodule ℝ) (p q : ℕ) :
    ∃ (I : Finset (ℕ × ℕ)) (C : ℝ≥0), ∀ φ : 𝓢(ℝ, ℂ), φ ∈ SchwartzMap.lizorkinSubmodule ℝ →
      ∀ x ξ : ℝ, ξ ≠ 0 →
        (1 + |x|) ^ p * ‖∫ t : ℝ, φ t * ψ (ξ * (t - x)) *
            Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (t : ℂ))‖ ≤
          (C : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
  let ψ₀ : 𝓢(ℝ, ℂ) := modulateCLM c₂ ψ
  let ψhat : 𝓢(ℝ, ℂ) := fourierSymmCLM ψ₀
  have hψ_psi : ψhat ∈ SchwartzMap.psiSubmodule ℝ :=
    mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hψ
  let M_ψ (n : ℕ) : ℝ := ∫ u : ℝ, (1 + |u| ^ (q + p)) * ‖iteratedDeriv n ψhat u‖
  have hM_ψ_nonneg (n : ℕ) : 0 ≤ M_ψ n := integral_nonneg fun _ ↦ by positivity
  let Q₁ : Seminorm ℂ 𝓢(ℝ, ℂ) :=
    ((Finset.Iic (q + 2, p + q + p)).sup (schwartzSeminormFamily ℂ ℝ ℂ)).comp
      fourierSymmCLM.toLinearMap
  have hQ₁_cont : Continuous ⇑Q₁ :=
    ((schwartz_withSeminorms ℂ ℝ ℂ).finset_sups.continuous_seminorm _).comp
      fourierSymmCLM.continuous
  obtain ⟨I, C₀, _, hC₀⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ ℝ ℂ) Q₁ hQ₁_cont
  let Bψ1 : ℝ := ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) *
    SchwartzMap.seminorm ℂ 0 ((p - j) + q) ψhat * (2 ^ (q + 2) * Real.pi)
  let Bψ2 : ℝ := ∑ j ∈ Finset.range (p + 1), (p.choose j : ℝ) * M_ψ (p - j)
  let B0_1 : ℝ := SchwartzMap.seminorm ℂ 0 q ψhat * (2 ^ (q + 2) * Real.pi)
  let B0_2 : ℝ := M_ψ 0
  let Btot : ℝ := 2 ^ p * (2 ^ q : ℝ) * (B0_1 + B0_2 + Bψ1 + Bψ2) * (C₀ : ℝ)
  have hBtot0 : 0 ≤ Btot := by
    have h1 : 0 ≤ Bψ1 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2 : 0 ≤ Bψ2 := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_ψ_nonneg _)
    have h3 : 0 ≤ B0_2 := hM_ψ_nonneg 0
    positivity
  refine ⟨I, ⟨Btot, hBtot0⟩, fun φ hφ x ξ hξ ↦ ?_⟩
  let φhat : 𝓢(ℝ, ℂ) := fourierSymmCLM φ
  have hφ_psi : φhat ∈ SchwartzMap.psiSubmodule ℝ :=
    mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hφ
  let H : 𝓢(ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (dilateCLM (-ξ⁻¹) (neg_ne_zero.mpr (inv_ne_zero hξ)) ψhat : ℝ → ℂ)
      φhat
  have hH_val (w : ℝ) : H w = φhat w * ψhat (-w / ξ) := by
    simp only [H, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth _),
      smul_eq_mul, dilateCLM_apply, dilateFun_apply]
    ring_nf
  have hint_eq : ∫ t : ℝ, φ t * ψ (ξ * (t - x)) *
      Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (t : ℂ)) =
      ((|ξ| : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (x : ℂ)) *
        ∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by
    let h_t : 𝓢(ℝ, ℂ) := conjSchwartz (modulateCLM (c₂ * ξ)
      (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ ψ)))
    have hL : ∫ t : ℝ, φ t * ψ (ξ * (t - x)) *
        Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (t : ℂ)) =
        ∫ t : ℝ, φ t * star (h_t t) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp [h_t, modulateCLM_apply, modulateFun_apply, SchwartzMap.compSubConstCLM_apply,
        dilateCLM_apply, dilateFun_apply]; ring
    have hstar_h (w : ℝ) : star (fourierSymmCLM h_t w) =
        ((|ξ| : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (x : ℂ)) *
          ψhat (-w / ξ) * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by
      have hconj : fourierSymmCLM h_t w = star (fourierSymmCLM
          (modulateCLM (c₂ * ξ) (SchwartzMap.compSubConstCLM ℂ x (dilateCLM ξ hξ ψ))) (-w)) := by
        rw [fourierSymmCLM_apply, fourierSymmCLM_apply, fourierSymm_def, fourierSymm_def,
          star_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
          mul_comm _ ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)]
        congr 1; rw [← integral_conj]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only; rw [map_mul, ← Complex.exp_conj]
        simp only [h_t, conjSchwartz_apply, Complex.star_def, map_mul,
          map_neg, Complex.conj_I, Complex.conj_ofReal]
        congr 2; push_cast; ring
      rw [hconj, star_star, fourierSymmCLM_modulateCLM]
      have hdil_eq : dilateCLM ξ hξ ψ = dilateCLM (ξ⁻¹)⁻¹ (inv_ne_zero (inv_ne_zero hξ)) ψ := by
        ext u; simp [dilateCLM_apply, dilateFun_apply]
      rw [hdil_eq, fourierSymmCLM_compSubConst_dilate ψ x (inv_ne_zero hξ) (-w - c₂ * ξ), abs_inv]
      have hψ_eval : fourierSymmCLM ψ (ξ⁻¹ * (-w - c₂ * ξ)) = ψhat (-w / ξ) := by
        dsimp [ψhat, ψ₀]; rw [fourierSymmCLM_modulateCLM]; congr 1; field_simp [hξ]
      rw [hψ_eval, Complex.ofReal_inv]
      have hexp : Complex.exp (-Complex.I * (x : ℂ) * ((-w - c₂ * ξ : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * (x : ℂ) * (w : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [hL, ← integral_fourierSymmCLM_mul_star φ h_t]
    have hrew : (fun w : ℝ ↦ fourierSymmCLM φ w * star (fourierSymmCLM h_t w)) = fun w : ℝ ↦
        (((|ξ| : ℝ)⁻¹ : ℂ) * Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (x : ℂ))) *
          (H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))) := by
      ext w; rw [hstar_h w, hH_val w]; simp only [φhat]; ring
    rw [hrew, integral_const_mul]
  have hnorm_eq : ‖∫ t : ℝ, φ t * ψ (ξ * (t - x)) *
      Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (t : ℂ))‖ =
      |ξ|⁻¹ * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ := by
    rw [hint_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_abs,
      show Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (x : ℂ) =
        Complex.I * ((c₂ * ξ * x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hH_deriv (k : ℕ) (w : ℝ) :
      ‖iteratedDeriv k (H : ℝ → ℂ) w‖ ≤ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
          ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ * ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖ := by
    have hfun : (H : ℝ → ℂ) = (φhat : ℝ → ℂ) * (fun u : ℝ ↦ ψhat ((-ξ⁻¹) * u)) := by
      ext u; rw [Pi.mul_apply, hH_val]; congr 2; field_simp [hξ]
    have hcd : ContDiff ℝ k (fun u : ℝ ↦ ψhat ((-ξ⁻¹) * u)) :=
      (ψhat.smooth k).comp (contDiff_const.mul contDiff_id)
    rw [hfun, iteratedDeriv_mul ((φhat.smooth k).contDiffAt) hcd.contDiffAt]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hdc :=
      congrFun (iteratedDeriv_comp_const_smul (n := k - j) (ψhat.smooth (k - j)) (-ξ⁻¹)) w
    rw [norm_mul, norm_mul, Complex.norm_natCast, hdc, norm_smul, norm_pow,
      Real.norm_eq_abs, abs_neg, abs_inv]
    rw [show (-ξ⁻¹) * w = -w / ξ by field_simp [hξ]]; apply le_of_eq; ring
  have hk_bound (k : ℕ) (hk : k = 0 ∨ k = p) :
      |x| ^ k * |ξ|⁻¹ * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
        (2 ^ q : ℝ) * (if k = 0 then B0_1 + B0_2 else Bψ1 + Bψ2) * Q₁ φ *
          (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
    have hk_le : k ≤ p := by rcases hk with rfl | rfl <;> omega
    have hstep1 : |x| ^ k * |ξ|⁻¹ * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
        |ξ|⁻¹ * ∫ w : ℝ, ‖iteratedDeriv k (H : ℝ → ℂ) w‖ := by
      calc |x| ^ k * |ξ|⁻¹ * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖
          = |ξ|⁻¹ * (|x| ^ k * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖) := by
            ring
        _ ≤ |ξ|⁻¹ * ∫ w : ℝ, ‖iteratedDeriv k (H : ℝ → ℂ) w‖ :=
            mul_le_mul_of_nonneg_left (integral_mul_cexp_bound_of_schwartz H k x)
              (inv_nonneg.mpr (abs_nonneg _))
    have hterm_int (j : ℕ) :
        Integrable (fun w : ℝ ↦
          ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ * ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖)
          volume :=
      ((integrable_iteratedDeriv_schwartz φhat j).norm.mul_const _).mono'
        (((φhat.smooth j).continuous_iteratedDeriv' j).norm.mul
          (((ψhat.smooth (k - j)).continuous_iteratedDeriv' (k - j)).norm.comp
            (continuous_id.neg.div_const ξ))).aestronglyMeasurable
        (.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
          gcongr; simpa using ψhat.le_seminorm' ℂ 0 (k - j) (-w / ξ))
    have hsum_bd : ∫ w : ℝ, ‖iteratedDeriv k (H : ℝ → ℂ) w‖ ≤ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
          ∫ w : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
            ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖ := by
      have hint_sum : Integrable (fun w : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
            (‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖)) volume :=
        integrable_finsetSum _ fun j _ ↦ ((hterm_int j).const_mul _)
      refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_sum
        (.of_forall fun w ↦ (hH_deriv k w).trans_eq (by
          refine Finset.sum_congr rfl fun j _ ↦ by ring))).trans_eq ?_
      rw [integral_finsetSum _ fun j _ ↦ (hterm_int j).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
    by_cases h1 : 1 ≤ |ξ|
    · have hpow_r : |ξ| ^ (-(q : ℝ)) ≤ (2 ^ q : ℝ) * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
        simpa [h1] using rpow_neg_natCast_mul_add_inv_le hξ_pos (Or.inl h1) q
      have hterm_ge1 (j : ℕ) (hj : j ≤ k) :
          |ξ|⁻¹ * ((k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
            ∫ w : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖) ≤
            (k.choose j : ℝ) * SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat *
              (2 ^ (q + 2) * Real.pi) * Q₁ φ * |ξ| ^ (-(q : ℝ)) := by
        have hψ_bd (w : ℝ) : ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖ ≤
            SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat * |w| ^ q * |ξ| ^ (-(q : ℝ)) := by
          have hmv := norm_iteratedDeriv_le_seminorm_mul_pow_zero hψ_psi (k - j) q (-w / ξ)
          rw [neg_div, abs_neg, abs_div, div_pow] at hmv
          rw [← neg_div] at hmv
          rw [Real.rpow_neg hξ_pos.le, Real.rpow_natCast, mul_assoc]
          exact hmv.trans_eq (by rw [div_eq_mul_inv])
        have hφ_int : ∫ w : ℝ, |w| ^ q * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ ≤
            (2 ^ (q + 2) * Real.pi) * Q₁ φ := by
          have hpt (w : ℝ) : |w| ^ q * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ ≤
              (2 ^ (q + 2) * Q₁ φ) * (1 + w ^ 2)⁻¹ := by
            have h1w : (1 + |w|) ^ (q + 2) * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ ≤
                2 ^ (q + 2) * Q₁ φ := by
              have hle := φhat.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (q + 2, p + q + p))
                (k := q + 2) (n := j) le_rfl (by omega) w
              have hsup_eq : ((Finset.Iic (q + 2, p + q + p)).sup fun m ↦
                  SchwartzMap.seminorm ℂ m.1 m.2) φhat =
                  (Finset.Iic (q + 2, p + q + p)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φhat :=
                congrArg (fun S : Seminorm ℂ 𝓢(ℝ, ℂ) ↦ S φhat)
                  (Finset.sup_congr rfl fun m _ ↦
                    (SchwartzMap.schwartzSeminormFamily_apply ℂ ℝ ℂ m.1 m.2).symm)
              rw [hsup_eq] at hle
              simpa [Q₁, φhat, Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
                hle
            have h12 : (1 + |w|) ^ 2 ≤ (1 + |w|) ^ (q + 2) :=
              pow_le_pow_right₀ (by linarith [abs_nonneg w]) (by omega)
            have hw2 : 1 + w ^ 2 ≤ (1 + |w|) ^ 2 := by
              rw [← sq_abs w]; nlinarith [abs_nonneg w]
            calc |w| ^ q * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖
                ≤ (1 + |w|) ^ q * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ := by gcongr; linarith
              _ = ((1 + |w|) ^ (q + 2) * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖) *
                    ((1 + |w|) ^ 2)⁻¹ := by
                  rw [pow_add]; field_simp [(by positivity : 1 + |w| ≠ 0)]
              _ ≤ (2 ^ (q + 2) * Q₁ φ) * (1 + w ^ 2)⁻¹ := by gcongr
          calc ∫ w : ℝ, |w| ^ q * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖
              ≤ ∫ w : ℝ, (2 ^ (q + 2) * Q₁ φ) * (1 + w ^ 2)⁻¹ :=
                integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
                  (integrable_inv_one_add_sq.const_mul _) (.of_forall hpt)
            _ = (2 ^ (q + 2) * Q₁ φ) * Real.pi := by
                rw [integral_const_mul, integral_univ_inv_one_add_sq]
            _ = (2 ^ (q + 2) * Real.pi) * Q₁ φ := by ring
        have hint_bd : ∫ w : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖ ≤
            SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat * ((2 ^ (q + 2) * Real.pi) * Q₁ φ) *
              |ξ| ^ (-(q : ℝ)) := by
          have hint_q :
              Integrable (fun w : ℝ ↦ |w| ^ q * ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖) volume := by
            simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
              φhat.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) q j
          refine (integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            ((hint_q.const_mul (SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat)).mul_const
              (|ξ| ^ (-(q : ℝ))))
            (.of_forall fun w ↦ ?_)).trans ?_
          · exact (mul_le_mul_of_nonneg_left (hψ_bd w) (norm_nonneg _)).trans_eq (by ring)
          · rw [integral_mul_const, integral_const_mul]; gcongr
        have hxi_le1 : |ξ|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        have hxi_pow : |ξ|⁻¹ ^ (k - j) ≤ 1 := pow_le_one₀ (by positivity) hxi_le1
        calc |ξ|⁻¹ * ((k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
              ∫ w : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
                ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖)
            ≤ 1 * ((k.choose j : ℝ) * 1 *
                (SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat * ((2 ^ (q + 2) * Real.pi) * Q₁ φ) *
                  |ξ| ^ (-(q : ℝ)))) := by gcongr
          _ = (k.choose j : ℝ) * SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat *
                (2 ^ (q + 2) * Real.pi) * Q₁ φ * |ξ| ^ (-(q : ℝ)) := by ring
      refine hstep1.trans ((mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans ?_)
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj ↦
        hterm_ge1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          one_mul, tsub_zero, ↓reduceIte, B0_1]
        have hB20 : 0 ≤ B0_2 := hM_ψ_nonneg 0
        calc SchwartzMap.seminorm ℂ 0 (0 + q) ψhat * (2 ^ (q + 2) * Real.pi) * Q₁ φ *
              |ξ| ^ (-(q : ℝ))
            ≤ (B0_1 + B0_2) * Q₁ φ * ((2 ^ q : ℝ) * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ))) := by
              rw [zero_add]; gcongr; linarith
          _ = _ := by ring
      · have hkp : k = p := hk.resolve_left hk0
        subst hkp
        simp only [hk0, ↓reduceIte]
        have hB20 : 0 ≤ Bψ2 :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_ψ_nonneg _)
        calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
              SchwartzMap.seminorm ℂ 0 ((k - j) + q) ψhat * (2 ^ (q + 2) * Real.pi) * Q₁ φ *
                |ξ| ^ (-(q : ℝ))
            = Bψ1 * Q₁ φ * |ξ| ^ (-(q : ℝ)) := by
              dsimp [Bψ1]; simp_rw [← Finset.sum_mul]
          _ ≤ (Bψ1 + Bψ2) * Q₁ φ * ((2 ^ q : ℝ) * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ))) := by
              gcongr; linarith
          _ = _ := by ring
    · have hlt1 : |ξ| < 1 := lt_of_not_ge h1
      have hpow_r : |ξ| ^ (q : ℝ) ≤ (2 ^ q : ℝ) * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
        simpa [not_le.mpr hlt1] using rpow_neg_natCast_mul_add_inv_le hξ_pos (Or.inr hlt1) q
      have hterm_lt1 (j : ℕ) (hj : j ≤ k) :
          |ξ|⁻¹ * ((k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
            ∫ w : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖) ≤
            (k.choose j : ℝ) * M_ψ (k - j) * Q₁ φ * |ξ| ^ q := by
        have hcomp := Measure.integral_comp_mul_left (fun w : ℝ ↦
          ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ * ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖)
          (-ξ)
        simp only [abs_inv, abs_neg, smul_eq_mul,
          show ∀ u : ℝ, -((-ξ) * u) / ξ = u from fun u ↦ by field_simp [hξ]] at hcomp
        have hsub_int : |ξ|⁻¹ * ∫ w : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) w‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) (-w / ξ)‖ =
            ∫ u : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) (-ξ * u)‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖ := hcomp.symm
        rw [mul_left_comm |ξ|⁻¹, hsub_int]
        have hφ_bd (u : ℝ) : ‖iteratedDeriv j (φhat : ℝ → ℂ) (-ξ * u)‖ ≤
            Q₁ φ * (|ξ| ^ (k - j) * |ξ| ^ q * (1 + |u| ^ (q + p))) := by
          have hmv := norm_iteratedDeriv_le_seminorm_mul_pow_zero hφ_psi j (k - j + q) (-ξ * u)
          have hsemi_le : SchwartzMap.seminorm ℂ 0 (j + (k - j + q)) φhat ≤ Q₁ φ :=
            Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) (Finset.mem_Iic.mpr
              (Prod.mk_le_mk.mpr ⟨Nat.zero_le _, by omega⟩)) φhat
          have hpow_u : |u| ^ (k - j + q) ≤ 1 + |u| ^ (q + p) := by
            by_cases hu : |u| ≤ 1
            · exact (pow_le_one₀ (abs_nonneg u) hu).trans
                (by linarith [pow_nonneg (abs_nonneg u) (q + p)])
            · have hgt : 1 ≤ |u| := (lt_of_not_ge hu).le
              exact (pow_le_pow_right₀ hgt (by omega : k - j + q ≤ q + p)).trans (by linarith)
          calc ‖iteratedDeriv j (φhat : ℝ → ℂ) (-ξ * u)‖
              ≤ Q₁ φ * |-ξ * u| ^ (k - j + q) := hmv.trans (mul_le_mul_of_nonneg_right hsemi_le
                (by positivity))
            _ = Q₁ φ * (|ξ| ^ (k - j) * |ξ| ^ q * |u| ^ (k - j + q)) := by
                rw [abs_mul, abs_neg, mul_pow, pow_add]
            _ ≤ Q₁ φ * (|ξ| ^ (k - j) * |ξ| ^ q * (1 + |u| ^ (q + p))) := by gcongr
        have hψ_m : Integrable
            (fun u : ℝ ↦ (1 + |u| ^ (q + p)) * ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖)
            volume := by
          have h0 : Integrable (fun u : ℝ ↦ ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖) volume :=
            (integrable_iteratedDeriv_schwartz ψhat (k - j)).norm
          have hqp : Integrable
              (fun u : ℝ ↦ |u| ^ (q + p) * ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖) volume := by
            simpa [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using
              ψhat.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) (q + p) (k - j)
          exact (h0.add hqp).congr (.of_forall fun u ↦ by
            simp only [Pi.add_apply, pow_add]; ring)
        have hint_le : ∫ u : ℝ, ‖iteratedDeriv j (φhat : ℝ → ℂ) (-ξ * u)‖ *
              ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖ ≤
            Q₁ φ * |ξ| ^ (k - j) * |ξ| ^ q * M_ψ (k - j) := by
          rw [← integral_const_mul]
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
            (hψ_m.const_mul _) (.of_forall fun u ↦ ?_)
          dsimp only
          calc ‖iteratedDeriv j (φhat : ℝ → ℂ) (-ξ * u)‖ *
                ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖
              ≤ (Q₁ φ * (|ξ| ^ (k - j) * |ξ| ^ q * (1 + |u| ^ (q + p)))) *
                  ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖ := by gcongr; exact hφ_bd u
            _ = (Q₁ φ * |ξ| ^ (k - j) * |ξ| ^ q) *
                  ((1 + |u| ^ (q + p)) * ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖) := by ring
        calc (k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) * ∫ u : ℝ,
              ‖iteratedDeriv j (φhat : ℝ → ℂ) (-ξ * u)‖ *
                ‖iteratedDeriv (k - j) (ψhat : ℝ → ℂ) u‖
            ≤ (k.choose j : ℝ) * |ξ|⁻¹ ^ (k - j) *
                (Q₁ φ * |ξ| ^ (k - j) * |ξ| ^ q * M_ψ (k - j)) := by gcongr
          _ = (k.choose j : ℝ) * M_ψ (k - j) * Q₁ φ * |ξ| ^ q *
                ((|ξ|⁻¹ * |ξ|) ^ (k - j)) := by rw [mul_pow]; ring
          _ = (k.choose j : ℝ) * M_ψ (k - j) * Q₁ φ * |ξ| ^ q := by
              rw [inv_mul_cancel₀ hξ_pos.ne', one_pow, mul_one]
      refine hstep1.trans ((mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans ?_)
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun j hj ↦
        hterm_lt1 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
          one_mul, tsub_zero, ↓reduceIte, B0_2]
        have hB10 : 0 ≤ B0_1 := by positivity
        rw [← Real.rpow_natCast |ξ| q]
        calc M_ψ 0 * Q₁ φ * |ξ| ^ (q : ℝ)
            ≤ (B0_1 + M_ψ 0) * Q₁ φ * ((2 ^ q : ℝ) * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ))) := by
              gcongr; linarith
          _ = _ := by ring
      · have hkp : k = p := hk.resolve_left hk0
        subst hkp
        simp only [hk0, ↓reduceIte]
        have hB10 : 0 ≤ Bψ1 := Finset.sum_nonneg fun _ _ ↦ by positivity
        calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M_ψ (k - j) * Q₁ φ * |ξ| ^ q
            = Bψ2 * Q₁ φ * |ξ| ^ (q : ℝ) := by
              rw [Real.rpow_natCast]; dsimp [Bψ2]; simp_rw [← Finset.sum_mul]
          _ ≤ (Bψ1 + Bψ2) * Q₁ φ * ((2 ^ q : ℝ) * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ))) := by
              gcongr; linarith
          _ = _ := by ring
  have h1x : (1 + |x|) ^ p ≤ 2 ^ p * max 1 (|x| ^ p) := by
    rcases le_total |x| 1 with hx | hx
    · calc (1 + |x|) ^ p ≤ (1 + 1 : ℝ) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 2 ^ p * 1 := by norm_num
        _ ≤ 2 ^ p * max 1 (|x| ^ p) := by gcongr; exact le_max_left _ _
    · calc (1 + |x|) ^ p ≤ (|x| + |x|) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
        _ = 2 ^ p * |x| ^ p := by rw [← two_mul, mul_pow]
        _ ≤ 2 ^ p * max 1 (|x| ^ p) := by gcongr; exact le_max_right _ _
  have hk0 := hk_bound 0 (Or.inl rfl)
  have hkp := hk_bound p (Or.inr rfl)
  simp only [pow_zero, one_mul, ↓reduceIte] at hk0
  have h0_le : |ξ|⁻¹ * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
      (2 ^ q : ℝ) * (B0_1 + B0_2 + Bψ1 + Bψ2) * Q₁ φ * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
    refine hk0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (apply_nonneg Q₁ φ)) (by positivity))
    have h1 : 0 ≤ Bψ1 := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h2 : 0 ≤ Bψ2 := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_ψ_nonneg _)
    linarith
  have hp_le : |x| ^ p * |ξ|⁻¹ * ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖ ≤
      (2 ^ q : ℝ) * (B0_1 + B0_2 + Bψ1 + Bψ2) * Q₁ φ * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
    refine hkp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by positivity)) (apply_nonneg Q₁ φ)) (by positivity))
    split_ifs
    · have h1 : 0 ≤ Bψ1 := Finset.sum_nonneg fun _ _ ↦ by positivity
      have h2 : 0 ≤ Bψ2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_ψ_nonneg _)
      linarith
    · have h3 : 0 ≤ B0_2 := hM_ψ_nonneg 0
      linarith [show 0 ≤ B0_1 by positivity]
  have hmax_le : max 1 (|x| ^ p) * (|ξ|⁻¹ *
        ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖) ≤
      (2 ^ q : ℝ) * (B0_1 + B0_2 + Bψ1 + Bψ2) * Q₁ φ * (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by
    rw [max_mul_of_nonneg _ _ (by positivity)]
    exact max_le (by simpa using h0_le) (by simpa [mul_assoc] using hp_le)
  calc (1 + |x|) ^ p * ‖∫ t : ℝ, φ t * ψ (ξ * (t - x)) *
          Complex.exp (Complex.I * (c₂ : ℂ) * (ξ : ℂ) * (t : ℂ))‖
      = (1 + |x|) ^ p * (|ξ|⁻¹ *
          ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖) := by rw [hnorm_eq]
    _ ≤ (2 ^ p * max 1 (|x| ^ p)) * (|ξ|⁻¹ *
          ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖) := by gcongr
    _ = 2 ^ p * (max 1 (|x| ^ p) * (|ξ|⁻¹ *
          ‖∫ w : ℝ, H w * Complex.exp (Complex.I * (x : ℂ) * (w : ℂ))‖)) := by ring
    _ ≤ 2 ^ p * ((2 ^ q : ℝ) * (B0_1 + B0_2 + Bψ1 + Bψ2) * Q₁ φ *
          (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ))) := by gcongr
    _ ≤ 2 ^ p * ((2 ^ q : ℝ) * (B0_1 + B0_2 + Bψ1 + Bψ2) *
          ((C₀ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ) *
          (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ))) := by
        have hB1 : 0 ≤ B0_1 := by positivity
        have hB2 : 0 ≤ B0_2 := hM_ψ_nonneg 0
        have hB3 : 0 ≤ Bψ1 := Finset.sum_nonneg fun _ _ ↦ by positivity
        have hB4 : 0 ≤ Bψ2 :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hM_ψ_nonneg _)
        have hC : Q₁ φ ≤ (C₀ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ := by
          simpa [smul_apply, NNReal.smul_def, smul_eq_mul] using hC₀ φ
        gcongr
    _ = ((⟨Btot, hBtot0⟩ : ℝ≥0) : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ *
          (|ξ| + |ξ|⁻¹) ^ (-(q : ℝ)) := by simp only [Btot]; ring

/-! ### 4. Distributional FRST reconstruction -/

private theorem continuous_iteratedDeriv_eval (m : ℕ) (s : ℝ) :
    Continuous (fun φ : 𝓢(ℝ, ℂ) ↦ iteratedDeriv m (φ : ℝ → ℂ) s) := by
  rw [continuous_iff_continuousAt]; intro φ₀
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have ht : Tendsto (fun φ : 𝓢(ℝ, ℂ) ↦ SchwartzMap.seminorm ℂ 0 m (φ - φ₀)) (𝓝 φ₀) (𝓝 0) := by
    have ht1 : Tendsto (fun φ : 𝓢(ℝ, ℂ) ↦ φ - φ₀) (𝓝 φ₀) (𝓝 0) := by
      simpa only [sub_self] using (continuous_sub_right φ₀).tendsto φ₀
    simpa only [Function.comp_def, map_zero, SchwartzMap.schwartzSeminormFamily_apply] using
      ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (0, m)).tendsto 0 |>.comp ht1
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with φ hφ
  rw [dist_eq_norm]
  have hsub : iteratedDeriv m (φ : ℝ → ℂ) s - iteratedDeriv m (φ₀ : ℝ → ℂ) s =
      iteratedDeriv m (⇑(φ - φ₀)) s :=
    (iteratedDeriv_sub ((φ.smooth m).contDiffAt) ((φ₀.smooth m).contDiffAt)).symm
  rw [hsub]
  exact (by simpa using (φ - φ₀).le_seminorm' ℂ 0 m s :
    ‖iteratedDeriv m (⇑(φ - φ₀)) s‖ ≤ SchwartzMap.seminorm ℂ 0 m (φ - φ₀)).trans_lt hφ

private theorem norm_frftKernel_abs (α t ξ : ℝ) : ‖frftKernel α t ξ‖ = ‖frftConst α‖ := by
  rw [frftKernel_def, norm_mul,
    show Complex.I * (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ) =
      Complex.I * (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * frftCot α - t * ξ * frftCsc α : ℝ) : ℂ) from rfl,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem frstAdmissibilityConst_conj_neg (α : ℝ) (g ψ : 𝓢(ℝ, ℂ)) :
    frstAdmissibilityConst (conjSchwartz ψ) (conjSchwartz g) (frftCsc (-α)) =
      frstAdmissibilityConst g ψ (frftCsc α) := by
  simp only [frstAdmissibilityConst_def, frftCsc_neg]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp_rw [fourierSymm_conjSchwartz, star_star]
  simp only [neg_mul, neg_neg]
  ring

/-- **Distributional FRST reconstruction formula** (`\eqref{reconstruction}`): for any `α` with
`sin α ≠ 0`, any synthesis window `ψ` satisfying `modulateCLM (frftCsc α) ψ ∈ 𝓢₀(ℝ)`, any
tempered distribution `f : 𝓢'(ℝ, ℂ)`, and any test function `φ ∈ chirpLizorkinSubmodule (-α)`,
the 2D synthesis pairing against `frstDist α g f` is integrable and equals
`frstAdmissibilityConst g ψ (frftCsc α) * f φ`. -/
theorem frst_dist_reconstruction {α : ℝ} (hsin : Real.sin α ≠ 0) (g : 𝓢(ℝ, ℂ))
    {ψ : 𝓢(ℝ, ℂ)} (hψ : modulateCLM (frftCsc α) ψ ∈ SchwartzMap.lizorkinSubmodule ℝ)
    (f : 𝓢'(ℝ, ℂ)) {φ : 𝓢(ℝ, ℂ)} (hφ : φ ∈ chirpLizorkinSubmodule (-α)) :
    Integrable (fun p : ℝ × ℝ ↦
        frstDist α g f p.1 p.2 *
          (∫ t : ℝ, φ t * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2)) volume ∧
      ((|Real.sin α| : ℝ) : ℂ) *
          ∫ p : ℝ × ℝ, frstDist α g f p.1 p.2 *
            (∫ t : ℝ, φ t * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2) =
        frstAdmissibilityConst g ψ (frftCsc α) * f φ := by
  let Ψ : ℝ × ℝ → ℂ := fun p ↦
    ∫ t : ℝ, φ t * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2
  let Φ : ℝ × ℝ → 𝓢(ℝ, ℂ) := fun p ↦
    (((|Real.sin α| : ℝ) : ℂ) * Ψ p) • frstTestSchwartz α g p.1 p.2
  have hΨ_cont : Continuous Ψ := by
    rw [continuous_iff_continuousAt]; intro p₀
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun t : ℝ ↦ ‖φ t‖ * (SchwartzMap.seminorm ℂ 0 0 ψ * ‖frftConst (-α)‖))
      (.of_forall fun p ↦ ?_) (.of_forall fun p ↦ .of_forall fun t ↦ ?_)
      ((φ.integrable (μ := volume)).norm.mul_const _) (.of_forall fun t ↦ ?_)
    · have hc_t : Continuous fun t : ℝ ↦ φ t * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2 := by
        simp_rw [frftKernel_def]; fun_prop
      exact hc_t.aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_frftKernel_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ψ.norm_le_seminorm ℂ _) (norm_nonneg _)) (norm_nonneg _)
    · have hc_p : Continuous fun p : ℝ × ℝ ↦
          φ t * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2 := by
        simp_rw [frftKernel_def]; fun_prop
      exact hc_p.continuousAt
  have hy_eq : ySpace = {p : ℝ × ℝ | p.2 ≠ 0} := Set.ext mem_ySpace_iff
  have hy_open : IsOpen ySpace := by
    rw [hy_eq]; exact isClosed_singleton.isOpen_compl.preimage continuous_snd
  have hΦ_cont : ContinuousOn Φ ySpace :=
    (continuous_const.mul hΨ_cont).continuousOn.smul (continuousOn_frstTestSchwartz α g)
  have hΦ_zero : ∀ p : ℝ × ℝ, p ∉ ySpace → Φ p = 0 := fun p hp ↦ by
    have hp0 : p.2 = 0 := by
      by_contra hne; exact hp ((mem_ySpace_iff p).mpr hne)
    simp [Φ, hp0, frstTestSchwartz_zero_snd]
  let φ₀ : 𝓢(ℝ, ℂ) := chirpCLM (frftCot (-α)) φ
  have hφ₀ : φ₀ ∈ SchwartzMap.lizorkinSubmodule ℝ :=
    mem_chirpLizorkinSubmodule_iff.mp hφ
  have hΨ_norm {x ξ : ℝ} :
      ‖Ψ (x, ξ)‖ = ‖frftConst (-α)‖ *
        ‖∫ t : ℝ, φ₀ t * ψ (ξ * (t - x)) *
          Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ))‖ := by
    have heq : Ψ (x, ξ) = frftConst (-α) * chirpFun (-frftCot α) ξ *
        ∫ t : ℝ, φ₀ t * ψ (ξ * (t - x)) *
          Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ)) := by
      dsimp only [Ψ]; rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      simp only [φ₀, chirpCLM_apply, frftKernel_def, frftCot_neg, frftCsc_neg, chirpFun_apply]
      have hexp : Complex.exp (Complex.I *
            (((t ^ 2 + ξ ^ 2 : ℝ) / 2 * -frftCot α - t * ξ * -frftCsc α : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (ξ : ℂ) ^ 2 / 2) *
            (Complex.exp (Complex.I * ((-frftCot α : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) *
              Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hexp]; ring
    rw [heq, norm_mul, norm_mul, norm_chirpFun, mul_one]
  have hΦ_int :
      ∀ k n : ℕ, Integrable (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Φ p)) volume := by
    intro k n
    obtain ⟨a, b, d, C₁, hC₁0, hfrst_bd⟩ := frstTestSchwartz_seminorm_bound α g k n
    obtain ⟨I, C₂, hbd_Ψ⟩ := norm_lizorkin_synth_pairing_le hψ (a + 2) (b + d + 2)
    let K : ℝ := |Real.sin α| * ‖frftConst (-α)‖ * C₁ * ((C₂ : ℝ) *
      (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ₀) * 2 ^ (b + d)
    have hK0 : 0 ≤ K := by positivity
    have hmeas :
        AEStronglyMeasurable (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Φ p)) volume := by
      have hind : (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Φ p)) =
          ySpace.indicator (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Φ p)) := by
        ext p; by_cases hp : p ∈ ySpace
        · simp [hp]
        · simp [hp, hΦ_zero p hp]
      rw [hind, aestronglyMeasurable_indicator_iff hy_open.measurableSet]
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ k n (Φ p)) ySpace :=
        ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, n)).comp_continuousOn hΦ_cont
      exact hcont.aestronglyMeasurable hy_open.measurableSet
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦ K * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹))
        volume := by
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
      exact (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul K
    refine hdom_int.mono' hmeas (.of_forall fun ⟨x, ξ⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (apply_nonneg _ _)]
    by_cases hξ : ξ = 0
    · subst hξ
      have h0 : Φ (x, 0) = 0 := hΦ_zero (x, 0) (by rw [mem_ySpace_iff]; simp)
      rw [h0, map_zero]
      positivity
    · have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
      have hsum_ge2 : (2 : ℝ) ≤ |ξ| + |ξ|⁻¹ := by
        have hsq : 0 ≤ (|ξ| - 1) ^ 2 := sq_nonneg _
        have hmul : 2 * |ξ| ≤ |ξ| ^ 2 + 1 := by linarith
        rw [← le_div_iff₀ hξ_pos] at hmul
        calc (2 : ℝ) ≤ (|ξ| ^ 2 + 1) / |ξ| := hmul
          _ = |ξ| + |ξ|⁻¹ := by field_simp [hξ_pos.ne']
      have hxi1 : 1 + |ξ| ≤ 2 * (|ξ| + |ξ|⁻¹) := by
        linarith [abs_nonneg ξ, inv_nonneg.mpr (abs_nonneg ξ)]
      have hxi2 : 1 + |ξ|⁻¹ ≤ 2 * (|ξ| + |ξ|⁻¹) := by
        linarith [abs_nonneg ξ, inv_nonneg.mpr (abs_nonneg ξ)]
      have hP_bd : (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d ≤
          2 ^ (b + d) * (|ξ| + |ξ|⁻¹) ^ (b + d) := by
        calc (1 + |ξ|) ^ b * (1 + |ξ|⁻¹) ^ d
            ≤ (2 * (|ξ| + |ξ|⁻¹)) ^ b * (2 * (|ξ| + |ξ|⁻¹)) ^ d := by gcongr
          _ = 2 ^ (b + d) * (|ξ| + |ξ|⁻¹) ^ (b + d) := by
              rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      have hP_pos : 0 < |ξ| + |ξ|⁻¹ := by positivity
      have hP_sq : 1 + ξ ^ 2 ≤ (|ξ| + |ξ|⁻¹) ^ 2 := by
        have h2 : |ξ| * |ξ|⁻¹ = 1 := mul_inv_cancel₀ hξ_pos.ne'
        have hadd : (|ξ| + |ξ|⁻¹) ^ 2 = ξ ^ 2 + 2 + (|ξ|⁻¹) ^ 2 := by
          rw [add_sq, sq_abs, mul_assoc 2, h2]; ring
        linarith [sq_nonneg |ξ|⁻¹]
      have hx_sq : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
      have hP_inv : (|ξ| + |ξ|⁻¹) ^ (b + d) * (|ξ| + |ξ|⁻¹) ^ (-((b + d + 2 : ℕ) : ℝ)) ≤
          (1 + ξ ^ 2)⁻¹ := by
        rw [Real.rpow_neg hP_pos.le, Real.rpow_natCast, pow_add _ (b + d) 2, mul_inv_rev]
        have hne : (|ξ| + |ξ|⁻¹) ^ (b + d) ≠ 0 := (pow_pos hP_pos _).ne'
        calc (|ξ| + |ξ|⁻¹) ^ (b + d) *
              (((|ξ| + |ξ|⁻¹) ^ 2)⁻¹ * ((|ξ| + |ξ|⁻¹) ^ (b + d))⁻¹)
            = ((|ξ| + |ξ|⁻¹) ^ (b + d) * ((|ξ| + |ξ|⁻¹) ^ (b + d))⁻¹) *
                ((|ξ| + |ξ|⁻¹) ^ 2)⁻¹ := by ring
          _ = ((|ξ| + |ξ|⁻¹) ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hne, one_mul]
          _ ≤ (1 + ξ ^ 2)⁻¹ := inv_anti₀ (by positivity) hP_sq
      have hΨ_bd : ‖∫ t : ℝ, φ₀ t * ψ (ξ * (t - x)) *
            Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ))‖ ≤
          ((C₂ : ℝ) * (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ₀) *
            ((1 + |x|) ^ (a + 2))⁻¹ * (|ξ| + |ξ|⁻¹) ^ (-((b + d + 2 : ℕ) : ℝ)) := by
        have hb := hbd_Ψ φ₀ hφ₀ x ξ hξ
        rw [← le_div_iff₀' (pow_pos (by positivity : 0 < 1 + |x|) (a + 2))] at hb
        exact hb.trans_eq (by simp only [div_eq_mul_inv]; ring)
      have hx_inv : (1 + |x|) ^ a * ((1 + |x|) ^ (a + 2))⁻¹ ≤ (1 + x ^ 2)⁻¹ := by
        rw [pow_add _ a 2, mul_inv_rev]
        have hne : (1 + |x|) ^ a ≠ 0 := (pow_pos (by positivity) a).ne'
        calc (1 + |x|) ^ a * (((1 + |x|) ^ 2)⁻¹ * ((1 + |x|) ^ a)⁻¹)
            = ((1 + |x|) ^ a * ((1 + |x|) ^ a)⁻¹) * ((1 + |x|) ^ 2)⁻¹ := by ring
          _ = ((1 + |x|) ^ 2)⁻¹ := by rw [mul_inv_cancel₀ hne, one_mul]
          _ ≤ (1 + x ^ 2)⁻¹ := inv_anti₀ (by positivity) hx_sq
      have hS_bd : SchwartzMap.seminorm ℂ k n (frstTestSchwartz α g x ξ) ≤
          C₁ * (1 + |x|) ^ a * (2 ^ (b + d) * (|ξ| + |ξ|⁻¹) ^ (b + d)) :=
        (hfrst_bd x ξ hξ).trans (by
          rw [mul_assoc (C₁ * (1 + |x|) ^ a)]
          exact mul_le_mul_of_nonneg_left hP_bd (by positivity))
      dsimp only [Φ]
      rw [map_smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, hΨ_norm]
      calc |Real.sin α| * (‖frftConst (-α)‖ * ‖∫ t : ℝ, φ₀ t * ψ (ξ * (t - x)) *
              Complex.exp (Complex.I * (frftCsc α : ℂ) * (ξ : ℂ) * (t : ℂ))‖) *
            SchwartzMap.seminorm ℂ k n (frstTestSchwartz α g x ξ)
          ≤ |Real.sin α| * (‖frftConst (-α)‖ * (((C₂ : ℝ) *
                (I.sup (schwartzSeminormFamily ℂ ℝ ℂ)) φ₀) *
                ((1 + |x|) ^ (a + 2))⁻¹ * (|ξ| + |ξ|⁻¹) ^ (-((b + d + 2 : ℕ) : ℝ)))) *
              (C₁ * (1 + |x|) ^ a * (2 ^ (b + d) * (|ξ| + |ξ|⁻¹) ^ (b + d))) := by gcongr
        _ = K * (((1 + |x|) ^ a * ((1 + |x|) ^ (a + 2))⁻¹) *
              ((|ξ| + |ξ|⁻¹) ^ (b + d) * (|ξ| + |ξ|⁻¹) ^ (-((b + d + 2 : ℕ) : ℝ)))) := by
              dsimp [K]; ring
        _ ≤ K * ((1 + x ^ 2)⁻¹ * (1 + ξ ^ 2)⁻¹) := by gcongr
  have h0_eval (s : ℝ) :
      ∫ p : ℝ × ℝ, (Φ p : ℝ → ℂ) s = frstAdmissibilityConst g ψ (frftCsc α) * φ s := by
    have hψ_zero : fourierSymm (conjSchwartz ψ) (-frftCsc (-α)) = 0 := by
      rw [frftCsc_neg, neg_neg, fourierSymm_conjSchwartz]
      have h0 : fourierSymm ψ (-frftCsc α) =
          fourierSymmCLM (modulateCLM (frftCsc α) ψ) 0 := by
        rw [fourierSymmCLM_modulateCLM, zero_sub, fourierSymmCLM_apply]
      rw [h0, SchwartzMap.apply_zero_of_mem_psiSubmodule
        (mem_lizorkinSubmodule_iff_fourierSymmCLM_mem_psiSubmodule.mp hψ), star_zero]
    have hint_eq : (fun p : ℝ × ℝ ↦ (Φ p : ℝ → ℂ) s) = fun p : ℝ × ℝ ↦
        ((|Real.sin (-α)| : ℝ) : ℂ) * (frstFun (-α) (conjSchwartz ψ) φ p.1 p.2 *
          conjSchwartz g (p.2 * (s - p.1)) * frftKernel (-(-α)) s p.2) := by
      ext ⟨x, ξ⟩
      by_cases hξ : ξ = 0
      · subst hξ; simp [Φ, Ψ, frstTestSchwartz_zero_snd, frstFun_def, frstKernel_def]
      · dsimp only [Φ, Ψ]
        rw [smul_apply, smul_eq_mul, frstTestSchwartz_apply, frstKernel_def, Real.sin_neg, abs_neg,
          neg_neg, frstFun_def]
        have hinner : ((|ξ| : ℝ) : ℂ) *
              ∫ t : ℝ, φ t * ψ (ξ * (t - x)) * frftKernel (-α) t ξ =
            ∫ t : ℝ, φ t * frstKernel (-α) (conjSchwartz ψ) x ξ t := by
          rw [← integral_const_mul]
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          simp only [frstKernel_def, conjSchwartz_apply, star_star]; ring
        calc ((|Real.sin α| : ℝ) : ℂ) *
              (∫ t : ℝ, φ t * ψ (ξ * (t - x)) * frftKernel (-α) t ξ) *
              (((|ξ| : ℝ) : ℂ) * star (g (ξ * (s - x))) * frftKernel α s ξ)
            = ((|Real.sin α| : ℝ) : ℂ) * (((( |ξ| : ℝ) : ℂ) *
                ∫ t : ℝ, φ t * ψ (ξ * (t - x)) * frftKernel (-α) t ξ) *
                conjSchwartz g (ξ * (s - x)) * frftKernel α s ξ) := by
                simp only [conjSchwartz_apply]; ring
          _ = ((|Real.sin α| : ℝ) : ℂ) * ((∫ t : ℝ, φ t * frstKernel (-α) (conjSchwartz ψ) x ξ t) *
                conjSchwartz g (ξ * (s - x)) * frftKernel α s ξ) := by rw [hinner]
    rw [hint_eq, integral_const_mul, ← frstSynthFun_def (-α) (conjSchwartz g)
        (fun p ↦ frstFun (-α) (conjSchwartz ψ) φ p.1 p.2) s,
      frst_reconstruction_schwartz (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin)
        φ (conjSchwartz ψ) (conjSchwartz g) s hψ_zero,
      frstAdmissibilityConst_conj_neg]
  let F : 𝓢(ℝ, ℂ) := frstAdmissibilityConst g ψ (frftCsc α) • φ
  have hF_deriv : ∀ (n : ℕ) (s : ℝ),
      iteratedDeriv n (F : ℝ → ℂ) s = ∫ p : ℝ × ℝ, iteratedDeriv n (Φ p : ℝ → ℂ) s := by
    intro n
    induction n with
    | zero =>
      intro s
      simp only [iteratedDeriv_zero, F, smul_apply, smul_eq_mul, h0_eval s]
    | succ n ih =>
      intro s
      have hm_meas (m : ℕ) (u : ℝ) :
          AEStronglyMeasurable (fun p : ℝ × ℝ ↦ iteratedDeriv m (Φ p : ℝ → ℂ) u) volume := by
        have hind : (fun p : ℝ × ℝ ↦ iteratedDeriv m (Φ p : ℝ → ℂ) u) =
            ySpace.indicator (fun p : ℝ × ℝ ↦ iteratedDeriv m (Φ p : ℝ → ℂ) u) := by
          ext p; by_cases hp : p ∈ ySpace
          · simp [hp]
          · simp [hp, hΦ_zero p hp]
        rw [hind, aestronglyMeasurable_indicator_iff hy_open.measurableSet]
        exact ((continuous_iteratedDeriv_eval m u).comp_continuousOn hΦ_cont).aestronglyMeasurable
          hy_open.measurableSet
      have hn_int : Integrable (fun p : ℝ × ℝ ↦ iteratedDeriv n (Φ p : ℝ → ℂ) s) volume :=
        (hΦ_int 0 n).mono' (hm_meas n s) (.of_forall fun p ↦ by
          simpa using (Φ p).le_seminorm' ℂ 0 n s)
      have hderiv_pair := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
        (bound := fun p : ℝ × ℝ ↦ SchwartzMap.seminorm ℂ 0 (n + 1) (Φ p))
        (F := fun u p ↦ iteratedDeriv n (Φ p : ℝ → ℂ) u)
        (F' := fun u p ↦ iteratedDeriv (n + 1) (Φ p : ℝ → ℂ) u)
        (x₀ := s) (s := Set.univ) Filter.univ_mem
        (.of_forall fun u ↦ hm_meas n u) hn_int (hm_meas (n + 1) s)
        (.of_forall fun p u _ ↦ by simpa using (Φ p).le_seminorm' ℂ 0 (n + 1) u)
        (hΦ_int 0 (n + 1))
        (.of_forall fun p u _ ↦ by
          rw [iteratedDeriv_succ]
          exact (((Φ p).smooth (n + 1)).differentiable_iteratedDeriv' n u).hasDerivAt)
      rw [iteratedDeriv_succ, funext ih, hderiv_pair.2.deriv]
  obtain ⟨hf_int, hf_eq⟩ := tempered_apply_of_pointwise_integral hy_open.measurableSet
    hΦ_cont hΦ_zero hΦ_int hF_deriv f
  have hf_rew : (fun p : ℝ × ℝ ↦ f (Φ p)) = fun p : ℝ × ℝ ↦
      ((|Real.sin α| : ℝ) : ℂ) * (frstDist α g f p.1 p.2 * Ψ p) := by
    ext p; simp only [Φ, map_smul, smul_eq_mul, frstDist_def]; ring
  have hf_int' : Integrable (fun p : ℝ × ℝ ↦ frstDist α g f p.1 p.2 * Ψ p) volume := by
    rw [hf_rew] at hf_int
    have hne : ((|Real.sin α| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr hsin)
    exact (hf_int.const_mul (((|Real.sin α| : ℝ) : ℂ)⁻¹)).congr (.of_forall fun p ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul])
  refine ⟨hf_int', ?_⟩
  rw [hf_rew, integral_const_mul] at hf_eq
  simpa only [F, map_smul, smul_eq_mul, Ψ] using hf_eq.symm

/-- Existence form of distributional FRST reconstruction for any nonzero `g ∈ 𝓢(ℝ, ℂ)`. -/
theorem frst_dist_reconstruction_of_ne_zero {α : ℝ} (hsin : Real.sin α ≠ 0)
    {g : 𝓢(ℝ, ℂ)} (hg : g ≠ 0) :
    ∃ ψ : 𝓢(ℝ, ℂ),
      modulateCLM (frftCsc α) ψ ∈ SchwartzMap.lizorkinSubmodule ℝ ∧
        frstAdmissibilityConst g ψ (frftCsc α) ≠ 0 ∧
        ∀ (f : 𝓢'(ℝ, ℂ)) {φ : 𝓢(ℝ, ℂ)}, φ ∈ chirpLizorkinSubmodule (-α) →
          f φ = (((|Real.sin α| : ℝ) : ℂ) / frstAdmissibilityConst g ψ (frftCsc α)) *
            ∫ p : ℝ × ℝ, frstDist α g f p.1 p.2 *
              (∫ t : ℝ, φ t * ψ (p.2 * (t - p.1)) * frftKernel (-α) t p.2) := by
  obtain ⟨ψ, hψ, hadm⟩ := exists_synthesisWindow_of_ne_zero hsin hg
  refine ⟨ψ, hψ, hadm, fun f φ hφ ↦ ?_⟩
  have hrec := (frst_dist_reconstruction hsin g hψ f hφ).2
  rw [div_mul_eq_mul_div, eq_div_iff hadm, hrec]
  ring

end Papers.arxiv_2509_17909
