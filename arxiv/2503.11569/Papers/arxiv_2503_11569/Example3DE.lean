module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoaki Okayama, "Improvement of
   Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and
   their theoretical analysis", arXiv:2503.11569 (v3), https://arxiv.org/abs/2503.11569v3, DOI:
   https://doi.org/10.1016/j.cam.2025.117055. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11569.DECollocation
public import Papers.arxiv_2503_11569.DEStripBounds
public import Papers.arxiv_2503_11569.Example3
public import Papers.arxiv_2503_11569.StripRiemannSurface

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Example 5.3: Double-Exponential Riemann-Surface Lifts and Regularity

This module constructs branch-cut-free holomorphic square-root lifts on the two-point strip
compactification `StripClosure d` (`0 < d < π / 2`) for Example 5.3 of
`VolterraFredholm.tex` (`arXiv:2503.11569v3`, lines 1197–1215), and verifies the DE
Riemann-surface regularity hypotheses and convergence theorem (`ex3_de_convergence`) at
`α = 1 / 2`, `d = 1.57`.

## Main declarations

* Logarithmic primitive of $\cosh(\frac{\pi}{2}\sinh\zeta)$: `ex3LogCosh`, `exp_ex3LogCosh`,
  `ex3LogCosh_neg`, `ex3LogCosh_ofReal`, `continuousOn_ex3LogCosh`, `differentiableOn_ex3LogCosh`.
* Holomorphic square roots on `StripClosure d`: `ex3SqrtOneAdd`, `ex3SqrtOneSub`,
  `ex3SqrtOneSubSq`, `ex3SqrtOneAdd_sq`, `ex3SqrtOneSub_sq`, `ex3SqrtOneSubSq_sq`,
  `norm_ex3SqrtOneAdd_pt`, `ex3SqrtOneAdd_deRealEmbed`, `ex3SqrtOneSub_deRealEmbed`,
  `ex3SqrtOneSubSq_deRealEmbed`, `isMemStripHC_ex3SqrtOneAdd`, `isMemStripHC_ex3SqrtOneSub`,
  `isMemStripHC_ex3SqrtOneSubSq`.
* DE Riemann-surface kernels, RHS, and convergence: `ex3K₁Strip`, `ex3K₂Strip`, `ex3RHSStrip`,
  `ex3K₁Strip_deRealEmbed`, `ex3K₂Strip_deRealEmbed`, `ex3RHSStrip_deRealEmbed`,
  `ex3_k1_strip_isUniformDEKernelHC`, `ex3_k2_strip_isUniformDEKernelHC`,
  `ex3_k1_strip_isUniformLeftDEMAlpha`, `ex3_k2_strip_isUniformLeftDEMAlpha`,
  `ex3_rhs_strip_isMemDEMAlpha`, `ex3_de_convergence`.

## Source correspondence

`VolterraFredholm.tex` (`arXiv:2503.11569v3`):
* Section 5, Example 5.3 (`\label{ex:3}`, lines 1197–1215) on $\psi^{\mathrm{DE}}(\mathscr{D}_d)$
  with $\alpha = 1 / 2$, $d = 1.57$.
-/

public section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction Matrix

namespace Papers.arxiv_2503_11569

/-! ### 1. Branch-Cut-Free Logarithmic Primitive of `cosh((π/2) sinh ζ)` on `closedStrip d` -/

private noncomputable def ex3LogIntegrand (η : ℂ) : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) * Complex.cosh η *
      Complex.sinh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh η) /
    Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh η)

/-- Holomorphic primitive along $[0, \zeta]$ of the logarithmic derivative of
$\zeta \mapsto \cosh(\frac{\pi}{2}\sinh\zeta)$ on `Quadrature.closedStrip d`. -/
noncomputable def ex3LogCosh (ζ : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, ex3LogIntegrand ((t : ℂ) * ζ) * ζ

private lemma closedStrip_smul_mem {d t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) : (t : ℂ) * ζ ∈ Quadrature.closedStrip d := by
  rw [Quadrature.mem_closedStrip_iff] at hζ ⊢
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
    abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hζ

private lemma openStrip_smul_mem {d t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.openStrip d) : (t : ℂ) * ζ ∈ Quadrature.openStrip d := by
  rw [Quadrature.mem_openStrip_iff] at hζ ⊢
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
    abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hζ

private lemma continuousOn_ex3LogIntegrand {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ContinuousOn ex3LogIntegrand (Quadrature.closedStrip d) := by
  refine ContinuousOn.div ?_ ?_ fun η hη ↦ Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ hη
  · exact ((continuousOn_const.mul Complex.continuous_cosh.continuousOn).mul
      (Complex.continuous_sinh.comp (continuous_const.mul Complex.continuous_sinh)).continuousOn)
  · exact (Complex.continuous_cosh.comp
      (continuous_const.mul Complex.continuous_sinh)).continuousOn

private lemma differentiableOn_ex3LogIntegrand {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    DifferentiableOn ℂ ex3LogIntegrand (Quadrature.openStrip d) := by
  intro η hη
  have hne : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh η) ≠ 0 :=
    Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ (Quadrature.openStrip_subset_closedStrip d hη)
  have h1 : DifferentiableAt ℂ
      (fun w : ℂ ↦ ((Real.pi / 2 : ℝ) : ℂ) * Complex.cosh w *
        Complex.sinh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh w)) η := by
    fun_prop
  have h2 : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh w)) η := by
    fun_prop
  exact (h1.div h2 hne).differentiableWithinAt

/-- Exponential identity $\exp(\mathrm{ex3LogCosh}\,\zeta) = \cosh(\frac{\pi}{2}\sinh\zeta)$
on `Quadrature.closedStrip d` for `0 < d < π / 2`. -/
theorem exp_ex3LogCosh {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) {ζ : ℂ}
    (hζ : ζ ∈ Quadrature.closedStrip d) :
    Complex.exp (ex3LogCosh ζ) = Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) := by
  let d' : ℝ := (d + Real.pi / 2) / 2
  have hd'0 : 0 < d' := by dsimp [d']; linarith
  have hd'π : d' < Real.pi / 2 := by dsimp [d']; linarith
  have hdd' : d < d' := by dsimp [d']; linarith
  let ε : ℝ := (d' - d) / (2 * d)
  have hε0 : 0 < ε := by dsimp [ε]; positivity
  let U : Set ℝ := Set.Ioo (-ε) (1 + ε)
  have hU_open : IsOpen U := isOpen_Ioo
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ U := fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hU_mem : ∀ t ∈ U, (t : ℂ) * ζ ∈ Quadrature.closedStrip d' := fun t ht ↦ by
    rw [Quadrature.mem_closedStrip_iff]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul]
    have him : |ζ.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hζ
    have ht_abs : |t| ≤ 1 + ε := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmul : |t| * |ζ.im| ≤ (1 + ε) * d :=
      mul_le_mul ht_abs him (abs_nonneg _) (by positivity)
    have hbound : (1 + ε) * d ≤ d' := by
      dsimp [ε]
      have hd_ne : d ≠ 0 := hd0.ne'
      field_simp [hd_ne]
      linarith
    exact hmul.trans hbound
  let g : ℝ → ℂ := fun t ↦ ex3LogIntegrand ((t : ℂ) * ζ) * ζ
  have hg_contU : ContinuousOn g U :=
    ((continuousOn_ex3LogIntegrand hd'0 hd'π).comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hU_mem).mul
      continuousOn_const
  let φ : ℝ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..s, g t
  have hφ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g s) s := fun s hs ↦ by
    have hcont_at : ContinuousAt g s := hg_contU.continuousAt (hU_open.mem_nhds (hIcc_sub hs))
    have hmeas : StronglyMeasurableAtFilter g (𝓝 s) MeasureTheory.volume :=
      ⟨U, hU_open.mem_nhds (hIcc_sub hs), hg_contU.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
    have hint : IntervalIntegrable g MeasureTheory.volume 0 s :=
      (hg_contU.mono ((Set.uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hs).trans
        hIcc_sub)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  let ψ : ℝ → ℂ := fun s ↦
    Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ((s : ℂ) * ζ)) * Complex.exp (-φ s)
  have hψ_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ 0 s := fun s hs ↦ by
    have hs_mem : (s : ℂ) * ζ ∈ Quadrature.closedStrip d := closedStrip_smul_mem hs hζ
    have hne : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ((s : ℂ) * ζ)) ≠ 0 :=
      Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ hs_mem
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ζ) ζ s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const ζ
    have hsinh : HasDerivAt (fun t : ℝ ↦ Complex.sinh ((t : ℂ) * ζ))
        (Complex.cosh ((s : ℂ) * ζ) * ζ) s := by
      refine ((Complex.hasDerivAt_sinh ((s : ℂ) * ζ)).scomp s hlin).congr_deriv ?_
      simp [smul_eq_mul, mul_comm]
    have hmul : HasDerivAt (fun t : ℝ ↦ ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ((t : ℂ) * ζ))
        (((Real.pi / 2 : ℝ) : ℂ) * (Complex.cosh ((s : ℂ) * ζ) * ζ)) s :=
      hsinh.const_mul ((Real.pi / 2 : ℝ) : ℂ)
    have hcosh : HasDerivAt
        (fun t : ℝ ↦ Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ((t : ℂ) * ζ)))
        (Complex.sinh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ((s : ℂ) * ζ)) *
          (((Real.pi / 2 : ℝ) : ℂ) * (Complex.cosh ((s : ℂ) * ζ) * ζ))) s := by
      refine ((Complex.hasDerivAt_cosh _).scomp s hmul).congr_deriv ?_
      simp [smul_eq_mul, mul_comm]
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-φ t))
        (Complex.exp (-φ s) * (-g s)) s := by
      refine ((Complex.hasDerivAt_exp (-φ s)).scomp s (hφ_deriv s hs).neg).congr_deriv ?_
      simp [smul_eq_mul, mul_comm]
    refine (hcosh.mul hexp).congr_deriv ?_
    dsimp [g, ex3LogIntegrand]
    field_simp [hne]
    ring
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.Icc (0 : ℝ) 1)
    (x := (0 : ℝ)) (y := (1 : ℝ)) (f := ψ) (C := 0)
    (fun s hs ↦ (hψ_deriv s hs).differentiableAt)
    (fun s hs ↦ by rw [(hψ_deriv s hs).deriv, norm_zero])
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmv
  have hψ0 : ψ 0 = 1 := by simp [ψ, φ]
  have hψ1 : ψ 1 =
      Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) * Complex.exp (-ex3LogCosh ζ) := by
    dsimp [ψ, φ, ex3LogCosh, g]
    simp
  rw [hψ1, hψ0] at hmv
  calc Complex.exp (ex3LogCosh ζ)
      = Complex.exp (ex3LogCosh ζ) *
          (Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) *
            Complex.exp (-ex3LogCosh ζ)) := by rw [hmv, mul_one]
    _ = Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) *
          (Complex.exp (ex3LogCosh ζ) * Complex.exp (-ex3LogCosh ζ)) := by ring
    _ = Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Evenness $\mathrm{ex3LogCosh}(-\zeta) = \mathrm{ex3LogCosh}(\zeta)$. -/
theorem ex3LogCosh_neg (ζ : ℂ) : ex3LogCosh (-ζ) = ex3LogCosh ζ := by
  unfold ex3LogCosh
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hneg : (t : ℂ) * (-ζ) = -((t : ℂ) * ζ) := by ring
  rw [hneg]
  dsimp [ex3LogIntegrand]
  simp_rw [Complex.cosh_neg, Complex.sinh_neg, mul_neg, Complex.sinh_neg, Complex.cosh_neg]
  ring

/-- Along the real axis, `ex3LogCosh (x : ℂ)` is real-valued with exponential equal to
`Real.cosh ((π / 2) * Real.sinh x)`. -/
theorem ex3LogCosh_ofReal (x : ℝ) :
    (ex3LogCosh (x : ℂ)).im = 0 ∧
      Real.exp (ex3LogCosh (x : ℂ)).re = Real.cosh ((Real.pi / 2) * Real.sinh x) := by
  let gR : ℝ → ℝ := fun t ↦
    ((Real.pi / 2) * Real.cosh (t * x) * Real.sinh ((Real.pi / 2) * Real.sinh (t * x)) /
      Real.cosh ((Real.pi / 2) * Real.sinh (t * x))) * x
  have heq : ∀ t : ℝ, ex3LogIntegrand ((t : ℂ) * (x : ℂ)) * (x : ℂ) = (gR t : ℂ) := fun t ↦ by
    dsimp [ex3LogIntegrand, gR]
    simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; rfl
  have hval : ex3LogCosh (x : ℂ) = ((∫ t in (0 : ℝ)..1, gR t : ℝ) : ℂ) := by
    unfold ex3LogCosh
    rw [intervalIntegral.integral_congr fun t _ ↦ heq t, intervalIntegral.integral_ofReal]
  have him : (ex3LogCosh (x : ℂ)).im = 0 := by rw [hval, Complex.ofReal_im]
  have hexp := exp_ex3LogCosh (d := 1 / 2) (by norm_num) (by linarith [Real.pi_gt_d2])
    (by simp [Quadrature.mem_closedStrip_iff] : (x : ℂ) ∈ Quadrature.closedStrip (1 / 2))
  have hexp_re : ((Real.exp (ex3LogCosh (x : ℂ)).re : ℝ) : ℂ) =
      ((Real.cosh ((Real.pi / 2) * Real.sinh x) : ℝ) : ℂ) := by
    have hre_c : ex3LogCosh (x : ℂ) = ((ex3LogCosh (x : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    calc ((Real.exp (ex3LogCosh (x : ℂ)).re : ℝ) : ℂ)
        = Complex.exp ((ex3LogCosh (x : ℂ)).re : ℂ) := by rw [Complex.ofReal_exp]
      _ = Complex.exp (ex3LogCosh (x : ℂ)) := by rw [← hre_c]
      _ = Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh (x : ℂ)) := hexp
      _ = ((Real.cosh ((Real.pi / 2) * Real.sinh x) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_cosh]
  exact ⟨him, Complex.ofReal_injective hexp_re⟩

/-- Continuity of `ex3LogCosh` on `Quadrature.closedStrip d` for `0 < d < π / 2`. -/
theorem continuousOn_ex3LogCosh {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ContinuousOn ex3LogCosh (Quadrature.closedStrip d) := by
  intro ζ₀ hζ₀
  let S : Set ℂ := Quadrature.closedStrip d ∩ Metric.closedBall ζ₀ 1
  have hS_closed : IsClosed S :=
    (Quadrature.isClosed_closedStrip d).inter Metric.isClosed_closedBall
  have hS_bdd : Bornology.IsBounded S :=
    Metric.isBounded_closedBall.subset Set.inter_subset_right
  have hS_compact : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hS_closed, hS_bdd⟩
  have hG_cont : ContinuousOn (fun p : ℂ × ℝ ↦ ex3LogIntegrand ((p.2 : ℂ) * p.1) * p.1)
      (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1) (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
    have h1 := (continuousOn_ex3LogIntegrand hd0 hdπ).comp hmap fun p hp ↦
      closedStrip_smul_mem hp.2 hp.1.1
    exact h1.mul continuous_fst.continuousOn
  obtain ⟨M, hM⟩ := (hS_compact.prod isCompact_Icc).exists_bound_of_continuousOn hG_cont
  have hnhds : S ∈ 𝓝[Quadrature.closedStrip d] ζ₀ := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Metric.closedBall ζ₀ 1, Metric.closedBall_mem_nhds ζ₀ zero_lt_one,
      fun z hz ↦ ⟨hz.2, hz.1⟩⟩
  have hF_meas : ∀ᶠ ζ in 𝓝[Quadrature.closedStrip d] ζ₀,
      MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ ex3LogIntegrand ((t : ℂ) * ζ) * ζ)
        (MeasureTheory.volume.restrict (uIoc 0 1)) := by
    filter_upwards [hnhds] with ζ hζ
    have hcont_t : ContinuousOn (fun t : ℝ ↦ ex3LogIntegrand ((t : ℂ) * ζ) * ζ)
        (Set.Icc (0 : ℝ) 1) :=
      ((continuousOn_ex3LogIntegrand hd0 hdπ).comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ closedStrip_smul_mem ht hζ.1).mul continuousOn_const
    rw [uIoc_of_le zero_le_one]
    exact (hcont_t.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ ζ in 𝓝[Quadrature.closedStrip d] ζ₀,
      ∀ᵐ t ∂MeasureTheory.volume, t ∈ uIoc (0 : ℝ) 1 →
        ‖ex3LogIntegrand ((t : ℂ) * ζ) * ζ‖ ≤ max M 0 := by
    filter_upwards [hnhds] with ζ hζ
    refine MeasureTheory.ae_of_all _ fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    exact (hM (ζ, t) ⟨hζ, htIcc⟩).trans (le_max_left M 0)
  have h_cont_pt : ∀ᵐ t ∂MeasureTheory.volume, t ∈ uIoc (0 : ℝ) 1 →
      ContinuousWithinAt (fun ζ : ℂ ↦ ex3LogIntegrand ((t : ℂ) * ζ) * ζ)
        (Quadrature.closedStrip d) ζ₀ := by
    refine MeasureTheory.ae_of_all _ fun t ht ↦ ?_
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩
    have hm : ContinuousWithinAt (fun ζ : ℂ ↦ (t : ℂ) * ζ) (Quadrature.closedStrip d) ζ₀ :=
      (continuous_const.mul continuous_id).continuousWithinAt
    have hmap : Set.MapsTo (fun ζ : ℂ ↦ (t : ℂ) * ζ) (Quadrature.closedStrip d)
        (Quadrature.closedStrip d) := fun ζ hζ ↦ closedStrip_smul_mem htIcc hζ
    have h1 := ((continuousOn_ex3LogIntegrand hd0 hdπ ((t : ℂ) * ζ₀)
      (closedStrip_smul_mem htIcc hζ₀)).comp hm hmap)
    exact h1.mul continuousWithinAt_id
  exact intervalIntegral.continuousWithinAt_of_dominated_interval hF_meas h_bound
    intervalIntegrable_const h_cont_pt

/-- Complex differentiability of `ex3LogCosh` on `Quadrature.openStrip d` for `0 < d < π / 2`. -/
theorem differentiableOn_ex3LogCosh {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    DifferentiableOn ℂ ex3LogCosh (Quadrature.openStrip d) := by
  intro ζ₀ hζ₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (Quadrature.isOpen_openStrip d) ζ₀ hζ₀
  let r₀ : ℝ := r / 2
  have hr₀ : 0 < r₀ := half_pos hr
  have hcball : Metric.closedBall ζ₀ r₀ ⊆ Quadrature.openStrip d :=
    (Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)).trans hball
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
  let F : ℂ → ℝ → ℂ := fun ζ t ↦ ex3LogIntegrand ((t : ℂ) * ζ) * ζ
  let F' : ℂ → ℝ → ℂ := fun ζ t ↦
    deriv ex3LogIntegrand ((t : ℂ) * ζ) * (t : ℂ) * ζ + ex3LogIntegrand ((t : ℂ) * ζ)
  have hd_diff : DifferentiableOn ℂ (deriv ex3LogIntegrand) (Quadrature.openStrip d) :=
    DifferentiableOn.deriv (differentiableOn_ex3LogIntegrand hd0 hdπ)
      (Quadrature.isOpen_openStrip d)
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall ζ₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hmap : ContinuousOn (fun p : ℂ × ℝ ↦ (p.2 : ℂ) * p.1)
        (Metric.closedBall ζ₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst).continuousOn
    have hsub : ∀ p ∈ Metric.closedBall ζ₀ r₀ ×ˢ Set.Icc (0 : ℝ) 1,
        (p.2 : ℂ) * p.1 ∈ Quadrature.openStrip d := fun p hp ↦
      openStrip_smul_mem hp.2 (hcball hp.1)
    have h1 := (hd_diff.continuousOn.comp hmap hsub).mul
      (Complex.continuous_ofReal.comp continuous_snd).continuousOn |>.mul
      continuous_fst.continuousOn
    have h2 := (differentiableOn_ex3LogIntegrand hd0 hdπ).continuousOn.comp hmap hsub
    exact h1.add h2
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall ζ₀ r₀ |>.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ᶠ ζ in 𝓝 ζ₀, MeasureTheory.AEStronglyMeasurable (F ζ) μ := by
    filter_upwards [Metric.closedBall_mem_nhds ζ₀ hr₀] with ζ hζ
    have hcont : ContinuousOn (F ζ) (Set.Icc (0 : ℝ) 1) :=
      ((differentiableOn_ex3LogIntegrand hd0 hdπ).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ openStrip_smul_mem ht (hcball hζ)).mul continuousOn_const
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF_int : MeasureTheory.Integrable (F ζ₀) μ := by
    have hcont : ContinuousOn (F ζ₀) (Set.Icc (0 : ℝ) 1) :=
      ((differentiableOn_ex3LogIntegrand hd0 hdπ).continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn
        fun t ht ↦ openStrip_smul_mem ht hζ₀).mul continuousOn_const
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' ζ₀) μ := by
    have hcont : ContinuousOn (F' ζ₀) (Set.Icc (0 : ℝ) 1) :=
      hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun t ht ↦ ⟨Metric.mem_closedBall_self hr₀.le, ht⟩
    exact (hcont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ t ∂μ, ∀ ζ ∈ Metric.ball ζ₀ r₀, ‖F' ζ t‖ ≤ max B 0 := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine MeasureTheory.ae_of_all _ fun t ht ζ hζ ↦ ?_
    exact (hB (ζ, t) ⟨Metric.ball_subset_closedBall hζ, ⟨ht.1.le, ht.2⟩⟩).trans (le_max_left B 0)
  have h_bound_int : MeasureTheory.Integrable (fun _ : ℝ ↦ max B 0) μ :=
    MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have h_diff : ∀ᵐ t ∂μ, ∀ ζ ∈ Metric.ball ζ₀ r₀,
      HasDerivAt (fun w ↦ F w t) (F' ζ t) ζ := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine MeasureTheory.ae_of_all _ fun t ht ζ hζ ↦ ?_
    have hmem : (t : ℂ) * ζ ∈ Quadrature.openStrip d :=
      openStrip_smul_mem ⟨ht.1.le, ht.2⟩ (hcball (Metric.ball_subset_closedBall hζ))
    have hlin : HasDerivAt (fun w : ℂ ↦ (t : ℂ) * w) (t : ℂ) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (t : ℂ)
    have hlog_d : HasDerivAt ex3LogIntegrand (deriv ex3LogIntegrand ((t : ℂ) * ζ))
        ((t : ℂ) * ζ) :=
      ((differentiableOn_ex3LogIntegrand hd0 hdπ).differentiableAt
        ((Quadrature.isOpen_openStrip d).mem_nhds hmem)).hasDerivAt
    have hcomp := hlog_d.comp ζ hlin
    refine (hcomp.mul (hasDerivAt_id ζ)).congr_deriv ?_
    dsimp [F']; ring
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ζ₀ hr₀)
    hF_meas hF_int hF'_meas h_bound h_bound_int h_diff).2
  have heq : (fun ζ ↦ ∫ t : ℝ, F ζ t ∂μ) = ex3LogCosh := by
    ext ζ; dsimp [F, ex3LogCosh, μ]; rw [intervalIntegral.integral_of_le zero_le_one]
  rw [heq] at hd_int
  exact hd_int.differentiableAt.differentiableWithinAt

/-! ### 2. Branch-Cut-Free Square Roots on `StripClosure d` -/

/-- Branch-cut-free lift of $\sqrt{1 + z}$ along `deProj (-1) 1 d` on `StripClosure d`. -/
noncomputable def ex3SqrtOneAdd (d : ℝ) : StripClosure d → ℂ
  | .left => 0
  | .right => (Real.sqrt 2 : ℂ)
  | .pt ζ => Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 / 2)

/-- Branch-cut-free lift of $\sqrt{1 - z}$ along `deProj (-1) 1 d` on `StripClosure d`. -/
noncomputable def ex3SqrtOneSub (d : ℝ) : StripClosure d → ℂ
  | .left => (Real.sqrt 2 : ℂ)
  | .right => 0
  | .pt ζ => Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 / 2)

/-- Branch-cut-free lift of $\sqrt{1 - z^2}$ along `deProj (-1) 1 d` on `StripClosure d`. -/
noncomputable def ex3SqrtOneSubSq (d : ℝ) (p : StripClosure d) : ℂ :=
  ex3SqrtOneAdd d p * ex3SqrtOneSub d p

@[simp] theorem ex3SqrtOneAdd_left (d : ℝ) : ex3SqrtOneAdd d .left = 0 := by
  unfold ex3SqrtOneAdd; rfl

@[simp] theorem ex3SqrtOneAdd_right (d : ℝ) : ex3SqrtOneAdd d .right = (Real.sqrt 2 : ℂ) := by
  unfold ex3SqrtOneAdd; rfl

@[simp] theorem ex3SqrtOneAdd_pt (d : ℝ) (ζ : Quadrature.closedStrip d) :
    ex3SqrtOneAdd d (.pt ζ) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 / 2) := by
  unfold ex3SqrtOneAdd; rfl

@[simp] theorem ex3SqrtOneSub_left (d : ℝ) : ex3SqrtOneSub d .left = (Real.sqrt 2 : ℂ) := by
  unfold ex3SqrtOneSub; rfl

@[simp] theorem ex3SqrtOneSub_right (d : ℝ) : ex3SqrtOneSub d .right = 0 := by
  unfold ex3SqrtOneSub; rfl

@[simp] theorem ex3SqrtOneSub_pt (d : ℝ) (ζ : Quadrature.closedStrip d) :
    ex3SqrtOneSub d (.pt ζ) =
      Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 / 2) := by
  unfold ex3SqrtOneSub; rfl

@[simp] theorem ex3SqrtOneSubSq_apply (d : ℝ) (p : StripClosure d) :
    ex3SqrtOneSubSq d p = ex3SqrtOneAdd d p * ex3SqrtOneSub d p := by
  unfold ex3SqrtOneSubSq; rfl

private lemma deTransform_m1_1 (ζ : ℂ) :
    Sinc.deTransform (-1) 1 ζ = Complex.tanh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ) := by
  rw [Sinc.deTransform_def]; norm_num

private lemma deReal_m1_1 (x : ℝ) :
    Sinc.deReal (-1) 1 x = Real.tanh ((Real.pi / 2) * Real.sinh x) := by
  rw [Sinc.deReal_def]; norm_num

theorem ex3SqrtOneAdd_sq {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (ζ : Quadrature.closedStrip d) :
    (ex3SqrtOneAdd d (.pt ζ)) ^ 2 = 1 + Sinc.deTransform (-1) 1 ζ.1 := by
  have hne : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) ≠ 0 :=
    Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ ζ.2
  have hexp : Complex.exp (ex3LogCosh ζ.1) =
      Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) :=
    exp_ex3LogCosh hd0 hdπ ζ.2
  have htwo : 2 * (((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 / 2) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 := by
    push_cast; ring
  rw [ex3SqrtOneAdd_pt, sq, ← Complex.exp_add, ← two_mul, htwo, Complex.exp_sub, hexp,
    deTransform_m1_1, Complex.tanh_eq_sinh_div_cosh, one_add_div hne, Complex.cosh_add_sinh]

theorem ex3SqrtOneSub_sq {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (ζ : Quadrature.closedStrip d) :
    (ex3SqrtOneSub d (.pt ζ)) ^ 2 = 1 - Sinc.deTransform (-1) 1 ζ.1 := by
  have hne : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) ≠ 0 :=
    Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ ζ.2
  have hexp : Complex.exp (ex3LogCosh ζ.1) =
      Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) :=
    exp_ex3LogCosh hd0 hdπ ζ.2
  have htwo : 2 * (-((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 / 2) =
      -((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1 - ex3LogCosh ζ.1 := by
    push_cast; ring
  rw [ex3SqrtOneSub_pt, sq, ← Complex.exp_add, ← two_mul, htwo, Complex.exp_sub, hexp,
    deTransform_m1_1, Complex.tanh_eq_sinh_div_cosh, one_sub_div hne]
  have hid : Complex.cosh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) -
      Complex.sinh (((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) =
      Complex.exp (-((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ.1) := by
    rw [Complex.cosh_sub_sinh]; ring_nf
  rw [hid]

theorem ex3SqrtOneSubSq_sq {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (ζ : Quadrature.closedStrip d) :
    (ex3SqrtOneSubSq d (.pt ζ)) ^ 2 = 1 - Sinc.deTransform (-1) 1 ζ.1 ^ 2 := by
  rw [ex3SqrtOneSubSq_apply, mul_pow, ex3SqrtOneAdd_sq hd0 hdπ ζ, ex3SqrtOneSub_sq hd0 hdπ ζ]
  ring

theorem norm_ex3SqrtOneAdd_pt {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (ζ : Quadrature.closedStrip d) :
    ‖ex3SqrtOneAdd d (.pt ζ)‖ = Real.sqrt ‖1 + Sinc.deTransform (-1) 1 ζ.1‖ := by
  have hsq : ‖ex3SqrtOneAdd d (.pt ζ)‖ ^ 2 = ‖1 + Sinc.deTransform (-1) 1 ζ.1‖ := by
    rw [← norm_pow, ex3SqrtOneAdd_sq hd0 hdπ ζ]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma ex3SqrtOneAdd_ofReal {d : ℝ} (x : ℝ) (hx : (x : ℂ) ∈ Quadrature.closedStrip d) :
    ex3SqrtOneAdd d (.pt ⟨(x : ℂ), hx⟩) = (Real.sqrt (1 + Sinc.deReal (-1) 1 x) : ℂ) ∧
      0 < (ex3SqrtOneAdd d (.pt ⟨(x : ℂ), hx⟩)).re := by
  have hlog := ex3LogCosh_ofReal x
  have hlog_eq : ex3LogCosh (x : ℂ) = ((ex3LogCosh (x : ℂ)).re : ℂ) :=
    Complex.ext rfl hlog.1
  have hcosh_pos : 0 < Real.cosh ((Real.pi / 2) * Real.sinh x) := Real.cosh_pos _
  have hval_r :
      Real.exp ((Real.pi / 4) * Real.sinh x - (ex3LogCosh (x : ℂ)).re / 2) =
        Real.sqrt (1 + Sinc.deReal (-1) 1 x) := by
    have hde : 1 + Sinc.deReal (-1) 1 x =
        Real.exp ((Real.pi / 2) * Real.sinh x) / Real.cosh ((Real.pi / 2) * Real.sinh x) := by
      rw [deReal_m1_1, Real.tanh_eq_sinh_div_cosh, one_add_div hcosh_pos.ne']
      have hcs : Real.cosh ((Real.pi / 2) * Real.sinh x) +
          Real.sinh ((Real.pi / 2) * Real.sinh x) =
          Real.exp ((Real.pi / 2) * Real.sinh x) := by
        simp_rw [Real.cosh_eq, Real.sinh_eq]; ring
      rw [hcs]
    have hpos : 0 < Real.exp ((Real.pi / 4) * Real.sinh x - (ex3LogCosh (x : ℂ)).re / 2) :=
      Real.exp_pos _
    have hsq : (Real.exp ((Real.pi / 4) * Real.sinh x - (ex3LogCosh (x : ℂ)).re / 2)) ^ 2 =
        1 + Sinc.deReal (-1) 1 x := by
      rw [sq, ← Real.exp_add, show ((Real.pi / 4) * Real.sinh x - (ex3LogCosh (x : ℂ)).re / 2) +
          ((Real.pi / 4) * Real.sinh x - (ex3LogCosh (x : ℂ)).re / 2) =
          (Real.pi / 2) * Real.sinh x - (ex3LogCosh (x : ℂ)).re by ring,
        Real.exp_sub, hlog.2, hde]
    rw [← hsq, Real.sqrt_sq hpos.le]
  have hval_c : ex3SqrtOneAdd d (.pt ⟨(x : ℂ), hx⟩) =
      (Real.sqrt (1 + Sinc.deReal (-1) 1 x) : ℂ) := by
    rw [ex3SqrtOneAdd_pt, ← Complex.ofReal_sinh, hlog_eq]
    have hexp_eq : ((Real.pi / 4 : ℝ) : ℂ) * (Real.sinh x : ℂ) -
        ((ex3LogCosh (x : ℂ)).re : ℂ) / 2 =
        (((Real.pi / 4) * Real.sinh x - (ex3LogCosh (x : ℂ)).re / 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hexp_eq, ← Complex.ofReal_exp, hval_r]
  have hpos_de : 0 < 1 + Sinc.deReal (-1) 1 x := by
    have h := Sinc.deReal_mem_Ioo (by norm_num : (-1 : ℝ) < 1) x
    linarith [h.1]
  refine ⟨hval_c, ?_⟩
  rw [hval_c, Complex.ofReal_re]
  exact Real.sqrt_pos.mpr hpos_de

theorem ex3SqrtOneAdd_deRealEmbed {d : ℝ} (hd0 : 0 < d) (_hdπ : d < Real.pi / 2)
    (t : Set.Icc (-1 : ℝ) 1) :
    ex3SqrtOneAdd d (deRealEmbed (-1) 1 d (by norm_num) hd0.le t) =
      (Real.sqrt (1 + (t : ℝ)) : ℂ) := by
  rcases eq_or_lt_of_le t.2.1 with hta | hta
  · have ht_eq : t = ⟨-1, le_rfl, by norm_num⟩ := Subtype.ext hta.symm
    rw [ht_eq, deRealEmbed_left, ex3SqrtOneAdd_left]
    norm_num
  · rcases eq_or_lt_of_le t.2.2 with htb | htb
    · have ht_eq : t = ⟨1, by norm_num, le_rfl⟩ := Subtype.ext htb
      rw [ht_eq, deRealEmbed_right, ex3SqrtOneAdd_right]
      norm_num
    · have ht_eq : t = ⟨t.1, hta.le, htb.le⟩ := Subtype.ext rfl
      rw [ht_eq, deRealEmbed_Ioo (-1) 1 d (by norm_num) hd0.le ⟨hta, htb⟩]
      rw [(ex3SqrtOneAdd_ofReal (Sinc.deInv (-1) 1 (t : ℝ)) _).1,
        Sinc.deReal_deInv (by norm_num : (-1 : ℝ) < 1) ⟨hta, htb⟩]

theorem ex3SqrtOneSub_deRealEmbed {d : ℝ} (hd0 : 0 < d) (_hdπ : d < Real.pi / 2)
    (t : Set.Icc (-1 : ℝ) 1) :
    ex3SqrtOneSub d (deRealEmbed (-1) 1 d (by norm_num) hd0.le t) =
      (Real.sqrt (1 - (t : ℝ)) : ℂ) := by
  rcases eq_or_lt_of_le t.2.1 with hta | hta
  · have ht_eq : t = ⟨-1, le_rfl, by norm_num⟩ := Subtype.ext hta.symm
    rw [ht_eq, deRealEmbed_left, ex3SqrtOneSub_left]
    norm_num
  · rcases eq_or_lt_of_le t.2.2 with htb | htb
    · have ht_eq : t = ⟨1, by norm_num, le_rfl⟩ := Subtype.ext htb
      rw [ht_eq, deRealEmbed_right, ex3SqrtOneSub_right]
      norm_num
    · have ht_eq : t = ⟨t.1, hta.le, htb.le⟩ := Subtype.ext rfl
      rw [ht_eq, deRealEmbed_Ioo (-1) 1 d (by norm_num) hd0.le ⟨hta, htb⟩]
      have hinv : -Sinc.deInv (-1) 1 (t : ℝ) = Sinc.deInv (-1) 1 (-(t : ℝ)) := by
        rw [Sinc.deInv_def, Sinc.deInv_def]
        rw [show (t : ℝ) - (-1 : ℝ) = 1 + (t : ℝ) by ring,
          show (1 : ℝ) - (-(t : ℝ)) = 1 + (t : ℝ) by ring,
          show (-(t : ℝ)) - (-1 : ℝ) = 1 - (t : ℝ) by ring]
        rw [Real.log_div (by linarith [hta, htb]) (by linarith [hta, htb]),
          Real.log_div (by linarith [hta, htb]) (by linarith [hta, htb]),
          ← Real.arsinh_neg]
        congr 1; ring
      have hmem : (Sinc.deInv (-1) 1 (-(t : ℝ)) : ℂ) ∈ Quadrature.closedStrip d := by
        simpa [Quadrature.mem_closedStrip_iff] using hd0.le
      have hpt_eq :
          ex3SqrtOneSub d (.pt ⟨(Sinc.deInv (-1) 1 (t : ℝ) : ℂ),
            by simpa [Quadrature.mem_closedStrip_iff] using hd0.le⟩) =
          ex3SqrtOneAdd d (.pt ⟨(Sinc.deInv (-1) 1 (-(t : ℝ)) : ℂ), hmem⟩) := by
        rw [ex3SqrtOneSub_pt, ex3SqrtOneAdd_pt]
        dsimp only
        have hc : (-(Sinc.deInv (-1) 1 (t : ℝ) : ℂ)) = (Sinc.deInv (-1) 1 (-(t : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_neg, hinv]
        rw [← hc, Complex.sinh_neg, ex3LogCosh_neg]; ring_nf
      rw [hpt_eq, (ex3SqrtOneAdd_ofReal (Sinc.deInv (-1) 1 (-(t : ℝ))) hmem).1,
        Sinc.deReal_deInv (by norm_num : (-1 : ℝ) < 1) ⟨by linarith, by linarith⟩]
      ring_nf

theorem ex3SqrtOneSubSq_deRealEmbed {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (t : Set.Icc (-1 : ℝ) 1) :
    ex3SqrtOneSubSq d (deRealEmbed (-1) 1 d (by norm_num) hd0.le t) =
      (Real.sqrt (1 - (t : ℝ) ^ 2) : ℂ) := by
  rw [ex3SqrtOneSubSq_apply, ex3SqrtOneAdd_deRealEmbed hd0 hdπ t,
    ex3SqrtOneSub_deRealEmbed hd0 hdπ t, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by linarith [t.2.1])]
  congr 2; ring

private lemma exists_ex3SqrtOneAdd_right_bound {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    ∃ R ≥ 0, ∀ ζ : Quadrature.closedStrip d, R ≤ ζ.1.re →
      0 < (ex3SqrtOneAdd d (.pt ζ)).re ∧
        ‖(Real.sqrt 2 : ℂ) - ex3SqrtOneAdd d (.pt ζ)‖ ≤
          (1 / Real.sqrt 2) * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1‖ := by
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  let B : ℝ := C_d * 2
  have hB : 0 < B := by dsimp [B]; positivity
  let R : ℝ := max 0 (-Real.log (1 / (2 * B)) / (Real.pi * Real.cos d))
  have hR0 : 0 ≤ R := le_max_left _ _
  have hsmall : ∀ ζ ∈ Quadrature.closedStrip d, R ≤ ζ.re →
      ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ < 1 := fun ζ hζ hre ↦ by
    have hre0 : 0 ≤ ζ.re := hR0.trans hre
    have h1 := (hdec (by norm_num : (-1 : ℝ) < 1) hζ).2.2.2.1 hre0
    have habs : ζ.re ≤ |Real.sinh ζ.re| := by
      have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
        have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x := fun x ↦
          (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
        have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
          (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
          fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]
        simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hre0)]
      exact hpos _ hre0
    have hlog : -Real.pi * Real.cos d * |Real.sinh ζ.re| ≤ Real.log (1 / (2 * B)) := by
      have hR1 := (le_max_right 0 (-Real.log (1 / (2 * B)) / (Real.pi * Real.cos d))).trans hre
      have hc : 0 < Real.pi * Real.cos d := mul_pos Real.pi_pos hcos_d
      have hmul : -Real.log (1 / (2 * B)) ≤ Real.pi * Real.cos d * ζ.re :=
        (div_le_iff₀ hc).mp hR1 |>.trans_eq (mul_comm _ _)
      nlinarith
    have hexp : Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) ≤ 1 / (2 * B) :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log (by positivity))
    calc ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖
        ≤ C_d * (1 - (-1)) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) := by
          simpa using h1
      _ = B * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.re|) := by dsimp [B]; ring
      _ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left hexp hB.le
      _ = 1 / 2 := by field_simp [hB.ne']
      _ < 1 := by norm_num
  have hre_ne : ∀ ζ : Quadrature.closedStrip d, R ≤ ζ.1.re →
      (ex3SqrtOneAdd d (.pt ζ)).re ≠ 0 := fun ζ hre hzero ↦ by
    set z : ℂ := ex3SqrtOneAdd d (.pt ζ)
    have hz_eq : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hzero]
    have hz2 : (z ^ 2).re = -z.im ^ 2 := by
      conv_lhs => rw [hz_eq]
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, mul_neg_one, Complex.neg_re,
        Complex.ofReal_re]
    have hnorm_ge : 2 ≤ ‖z ^ 2 - (2 : ℂ)‖ := by
      have hre2 : (2 : ℝ) ≤ |(z ^ 2 - (2 : ℂ)).re| := by
        rw [Complex.sub_re, hz2, show (2 : ℂ).re = 2 by rfl]
        have hle : -z.im ^ 2 - 2 ≤ -2 := by linarith [sq_nonneg z.im]
        rw [abs_of_nonpos (by linarith)]; linarith
      exact hre2.trans (Complex.abs_re_le_norm _)
    have hz2_diff : z ^ 2 - (2 : ℂ) = -(1 - Sinc.deTransform (-1) 1 ζ.1) := by
      dsimp [z]; rw [ex3SqrtOneAdd_sq hd0 hdπ ζ]; ring
    rw [hz2_diff, norm_neg] at hnorm_ge
    linarith [hsmall ζ.1 ζ.2 hre]
  refine ⟨R, hR0, fun ζ hre ↦ ?_⟩
  have hpos_re : 0 < (ex3SqrtOneAdd d (.pt ζ)).re := by
    let γ : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) * (R : ℂ) + (t : ℂ) * ζ.1
    have hγ_cont : Continuous γ :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul
        continuous_const).add (Complex.continuous_ofReal.mul continuous_const)
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Quadrature.closedStrip d ∧ R ≤ (γ t).re :=
      fun t ht ↦ by
        rw [Quadrature.mem_closedStrip_iff]
        have him : (γ t).im = t * ζ.1.im := by
          dsimp [γ]; simp [Complex.mul_im]
        have hre_t : (γ t).re = (1 - t) * R + t * ζ.1.re := by
          dsimp [γ]; simp [Complex.mul_re]
        refine ⟨?_, ?_⟩
        · rw [him, abs_mul, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
            (Quadrature.mem_closedStrip_iff.mp ζ.2)
        · rw [hre_t]; nlinarith [ht.1, ht.2]
    let f : ℝ → ℝ := fun t ↦
      (Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh (γ t) - ex3LogCosh (γ t) / 2)).re
    have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
      have harg : ContinuousOn
          (fun t : ℝ ↦ ((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh (γ t) - ex3LogCosh (γ t) / 2)
          (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_const.mul (Complex.continuous_sinh.comp hγ_cont).continuousOn).sub
          (((continuousOn_ex3LogCosh hd0 hdπ).comp hγ_cont.continuousOn
            fun t ht ↦ (hγ_mem t ht).1).div_const 2)
      exact Complex.continuous_re.continuousOn.comp
        (Complex.continuous_exp.continuousOn.comp harg (Set.mapsTo_univ _ _))
        (Set.mapsTo_univ _ _)
    have hf0 : 0 < f 0 := by
      have h0 : γ 0 = (R : ℂ) := by simp [γ]
      have hR_mem : (R : ℂ) ∈ Quadrature.closedStrip d := by
        simpa [Quadrature.mem_closedStrip_iff] using hd0.le
      have hpos0 := (ex3SqrtOneAdd_ofReal R hR_mem).2
      simpa [f, h0, ex3SqrtOneAdd_pt] using hpos0
    have hf1 : f 1 = (ex3SqrtOneAdd d (.pt ζ)).re := by
      have h1 : γ 1 = ζ.1 := by simp [γ]
      simp [f, h1, ex3SqrtOneAdd_pt]
    by_contra hle
    push Not at hle
    rw [← hf1] at hle
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hf_cont ⟨hle, hf0.le⟩
    exact hre_ne ⟨γ t, (hγ_mem t ht).1⟩ (hγ_mem t ht).2 (by simpa [f, ex3SqrtOneAdd_pt] using hft)
  refine ⟨hpos_re, ?_⟩
  set z : ℂ := ex3SqrtOneAdd d (.pt ζ)
  have hden : Real.sqrt 2 ≤ ‖(Real.sqrt 2 : ℂ) + z‖ := by
    have h1 : Real.sqrt 2 ≤ ((Real.sqrt 2 : ℂ) + z).re := by
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    exact h1.trans (Complex.re_le_norm _)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hnum : ((Real.sqrt 2 : ℂ) - z) * ((Real.sqrt 2 : ℂ) + z) =
      (1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1 := by
    have h2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    calc ((Real.sqrt 2 : ℂ) - z) * ((Real.sqrt 2 : ℂ) + z)
        = ((Real.sqrt 2 : ℂ)) ^ 2 - z ^ 2 := by ring
      _ = 2 - (1 + Sinc.deTransform (-1) 1 ζ.1) := by rw [h2, ex3SqrtOneAdd_sq hd0 hdπ ζ]
      _ = (1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1 := by ring
  have hmul_norm : ‖(Real.sqrt 2 : ℂ) - z‖ * ‖(Real.sqrt 2 : ℂ) + z‖ =
      ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1‖ := by
    rw [← norm_mul, hnum]
  have hle1 : ‖(Real.sqrt 2 : ℂ) - z‖ * Real.sqrt 2 ≤ ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1‖ := by
    calc ‖(Real.sqrt 2 : ℂ) - z‖ * Real.sqrt 2
        ≤ ‖(Real.sqrt 2 : ℂ) - z‖ * ‖(Real.sqrt 2 : ℂ) + z‖ :=
          mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1‖ := hmul_norm
  rw [← le_div_iff₀ hsqrt_pos] at hle1
  simpa [div_eq_inv_mul, one_div] using hle1

private lemma abs_le_abs_sinh_ex3 (u : ℝ) : |u| ≤ |Real.sinh u| := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    have hd : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ Real.sinh r - r) (Real.cosh x - 1) x := fun x ↦
      (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (by fun_prop)
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
      fun x _ ↦ by rw [(hd x).deriv]; linarith [Real.one_le_cosh x]
    simpa using hm (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]; exact hpos u h
  · have := hpos (-u) (neg_nonneg.mpr h)
    rw [Real.sinh_neg] at this
    rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]; linarith

/-- Continuity of `ex3SqrtOneAdd d : StripClosure d → ℂ` for `0 < d < π / 2`. -/
theorem continuous_ex3SqrtOneAdd {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    Continuous (ex3SqrtOneAdd d) := by
  rw [continuous_stripClosure_iff]
  obtain ⟨C_d, hCd, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  obtain ⟨R₀, hR₀0, hR₀⟩ := exists_ex3SqrtOneAdd_right_bound hd0 hdπ
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have hc_pos : 0 < Real.pi * Real.cos d := mul_pos Real.pi_pos hcos_d
  let B : ℝ := 2 * C_d
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have harg : ContinuousOn
        (fun ζ : ℂ ↦ ((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ - ex3LogCosh ζ / 2)
        (Quadrature.closedStrip d) :=
      (continuousOn_const.mul Complex.continuous_sinh.continuousOn).sub
        ((continuousOn_ex3LogCosh hd0 hdπ).div_const 2)
    have hcont_cs := Complex.continuous_exp.continuousOn.comp harg (Set.mapsTo_univ _ _)
    exact hcont_cs.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2
  · let η : ℝ := ε ^ 2 / (2 * B)
    have hη : 0 < η := by positivity
    let R : ℝ := max 0 (-Real.log η / (Real.pi * Real.cos d))
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    have hre0 : ζ.1.re ≤ 0 :=
      hζ.trans (by dsimp [R]; linarith [le_max_left (0 : ℝ) (-Real.log η / (Real.pi * Real.cos d))])
    have h1 := (hdec (by norm_num : (-1 : ℝ) < 1) ζ.2).2.2.1 hre0
    have habs : -ζ.1.re ≤ |Real.sinh ζ.1.re| := by
      simpa [abs_of_nonpos hre0] using abs_le_abs_sinh_ex3 ζ.1.re
    have hlog : -Real.pi * Real.cos d * |Real.sinh ζ.1.re| ≤ Real.log η := by
      have hR := (le_max_right (0 : ℝ) (-Real.log η / (Real.pi * Real.cos d))).trans
        (by linarith [hζ] : max 0 (-Real.log η / (Real.pi * Real.cos d)) ≤ -ζ.1.re)
      have hmul : -Real.log η ≤ Real.pi * Real.cos d * (-ζ.1.re) :=
        (div_le_iff₀ hc_pos).mp hR |>.trans_eq (mul_comm _ _)
      nlinarith
    have hexp : Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) ≤ η :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hη)
    have hnorm_lt : ‖1 + Sinc.deTransform (-1) 1 ζ.1‖ < ε ^ 2 := by
      have hsub : 1 + Sinc.deTransform (-1) 1 ζ.1 =
          Sinc.deTransform (-1) 1 ζ.1 - ((-1 : ℝ) : ℂ) := by push_cast; ring
      rw [hsub]
      calc ‖Sinc.deTransform (-1) 1 ζ.1 - ((-1 : ℝ) : ℂ)‖
          ≤ C_d * (1 - (-1)) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) := h1
        _ = B * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) := by dsimp [B]; ring
        _ ≤ B * η := mul_le_mul_of_nonneg_left hexp hB.le
        _ = ε ^ 2 / 2 := by dsimp [η]; field_simp [hB.ne']
        _ < ε ^ 2 := half_lt_self (sq_pos_of_pos hε)
    rw [stripPt_eq, ex3SqrtOneAdd_left, sub_zero, norm_ex3SqrtOneAdd_pt hd0 hdπ ζ]
    calc Real.sqrt ‖1 + Sinc.deTransform (-1) 1 ζ.1‖
        < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg _) hnorm_lt
      _ = ε := Real.sqrt_sq hε.le
  · let η : ℝ := Real.sqrt 2 * ε / (2 * B)
    have hη : 0 < η := by positivity
    let R : ℝ := max R₀ (-Real.log η / (Real.pi * Real.cos d))
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    have hR0_le : R₀ ≤ ζ.1.re := (le_max_left R₀ _).trans hζ
    have hre0 : 0 ≤ ζ.1.re := hR₀0.trans hR0_le
    have h1 := (hdec (by norm_num : (-1 : ℝ) < 1) ζ.2).2.2.2.1 hre0
    have habs : ζ.1.re ≤ |Real.sinh ζ.1.re| := by
      simpa [abs_of_nonneg hre0] using abs_le_abs_sinh_ex3 ζ.1.re
    have hlog : -Real.pi * Real.cos d * |Real.sinh ζ.1.re| ≤ Real.log η := by
      have hR := (le_max_right R₀ (-Real.log η / (Real.pi * Real.cos d))).trans hζ
      have hmul : -Real.log η ≤ Real.pi * Real.cos d * ζ.1.re :=
        (div_le_iff₀ hc_pos).mp hR |>.trans_eq (mul_comm _ _)
      nlinarith
    have hexp : Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) ≤ η :=
      (Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hη)
    have hbd := (hR₀ ζ hR0_le).2
    rw [stripPt_eq, ex3SqrtOneAdd_right, norm_sub_rev]
    calc ‖(Real.sqrt 2 : ℂ) - ex3SqrtOneAdd d (.pt ζ)‖
        ≤ (1 / Real.sqrt 2) * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1‖ := hbd
      _ ≤ (1 / Real.sqrt 2) * (B * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ.1‖
              ≤ C_d * (1 - (-1)) * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) := by
                simpa using h1
            _ = B * Real.exp (-Real.pi * Real.cos d * |Real.sinh ζ.1.re|) := by dsimp [B]; ring
      _ ≤ (1 / Real.sqrt 2) * (B * η) := by gcongr
      _ = ε / 2 := by
          dsimp [η]
          have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
          field_simp [hB.ne', hs2]
      _ < ε := half_lt_self hε

theorem isMemStripHC_ex3SqrtOneAdd {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsMemStripHC d (ex3SqrtOneAdd d) := by
  refine IsMemStripHC.mk ?_ (continuous_ex3SqrtOneAdd hd0 hdπ)
  have hdiff : DifferentiableOn ℂ
      (fun ζ : ℂ ↦ Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ - ex3LogCosh ζ / 2))
      (Quadrature.openStrip d) :=
    (((differentiableOn_const _).mul Complex.differentiable_sinh.differentiableOn).sub
      ((differentiableOn_ex3LogCosh hd0 hdπ).div_const 2)).cexp
  refine hdiff.congr fun ζ hζ ↦ ?_
  rw [stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ), ex3SqrtOneAdd_pt]

private lemma continuous_ex3SqrtOneSub {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    Continuous (ex3SqrtOneSub d) := by
  have hadd := continuous_stripClosure_iff.mp (continuous_ex3SqrtOneAdd hd0 hdπ)
  rw [continuous_stripClosure_iff]
  have hneg_mem : ∀ ζ : Quadrature.closedStrip d, -ζ.1 ∈ Quadrature.closedStrip d := fun ζ ↦
    Quadrature.mem_closedStrip_iff.mpr (by simpa using Quadrature.mem_closedStrip_iff.mp ζ.2)
  have hsymm : ∀ ζ : Quadrature.closedStrip d,
      ex3SqrtOneSub d (.pt ζ) = ex3SqrtOneAdd d (.pt ⟨-ζ.1, hneg_mem ζ⟩) := fun ζ ↦ by
    rw [ex3SqrtOneSub_pt, ex3SqrtOneAdd_pt, Complex.sinh_neg, ex3LogCosh_neg]; ring_nf
  refine ⟨?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · have harg : ContinuousOn
        (fun ζ : ℂ ↦ -((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ - ex3LogCosh ζ / 2)
        (Quadrature.closedStrip d) :=
      (continuousOn_const.mul Complex.continuous_sinh.continuousOn).sub
        ((continuousOn_ex3LogCosh hd0 hdπ).div_const 2)
    have hcont_cs := Complex.continuous_exp.continuousOn.comp harg (Set.mapsTo_univ _ _)
    exact hcont_cs.comp_continuous continuous_subtype_val fun ζ ↦ ζ.2
  · obtain ⟨R, hR⟩ := hadd.2.2 ε hε
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    rw [stripPt_eq, hsymm ζ, ex3SqrtOneSub_left, ← ex3SqrtOneAdd_right]
    exact hR ⟨-ζ.1, hneg_mem ζ⟩ (by simp only [Complex.neg_re]; linarith)
  · obtain ⟨R, hR⟩ := hadd.2.1 ε hε
    refine ⟨R, fun ζ hζ ↦ ?_⟩
    rw [stripPt_eq, hsymm ζ, ex3SqrtOneSub_right, ← ex3SqrtOneAdd_left]
    exact hR ⟨-ζ.1, hneg_mem ζ⟩ (by simp only [Complex.neg_re]; linarith)

theorem isMemStripHC_ex3SqrtOneSub {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsMemStripHC d (ex3SqrtOneSub d) := by
  refine IsMemStripHC.mk ?_ (continuous_ex3SqrtOneSub hd0 hdπ)
  have hdiff : DifferentiableOn ℂ
      (fun ζ : ℂ ↦
        Complex.exp (-((Real.pi / 4 : ℝ) : ℂ) * Complex.sinh ζ - ex3LogCosh ζ / 2))
      (Quadrature.openStrip d) :=
    (((differentiableOn_const _).mul Complex.differentiable_sinh.differentiableOn).sub
      ((differentiableOn_ex3LogCosh hd0 hdπ).div_const 2)).cexp
  refine hdiff.congr fun ζ hζ ↦ ?_
  rw [stripEval_of_mem _ (Quadrature.openStrip_subset_closedStrip d hζ), ex3SqrtOneSub_pt]

theorem isMemStripHC_ex3SqrtOneSubSq {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2) :
    IsMemStripHC d (ex3SqrtOneSubSq d) :=
  (isMemStripHC_ex3SqrtOneAdd hd0 hdπ).mul (isMemStripHC_ex3SqrtOneSub hd0 hdπ)

/-! ### 3. DE Riemann-Surface Kernels, RHS, and `d = 1.57`, `α = 1 / 2` Regularity -/

/-- Riemann-surface Volterra kernel for Example 5.3 on `StripClosure d`. -/
noncomputable def ex3K₁Strip (d : ℝ) (p q : StripClosure d) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) * deProj (-1) 1 d p * Complex.exp (-deProj (-1) 1 d q) *
    (deProj (-1) 1 d p - deProj (-1) 1 d q) * ex3SqrtOneAdd d q

/-- Riemann-surface Fredholm kernel for Example 5.3 on `StripClosure d`. -/
noncomputable def ex3K₂Strip (d : ℝ) (p q : StripClosure d) : ℂ :=
  -((1 / Real.pi : ℝ) : ℂ) * (deProj (-1) 1 d q + deProj (-1) 1 d p ^ 2) * ex3SqrtOneSubSq d q

/-- Riemann-surface right-hand side for Example 5.3 on `StripClosure d`. -/
noncomputable def ex3RHSStrip (d : ℝ) (p : StripClosure d) : ℂ :=
  ex3SqrtOneAdd d p -
    (deProj (-1) 1 d p / (2 * (Real.pi : ℂ))) *
      ((deProj (-1) 1 d p + 3) * Complex.exp (-deProj (-1) 1 d p) +
        (Real.exp 1 : ℂ) * (deProj (-1) 1 d p - 1)) +
    ((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * deProj (-1) 1 d p ^ 2 + 1)

theorem ex3K₁Strip_deRealEmbed {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (t s : Set.Icc (-1 : ℝ) 1) :
    ex3K₁Strip d (deRealEmbed (-1) 1 d (by norm_num) hd0.le t)
        (deRealEmbed (-1) 1 d (by norm_num) hd0.le s) =
      ex3K₁ (t : ℝ) (s : ℝ) := by
  unfold ex3K₁Strip
  rw [deProj_deRealEmbed, deProj_deRealEmbed, ex3SqrtOneAdd_deRealEmbed hd0 hdπ s]
  have h1s : (Real.sqrt (1 + (s : ℝ)) : ℂ) = (1 + (s : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) := by
    have h0 : 0 ≤ 1 + (s : ℝ) := by linarith [s.2.1]
    rw [show (1 : ℂ) + (s : ℂ) = ((1 + (s : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]
  rw [h1s, ex3K₁_apply]

theorem ex3K₂Strip_deRealEmbed {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (t s : Set.Icc (-1 : ℝ) 1) :
    ex3K₂Strip d (deRealEmbed (-1) 1 d (by norm_num) hd0.le t)
        (deRealEmbed (-1) 1 d (by norm_num) hd0.le s) =
      ex3K₂ (t : ℝ) (s : ℝ) := by
  unfold ex3K₂Strip
  rw [deProj_deRealEmbed, deProj_deRealEmbed, ex3SqrtOneSubSq_deRealEmbed hd0 hdπ s]
  have h1s2 : (Real.sqrt (1 - (s : ℝ) ^ 2) : ℂ) = (1 - (s : ℂ) ^ 2) ^ ((1 / 2 : ℝ) : ℂ) := by
    have h0 : 0 ≤ 1 - (s : ℝ) ^ 2 := by nlinarith [s.2.1, s.2.2]
    rw [show (1 : ℂ) - (s : ℂ) ^ 2 = ((1 - (s : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]
  rw [h1s2, ex3K₂_apply]

theorem ex3RHSStrip_deRealEmbed {d : ℝ} (hd0 : 0 < d) (hdπ : d < Real.pi / 2)
    (t : Set.Icc (-1 : ℝ) 1) :
    ex3RHSStrip d (deRealEmbed (-1) 1 d (by norm_num) hd0.le t) = ex3RHS (t : ℝ) := by
  unfold ex3RHSStrip
  rw [deProj_deRealEmbed, ex3SqrtOneAdd_deRealEmbed hd0 hdπ t]
  have h1t : (Real.sqrt (1 + (t : ℝ)) : ℂ) = (1 + (t : ℂ)) ^ ((1 / 2 : ℝ) : ℂ) := by
    have h0 : 0 ≤ 1 + (t : ℝ) := by linarith [t.2.1]
    rw [show (1 : ℂ) + (t : ℂ) = ((1 + (t : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow h0]
  rw [h1t, ex3RHS_apply]

private lemma isMemStripHC_congr {d : ℝ} {F G : StripClosure d → ℂ} (h : IsMemStripHC d F)
    (heq : ∀ p, G p = F p) : IsMemStripHC d G := by
  rwa [show G = F from funext heq]

/-- Uniform `IsUniformDEKernelHC` regularity of `ex3K₁Strip 1.57`. -/
theorem ex3_k1_strip_isUniformDEKernelHC :
    IsUniformDEKernelHC 1.57 (ex3K₁Strip 1.57) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  have hproj := isMemStripHC_deProj (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  have hsqrt := isMemStripHC_ex3SqrtOneAdd hd0 hdπ
  rw [isUniformDEKernelHC_iff]
  refine ⟨?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · have hc_proj : Continuous (deProj (-1) 1 1.57) := hproj.continuous
    have hc_sqrt : Continuous (ex3SqrtOneAdd 1.57) := hsqrt.continuous
    change Continuous (fun x : StripClosure 1.57 × StripClosure 1.57 ↦
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * deProj (-1) 1 1.57 x.1 *
        Complex.exp (-deProj (-1) 1 1.57 x.2) *
        (deProj (-1) 1 1.57 x.1 - deProj (-1) 1 1.57 x.2) *
        ex3SqrtOneAdd 1.57 x.2)
    fun_prop
  · have hexp : IsMemStripHC 1.57 (fun q ↦ Complex.exp (-deProj (-1) 1 1.57 q)) :=
      hproj.comp_differentiable (Complex.differentiable_exp.comp differentiable_neg)
    have hdiff : IsMemStripHC 1.57 (fun q ↦ deProj (-1) 1 1.57 p - deProj (-1) 1 1.57 q) :=
      (IsMemStripHC.const 1.57 _).sub hproj
    have h1 := ((IsMemStripHC.const 1.57 (((1 / (2 * Real.pi) : ℝ) : ℂ) *
      deProj (-1) 1 1.57 p)).mul hexp).mul hdiff |>.mul hsqrt
    exact isMemStripHC_congr h1 fun q ↦ by simp [ex3K₁Strip]
  · have hpoly : IsMemStripHC 1.57
        (fun p ↦ deProj (-1) 1 1.57 p * (deProj (-1) 1 1.57 p - deProj (-1) 1 1.57 q)) :=
      hproj.mul (hproj.sub (IsMemStripHC.const 1.57 _))
    have hc := hpoly.smul
      (((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-deProj (-1) 1 1.57 q) * ex3SqrtOneAdd 1.57 q)
    exact isMemStripHC_congr hc fun p ↦ by simp [ex3K₁Strip]; ring

/-- Uniform `IsUniformDEKernelHC` regularity of `ex3K₂Strip 1.57`. -/
theorem ex3_k2_strip_isUniformDEKernelHC :
    IsUniformDEKernelHC 1.57 (ex3K₂Strip 1.57) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  have hproj := isMemStripHC_deProj (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  have hsqrt := isMemStripHC_ex3SqrtOneSubSq hd0 hdπ
  rw [isUniformDEKernelHC_iff]
  refine ⟨?_, fun p ↦ ?_, fun q ↦ ?_⟩
  · have hc_proj : Continuous (deProj (-1) 1 1.57) := hproj.continuous
    have hc_sqrt : Continuous (ex3SqrtOneSubSq 1.57) := hsqrt.continuous
    change Continuous (fun x : StripClosure 1.57 × StripClosure 1.57 ↦
      -((1 / Real.pi : ℝ) : ℂ) * (deProj (-1) 1 1.57 x.2 + deProj (-1) 1 1.57 x.1 ^ 2) *
        ex3SqrtOneSubSq 1.57 x.2)
    fun_prop
  · have hsum : IsMemStripHC 1.57
        (fun q ↦ deProj (-1) 1 1.57 q + deProj (-1) 1 1.57 p ^ 2) :=
      hproj.add (IsMemStripHC.const 1.57 _)
    have h1 := (hsum.smul (-((1 / Real.pi : ℝ) : ℂ))).mul hsqrt
    exact isMemStripHC_congr h1 fun q ↦ by simp [ex3K₂Strip]
  · have hsum : IsMemStripHC 1.57
        (fun p ↦ deProj (-1) 1 1.57 q + deProj (-1) 1 1.57 p * deProj (-1) 1 1.57 p) :=
      (IsMemStripHC.const 1.57 _).add (hproj.mul hproj)
    have h1 := hsum.smul (-((1 / Real.pi : ℝ) : ℂ) * ex3SqrtOneSubSq 1.57 q)
    exact isMemStripHC_congr h1 fun p ↦ by simp [ex3K₂Strip, sq]; ring

private lemma isUniformLeftDEMAlpha_smul_add {a b α d : ℝ}
    {F₁ F₂ : StripClosure d → ℂ} {c₁ c₂ : StripClosure d → ℂ} {k : StripClosure d → StripClosure d →
      ℂ}
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hc₁ : ∀ q, ‖c₁ q‖ ≤ B₁) (hc₂ : ∀ q, ‖c₂ q‖ ≤ B₂)
    (hF₁ : IsMemDEMAlpha a b α d F₁) (hF₂ : IsMemDEMAlpha a b α d F₂)
    (hk_eq : ∀ p q, k p q = c₁ q * F₁ p + c₂ q * F₂ p) :
    IsUniformLeftDEMAlpha a b α d k := by
  rw [isMemDEMAlpha_iff] at hF₁ hF₂
  obtain ⟨hHC₁, C₁, hC₁⟩ := hF₁
  obtain ⟨hHC₂, C₂, hC₂⟩ := hF₂
  rw [isUniformLeftDEMAlpha_iff]
  refine ⟨fun q ↦ isMemStripHC_congr ((hHC₁.smul (c₁ q)).add (hHC₂.smul (c₂ q)))
    (fun p ↦ hk_eq p q),
    B₁ * max C₁ 0 + B₂ * max C₂ 0, fun q ζ hζ ↦ ?_⟩
  have heq : (fun p ↦ k p q) = fun p ↦ c₁ q * F₁ p + c₂ q * F₂ p := funext fun p ↦ hk_eq p q
  have h1 := hC₁ ζ hζ
  have h2 := hC₂ ζ hζ
  have h1L : ‖stripEval F₁ ζ - F₁ .left‖ ≤ max C₁ 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α :=
    h1.1.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.rpow_nonneg (norm_nonneg _) α))
  have h1R : ‖F₁ .right - stripEval F₁ ζ‖ ≤ max C₁ 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α :=
    h1.2.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.rpow_nonneg (norm_nonneg _) α))
  have h2L : ‖stripEval F₂ ζ - F₂ .left‖ ≤ max C₂ 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α :=
    h2.1.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (Real.rpow_nonneg (norm_nonneg _) α))
  have h2R : ‖F₂ .right - stripEval F₂ ζ‖ ≤ max C₂ 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α :=
    h2.2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (Real.rpow_nonneg (norm_nonneg _) α))
  have hse : stripEval (fun p ↦ k p q) ζ = c₁ q * stripEval F₁ ζ + c₂ q * stripEval F₂ ζ := by
    rw [heq]
    by_cases hζc : ζ ∈ Quadrature.closedStrip d <;> simp [stripEval_of_mem, hζc]
  rw [hse, hk_eq .left q, hk_eq .right q]
  constructor
  · calc ‖c₁ q * stripEval F₁ ζ + c₂ q * stripEval F₂ ζ - (c₁ q * F₁ .left + c₂ q * F₂ .left)‖
        = ‖c₁ q * (stripEval F₁ ζ - F₁ .left) + c₂ q * (stripEval F₂ ζ - F₂ .left)‖ := by ring_nf
      _ ≤ ‖c₁ q‖ * ‖stripEval F₁ ζ - F₁ .left‖ + ‖c₂ q‖ * ‖stripEval F₂ ζ - F₂ .left‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ B₁ * (max C₁ 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α) +
            B₂ * (max C₂ 0 * ‖Sinc.deTransform a b ζ - a‖ ^ α) :=
          add_le_add (mul_le_mul (hc₁ q) h1L (norm_nonneg _) hB₁)
            (mul_le_mul (hc₂ q) h2L (norm_nonneg _) hB₂)
      _ = (B₁ * max C₁ 0 + B₂ * max C₂ 0) * ‖Sinc.deTransform a b ζ - a‖ ^ α := by ring
  · calc ‖c₁ q * F₁ .right + c₂ q * F₂ .right - (c₁ q * stripEval F₁ ζ + c₂ q * stripEval F₂ ζ)‖
        = ‖c₁ q * (F₁ .right - stripEval F₁ ζ) + c₂ q * (F₂ .right - stripEval F₂ ζ)‖ := by ring_nf
      _ ≤ ‖c₁ q‖ * ‖F₁ .right - stripEval F₁ ζ‖ + ‖c₂ q‖ * ‖F₂ .right - stripEval F₂ ζ‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ B₁ * (max C₁ 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) +
            B₂ * (max C₂ 0 * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α) :=
          add_le_add (mul_le_mul (hc₁ q) h1R (norm_nonneg _) hB₁)
            (mul_le_mul (hc₂ q) h2R (norm_nonneg _) hB₂)
      _ = (B₁ * max C₁ 0 + B₂ * max C₂ 0) * ‖(b : ℂ) - Sinc.deTransform a b ζ‖ ^ α := by ring

/-- Uniform `IsUniformLeftDEMAlpha` regularity of `ex3K₁Strip 1.57` with `α = 1 / 2`. -/
theorem ex3_k1_strip_isUniformLeftDEMAlpha :
    IsUniformLeftDEMAlpha (-1) 1 (1 / 2) 1.57 (ex3K₁Strip 1.57) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  let _ : CompactSpace (StripClosure 1.57) := compactSpace_stripClosure hd0
  have hproj_m := isMemDEMAlpha_deProj (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hd0 hdπ
  have hproj_sq := hproj_m.mul hd0 hproj_m
  let c₁ : StripClosure 1.57 → ℂ := fun q ↦
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (-deProj (-1) 1 1.57 q) * ex3SqrtOneAdd 1.57 q
  let c₂ : StripClosure 1.57 → ℂ := fun q ↦
    -((1 / (2 * Real.pi) : ℝ) : ℂ) * deProj (-1) 1 1.57 q * Complex.exp (-deProj (-1) 1 1.57 q) *
      ex3SqrtOneAdd 1.57 q
  have hc_proj : Continuous (deProj (-1) 1 1.57) :=
    continuous_deProj (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  have hc_sqrt : Continuous (ex3SqrtOneAdd 1.57) := continuous_ex3SqrtOneAdd hd0 hdπ
  have hc₁_cont : Continuous c₁ := by dsimp [c₁]; fun_prop
  have hc₂_cont : Continuous c₂ := by dsimp [c₂]; fun_prop
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hc₁_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hc₂_cont.continuousOn
  exact isUniformLeftDEMAlpha_smul_add (le_max_right M₁ 0) (le_max_right M₂ 0)
    (fun q ↦ (hM₁ q trivial).trans (le_max_left M₁ 0))
    (fun q ↦ (hM₂ q trivial).trans (le_max_left M₂ 0))
    hproj_sq hproj_m fun p q ↦ by simp only [ex3K₁Strip, c₁, c₂]; ring

/-- Uniform `IsUniformLeftDEMAlpha` regularity of `ex3K₂Strip 1.57` with `α = 1 / 2`. -/
theorem ex3_k2_strip_isUniformLeftDEMAlpha :
    IsUniformLeftDEMAlpha (-1) 1 (1 / 2) 1.57 (ex3K₂Strip 1.57) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  let _ : CompactSpace (StripClosure 1.57) := compactSpace_stripClosure hd0
  have hproj_m := isMemDEMAlpha_deProj (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hd0 hdπ
  have hproj_sq := hproj_m.mul hd0 hproj_m
  let c₁ : StripClosure 1.57 → ℂ := fun q ↦ -((1 / Real.pi : ℝ) : ℂ) * ex3SqrtOneSubSq 1.57 q
  let c₂ : StripClosure 1.57 → ℂ := fun q ↦
    -((1 / Real.pi : ℝ) : ℂ) * deProj (-1) 1 1.57 q * ex3SqrtOneSubSq 1.57 q
  have hc_proj : Continuous (deProj (-1) 1 1.57) :=
    continuous_deProj (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  have hc_sqrt : Continuous (ex3SqrtOneSubSq 1.57) :=
    (isMemStripHC_ex3SqrtOneSubSq hd0 hdπ).continuous
  have hc₁_cont : Continuous c₁ := by dsimp [c₁]; fun_prop
  have hc₂_cont : Continuous c₂ := by dsimp [c₂]; fun_prop
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hc₁_cont.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hc₂_cont.continuousOn
  exact isUniformLeftDEMAlpha_smul_add (le_max_right M₁ 0) (le_max_right M₂ 0)
    (fun q ↦ (hM₁ q trivial).trans (le_max_left M₁ 0))
    (fun q ↦ (hM₂ q trivial).trans (le_max_left M₂ 0))
    hproj_sq (IsMemDEMAlpha.const (-1) 1 (1 / 2) 1.57 1)
    fun p q ↦ by simp only [ex3K₂Strip, c₁, c₂, sq]; ring

private lemma norm_one_sub_deTransform_ge_one_of_re_nonpos {d : ℝ} (hd0 : 0 < d)
    (hdπ : d < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Quadrature.closedStrip d) (hre : ζ.re ≤ 0) :
    1 ≤ ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ := by
  set η : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * Complex.sinh ζ
  have hη_ne : Complex.cosh η ≠ 0 := Sinc.cosh_pi_half_sinh_ne_zero hd0 hdπ hζ
  have hcosh_eq : Complex.cosh η = Complex.exp (-η) * (Complex.exp (2 * η) + 1) / 2 := by
    rw [Complex.cosh, mul_add, ← Complex.exp_add, mul_one]
    congr 2; ring_nf
  have hden_ne : Complex.exp (2 * η) + 1 ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℂ ↦ Complex.exp (-η) * z / 2) h0
    rw [← hcosh_eq, mul_zero, zero_div] at this
    exact hη_ne this
  have hid : (1 : ℂ) - Sinc.deTransform (-1) 1 ζ =
      2 / (Complex.exp (2 * η) + 1) := by
    have hexp_ne : Complex.exp (-η) ≠ 0 := Complex.exp_ne_zero (-η)
    calc (1 : ℂ) - Sinc.deTransform (-1) 1 ζ
        = Complex.exp (-η) / Complex.cosh η := by
            rw [deTransform_m1_1, Complex.tanh_eq_sinh_div_cosh, one_sub_div hη_ne,
              Complex.cosh_sub_sinh]
      _ = Complex.exp (-η) / (Complex.exp (-η) * (Complex.exp (2 * η) + 1) / 2) := by
            rw [hcosh_eq]
      _ = 2 / (Complex.exp (2 * η) + 1) := by field_simp [hexp_ne, hden_ne]
  have hcos_d : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hdπ⟩
  have him : |ζ.im| ≤ d := Quadrature.mem_closedStrip_iff.mp hζ
  have hcos_y : 0 < Real.cos ζ.im := by
    refine hcos_d.trans_le ?_
    rw [← Real.cos_abs ζ.im]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, him.trans (hdπ.le.trans (by linarith [Real.pi_pos]))⟩
      ⟨hd0.le, hdπ.le.trans (by linarith [Real.pi_pos])⟩ him
  have hre_η : η.re ≤ 0 := by
    have hsinh_re : (Complex.sinh ζ).re = Real.sinh ζ.re * Real.cos ζ.im := by
      rw [Complex.sinh, div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by norm_num,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
        Complex.exp_re, Complex.exp_re, Complex.neg_re, Complex.neg_im, Real.cos_neg, Real.sinh_eq]
      ring
    dsimp [η]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsinh_re]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (Real.sinh_nonpos_iff.mpr hre) hcos_y.le)
  have hnorm_le : ‖Complex.exp (2 * η) + 1‖ ≤ 2 := by
    have h1 : ‖Complex.exp (2 * η)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, show (2 : ℂ).re = 2 by rfl, show (2 : ℂ).im = 0 by rfl,
        zero_mul, sub_zero]
      linarith
    linarith [norm_add_le (Complex.exp (2 * η)) 1, show ‖(1 : ℂ)‖ = 1 by norm_num]
  rw [hid, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (one_le_div (norm_pos_iff.mpr hden_ne)).mpr hnorm_le

/-- Membership of `ex3RHSStrip 1.57` in `IsMemDEMAlpha (-1) 1 (1 / 2) 1.57`. -/
theorem ex3_rhs_strip_isMemDEMAlpha :
    IsMemDEMAlpha (-1) 1 (1 / 2) 1.57 (ex3RHSStrip 1.57) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  let _ : CompactSpace (StripClosure 1.57) := compactSpace_stripClosure hd0
  have hsqrt_hc := isMemStripHC_ex3SqrtOneAdd hd0 hdπ
  obtain ⟨R₀, hR₀0, hR₀⟩ := exists_ex3SqrtOneAdd_right_bound hd0 hdπ
  obtain ⟨B_s, hBs⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hsqrt_hc.continuous.continuousOn
  let B_s' : ℝ := max B_s 0 + Real.sqrt 2
  have hBs'_nn : 0 ≤ B_s' := by positivity
  obtain ⟨C_d, _, hdec⟩ := Sinc.exists_deTransform_strip_decay hd0 hdπ
  let D : ℝ := max (2 * C_d) 1
  have hD : 0 < D := by positivity
  let c_low : ℝ := min 1 (Real.exp (-Real.pi * Real.sinh R₀))
  have hc_low : 0 < c_low := lt_min zero_lt_one (Real.exp_pos _)
  let C_sqrt : ℝ := max 1 (max ((1 / Real.sqrt 2) * Real.sqrt D) (B_s' / Real.sqrt c_low))
  have hsqrt_m : IsMemDEMAlpha (-1) 1 (1 / 2) 1.57 (ex3SqrtOneAdd 1.57) := by
    rw [isMemDEMAlpha_iff]
    refine ⟨hsqrt_hc, C_sqrt, fun ζ hζ ↦ ?_⟩
    have hζc := Quadrature.openStrip_subset_closedStrip 1.57 hζ
    rw [stripEval_of_mem _ hζc, ex3SqrtOneAdd_left, ex3SqrtOneAdd_right, sub_zero]
    refine ⟨?_, ?_⟩
    · rw [norm_ex3SqrtOneAdd_pt hd0 hdπ ⟨ζ, hζc⟩]
      have hsub : 1 + Sinc.deTransform (-1) 1 ζ = Sinc.deTransform (-1) 1 ζ - ((-1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsub, ← Real.sqrt_eq_rpow]
      exact le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _)
    · by_cases hre : R₀ ≤ ζ.re
      · have hbd1 := (hR₀ ⟨ζ, hζc⟩ hre).2
        have hde_le : ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ≤ D := by
          have h1 := (hdec (by norm_num : (-1 : ℝ) < 1) hζc).2.1
          calc ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖
              ≤ C_d * (1 - (-1)) := by simpa using h1
            _ = 2 * C_d := by ring
            _ ≤ D := le_max_left _ _
        have hrpow : ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ≤
            Real.sqrt D * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) := by
          have hsq : Real.sqrt ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ≤ Real.sqrt D :=
            Real.sqrt_le_sqrt hde_le
          have hmul := mul_le_mul_of_nonneg_right hsq
            (Real.sqrt_nonneg ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖)
          rwa [Real.mul_self_sqrt (norm_nonneg _),
            Real.sqrt_eq_rpow ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖] at hmul
        calc ‖(Real.sqrt 2 : ℂ) - ex3SqrtOneAdd 1.57 (.pt ⟨ζ, hζc⟩)‖
            ≤ (1 / Real.sqrt 2) * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ := hbd1
          _ ≤ (1 / Real.sqrt 2) *
                (Real.sqrt D * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow (by positivity)
          _ = ((1 / Real.sqrt 2) * Real.sqrt D) *
                ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) := by ring
          _ ≤ C_sqrt * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
      · push Not at hre
        have hlow : c_low ≤ ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ := by
          rcases le_or_gt ζ.re 0 with hle0 | hgt0
          · exact (min_le_left _ _).trans
              (norm_one_sub_deTransform_ge_one_of_re_nonpos hd0 hdπ hζc hle0)
          · have hge := norm_right_sub_deTransform_ge (by norm_num : (-1 : ℝ) < 1) hd0 hdπ hζc
            have hsinh_le : |Real.sinh ζ.re| ≤ Real.sinh R₀ := by
              rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hgt0.le)]
              exact Real.sinh_le_sinh.mpr hre.le
            have hcos_le : Real.cos ζ.im ≤ 1 := Real.cos_le_one _
            have hcos_nn : 0 ≤ Real.cos ζ.im := (Real.cos_pos_of_mem_Ioo
              ⟨by linarith [Real.pi_pos], hdπ⟩).le.trans (by
                have him := Quadrature.mem_closedStrip_iff.mp hζc
                rw [← Real.cos_abs ζ.im]
                exact Real.strictAntiOn_cos.antitoneOn
                  ⟨abs_nonneg _, him.trans (hdπ.le.trans (by linarith [Real.pi_pos]))⟩
                  ⟨hd0.le, hdπ.le.trans (by linarith [Real.pi_pos])⟩ him)
            have hexp_le : Real.exp (-Real.pi * Real.sinh R₀) ≤
                ((1 - (-1 : ℝ)) / 2) * Real.exp (-Real.pi * |Real.sinh ζ.re| * Real.cos ζ.im) := by
              rw [show (1 - (-1 : ℝ)) / 2 = 1 by norm_num, one_mul, Real.exp_le_exp]
              have h1 : |Real.sinh ζ.re| * Real.cos ζ.im ≤ Real.sinh R₀ * 1 :=
                mul_le_mul hsinh_le hcos_le hcos_nn (Real.sinh_nonneg_iff.mpr hR₀0)
              nlinarith [Real.pi_pos]
            exact (min_le_right _ _).trans (hexp_le.trans (hge.trans_eq (by norm_num)))
        have hsqrt_low : Real.sqrt c_low ≤
            ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt hlow
        have hdiff_le : ‖(Real.sqrt 2 : ℂ) - ex3SqrtOneAdd 1.57 (.pt ⟨ζ, hζc⟩)‖ ≤ B_s' := by
          have hz := (hBs (.pt ⟨ζ, hζc⟩) trivial).trans (le_max_left B_s 0)
          have hr : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
          linarith [norm_sub_le (Real.sqrt 2 : ℂ) (ex3SqrtOneAdd 1.57 (.pt ⟨ζ, hζc⟩))]
        calc ‖(Real.sqrt 2 : ℂ) - ex3SqrtOneAdd 1.57 (.pt ⟨ζ, hζc⟩)‖
            ≤ B_s' := hdiff_le
          _ = (B_s' / Real.sqrt c_low) * Real.sqrt c_low := by
              have hne : Real.sqrt c_low ≠ 0 := (Real.sqrt_pos.mpr hc_low).ne'
              field_simp [hne]
          _ ≤ (B_s' / Real.sqrt c_low) * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hsqrt_low (by positivity)
          _ ≤ C_sqrt * ‖(1 : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _)
  let P : ℂ → ℂ := fun z ↦
    -(z / (2 * (Real.pi : ℂ))) * ((z + 3) * Complex.exp (-z) + (Real.exp 1 : ℂ) * (z - 1)) +
      ((16 * Real.sqrt 2 / (105 * Real.pi) : ℝ) : ℂ) * (7 * z ^ 2 + 1)
  have hP_diff : Differentiable ℂ P := by dsimp [P]; fun_prop
  have hP_c1 : ContDiff ℂ 1 P := by dsimp [P]; fun_prop
  have hproj_hc := isMemStripHC_deProj (by norm_num : (-1 : ℝ) < 1) hd0 hdπ
  obtain ⟨R₁, hR₁⟩ :=
    isCompact_univ.exists_bound_of_continuousOn hproj_hc.continuous.continuousOn
  let R₁' : ℝ := max R₁ 1
  have hR₁'_ge : 1 ≤ R₁' := le_max_right R₁ 1
  have hball_pt : ∀ ζ : Quadrature.closedStrip 1.57,
      Sinc.deTransform (-1) 1 ζ.1 ∈ Metric.closedBall (0 : ℂ) R₁' := fun ζ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖Sinc.deTransform (-1) 1 ζ.1‖ ≤ max R₁ 1
    simpa [deProj_pt] using (hR₁ (.pt ζ) trivial).trans (le_max_left R₁ 1)
  have hball_m1 : ((-1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R₁' := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonpos (by norm_num)]
    linarith
  have hball_p1 : ((1 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) R₁' := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  obtain ⟨M_P, hMP⟩ := (isCompact_closedBall (0 : ℂ) R₁').exists_bound_of_continuousOn
    (hP_c1.continuous_deriv (by norm_num)).continuousOn
  let M_P' : ℝ := max M_P 0
  have hP_lip : ∀ u ∈ Metric.closedBall (0 : ℂ) R₁', ∀ v ∈ Metric.closedBall (0 : ℂ) R₁',
      ‖P u - P v‖ ≤ M_P' * ‖u - v‖ := fun u hu v hv ↦ by
    have hmv := (convex_closedBall (0 : ℂ) R₁').norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ hP_diff.differentiableAt)
      (fun w hw ↦ (hMP w hw).trans (le_max_left M_P 0)) hv hu
    simpa [dist_eq_norm, M_P'] using hmv
  have hP_m : IsMemDEMAlpha (-1) 1 (1 / 2) 1.57 (fun p ↦ P (deProj (-1) 1 1.57 p)) := by
    rw [isMemDEMAlpha_iff]
    refine ⟨hproj_hc.comp_differentiable hP_diff, M_P' * Real.sqrt (2 * R₁'), fun ζ hζ ↦ ?_⟩
    have hζc := Quadrature.openStrip_subset_closedStrip 1.57 hζ
    rw [stripEval_of_mem _ hζc, deProj_pt, deProj_left, deProj_right]
    have hzw := hball_pt ⟨ζ, hζc⟩
    have hdiamL : ‖Sinc.deTransform (-1) 1 ζ - ((-1 : ℝ) : ℂ)‖ ≤ 2 * R₁' := by
      have h1 : ‖Sinc.deTransform (-1) 1 ζ‖ ≤ R₁' := by simpa [dist_zero_right] using hzw
      have h2 : ‖((-1 : ℝ) : ℂ)‖ ≤ R₁' := by simpa [dist_zero_right] using hball_m1
      linarith [norm_sub_le (Sinc.deTransform (-1) 1 ζ) ((-1 : ℝ) : ℂ)]
    have hdiamR : ‖((1 : ℝ) : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ≤ 2 * R₁' := by
      have h1 : ‖Sinc.deTransform (-1) 1 ζ‖ ≤ R₁' := by simpa [dist_zero_right] using hzw
      have h2 : ‖((1 : ℝ) : ℂ)‖ ≤ R₁' := by simpa [dist_zero_right] using hball_p1
      linarith [norm_sub_le ((1 : ℝ) : ℂ) (Sinc.deTransform (-1) 1 ζ)]
    have hrpow : ∀ r : ℝ, 0 ≤ r → r ≤ 2 * R₁' → r ≤ Real.sqrt (2 * R₁') * r ^ (1 / 2 : ℝ) :=
      fun r hr0 hrD ↦ by
        have hsq : Real.sqrt r ≤ Real.sqrt (2 * R₁') := Real.sqrt_le_sqrt hrD
        have hmul := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg r)
        rwa [Real.mul_self_sqrt hr0, Real.sqrt_eq_rpow r] at hmul
    refine ⟨?_, ?_⟩
    · calc ‖P (Sinc.deTransform (-1) 1 ζ) - P ((-1 : ℝ) : ℂ)‖
          ≤ M_P' * ‖Sinc.deTransform (-1) 1 ζ - ((-1 : ℝ) : ℂ)‖ := hP_lip _ hzw _ hball_m1
        _ ≤ M_P' * (Real.sqrt (2 * R₁') *
              ‖Sinc.deTransform (-1) 1 ζ - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hrpow _ (norm_nonneg _) hdiamL) (le_max_right M_P 0)
        _ = (M_P' * Real.sqrt (2 * R₁')) *
              ‖Sinc.deTransform (-1) 1 ζ - ((-1 : ℝ) : ℂ)‖ ^ (1 / 2 : ℝ) := by ring
    · calc ‖P ((1 : ℝ) : ℂ) - P (Sinc.deTransform (-1) 1 ζ)‖
          ≤ M_P' * ‖((1 : ℝ) : ℂ) - Sinc.deTransform (-1) 1 ζ‖ := hP_lip _ hball_p1 _ hzw
        _ ≤ M_P' * (Real.sqrt (2 * R₁') *
              ‖((1 : ℝ) : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hrpow _ (norm_nonneg _) hdiamR) (le_max_right M_P 0)
        _ = (M_P' * Real.sqrt (2 * R₁')) *
              ‖((1 : ℝ) : ℂ) - Sinc.deTransform (-1) 1 ζ‖ ^ (1 / 2 : ℝ) := by ring
  have hsum := hsqrt_m.add hP_m
  have heq : (ex3SqrtOneAdd 1.57 + fun p ↦ P (deProj (-1) 1 1.57 p)) = ex3RHSStrip 1.57 := by
    ext p; simp only [Pi.add_apply, P, ex3RHSStrip]; ring
  rwa [heq] at hsum

/-- Instantiation of `deSincCollocation_convergence` for Example 5.3 (`α = 1 / 2`, `d = 1.57`),
recovering `u_icc = ex3Sol` with double-exponential convergence
$O(e^{-\pi \cdot 1.57 \cdot N / \log(4 \cdot 1.57 \cdot N)})$. -/
theorem ex3_de_convergence :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (1 : ℝ) < 2 * (1.57 : ℝ) * N₀ / (1 / 2 : ℝ) ∧ ∃ C > 0, ∀ N ≥ N₀,
      let h := deStepSize 1.57 (1 / 2) N
      ∀ hh : 0 < h,
        let A := volterraDEMatrix (-1) 1 ex3K₁ N h + fredholmDEMatrix (-1) 1 ex3K₂ N h
        IsUnit (1 - A) ∧
          ∀ c : Finset.Icc (-(N : ℤ)) N → ℂ,
            (1 - A) *ᵥ c =
                (fun i ↦
                  ex3RHS_icc (Sinc.genSincNode (Sinc.deReal_mem_Ioo (by norm_num)) N h i)) →
              ‖ex3Sol - vDEApprox (by norm_num : (-1 : ℝ) < 1) N hh c‖ ≤
                C * Real.exp (-Real.pi * 1.57 * N / Real.log (2 * 1.57 * N / (1 / 2))) := by
  have hd0 : (0 : ℝ) < 1.57 := by norm_num
  have hdπ : (1.57 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_d2]
  have hk₁_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₁Strip 1.57) t s = ex3K₁ t s :=
    fun t ht s hs ↦ by
      rw [restrictDEKernel_eq (by norm_num) hd0.le (ex3K₁Strip 1.57) ⟨t, ht⟩ ⟨s, hs⟩,
        ex3K₁Strip_deRealEmbed hd0 hdπ ⟨t, ht⟩ ⟨s, hs⟩]
  have hk₂_eq : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₂Strip 1.57) t s = ex3K₂ t s :=
    fun t ht s hs ↦ by
      rw [restrictDEKernel_eq (by norm_num) hd0.le (ex3K₂Strip 1.57) ⟨t, ht⟩ ⟨s, hs⟩,
        ex3K₂Strip_deRealEmbed hd0 hdπ ⟨t, ht⟩ ⟨s, hs⟩]
  have hv_eq : ∀ f : C(Set.Icc (-1 : ℝ) 1, ℂ),
      volterraOpIcc (-1) 1 (by norm_num)
        (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₁Strip 1.57))
        (ex3_k1_strip_isUniformDEKernelHC.continuousOn_restrictDEKernel (by norm_num) hd0.le) f =
      volterraOpIcc (-1) 1 (by norm_num) ex3K₁ ex3K₁_continuousOn_Icc_prod f := fun f ↦ by
    ext t; simp only [volterraOpIcc_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 :=
      Set.uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ t.2 hs
    rw [hk₁_eq (t : ℝ) t.2 s hs_icc]
  have hk_eq : ∀ f : C(Set.Icc (-1 : ℝ) 1, ℂ),
      fredholmOpIcc (-1) 1 (by norm_num)
        (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₂Strip 1.57))
        (ex3_k2_strip_isUniformDEKernelHC.continuousOn_restrictDEKernel (by norm_num) hd0.le) f =
      fredholmOpIcc (-1) 1 (by norm_num) ex3K₂ ex3K₂_continuousOn_Icc_prod f := fun f ↦ by
    ext t; simp only [fredholmOpIcc_apply]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num)] at hs
    rw [hk₂_eq (t : ℝ) t.2 s hs_icc]
  have hinj : ∀ f : C(Set.Icc (-1 : ℝ) 1, ℂ),
      f - (volterraOpIcc (-1) 1 (by norm_num)
              (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₁Strip 1.57))
              (ex3_k1_strip_isUniformDEKernelHC.continuousOn_restrictDEKernel
                (by norm_num) hd0.le) +
            fredholmOpIcc (-1) 1 (by norm_num)
              (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₂Strip 1.57))
              (ex3_k2_strip_isUniformDEKernelHC.continuousOn_restrictDEKernel
                (by norm_num) hd0.le)) f = 0 → f = 0 := fun f hf ↦ by
    apply ex3_injective
    simpa only [add_apply, hv_eq f, hk_eq f] using hf
  obtain ⟨u_icc, _, ⟨_, hu_uniq⟩, _, _, N₀, hN₀, hN₀_log, C, hC, hconv⟩ :=
    deSincCollocation_convergence (by norm_num : (-1 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hd0 hdπ
      ex3_k1_strip_isUniformDEKernelHC ex3_k2_strip_isUniformDEKernelHC
      ex3_k1_strip_isUniformLeftDEMAlpha ex3_k2_strip_isUniformLeftDEMAlpha
      ex3_rhs_strip_isMemDEMAlpha hinj
  have hg_eq : restrictStripToIcc (by norm_num : (-1 : ℝ) < 1) hd0.le
      ex3_rhs_strip_isMemDEMAlpha.isMemStripHC.continuous = ex3RHS_icc := by
    ext t; simp only [restrictStripToIcc_apply, ex3RHS_icc_apply,
      ex3RHSStrip_deRealEmbed hd0 hdπ t]
  have hsol_ex3 : IsVFIESolutionIcc (-1) 1 (by norm_num)
      (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₁Strip 1.57))
      (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₂Strip 1.57))
      (ex3_k1_strip_isUniformDEKernelHC.continuousOn_restrictDEKernel (by norm_num) hd0.le)
      (ex3_k2_strip_isUniformDEKernelHC.continuousOn_restrictDEKernel (by norm_num) hd0.le)
      (restrictStripToIcc (by norm_num : (-1 : ℝ) < 1) hd0.le
        ex3_rhs_strip_isMemDEMAlpha.isMemStripHC.continuous) ex3Sol := by
    rw [isVFIESolutionIcc_iff, hg_eq, add_apply, hv_eq ex3Sol, hk_eq ex3Sol]
    exact isVFIESolutionIcc_iff.mp ex3_is_solution
  have hu_eq : ex3Sol = u_icc := hu_uniq ex3Sol hsol_ex3
  refine ⟨N₀, hN₀, hN₀_log, C, hC, fun N hN hh ↦ ?_⟩
  set h := deStepSize 1.57 (1 / 2) N
  have hm₁ : volterraDEMatrix (-1) 1
      (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₁Strip 1.57)) N h =
      volterraDEMatrix (-1) 1 ex3K₁ N h := by
    ext i j; simp only [volterraDEMatrix_apply]
    have hi := Sinc.deReal_mem_Ioo (by norm_num : (-1 : ℝ) < 1) ((i : ℤ) * h)
    have hj := Sinc.deReal_mem_Ioo (by norm_num : (-1 : ℝ) < 1) ((j : ℤ) * h)
    rw [hk₁_eq _ ⟨hi.1.le, hi.2.le⟩ _ ⟨hj.1.le, hj.2.le⟩]
  have hm₂ : fredholmDEMatrix (-1) 1
      (restrictDEKernel (-1) 1 1.57 (by norm_num) hd0.le (ex3K₂Strip 1.57)) N h =
      fredholmDEMatrix (-1) 1 ex3K₂ N h := by
    ext i j; simp only [fredholmDEMatrix_apply]
    have hi := Sinc.deReal_mem_Ioo (by norm_num : (-1 : ℝ) < 1) ((i : ℤ) * h)
    have hj := Sinc.deReal_mem_Ioo (by norm_num : (-1 : ℝ) < 1) ((j : ℤ) * h)
    rw [hk₂_eq _ ⟨hi.1.le, hi.2.le⟩ _ ⟨hj.1.le, hj.2.le⟩]
  obtain ⟨hunit, hbd⟩ := hconv N hN hh
  rw [hm₁, hm₂] at hunit hbd
  refine ⟨hunit, fun c hc ↦ ?_⟩
  rw [hu_eq]
  refine hbd c ?_
  refine funext fun i ↦ ?_
  rw [congr_fun hc i, hg_eq]

end Papers.arxiv_2503_11569

