module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C Fetecau, Hansol Park, Vishnu
   Vaidya, "Global energy minimizers for a diffusion-aggregation model on sphere",
   arXiv:2509.23227, https://arxiv.org/abs/2509.23227, DOI:
   https://doi.org/10.1088/1361-6544/ae6961. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23227.AppendixD

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2509_23227.SphereZonal

/-!
# Hyperbolic Representation of $\mathcal{H}_{m,d}(\xi)$, Monotonicity of $H(\eta)$, and Energy ODE

This module proves the sign trichotomy of the auxiliary determinant $\mathcal{H}_{m,d}(\xi)$ via
a hyperbolic Cayley change of variables and Korkine-Chebyshev integral inequality, the parametric
derivatives and monotonicity trichotomy of the full-support transition function $H(\eta)$,
strict monotonicity of the center-of-mass norm $s(\eta)$, the energy-comparison ODE identity
for $(g_1 g_2)'(\eta)$, and the strict ordering between $\kappa_1$ and $\kappa_2$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2509_23227.sign_of_functionalH_of_ne_one`,
  `Papers.arxiv_2509_23227.sign_of_functionalH`
* `Papers.arxiv_2509_23227.fsKernel1_eq_ibp`,
  `Papers.arxiv_2509_23227.hasDerivAt_fsKernel0`,
  `Papers.arxiv_2509_23227.hasDerivAt_fsKernel1`,
  `Papers.arxiv_2509_23227.hasDerivAt_transitionH`,
  `Papers.arxiv_2509_23227.hasDerivAt_transitionH_functionalH`,
  `Papers.arxiv_2509_23227.deriv_transitionH_neg`,
  `Papers.arxiv_2509_23227.deriv_transitionH_pos`,
  `Papers.arxiv_2509_23227.strictAntiOn_transitionH`,
  `Papers.arxiv_2509_23227.transitionH_eq_inv_kappa1_of_two`,
  `Papers.arxiv_2509_23227.kappa2_eq_kappa1_of_two`,
  `Papers.arxiv_2509_23227.strictMonoOn_transitionH`
* `Papers.arxiv_2509_23227.hasDerivAt_fsCenterRatio`,
  `Papers.arxiv_2509_23227.strictMonoOn_fsCenterRatio`,
  `Papers.arxiv_2509_23227.fsCenterRatio_mem_Ioo`
* `Papers.arxiv_2509_23227.continuousOn_fsG1_mul_fsG2`,
  `Papers.arxiv_2509_23227.hasDerivAt_fsG1`,
  `Papers.arxiv_2509_23227.hasDerivAt_fsG2`,
  `Papers.arxiv_2509_23227.hasDerivAt_fsG1_mul_fsG2`,
  `Papers.arxiv_2509_23227.deriv_fsG1_mul_fsG2_mul_deriv_transitionH_neg`,
  `Papers.arxiv_2509_23227.strictMonoOn_fsG1_mul_fsG2`,
  `Papers.arxiv_2509_23227.strictAntiOn_fsG1_mul_fsG2`
* `Papers.arxiv_2509_23227.kappa1_lt_kappa2`,
  `Papers.arxiv_2509_23227.kappa2_lt_kappa1`

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23227

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology Interval

/-! ### Hyperbolic representation, Korkine-Chebyshev inequality, and sign of `functionalH` -/

private lemma chebyshev_integral_neg_of_strictAntiOn {a b : ℝ} (hab : a < b) {f g w : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hw_cont : ContinuousOn w (Ioo a b)) (hw_int : IntegrableOn w (Ioo a b))
    (hw_pos : ∀ t ∈ Ioo a b, 0 < w t)
    (hf_anti : StrictAntiOn f (Ioo a b)) (hg_anti : StrictAntiOn g (Ioo a b)) :
    (∫ t in Ioo a b, f t * w t) * (∫ t in Ioo a b, g t * w t) -
      (∫ t in Ioo a b, f t * g t * w t) * (∫ t in Ioo a b, w t) < 0 := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hwIcc : IntegrableOn w (Icc a b) := (integrableOn_Icc_iff_integrableOn_Ioo).mpr hw_int
  have hint_mul : ∀ h : ℝ → ℝ, ContinuousOn h (Icc a b) → Integrable (fun t ↦ h t * w t) μ :=
    fun h hh ↦
      (integrableOn_Icc_iff_integrableOn_Ioo).mp (hwIcc.continuousOn_mul hh isCompact_Icc)
  have hfw := hint_mul f hf
  have hgw := hint_mul g hg
  have hfgw := hint_mul (fun t ↦ f t * g t) (hf.mul hg)
  let K : ℝ × ℝ → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2) * w p.1 * w p.2
  let K₁ : ℝ × ℝ → ℝ := fun p ↦ f p.1 * g p.1 * w p.1 * w p.2 - f p.1 * w p.1 * (g p.2 * w p.2)
  let K₂ : ℝ × ℝ → ℝ := fun p ↦ w p.1 * (f p.2 * g p.2 * w p.2) - g p.1 * w p.1 * (f p.2 * w p.2)
  have hK_eq : K = fun p ↦ K₁ p + K₂ p := by ext p; dsimp [K, K₁, K₂]; ring
  have hK₁_int : Integrable K₁ (μ.prod μ) := (hfgw.mul_prod hw_int).sub (hfw.mul_prod hgw)
  have hK₂_int : Integrable K₂ (μ.prod μ) := (hw_int.mul_prod hfgw).sub (hgw.mul_prod hfw)
  have hK_val : ∫ p, K p ∂μ.prod μ =
      2 * ((∫ t, f t * g t * w t ∂μ) * (∫ t, w t ∂μ) -
        (∫ t, f t * w t ∂μ) * (∫ t, g t * w t ∂μ)) := by
    rw [hK_eq, integral_add hK₁_int hK₂_int]
    have h1 : ∫ p, K₁ p ∂μ.prod μ = (∫ t, f t * g t * w t ∂μ) * (∫ t, w t ∂μ) -
        (∫ t, f t * w t ∂μ) * (∫ t, g t * w t ∂μ) := by
      dsimp [K₁]; rw [integral_sub (hfgw.mul_prod hw_int) (hfw.mul_prod hgw),
        integral_prod_mul (fun t ↦ f t * g t * w t) w,
        integral_prod_mul (fun t ↦ f t * w t) (fun t ↦ g t * w t)]
    have h2 : ∫ p, K₂ p ∂μ.prod μ = (∫ t, w t ∂μ) * (∫ t, f t * g t * w t ∂μ) -
        (∫ t, g t * w t ∂μ) * (∫ t, f t * w t ∂μ) := by
      dsimp [K₂]; rw [integral_sub (hw_int.mul_prod hfgw) (hgw.mul_prod hfw),
        integral_prod_mul w (fun t ↦ f t * g t * w t),
        integral_prod_mul (fun t ↦ g t * w t) (fun t ↦ f t * w t)]
    rw [h1, h2]; ring
  have hprod : μ.prod μ = (volume : Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo a b) := by
    simp only [μ, Measure.prod_restrict, Measure.volume_eq_prod]
  have hK_intOn : IntegrableOn K (Ioo a b ×ˢ Ioo a b) := by
    have hsum : Integrable (fun p ↦ K₁ p + K₂ p) (μ.prod μ) := hK₁_int.add hK₂_int
    rw [IntegrableOn, ← hprod, hK_eq]; exact hsum
  have hK_nonneg : ∀ p ∈ Ioo a b ×ˢ Ioo a b, 0 ≤ K p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩; dsimp [K]
    have hwxy := mul_pos (hw_pos x hx) (hw_pos y hy)
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · nlinarith [mul_pos (sub_pos.mpr (hf_anti hx hy hxy)) (sub_pos.mpr (hg_anti hx hy hxy))]
    · simp
    · nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr (hf_anti hy hx hyx))
        (sub_neg.mpr (hg_anti hy hx hyx))]
  have hK_cont : ContinuousOn K (Ioo a b ×ˢ Ioo a b) := by
    have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (Ioo a b ×ˢ Ioo a b) :=
      (hf.mono Ioo_subset_Icc_self).comp continuous_fst.continuousOn fun _ h ↦ h.1
    have hf2 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2) (Ioo a b ×ˢ Ioo a b) :=
      (hf.mono Ioo_subset_Icc_self).comp continuous_snd.continuousOn fun _ h ↦ h.2
    have hg1 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1) (Ioo a b ×ˢ Ioo a b) :=
      (hg.mono Ioo_subset_Icc_self).comp continuous_fst.continuousOn fun _ h ↦ h.1
    have hg2 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Ioo a b ×ˢ Ioo a b) :=
      (hg.mono Ioo_subset_Icc_self).comp continuous_snd.continuousOn fun _ h ↦ h.2
    have hw1 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1) (Ioo a b ×ˢ Ioo a b) :=
      hw_cont.comp continuous_fst.continuousOn fun _ h ↦ h.1
    have hw2 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2) (Ioo a b ×ˢ Ioo a b) :=
      hw_cont.comp continuous_snd.continuousOn fun _ h ↦ h.2
    exact (((hf1.sub hf2).mul (hg1.sub hg2)).mul hw1).mul hw2
  have hpos_int : 0 < ∫ p, K p ∂μ.prod μ := by
    rw [hprod, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono hK_nonneg) hK_intOn]
    let p₀ : ℝ × ℝ := ((2 * a + b) / 3, (a + 2 * b) / 3)
    have hp₀ : p₀ ∈ Ioo a b ×ˢ Ioo a b :=
      ⟨⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩,
        ⟨by dsimp [p₀]; linarith, by dsimp [p₀]; linarith⟩⟩
    have hKp₀ : 0 < K p₀ := mul_pos (mul_pos (mul_pos
      (sub_pos.mpr (hf_anti hp₀.1 hp₀.2 (by dsimp [p₀]; linarith)))
      (sub_pos.mpr (hg_anti hp₀.1 hp₀.2 (by dsimp [p₀]; linarith))))
      (hw_pos p₀.1 hp₀.1)) (hw_pos p₀.2 hp₀.2)
    exact ((hK_cont.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo) isOpen_Ioi).measure_pos
      volume ⟨p₀, hp₀, hKp₀⟩).trans_le (measure_mono fun p ⟨h1, h2⟩ ↦ ⟨(mem_Ioi.mp h2).ne', h1⟩)
  linarith

private lemma cosh_sub_cosh_pos {β s : ℝ} (hs : s ∈ Ioo (-β) β) :
    0 < Real.cosh β - Real.cosh s := by
  have hid : 2 * Real.exp s * (Real.cosh β - Real.cosh s) =
      (Real.exp β - Real.exp s) * (Real.exp s - Real.exp (-β)) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp β * Real.exp (-β) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp s * Real.exp (-s) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination h1 - h2
  have hpos := mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr hs.2))
    (sub_pos.mpr (Real.exp_lt_exp.mpr hs.1))
  nlinarith [Real.exp_pos s]

private lemma hyperbolic_cayley_integral {β : ℝ} (hβ : 0 < β) (α : ℝ) (k : ℕ) :
    IntegrableOn
        (fun t ↦ Real.cosh ((α + ((k : ℝ) + 1) / 2) * t) *
          (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2)) (Ioo 0 β) ∧
      ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cosh β + Real.sinh β * Real.cos θ) ^ α * Real.sin θ ^ k =
        (2 : ℝ) ^ (((k : ℝ) + 1) / 2) * (Real.sinh β) ^ (-(k : ℝ)) *
          ∫ t in Ioo 0 β, Real.cosh ((α + ((k : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2) := by
  have hsinh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hcs_sub : Real.cosh β - Real.sinh β = Real.exp (-β) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; ring
  have hcs_add : Real.cosh β + Real.sinh β = Real.exp β := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have hmin : ∀ θ, 0 < Real.cosh β + Real.sinh β * Real.cos θ := fun θ ↦
    (Real.exp_pos (-β)).trans_le (by nlinarith [Real.neg_one_le_cos θ])
  let u : ℝ → ℝ := fun s ↦ (Real.exp s - Real.cosh β) / Real.sinh β
  let φ : ℝ → ℝ := fun s ↦ Real.arccos (u s)
  let φ' : ℝ → ℝ := fun s ↦
    -(Real.exp (s / 2) / (Real.sqrt 2 * Real.sqrt (Real.cosh β - Real.cosh s)))
  have hu_mem : ∀ s ∈ Ioo (-β) β, u s ∈ Ioo (-1 : ℝ) 1 := fun s hs ↦
    ⟨(lt_div_iff₀ hsinh).mpr (by linarith [Real.exp_lt_exp.mpr hs.1]),
      (div_lt_iff₀ hsinh).mpr (by linarith [Real.exp_lt_exp.mpr hs.2])⟩
  have hsqrt_u : ∀ s ∈ Ioo (-β) β, Real.sqrt (1 - u s ^ 2) =
      Real.sqrt 2 * Real.exp (s / 2) * Real.sqrt (Real.cosh β - Real.cosh s) / Real.sinh β := by
    intro s hs
    have hd := cosh_sub_cosh_pos hs
    have h1_sub : 1 - u s ^ 2 =
        2 * Real.exp s * (Real.cosh β - Real.cosh s) / Real.sinh β ^ 2 := by
      dsimp [u]; rw [Real.cosh_eq s]; field_simp [hsinh.ne']
      have hes : Real.exp s * Real.exp (-s) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination -(Real.cosh_sq_sub_sinh_sq β) + hes
    have hexp_sq : Real.exp s = Real.exp (s / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [h1_sub, Real.sqrt_div (mul_nonneg (by positivity) hd.le), Real.sqrt_sq hsinh.le,
      Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le, hexp_sq,
      Real.sqrt_sq (Real.exp_pos _).le]
  have hderiv : ∀ s ∈ Ioo (-β) β, HasDerivWithinAt φ (φ' s) (Ioo (-β) β) s := fun s hs ↦ by
    have hum := hu_mem s hs
    have hu_d : HasDerivAt u (Real.exp s / Real.sinh β) s := by
      simpa [u, sub_zero] using ((Real.hasDerivAt_exp s).sub_const (Real.cosh β)).div_const _
    refine ((Real.hasDerivAt_arccos hum.1.ne' hum.2.ne).comp s hu_d).congr_deriv ?_
      |>.hasDerivWithinAt
    have hd := Real.sqrt_pos.mpr (cosh_sub_cosh_pos hs)
    have hs2 : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsqrt_u s hs]; dsimp [φ']; rw [hs2]
    field_simp [hsinh.ne', hd.ne', (Real.sqrt_pos.mpr two_pos).ne']
  have hinj : InjOn φ (Ioo (-β) β) := fun x hx y hy hxy ↦ by
    have hcos : u x = u y := by
      rw [← Real.cos_arccos (hu_mem x hx).1.le (hu_mem x hx).2.le,
        ← Real.cos_arccos (hu_mem y hy).1.le (hu_mem y hy).2.le]
      exact congrArg Real.cos hxy
    dsimp [u] at hcos; field_simp [hsinh.ne'] at hcos
    exact Real.exp_injective (by linarith)
  have himg : φ '' Ioo (-β) β = Ioo 0 Real.pi := by
    refine Subset.antisymm (fun _ ⟨s, hs, h⟩ ↦ h ▸ ⟨Real.arccos_pos.mpr (hu_mem s hs).2,
      Real.arccos_lt_pi.mpr (hu_mem s hs).1⟩) fun θ hθ ↦ ?_
    have hsin_θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hc1 : -1 < Real.cos θ := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_θ]
    have hc2 : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_θ]
    let w := Real.cosh β + Real.sinh β * Real.cos θ
    have hw1 : Real.exp (-β) < w := by dsimp [w]; nlinarith
    have hw2 : w < Real.exp β := by dsimp [w]; nlinarith
    have hw_pos := (Real.exp_pos (-β)).trans hw1
    refine ⟨Real.log w, ⟨Real.log_exp (-β) ▸ Real.log_lt_log (Real.exp_pos _) hw1,
      Real.log_exp β ▸ Real.log_lt_log hw_pos hw2⟩, ?_⟩
    dsimp [φ, u]
    rw [Real.exp_log hw_pos, show w - Real.cosh β = Real.sinh β * Real.cos θ by dsimp [w]; ring,
      mul_div_cancel_left₀ _ hsinh.ne', Real.arccos_cos hθ.1.le hθ.2.le]
  have hpointwise : ∀ γ : ℝ, ∀ s ∈ Ioo (-β) β,
      |φ' s| • ((Real.cosh β + Real.sinh β * Real.cos (φ s)) ^ γ * Real.sin (φ s) ^ k) =
        (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (Real.sinh β) ^ (-(k : ℝ)) *
          (Real.exp ((γ + ((k : ℝ) + 1) / 2) * s) *
            (Real.cosh β - Real.cosh s) ^ (((k : ℝ) - 1) / 2)) := by
    intro γ s hs
    have hum := hu_mem s hs
    have hd := cosh_sub_cosh_pos hs
    have hcos_φ : Real.cosh β + Real.sinh β * Real.cos (φ s) = Real.exp s := by
      dsimp [φ, u]; rw [Real.cos_arccos hum.1.le hum.2.le, mul_div_cancel₀ _ hsinh.ne']; ring
    have hsin_φ : Real.sin (φ s) =
        Real.sqrt 2 * Real.exp (s / 2) * Real.sqrt (Real.cosh β - Real.cosh s) / Real.sinh β := by
      dsimp [φ]; rw [Real.sin_arccos, hsqrt_u s hs]
    have habs_φ' : |φ' s| = Real.exp (s / 2) /
        ((2 : ℝ) ^ (1 / 2 : ℝ) * (Real.cosh β - Real.cosh s) ^ (1 / 2 : ℝ)) := by
      dsimp [φ']; rw [abs_neg, abs_of_pos (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [smul_eq_mul, habs_φ', hcos_φ, hsin_φ, ← Real.exp_mul s γ, div_pow, mul_pow, mul_pow,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) k,
      ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((Real.cosh β - Real.cosh s) ^ _) k,
      ← Real.rpow_mul hd.le, ← Real.exp_nat_mul, ← Real.rpow_natCast (Real.sinh β) k,
      div_eq_mul_inv _ ((Real.sinh β) ^ (k : ℝ)), ← Real.rpow_neg hsinh.le]
    have h2 : (2 : ℝ) ^ (1 / 2 * (k : ℝ)) / (2 : ℝ) ^ (1 / 2 : ℝ) =
        (2 : ℝ) ^ (((k : ℝ) - 1) / 2) := by rw [← Real.rpow_sub two_pos]; congr 1; ring
    have hy : (Real.cosh β - Real.cosh s) ^ (1 / 2 * (k : ℝ)) /
          (Real.cosh β - Real.cosh s) ^ (1 / 2 : ℝ) =
        (Real.cosh β - Real.cosh s) ^ (((k : ℝ) - 1) / 2) := by
      rw [← Real.rpow_sub hd]; congr 1; ring
    have he : Real.exp (s / 2) * Real.exp (s * γ) * Real.exp ((k : ℝ) * (s / 2)) =
        Real.exp ((γ + ((k : ℝ) + 1) / 2) * s) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ = ((2 : ℝ) ^ (1 / 2 * (k : ℝ)) / (2 : ℝ) ^ (1 / 2 : ℝ)) *
          (Real.sinh β) ^ (-(k : ℝ)) * ((Real.exp (s / 2) * Real.exp (s * γ) *
            Real.exp ((k : ℝ) * (s / 2))) * ((Real.cosh β - Real.cosh s) ^ (1 / 2 * (k : ℝ)) /
              (Real.cosh β - Real.cosh s) ^ (1 / 2 : ℝ))) := by ring
      _ = _ := by rw [h2, hy, he]
  have hexp_int : ∀ γ : ℝ, IntegrableOn
      (fun s ↦ Real.exp (γ * s) * (Real.cosh β - Real.cosh s) ^ (((k : ℝ) - 1) / 2))
      (Ioo (-β) β) := fun γ ↦ by
    let γ₀ := γ - ((k : ℝ) + 1) / 2
    have hG₀_cont : Continuous fun θ ↦
        (Real.cosh β + Real.sinh β * Real.cos θ) ^ γ₀ * Real.sin θ ^ k :=
      (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hmin θ).ne').mul (by fun_prop)
    have hp := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj
      _).mp (himg ▸ (integrableOn_Icc_iff_integrableOn_Ioo).mp
        hG₀_cont.continuousOn.integrableOn_Icc)
    let C := (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (Real.sinh β) ^ (-(k : ℝ))
    have hC : C ≠ 0 := by positivity
    refine IntegrableOn.congr_fun ((hp.congr_fun (fun s hs ↦ hpointwise γ₀ s hs)
      measurableSet_Ioo).const_mul C⁻¹) (fun s _ ↦ ?_) measurableSet_Ioo
    rw [show γ₀ + ((k : ℝ) + 1) / 2 = γ by ring,
      show (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (Real.sinh β) ^ (-(k : ℝ)) = C from rfl,
      ← mul_assoc, inv_mul_cancel₀ hC, one_mul]
  let γ := α + ((k : ℝ) + 1) / 2
  have hcosh_int : IntegrableOn
      (fun t ↦ Real.cosh (γ * t) * (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2))
      (Ioo 0 β) :=
    IntegrableOn.congr_fun (((hexp_int γ).mono_set (Ioo_subset_Ioo (neg_nonpos.mpr hβ.le) le_rfl)
      |>.add ((hexp_int (-γ)).mono_set (Ioo_subset_Ioo (neg_nonpos.mpr hβ.le) le_rfl))).const_mul
      (1 / 2 : ℝ))
      (fun t _ ↦ by simp only [Pi.add_apply]; rw [Real.cosh_eq (γ * t), neg_mul]; ring)
      measurableSet_Ioo
  refine ⟨hcosh_int, ?_⟩
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun θ ↦ (Real.cosh β + Real.sinh β * Real.cos θ) ^ α * Real.sin θ ^ k)
  rw [himg, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
    at hcov
  rw [hcov, setIntegral_congr_fun measurableSet_Ioo (hpointwise α), integral_const_mul]
  have hsplit : ∫ s in Ioo (-β) β,
        Real.exp (γ * s) * (Real.cosh β - Real.cosh s) ^ (((k : ℝ) - 1) / 2) =
      2 * ∫ t in Ioo 0 β,
        Real.cosh (γ * t) * (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : -β ≤ β)]
    have hIall := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr (hexp_int γ)
    have h0mem : (0 : ℝ) ∈ [[-β, β]] := mem_uIcc.mpr (Or.inl ⟨by linarith, hβ.le⟩)
    have hI2 := hIall.mono_set (uIcc_subset_uIcc h0mem right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hIall.mono_set (uIcc_subset_uIcc left_mem_uIcc h0mem)) hI2]
    have hneg_sym : (∫ s in (-β)..0,
          Real.exp (γ * s) * (Real.cosh β - Real.cosh s) ^ (((k : ℝ) - 1) / 2)) =
        ∫ t in (0 : ℝ)..β,
          Real.exp (-(γ * t)) * (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2) := by
      simpa only [neg_zero, mul_neg, Real.cosh_neg] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := β)
          (fun s ↦ Real.exp (γ * s) * (Real.cosh β - Real.cosh s) ^ (((k : ℝ) - 1) / 2))).symm
    have hI2_neg : IntervalIntegrable
        (fun t ↦ Real.exp (-(γ * t)) * (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2))
        volume 0 β := by
      simpa only [neg_mul] using ((intervalIntegrable_iff_integrableOn_Ioo_of_le
        (by linarith : -β ≤ β)).mpr (hexp_int (-γ))).mono_set
        (uIcc_subset_uIcc h0mem right_mem_uIcc)
    rw [hneg_sym, add_comm, ← intervalIntegral.integral_add hI2 hI2_neg,
      intervalIntegral.integral_of_le hβ.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by rw [Real.cosh_eq (γ * t)]; ring
  have h2pow : (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * 2 = (2 : ℝ) ^ (((k : ℝ) + 1) / 2) := by
    calc (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * 2
        = (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add two_pos]; congr 1; ring
  rw [hsplit]
  calc (2 : ℝ) ^ (((k : ℝ) - 1) / 2) * (Real.sinh β) ^ (-(k : ℝ)) *
        (2 * ∫ t in Ioo 0 β,
          Real.cosh (γ * t) * (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2))
      = ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) * 2) * (Real.sinh β) ^ (-(k : ℝ)) *
          ∫ t in Ioo 0 β, Real.cosh (γ * t) * (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2) :=
        by ring
    _ = _ := by rw [h2pow]

private lemma strictAntiOn_cosh_div_cosh {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictAntiOn (fun t ↦ Real.cosh (a * t) / Real.cosh (b * t)) (Ioi 0) := by
  have htanh_mono : StrictMono (fun u : ℝ ↦ Real.sinh u / Real.cosh u) := by
    refine strictMono_of_deriv_pos fun u ↦ ?_
    have hd : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x)
        ((Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u) / Real.cosh u ^ 2) u :=
      (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
    have hnum : Real.cosh u * Real.cosh u - Real.sinh u * Real.sinh u = 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq u]
    rw [hd.deriv, hnum]; positivity
  have hcont : ContinuousOn (fun t ↦ Real.cosh (a * t) / Real.cosh (b * t)) (Ioi 0) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun _ _ ↦ (Real.cosh_pos _).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht
  have hd_a : HasDerivAt (fun x ↦ Real.cosh (a * x)) (Real.sinh (a * t) * a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).cosh
  have hd_b : HasDerivAt (fun x ↦ Real.cosh (b * x)) (Real.sinh (b * t) * b) t := by
    simpa using ((hasDerivAt_id t).const_mul b).cosh
  have hd : HasDerivAt (fun x ↦ Real.cosh (a * x) / Real.cosh (b * x)) _ t :=
    hd_a.div hd_b (Real.cosh_pos _).ne'
  rw [hd.deriv]
  have h1 : 0 ≤ Real.sinh (a * t) / Real.cosh (a * t) :=
    div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  have h2 := htanh_mono (mul_lt_mul_of_pos_right hab ht)
  have h4 := (mul_le_mul_of_nonneg_left h2.le ha).trans_lt
    (mul_lt_mul_of_pos_right hab (h1.trans_lt h2))
  have hc1 := Real.cosh_pos (a * t)
  have hc2 := Real.cosh_pos (b * t)
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff₀ hc1 hc2] at h4
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hc2)

/-- For $m \ne 1$, $d \ge 1$, and $\xi > 1$, the sign of `functionalH m d ξ` is strictly opposite
to the sign of $\frac{1}{m - 1} + \frac{d - 1}{2}$. -/
theorem sign_of_functionalH_of_ne_one {m : ℝ} (hm : m ≠ 1) {d : ℕ} (hd : 1 ≤ d)
    {ξ : ℝ} (hξ : 1 < ξ) :
    (1 / (m - 1) + ((d : ℝ) - 1) / 2 < 0 → 0 < functionalH m d ξ) ∧
      (1 / (m - 1) + ((d : ℝ) - 1) / 2 = 0 → functionalH m d ξ = 0) ∧
      (0 < 1 / (m - 1) + ((d : ℝ) - 1) / 2 → functionalH m d ξ < 0) := by
  let q := (ξ + 1) / (ξ - 1)
  have hq1 : 1 < q := by dsimp [q]; rw [one_lt_div (by linarith)]; linarith
  let β := (1 / 2 : ℝ) * Real.log q
  have hβ : 0 < β := mul_pos (by norm_num) (Real.log_pos hq1)
  have hsinh : 0 < Real.sinh β := Real.sinh_pos_iff.mpr hβ
  have hcoth : Real.cosh β / Real.sinh β = ξ := by
    have he_inv : Real.exp β * Real.exp (-β) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he_sq : Real.exp β ^ 2 = q := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * β = Real.log q by dsimp [β]; ring,
        Real.exp_log (by linarith)]
    rw [Real.cosh_eq, Real.sinh_eq]
    have hnum : (Real.exp β + Real.exp (-β)) / 2 * (2 * Real.exp β) = q + 1 := by
      linear_combination he_sq + he_inv
    have hden : (Real.exp β - Real.exp (-β)) / 2 * (2 * Real.exp β) = q - 1 := by
      linear_combination he_sq - he_inv
    rw [← mul_div_mul_right _ _ (by positivity : 2 * Real.exp β ≠ 0), hnum, hden]
    dsimp [q]; field_simp [(by linarith : ξ - 1 ≠ 0)]; ring
  have hint_scale : ∀ (α : ℝ) (k : ℕ),
      ∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ α * Real.sin θ ^ k =
        (2 : ℝ) ^ (((k : ℝ) + 1) / 2) * (Real.sinh β) ^ (-(α + (k : ℝ))) *
          ∫ t in Ioo 0 β, Real.cosh ((α + ((k : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2) := by
    intro α k
    have hcay := (hyperbolic_cayley_integral hβ α k).2
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, (ξ + Real.cos θ) ^ α * Real.sin θ ^ k =
        (Real.sinh β) ^ (-α) * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cosh β + Real.sinh β * Real.cos θ) ^ α * Real.sin θ ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hw : 0 < ξ + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
      have hfac : Real.cosh β + Real.sinh β * Real.cos θ = Real.sinh β * (ξ + Real.cos θ) := by
        rw [← hcoth]; field_simp [hsinh.ne']
      rw [hfac, Real.mul_rpow hsinh.le hw.le, ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add hsinh, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [hcongr, hcay]
    have hps : (Real.sinh β) ^ (-α) * (Real.sinh β) ^ (-(k : ℝ)) =
        (Real.sinh β) ^ (-(α + (k : ℝ))) := by rw [← Real.rpow_add hsinh]; congr 1; ring
    calc (Real.sinh β) ^ (-α) * ((2 : ℝ) ^ (((k : ℝ) + 1) / 2) * (Real.sinh β) ^ (-(k : ℝ)) *
          ∫ t in Ioo 0 β, Real.cosh ((α + ((k : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2))
        = (2 : ℝ) ^ (((k : ℝ) + 1) / 2) * ((Real.sinh β) ^ (-α) * (Real.sinh β) ^ (-(k : ℝ))) *
            ∫ t in Ioo 0 β, Real.cosh ((α + ((k : ℝ) + 1) / 2) * t) *
              (Real.cosh β - Real.cosh t) ^ (((k : ℝ) - 1) / 2) := by ring
      _ = _ := by rw [hps]
  let A := (2 + ((d : ℝ) - 1) * (m - 1)) / (2 * (m - 1))
  have hA_eq : 1 / (m - 1) + ((d : ℝ) - 1) / 2 = A := by
    dsimp [A]; field_simp [sub_ne_zero.mpr hm]
  let f : ℝ → ℝ := fun t ↦ Real.cosh β - Real.cosh t
  let g : ℝ → ℝ := fun t ↦ Real.cosh (|A - 1 / 2| * t) / Real.cosh (|A + 1 / 2| * t)
  let w : ℝ → ℝ := fun t ↦
    Real.cosh (|A + 1 / 2| * t) * (Real.cosh β - Real.cosh t) ^ ((d : ℝ) / 2 - 1)
  have hw_int : IntegrableOn w (Ioo 0 β) :=
    ((hyperbolic_cayley_integral hβ (|A + 1 / 2| - (d : ℝ) / 2) (d - 1)).1).congr_fun
      (fun t _ ↦ by dsimp [w]; rw [Nat.cast_sub hd, Nat.cast_one]; congr 2 <;> ring)
      measurableSet_Ioo
  have hcosh_abs : ∀ c t : ℝ, Real.cosh (|c| * t) = Real.cosh (c * t) := fun c t ↦ by
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_nonpos hc, neg_mul, Real.cosh_neg]
  have hrp_d : ∀ t ∈ Ioo 0 β, (Real.cosh β - Real.cosh t) ^ (((d : ℝ) + 1 - 1) / 2) =
      (Real.cosh β - Real.cosh t) * (Real.cosh β - Real.cosh t) ^ ((d : ℝ) / 2 - 1) := by
    intro t ht
    have hd_pos := cosh_sub_cosh_pos ⟨by linarith [ht.1], ht.2⟩
    calc (Real.cosh β - Real.cosh t) ^ (((d : ℝ) + 1 - 1) / 2)
        = (Real.cosh β - Real.cosh t) ^ (1 + ((d : ℝ) / 2 - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hd_pos, Real.rpow_one]
  have hH_rep : functionalH m d ξ =
      (2 : ℝ) ^ ((d : ℝ) + 1) * (Real.sinh β) ^ (-(2 / (m - 1) + 2 * (d : ℝ) - 2)) *
        ((∫ t in Ioo 0 β, f t * w t) * (∫ t in Ioo 0 β, g t * w t) -
          (∫ t in Ioo 0 β, f t * g t * w t) * (∫ t in Ioo 0 β, w t)) := by
    rw [functionalH_def, hint_scale (1 / (m - 1) - 1) (d - 1),
      hint_scale (1 / (m - 1) - 1) (d + 1), hint_scale (1 / (m - 1) - 2) (d + 1),
      hint_scale (1 / (m - 1)) (d - 1)]
    have hI1 : ∫ t in Ioo 0 β,
          Real.cosh ((1 / (m - 1) - 1 + (((d - 1 : ℕ) : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ ((((d - 1 : ℕ) : ℝ) - 1) / 2) =
        ∫ t in Ioo 0 β, g t * w t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        dsimp only [g, w]; rw [Nat.cast_sub hd, Nat.cast_one, hcosh_abs, hcosh_abs]
        rw [show (1 / (m - 1) - 1 + ((d : ℝ) - 1 + 1) / 2) * t = (A - 1 / 2) * t by
          rw [← hA_eq]; ring, show ((d : ℝ) - 1 - 1) / 2 = (d : ℝ) / 2 - 1 by ring]
        field_simp [(Real.cosh_pos ((A + 1 / 2) * t)).ne']
    have hI2 : ∫ t in Ioo 0 β,
          Real.cosh ((1 / (m - 1) - 1 + (((d + 1 : ℕ) : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ ((((d + 1 : ℕ) : ℝ) - 1) / 2) =
        ∫ t in Ioo 0 β, f t * w t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [f, w]; rw [Nat.cast_add, Nat.cast_one, hcosh_abs, hrp_d t ht,
          show (1 / (m - 1) - 1 + ((d : ℝ) + 1 + 1) / 2) * t = (A + 1 / 2) * t by
            rw [← hA_eq]; ring]; ring
    have hI3 : ∫ t in Ioo 0 β,
          Real.cosh ((1 / (m - 1) - 2 + (((d + 1 : ℕ) : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ ((((d + 1 : ℕ) : ℝ) - 1) / 2) =
        ∫ t in Ioo 0 β, f t * g t * w t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
        dsimp only [f, g, w]; rw [Nat.cast_add, Nat.cast_one, hcosh_abs, hcosh_abs, hrp_d t ht,
          show (1 / (m - 1) - 2 + ((d : ℝ) + 1 + 1) / 2) * t = (A - 1 / 2) * t by
            rw [← hA_eq]; ring]
        field_simp [(Real.cosh_pos ((A + 1 / 2) * t)).ne']
    have hI4 : ∫ t in Ioo 0 β,
          Real.cosh ((1 / (m - 1) + (((d - 1 : ℕ) : ℝ) + 1) / 2) * t) *
            (Real.cosh β - Real.cosh t) ^ ((((d - 1 : ℕ) : ℝ) - 1) / 2) =
        ∫ t in Ioo 0 β, w t :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        dsimp only [w]; rw [Nat.cast_sub hd, Nat.cast_one, hcosh_abs]
        congr 2 <;> [(congr 1; rw [← hA_eq]; ring); ring]
    rw [hI1, hI2, hI3, hI4, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]
    have h2_12 : (2 : ℝ) ^ (((d : ℝ) - 1 + 1) / 2) * (2 : ℝ) ^ (((d : ℝ) + 1 + 1) / 2) =
        (2 : ℝ) ^ ((d : ℝ) + 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    have hs_12 : (Real.sinh β) ^ (-(1 / (m - 1) - 1 + ((d : ℝ) - 1))) *
          (Real.sinh β) ^ (-(1 / (m - 1) - 1 + ((d : ℝ) + 1))) =
        (Real.sinh β) ^ (-(2 / (m - 1) + 2 * (d : ℝ) - 2)) := by
      rw [← Real.rpow_add hsinh]; congr 1; ring
    have hs_34 : (Real.sinh β) ^ (-(1 / (m - 1) - 2 + ((d : ℝ) + 1))) *
          (Real.sinh β) ^ (-(1 / (m - 1) + ((d : ℝ) - 1))) =
        (Real.sinh β) ^ (-(2 / (m - 1) + 2 * (d : ℝ) - 2)) := by
      rw [← Real.rpow_add hsinh]; congr 1; ring
    set P₁ := ∫ t in Ioo 0 β, g t * w t
    set P₂ := ∫ t in Ioo 0 β, f t * w t
    set P₃ := ∫ t in Ioo 0 β, f t * g t * w t
    set P₄ := ∫ t in Ioo 0 β, w t
    calc (2 : ℝ) ^ (((d : ℝ) - 1 + 1) / 2) *
          (Real.sinh β) ^ (-(1 / (m - 1) - 1 + ((d : ℝ) - 1))) * P₁ *
          ((2 : ℝ) ^ (((d : ℝ) + 1 + 1) / 2) *
            (Real.sinh β) ^ (-(1 / (m - 1) - 1 + ((d : ℝ) + 1))) * P₂) -
          ((2 : ℝ) ^ (((d : ℝ) + 1 + 1) / 2) *
            (Real.sinh β) ^ (-(1 / (m - 1) - 2 + ((d : ℝ) + 1))) * P₃) *
          ((2 : ℝ) ^ (((d : ℝ) - 1 + 1) / 2) *
            (Real.sinh β) ^ (-(1 / (m - 1) + ((d : ℝ) - 1))) * P₄)
        = ((2 : ℝ) ^ (((d : ℝ) - 1 + 1) / 2) * (2 : ℝ) ^ (((d : ℝ) + 1 + 1) / 2)) *
            ((Real.sinh β) ^ (-(1 / (m - 1) - 1 + ((d : ℝ) - 1))) *
              (Real.sinh β) ^ (-(1 / (m - 1) - 1 + ((d : ℝ) + 1)))) * (P₂ * P₁) -
          ((2 : ℝ) ^ (((d : ℝ) - 1 + 1) / 2) * (2 : ℝ) ^ (((d : ℝ) + 1 + 1) / 2)) *
            ((Real.sinh β) ^ (-(1 / (m - 1) - 2 + ((d : ℝ) + 1))) *
              (Real.sinh β) ^ (-(1 / (m - 1) + ((d : ℝ) - 1)))) * (P₃ * P₄) := by ring
      _ = _ := by rw [h2_12, hs_12, hs_34]; ring
  have hf_cont : ContinuousOn f (Icc 0 β) := Continuous.continuousOn (by fun_prop)
  have hg_cont : ContinuousOn g (Icc 0 β) :=
    (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
      fun _ _ ↦ (Real.cosh_pos _).ne'
  have hw_cont : ContinuousOn w (Ioo 0 β) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop)) fun _ ht ↦
        Or.inl (cosh_sub_cosh_pos ⟨by linarith [ht.1], ht.2⟩).ne')
  have hw_pos : ∀ t ∈ Ioo 0 β, 0 < w t := fun _ ht ↦ mul_pos (Real.cosh_pos _)
    (Real.rpow_pos_of_pos (cosh_sub_cosh_pos ⟨by linarith [ht.1], ht.2⟩) _)
  have hf_anti : StrictAntiOn f (Ioo 0 β) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 β) (hf_cont.mono Ioo_subset_Icc_self)
      fun t ht ↦ ?_
    rw [interior_Ioo] at ht
    have hd_f : HasDerivAt f (-Real.sinh t) t := by
      simpa [f] using (Real.hasDerivAt_cosh t).const_sub (Real.cosh β)
    rw [hd_f.deriv]; exact neg_neg_of_pos (Real.sinh_pos_iff.mpr ht.1)
  have hpref : 0 < (2 : ℝ) ^ ((d : ℝ) + 1) *
      (Real.sinh β) ^ (-(2 / (m - 1) + 2 * (d : ℝ) - 2)) := by positivity
  rw [hH_rep, hA_eq]
  refine ⟨fun hA ↦ ?_, fun hA ↦ ?_, fun hA ↦ ?_⟩
  · have habs : |A + 1 / 2| < |A - 1 / 2| := by
      have hsq : |A + 1 / 2| ^ 2 < |A - 1 / 2| ^ 2 := by rw [sq_abs, sq_abs]; linarith
      nlinarith [abs_nonneg (A + 1 / 2), abs_nonneg (A - 1 / 2)]
    have hg_neg_anti : StrictAntiOn (fun t ↦ -g t) (Ioo 0 β) := fun x hx y hy hxy ↦ by
      dsimp only [g]
      have hlt := inv_strictAnti₀ (by positivity)
        (strictAntiOn_cosh_div_cosh (abs_nonneg _) habs hx.1 hy.1 hxy)
      rw [inv_div, inv_div] at hlt; exact neg_lt_neg hlt
    have hcheb := chebyshev_integral_neg_of_strictAntiOn hβ hf_cont hg_cont.neg
      hw_cont hw_int hw_pos hf_anti hg_neg_anti
    simp only [Pi.neg_apply, neg_mul, mul_neg, integral_neg] at hcheb
    exact mul_pos hpref (by linarith)
  · have hg1 : ∀ t, g t = 1 := fun t ↦ by
      dsimp only [g]
      rw [show |A - 1 / 2| = |A + 1 / 2| by rw [hA]; norm_num, div_self (Real.cosh_pos _).ne']
    simp only [hg1, one_mul, mul_one, sub_self, mul_zero]
  · have habs : |A - 1 / 2| < |A + 1 / 2| := by
      have hsq : |A - 1 / 2| ^ 2 < |A + 1 / 2| ^ 2 := by rw [sq_abs, sq_abs]; linarith
      nlinarith [abs_nonneg (A - 1 / 2), abs_nonneg (A + 1 / 2)]
    exact mul_neg_of_pos_of_neg hpref (chebyshev_integral_neg_of_strictAntiOn hβ hf_cont hg_cont
      hw_cont hw_int hw_pos hf_anti ((strictAntiOn_cosh_div_cosh (abs_nonneg _) habs).mono
      fun _ ht ↦ ht.1))

/-- For $m > 1$, $d \ge 1$, and $\xi > 1$, `functionalH m d ξ` is strictly negative. -/
theorem sign_of_functionalH {m : ℝ} (hm : 1 < m) {d : ℕ} (hd : 1 ≤ d) {ξ : ℝ} (hξ : 1 < ξ) :
    functionalH m d ξ < 0 := by
  have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hm' : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  exact (sign_of_functionalH_of_ne_one hm.ne' hd hξ).2.2 (by linarith)

/-! ### Integration by parts, parametric derivatives, and monotonicity trichotomy -/

/-- Integration-by-parts representation of `fsKernel1 d m η` for $d \ge 1$, $m \ne 1$, and
$\eta < -1$. -/
theorem fsKernel1_eq_ibp {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : m ≠ 1) (hη : η < -1) :
    fsKernel1 d m η =
      (1 / ((d : ℝ) * (m - 1))) *
        ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
  let α := 1 / (m - 1)
  have hbase : ∀ θ : ℝ, Real.cos θ - η ≠ 0 := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hu' : Continuous fun θ ↦ -Real.sin θ * α * (Real.cos θ - η) ^ (α - 1) :=
    ((Continuous.neg Real.continuous_sin).mul continuous_const).mul
      (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hbase θ))
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun θ ↦ (Real.cos θ - η) ^ α)
    (u' := fun θ ↦ -Real.sin θ * α * (Real.cos θ - η) ^ (α - 1))
    (v := fun θ ↦ (1 / (d : ℝ)) * Real.sin θ ^ d)
    (v' := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) (a := 0) (b := Real.pi)
    (fun θ _ ↦ ((Real.hasDerivAt_cos θ).sub_const η).rpow_const (p := α) (Or.inl (hbase θ)))
    (fun θ _ ↦ by
      convert ((Real.hasDerivAt_sin θ).pow d).const_mul (1 / (d : ℝ)) using 1
      field_simp [hd0.ne'])
    (hu'.intervalIntegrable 0 Real.pi) (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  simp only [Real.sin_pi, Real.sin_zero, zero_pow (by omega : d ≠ 0), mul_zero, sub_zero] at hibp
  rw [fsKernel1_def]
  calc ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ α * Real.sin θ ^ (d - 1) * Real.cos θ
      = ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ α * (Real.sin θ ^ (d - 1) * Real.cos θ) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
    _ = 0 - ∫ θ in (0 : ℝ)..Real.pi,
          (-Real.sin θ * α * (Real.cos θ - η) ^ (α - 1)) *
            ((1 / (d : ℝ)) * Real.sin θ ^ d) := hibp
    _ = _ := by
        rw [zero_sub, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        dsimp [α]; rw [pow_succ']; field_simp [hd0.ne', hm0]

private lemma hasDerivAt_cos_sub_rpow_integral (α : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    {η : ℝ} (hη : η < -1) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - x) ^ α * w θ)
      (-α * ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (α - 1) * w θ) η := by
  let s : Set ℝ := Icc (η - 1) ((η - 1) / 2)
  have hs_nhds : s ∈ 𝓝 η := Icc_mem_nhds (by linarith) (by linarith)
  have hs_pos : ∀ x ∈ s, ∀ θ : ℝ, 0 < Real.cos θ - x := fun _ hx θ ↦ by
    linarith [hx.2, Real.neg_one_le_cos θ]
  let F : ℝ → ℝ → ℝ := fun x θ ↦ (Real.cos θ - x) ^ α * w θ
  let F' : ℝ → ℝ → ℝ := fun x θ ↦ -α * ((Real.cos θ - x) ^ (α - 1) * w θ)
  have hF_cont : ∀ x ∈ s, Continuous (F x) := fun x hx ↦
    (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hs_pos x hx θ).ne').mul hw
  have hF'_contOn : ContinuousOn F'.uncurry (s ×ˢ Icc 0 Real.pi) :=
    continuousOn_const.mul ((ContinuousOn.rpow_const (by fun_prop) fun ⟨x, θ⟩ ⟨hx, _⟩ ↦
      Or.inl (hs_pos x hx θ).ne').mul (hw.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2))
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_contOn
  have hη_mem : η ∈ s := ⟨by linarith, by linarith⟩
  have hdom := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ ↦ M) hs_nhds
    (Filter.Eventually.mono hs_nhds fun x hx ↦ (hF_cont x hx).aestronglyMeasurable)
    ((hF_cont η hη_mem).intervalIntegrable 0 Real.pi)
    ((ContinuousOn.rpow_const (by fun_prop) (fun θ _ ↦ Or.inl (hs_pos η hη_mem θ).ne')
      |>.mul hw.continuousOn |>.const_mul (-α)).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun θ hθ x hx ↦ by
      rw [uIoc_of_le Real.pi_pos.le] at hθ; exact hM (x, θ) ⟨hx, hθ.1.le, hθ.2⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun θ _ x hx ↦ by
      have hd1 := ((hasDerivAt_id x).const_sub (Real.cos θ)).rpow_const (p := α)
        (Or.inl (hs_pos x hx θ).ne')
      refine (hd1.mul_const (w θ)).congr_deriv ?_
      dsimp [F']; ring)
  convert hdom.2 using 1
  rw [← intervalIntegral.integral_const_mul]

/-- Parametric derivative of `fsKernel0 d m` on $\eta < -1$ for $m \ne 1$. -/
theorem hasDerivAt_fsKernel0 {d : ℕ} {m η : ℝ} (hm : m ≠ 1) (hη : η < -1) :
    HasDerivAt (fsKernel0 d m)
      (-(1 / (m - 1)) *
        ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1))
      η := by
  have hm0 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
  have hdiv : (m - 1)⁻¹ = 1 / (m - 1) := by field_simp [hm0]
  have h := hasDerivAt_cos_sub_rpow_integral (m - 1)⁻¹ (w := fun θ ↦ Real.sin θ ^ (d - 1))
    (by fun_prop) hη
  rw [hdiv] at h
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ fsKernel0_def d m x)

/-- Parametric derivative of `fsKernel1 d m` on $\eta < -1$ for $m \ne 1$. -/
theorem hasDerivAt_fsKernel1 {d : ℕ} {m η : ℝ} (hm : m ≠ 1) (hη : η < -1) :
    HasDerivAt (fsKernel1 d m)
      (-(1 / (m - 1)) *
        ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ)
      η := by
  have hm0 : m - 1 ≠ 0 := sub_ne_zero.mpr hm
  have hdiv : (m - 1)⁻¹ = 1 / (m - 1) := by field_simp [hm0]
  have h := hasDerivAt_cos_sub_rpow_integral (m - 1)⁻¹
    (w := fun θ ↦ Real.sin θ ^ (d - 1) * Real.cos θ) (by fun_prop) hη
  rw [hdiv] at h
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
  · rw [fsKernel1_def]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  · congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Logarithmic-form parametric derivative of `transitionH d m` on $\eta < -1$ for $m > 1$. -/
theorem hasDerivAt_transitionH {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (transitionH d m)
      (-transitionH d m η * (1 / (m - 1)) *
        (((∫ θ in (0 : ℝ)..Real.pi,
              (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ) /
            fsKernel1 d m η) +
          (m - 2) *
            ((∫ θ in (0 : ℝ)..Real.pi,
                (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) /
              fsKernel0 d m η)))
      η := by
  have hk0 : 0 < fsKernel0 d m η := fsKernel0_pos hm hη.le
  have hk1 : 0 < fsKernel1 d m η := fsKernel1_pos hm hη.le
  let C := ((m - 1) / m) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)
  have hd0 := hasDerivAt_fsKernel0 (d := d) hm.ne' hη
  have hd1 := hasDerivAt_fsKernel1 (d := d) hm.ne' hη
  have hd_H : HasDerivAt (transitionH d m) _ η :=
    ((hd1.const_mul C).mul (hd0.rpow_const (p := m - 2) (Or.inl hk0.ne'))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by rw [transitionH_def]; dsimp [C])
  refine hd_H.congr_deriv ?_
  have hrp : (fsKernel0 d m η) ^ (m - 2) = fsKernel0 d m η * (fsKernel0 d m η) ^ (m - 2 - 1) := by
    calc (fsKernel0 d m η) ^ (m - 2)
        = (fsKernel0 d m η) ^ (1 + (m - 2 - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hk0, Real.rpow_one]
  set L₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)
  set L₁ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ
  set I₀ := fsKernel0 d m η
  set I₁ := fsKernel1 d m η
  set I₀p := I₀ ^ (m - 2 - 1)
  rw [transitionH_def]; dsimp [C]; rw [hrp]
  change ((C * (-(1 / (m - 1)) * L₁)) * (I₀ * I₀p) +
      (C * I₁) * (-(1 / (m - 1)) * L₀ * (m - 2) * I₀p)) =
    -(C * I₁ * (I₀ * I₀p)) * (1 / (m - 1)) * (L₁ / I₁ + (m - 2) * (L₀ / I₀))
  field_simp [hk0.ne', hk1.ne', (sub_pos.mpr hm).ne']; ring

/-- Parametric derivative of `transitionH d m` on $\eta < -1$ for $d \ge 1$ and $m > 1$ in terms
of the auxiliary determinant `functionalH m d (-η)`. -/
theorem hasDerivAt_transitionH_functionalH {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) :
    HasDerivAt (transitionH d m)
      (-transitionH d m η * ((m - 2) / (m - 1)) *
        (functionalH m d (-η) /
          ((∫ θ in (0 : ℝ)..Real.pi,
              (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1)) *
            fsKernel0 d m η)))
      η := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  let J₁ : ℝ → ℝ := fun x ↦
    ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - x) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1)
  have hJ₁_pos : 0 < J₁ η := by
    have hibp := fsKernel1_eq_ibp hd hm.ne' hη
    have hk1 := fsKernel1_pos (d := d) hm hη.le
    rw [hibp] at hk1
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hk1
  have hk0 : 0 < fsKernel0 d m η := fsKernel0_pos hm hη.le
  let C := (1 / (m * (d : ℝ))) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)
  have hev : transitionH d m =ᶠ[𝓝 η] fun x ↦ C * J₁ x * (fsKernel0 d m x) ^ (m - 2) := by
    filter_upwards [Iio_mem_nhds hη] with x hx
    rw [transitionH_def, fsKernel1_eq_ibp hd hm.ne' hx]; dsimp [C, J₁]
    field_simp [hd0.ne', hm0.ne', (by linarith : m ≠ 0)]
  have hdJ₁ := hasDerivAt_cos_sub_rpow_integral (1 / (m - 1) - 1)
    (w := fun θ ↦ Real.sin θ ^ (d + 1)) (by fun_prop) hη
  have hdI₀ := hasDerivAt_fsKernel0 (d := d) hm.ne' hη
  refine (((hdJ₁.const_mul C).mul (hdI₀.rpow_const (p := m - 2)
    (Or.inl hk0.ne'))).congr_of_eventuallyEq hev).congr_deriv ?_
  have hrp : (fsKernel0 d m η) ^ (m - 2) = fsKernel0 d m η * (fsKernel0 d m η) ^ (m - 2 - 1) := by
    calc (fsKernel0 d m η) ^ (m - 2)
        = (fsKernel0 d m η) ^ (1 + (m - 2 - 1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hk0, Real.rpow_one]
  have hfunc : functionalH m d (-η) =
      (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) *
          J₁ η -
        (∫ θ in (0 : ℝ)..Real.pi,
            (Real.cos θ - η) ^ (1 / (m - 1) - 1 - 1) * Real.sin θ ^ (d + 1)) *
          fsKernel0 d m η := by
    rw [functionalH_def, fsKernel0_def]; dsimp [J₁]
    simp_rw [show ∀ θ : ℝ, -η + Real.cos θ = Real.cos θ - η from fun _ ↦ by ring,
      show 1 / (m - 1) - 2 = 1 / (m - 1) - 1 - 1 by ring]
  rw [hev.self_of_nhds, hfunc]
  simp_rw [hrp]
  dsimp only [C, J₁]
  set K₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)
  set K₁ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1 - 1) * Real.sin θ ^ (d + 1)
  set I₀ := fsKernel0 d m η
  set j := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1)
  set I₀p := I₀ ^ (m - 2 - 1)
  have hj_ne : j ≠ 0 := hJ₁_pos.ne'
  clear_value K₀ K₁ I₀ j I₀p
  change (1 / (m * (d : ℝ)) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)) *
      (-(1 / (m - 1) - 1) * K₁) * (I₀ * I₀p) +
    ((1 / (m * (d : ℝ)) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)) * j) *
      (-(1 / (m - 1)) * K₀ * (m - 2) * I₀p) =
    -((1 / (m * (d : ℝ)) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1)) * j * (I₀ * I₀p)) *
      ((m - 2) / (m - 1)) * ((K₀ * j - K₁ * I₀) / (j * I₀))
  field_simp [hj_ne, hk0.ne', hm0.ne']; ring

private lemma deriv_transitionH_mul_factor_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m)
    (hη : η < -1) : ∃ K > 0, deriv (transitionH d m) η = K * (m - 2) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hH := transitionH_pos hd hm hη.le
  have hk0 := fsKernel0_pos (d := d) hm hη.le
  have hJ₁ : 0 < ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1) := by
    have hk1 := fsKernel1_pos (d := d) hm hη.le
    rw [fsKernel1_eq_ibp hd hm.ne' hη] at hk1
    exact (mul_pos_iff_of_pos_left (by positivity)).mp hk1
  have hfunc := sign_of_functionalH hm hd (ξ := -η) (by linarith)
  refine ⟨transitionH d m η / (m - 1) * (-functionalH m d (-η) /
    ((∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d + 1)) *
      fsKernel0 d m η)),
    mul_pos (div_pos hH (sub_pos.mpr hm)) (div_pos (neg_pos.mpr hfunc) (mul_pos hJ₁ hk0)), ?_⟩
  rw [(hasDerivAt_transitionH_functionalH hd hm hη).deriv]; ring

/-- For $d \ge 1$, $1 < m < 2$, and $\eta < -1$, `(transitionH d m)' η < 0`. -/
theorem deriv_transitionH_neg {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm1 : 1 < m) (hm2 : m < 2)
    (hη : η < -1) : deriv (transitionH d m) η < 0 := by
  obtain ⟨K, hK, hEq⟩ := deriv_transitionH_mul_factor_pos hd hm1 hη
  rw [hEq]; exact mul_neg_of_pos_of_neg hK (by linarith)

/-- For $d \ge 1$, $m > 2$, and $\eta < -1$, `0 < (transitionH d m)' η`. -/
theorem deriv_transitionH_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 2 < m) (hη : η < -1) :
    0 < deriv (transitionH d m) η := by
  have hm1 : 1 < m := by linarith
  obtain ⟨K, hK, hEq⟩ := deriv_transitionH_mul_factor_pos hd hm1 hη
  rw [hEq]; exact mul_pos hK (by linarith)

/-- For $d \ge 1$ and $1 < m < 2$, `transitionH d m` is strictly decreasing on $(-\infty, -1]$. -/
theorem strictAntiOn_transitionH {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    StrictAntiOn (transitionH d m) (Iic (-1)) :=
  strictAntiOn_of_deriv_neg (convex_Iic (-1)) (continuousOn_transitionH hm1) fun η hη ↦ by
    rw [interior_Iic, mem_Iio] at hη
    exact deriv_transitionH_neg hd hm1 hm2 hη

/-- For $d \ge 1$ and $m = 2$, `transitionH d 2 η = (kappa1 d 2)⁻¹`. -/
theorem transitionH_eq_inv_kappa1_of_two {d : ℕ} (hd : 1 ≤ d) (η : ℝ) :
    transitionH d 2 η = (kappa1 d 2)⁻¹ := by
  rw [transitionH_def, kappa1_def, fsKernel1_def]
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) - 2 = 0 by norm_num,
    div_one, Real.rpow_one, Real.rpow_zero, mul_one]
  have hk1 : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) * Real.sin θ ^ (d - 1) * Real.cos θ =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1) := by
    have hsplit : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) * Real.sin θ ^ (d - 1) * Real.cos θ =
        (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ ^ (d - 1)) -
          η * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) * Real.cos θ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hsplit, integral_sin_pow_mul_cos_eq_zero, mul_zero, sub_zero]
  rw [hk1, integral_cos_sq_mul_sin_pow hd]
  have hvol := roundSphereVolume_eq_mul_integral_sin_pow hd
  field_simp [(by positivity : (d : ℝ) + 1 ≠ 0), (TauCeti.roundSphereVolume_pos d).ne']
  linarith [hvol]

/-- For $d \ge 1$ and $m = 2$, `kappa2 d 2 = kappa1 d 2`. -/
theorem kappa2_eq_kappa1_of_two {d : ℕ} (hd : 1 ≤ d) : kappa2 d 2 = kappa1 d 2 := by
  rw [kappa2_def, transitionH_eq_inv_kappa1_of_two hd, inv_inv]

/-- For $d \ge 1$ and $m > 2$, `transitionH d m` is strictly increasing on $(-\infty, -1]$. -/
theorem strictMonoOn_transitionH {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictMonoOn (transitionH d m) (Iic (-1)) :=
  strictMonoOn_of_deriv_pos (convex_Iic (-1)) (continuousOn_transitionH (by linarith))
    fun η hη ↦ by
      rw [interior_Iic, mem_Iio] at hη
      exact deriv_transitionH_pos hd hm hη

/-! ### Center-of-mass ratio monotonicity, energy-comparison ODE, and $\kappa_1$ vs $\kappa_2$ -/

/-- Parametric derivative of `fsCenterRatio d m` on $\eta < -1$ for $m > 1$. -/
theorem hasDerivAt_fsCenterRatio {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (fsCenterRatio d m)
      ((1 / (m - 1)) *
        (((∫ θ in (0 : ℝ)..Real.pi,
              (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) *
            fsKernel1 d m η -
          (∫ θ in (0 : ℝ)..Real.pi,
              (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ) *
            fsKernel0 d m η) /
          (fsKernel0 d m η) ^ 2))
      η := by
  have hk0 : 0 < fsKernel0 d m η := fsKernel0_pos hm hη.le
  refine (((hasDerivAt_fsKernel1 (d := d) hm.ne' hη).div (hasDerivAt_fsKernel0 hm.ne' hη)
    hk0.ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦
      fsCenterRatio_def d m x)).congr_deriv ?_
  field_simp [hk0.ne', (sub_pos.mpr hm).ne']; ring

/-- For $m > 1$, `fsCenterRatio d m` is strictly increasing on $(-\infty, -1]$. -/
theorem strictMonoOn_fsCenterRatio {d : ℕ} {m : ℝ} (hm : 1 < m) :
    StrictMonoOn (fsCenterRatio d m) (Iic (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (-1)) (continuousOn_fsCenterRatio hm) fun η hη ↦ ?_
  rw [interior_Iic, mem_Iio] at hη
  rw [(hasDerivAt_fsCenterRatio hm hη).deriv]
  have hk0 := fsKernel0_pos (d := d) hm hη.le
  let f : ℝ → ℝ := Real.cos
  let g : ℝ → ℝ := fun θ ↦ -(Real.cos θ - η)⁻¹
  let w : ℝ → ℝ := fun θ ↦ (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1)
  have hpos_sub : ∀ θ : ℝ, 0 < Real.cos θ - η := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hf_cont : ContinuousOn f (Icc 0 Real.pi) := Continuous.continuousOn (by fun_prop)
  have hg_cont : ContinuousOn g (Icc 0 Real.pi) :=
    (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun θ _ ↦ (hpos_sub θ).ne').neg
  have hw_cont : Continuous w := by
    have : 0 ≤ 1 / (m - 1) := (one_div_pos.mpr (sub_pos.mpr hm)).le
    dsimp [w]; fun_prop
  have hw_int : IntegrableOn w (Ioo 0 Real.pi) :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mp hw_cont.continuousOn.integrableOn_Icc
  have hw_pos : ∀ θ ∈ Ioo 0 Real.pi, 0 < w θ := fun θ hθ ↦ mul_pos
    (Real.rpow_pos_of_pos (hpos_sub θ) _) (pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _)
  have hf_anti : StrictAntiOn f (Ioo 0 Real.pi) := Real.strictAntiOn_cos.mono Ioo_subset_Icc_self
  have hg_anti : StrictAntiOn g (Ioo 0 Real.pi) := fun x hx y hy hxy ↦
    neg_lt_neg (inv_strictAnti₀ (hpos_sub y) (sub_lt_sub_right (hf_anti hx hy hxy) η))
  have hcheb := chebyshev_integral_neg_of_strictAntiOn Real.pi_pos hf_cont hg_cont
    hw_cont.continuousOn hw_int hw_pos hf_anti hg_anti
  have hrp_inv : ∀ θ : ℝ, (Real.cos θ - η) ^ (1 / (m - 1) - 1) =
      (Real.cos θ - η)⁻¹ * (Real.cos θ - η) ^ (1 / (m - 1)) := fun θ ↦ by
    rw [Real.rpow_sub_one (hpos_sub θ).ne', div_eq_mul_inv, mul_comm]
  have hI0 : fsKernel0 d m η = ∫ θ in Ioo 0 Real.pi, w θ := by
    rw [fsKernel0_def, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
  have hI1 : fsKernel1 d m η = ∫ θ in Ioo 0 Real.pi, f θ * w θ := by
    rw [fsKernel1_def, intervalIntegral.integral_of_le Real.pi_pos.le,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp [f, w]; ring
  have hJ0 : (∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) =
      -∫ θ in Ioo 0 Real.pi, g θ * w θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by dsimp [g, w]; rw [hrp_inv θ]; ring
  have hJ1 : (∫ θ in (0 : ℝ)..Real.pi,
        (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ) =
      -∫ θ in Ioo 0 Real.pi, f θ * g θ * w θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
      dsimp [f, g, w]; rw [hrp_inv θ]; ring
  rw [hI0, hI1, hJ0, hJ1]
  have hsq : 0 < (∫ θ in Ioo 0 Real.pi, w θ) ^ 2 := sq_pos_of_pos (hI0 ▸ hk0)
  exact mul_pos (one_div_pos.mpr (sub_pos.mpr hm)) (div_pos (by linarith) hsq)

/-- For $m > 1$ and $\eta \le -1$, `fsCenterRatio d m η ∈ (0, 1)`. -/
theorem fsCenterRatio_mem_Ioo {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    fsCenterRatio d m η ∈ Ioo 0 1 := by
  have hk0 := fsKernel0_pos (d := d) hm hη
  have hk1 := fsKernel1_pos (d := d) hm hη
  have hα : 0 < 1 / (m - 1) := one_div_pos.mpr (sub_pos.mpr hm)
  rw [fsCenterRatio_def]
  refine ⟨div_pos hk1 hk0, (div_lt_one hk0).mpr ?_⟩
  have hdiff : fsKernel0 d m η - fsKernel1 d m η = ∫ θ in (0 : ℝ)..Real.pi,
      (Real.cos θ - η) ^ (1 / (m - 1)) * Real.sin θ ^ (d - 1) * (1 - Real.cos θ) := by
    rw [fsKernel0_def, fsKernel1_def, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  suffices 0 < fsKernel0 d m η - fsKernel1 d m η by linarith
  rw [hdiff]
  refine intervalIntegral.integral_pos Real.pi_pos (Continuous.continuousOn (by fun_prop))
    (fun θ hθ ↦ ?_) ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  · have hc1 : 0 ≤ Real.cos θ - η := by linarith [Real.neg_one_le_cos θ]
    have hc2 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2
    positivity
  · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub, sub_zero, one_pow, mul_one, mul_one]
    exact Real.rpow_pos_of_pos (by linarith) _

private lemma fsG1_eq_linear_comb {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η ≤ -1) :
    fsG1 d m η = (m - 2) * fsKernel1 d m η + 2 * η * fsKernel0 d m η := by
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hα : 0 ≤ 1 / (m - 1) := (one_div_pos.mpr hm0).le
  have hint : ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (m / (m - 1)) * Real.sin θ ^ (d - 1) =
      fsKernel1 d m η - η * fsKernel0 d m η := by
    rw [fsKernel1_def, fsKernel0_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
        ((Continuous.intervalIntegrable (by fun_prop) 0 Real.pi).const_mul η)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hc : 0 ≤ Real.cos θ - η := by linarith [Real.neg_one_le_cos θ]
    rw [show m / (m - 1) = 1 / (m - 1) + 1 by field_simp [hm0.ne']; ring,
      Real.rpow_add_one' hc (by positivity)]; ring
  rw [fsG1_def, hint]; ring

/-- For $m > 1$, `fun η ↦ fsG1 d m η * fsG2 d m η` is continuous on $(-\infty, -1]$. -/
theorem continuousOn_fsG1_mul_fsG2 {d : ℕ} {m : ℝ} (hm : 1 < m) :
    ContinuousOn (fun η ↦ fsG1 d m η * fsG2 d m η) (Iic (-1)) := by
  have hg1 : ContinuousOn (fsG1 d m) (Iic (-1)) :=
    ((continuousOn_const.mul (continuous_fsKernel1 hm).continuousOn).add
      ((continuousOn_const.mul continuousOn_id).mul
        (continuous_fsKernel0 hm).continuousOn)).congr fun _ hη ↦ fsG1_eq_linear_comb hm hη
  by_cases hd0 : d = 0
  · subst hd0
    exact continuousOn_const.congr fun η _ ↦ by
      rw [fsG2_def, Nat.cast_zero, zero_mul, Real.zero_rpow (sub_pos.mpr hm).ne', mul_zero,
        zero_mul, div_zero, mul_zero]
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hw : (0 : ℝ) < (d : ℝ) * Metric.unitBallVolume d :=
      mul_pos (by exact_mod_cast hd) (Metric.unitBallVolume_pos d)
    have hg2 : ContinuousOn (fsG2 d m) (Iic (-1)) :=
      (continuousOn_const.div (continuousOn_const.mul ((continuous_fsKernel0 hm).continuousOn
        |>.rpow_const fun _ hη ↦ Or.inl (fsKernel0_pos hm hη).ne')) fun η hη ↦
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sub_pos.mpr hm).ne')
          (Real.rpow_pos_of_pos hw _).ne')
          (Real.rpow_pos_of_pos (fsKernel0_pos hm hη) _).ne').congr fun η _ ↦ fsG2_def d m η
    exact hg1.mul hg2

/-- Parametric derivative of `fsG1 d m` on $\eta < -1$ for $m > 1$. -/
theorem hasDerivAt_fsG1 {d : ℕ} {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (fsG1 d m)
      (-(2 * η * m / (m - 1)) *
          (∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) +
        (m / (m - 1)) *
          ∫ θ in (0 : ℝ)..Real.pi,
            (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ)
      η := by
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hev : fsG1 d m =ᶠ[𝓝 η] fun x ↦ (m - 2) * fsKernel1 d m x + 2 * x * fsKernel0 d m x := by
    filter_upwards [Iio_mem_nhds hη] with x hx
    exact fsG1_eq_linear_comb hm hx.le
  have hd0 := hasDerivAt_fsKernel0 (d := d) hm.ne' hη
  have hd1 := hasDerivAt_fsKernel1 (d := d) hm.ne' hη
  have hd_x : HasDerivAt (fun x ↦ 2 * x) 2 η := by simpa using (hasDerivAt_id η).const_mul 2
  refine (((hd1.const_mul (m - 2)).add (hd_x.mul hd0)).congr_of_eventuallyEq hev).congr_deriv ?_
  have hpos : ∀ θ : ℝ, 0 < Real.cos θ - η := fun θ ↦ by linarith [Real.neg_one_le_cos θ]
  have hc2 : Continuous fun θ ↦ (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) :=
    (Continuous.rpow_const (by fun_prop) fun θ ↦ Or.inl (hpos θ).ne').mul (by fun_prop)
  have hc1 : Continuous fun θ ↦
      (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ :=
    hc2.mul Real.continuous_cos
  have hk0_split : fsKernel0 d m η =
      (∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ) -
        η * ∫ θ in (0 : ℝ)..Real.pi,
          (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) := by
    rw [fsKernel0_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 Real.pi)
        ((hc2.const_mul η).intervalIntegrable 0 Real.pi)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hrp : (Real.cos θ - η) ^ (1 / (m - 1)) =
        (Real.cos θ - η) ^ (1 / (m - 1) - 1) * (Real.cos θ - η) := by
      rw [← Real.rpow_add_one (hpos θ).ne', sub_add_cancel]
    rw [hrp]; ring
  set L₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)
  set L₁ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ
  rw [hk0_split]
  change (m - 2) * (-(1 / (m - 1)) * L₁) + (2 * (L₁ - η * L₀) + 2 * η * (-(1 / (m - 1)) * L₀)) =
    -(2 * η * m / (m - 1)) * L₀ + m / (m - 1) * L₁
  field_simp [hm0.ne']; ring

/-- Parametric derivative of `fsG2 d m` on $\eta < -1$ for $d \ge 1$ and $m > 1$. -/
theorem hasDerivAt_fsG2 {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (fsG2 d m)
      ((m / (2 * (m - 1) ^ 2 * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))) *
        ((∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)) /
          (fsKernel0 d m η) ^ (m + 1)))
      η := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hw := mul_pos hd0 (Metric.unitBallVolume_pos d)
  have hk0 := fsKernel0_pos (d := d) hm hη.le
  let C := 1 / (2 * (m - 1) * ((d : ℝ) * Metric.unitBallVolume d) ^ (m - 1))
  have hd_rpow := (hasDerivAt_fsKernel0 (d := d) hm.ne' hη).rpow_const (p := -m) (Or.inl hk0.ne')
  have hev : fsG2 d m =ᶠ[𝓝 η] fun y ↦ C * (fsKernel0 d m y) ^ (-m) := by
    filter_upwards [Iio_mem_nhds hη] with x hx
    rw [fsG2_def]; dsimp [C]
    rw [Real.rpow_neg (fsKernel0_pos hm hx.le).le, div_eq_mul_inv, mul_inv]; ring
  refine ((hd_rpow.const_mul C).congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp [C]; rw [show -m - 1 = -(m + 1) by ring, Real.rpow_neg hk0.le]
  set L₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)
  field_simp [hm0.ne', (Real.rpow_pos_of_pos hw _).ne', (Real.rpow_pos_of_pos hk0 _).ne']

/-- Fundamental energy-comparison ODE identity on $\eta < -1$ for $d \ge 1$ and $m > 1$:
$(g_1 g_2)'(\eta) = h(\eta)\left(-(m - 1)\frac{H'(\eta)}{H(\eta)}\right)$. -/
theorem hasDerivAt_fsG1_mul_fsG2 {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm : 1 < m) (hη : η < -1) :
    HasDerivAt (fun x ↦ fsG1 d m x * fsG2 d m x)
      (fsAuxH d m η * (-(m - 1) * (deriv (transitionH d m) η / transitionH d m η))) η := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm0 : 0 < m - 1 := sub_pos.mpr hm
  have hw := mul_pos hd0 (Metric.unitBallVolume_pos d)
  have hk0 := fsKernel0_pos (d := d) hm hη.le
  have hk1 := fsKernel1_pos (d := d) hm hη.le
  have hH := transitionH_pos hd hm hη.le
  refine ((hasDerivAt_fsG1 (d := d) hm hη).mul (hasDerivAt_fsG2 hd hm hη)).congr_deriv ?_
  rw [(hasDerivAt_transitionH hm hη).deriv, fsG1_eq_linear_comb hm hη.le, fsG2_def, fsAuxH_def,
    Real.rpow_add_one hk0.ne' m]
  set L₀ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1)
  set L₁ := ∫ θ in (0 : ℝ)..Real.pi,
    (Real.cos θ - η) ^ (1 / (m - 1) - 1) * Real.sin θ ^ (d - 1) * Real.cos θ
  field_simp [hm0.ne', (Real.rpow_pos_of_pos hw _).ne', hk0.ne', hk1.ne', hH.ne',
    (Real.rpow_pos_of_pos hk0 _).ne']; ring

/-- For $d \ge 1$, $m > 1$ with $m \ne 2$, and $\eta < -1$, $(g_1 g_2)'(\eta)$ and $H'(\eta)$
have strictly opposite signs. -/
theorem deriv_fsG1_mul_fsG2_mul_deriv_transitionH_neg {d : ℕ} (hd : 1 ≤ d) {m η : ℝ}
    (hm : 1 < m) (hm2 : m ≠ 2) (hη : η < -1) :
    deriv (fun x ↦ fsG1 d m x * fsG2 d m x) η * deriv (transitionH d m) η < 0 := by
  rw [(hasDerivAt_fsG1_mul_fsG2 hd hm hη).deriv]
  have hh := fsAuxH_pos hd hm hη.le
  have hH := transitionH_pos hd hm hη.le
  have hderiv_ne : deriv (transitionH d m) η ≠ 0 := by
    rcases lt_or_gt_of_ne hm2 with hlt | hgt
    · exact (deriv_transitionH_neg hd hm hlt hη).ne
    · exact (deriv_transitionH_pos hd hgt hη).ne'
  calc fsAuxH d m η * (-(m - 1) * (deriv (transitionH d m) η / transitionH d m η)) *
        deriv (transitionH d m) η
      = -(fsAuxH d m η * (m - 1) / transitionH d m η * (deriv (transitionH d m) η) ^ 2) := by ring
    _ < 0 := neg_neg_of_pos (mul_pos (div_pos (mul_pos hh (sub_pos.mpr hm)) hH)
        (sq_pos_of_ne_zero hderiv_ne))

/-- For $d \ge 1$ and $1 < m < 2$, $(g_1 g_2)(\eta)$ is strictly increasing on $(-\infty, -1]$. -/
theorem strictMonoOn_fsG1_mul_fsG2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    StrictMonoOn (fun η ↦ fsG1 d m η * fsG2 d m η) (Iic (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic (-1)) (continuousOn_fsG1_mul_fsG2 hm1)
    fun η hη ↦ ?_
  rw [interior_Iic, mem_Iio] at hη
  rw [(hasDerivAt_fsG1_mul_fsG2 hd hm1 hη).deriv]
  exact mul_pos (fsAuxH_pos hd hm1 hη.le) (mul_pos_of_neg_of_neg
    (neg_neg_of_pos (sub_pos.mpr hm1))
    (div_neg_of_neg_of_pos (deriv_transitionH_neg hd hm1 hm2 hη) (transitionH_pos hd hm1 hη.le)))

/-- For $d \ge 1$ and $m > 2$, $(g_1 g_2)(\eta)$ is strictly decreasing on $(-\infty, -1]$. -/
theorem strictAntiOn_fsG1_mul_fsG2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    StrictAntiOn (fun η ↦ fsG1 d m η * fsG2 d m η) (Iic (-1)) := by
  have hm1 : 1 < m := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1)) (continuousOn_fsG1_mul_fsG2 hm1)
    fun η hη ↦ ?_
  rw [interior_Iic, mem_Iio] at hη
  rw [(hasDerivAt_fsG1_mul_fsG2 hd hm1 hη).deriv]
  exact mul_neg_of_pos_of_neg (fsAuxH_pos hd hm1 hη.le) (mul_neg_of_neg_of_pos
    (neg_neg_of_pos (sub_pos.mpr hm1))
    (div_pos (deriv_transitionH_pos hd hm hη) (transitionH_pos hd hm1 hη.le)))

/-- For $d \ge 1$ and $1 < m < 2$, $\kappa_1 < \kappa_2$. -/
theorem kappa1_lt_kappa2 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm1 : 1 < m) (hm2 : m < 2) :
    kappa1 d m < kappa2 d m := by
  have hanti := strictAntiOn_transitionH hd hm1 hm2
  have hlt_neg1 : transitionH d m (-1) < transitionH d m (-2) :=
    hanti (by norm_num) (by norm_num) (by norm_num)
  have hle_lim : transitionH d m (-2) ≤ (kappa1 d m)⁻¹ := by
    refine ge_of_tendsto (tendsto_transitionH_atBot hd hm1) ?_
    filter_upwards [Iic_mem_atBot (-2 : ℝ)] with η hη
    exact hanti.antitoneOn (mem_Iic.mpr (by linarith [mem_Iic.mp hη])) (by norm_num) hη
  rw [kappa2_def]
  simpa only [inv_inv] using inv_strictAnti₀ (transitionH_pos hd hm1 le_rfl)
    (hlt_neg1.trans_le hle_lim)

/-- For $d \ge 1$ and $m > 2$, $\kappa_2 < \kappa_1$. -/
theorem kappa2_lt_kappa1 {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm : 2 < m) :
    kappa2 d m < kappa1 d m := by
  have hm1 : 1 < m := by linarith
  have hmono := strictMonoOn_transitionH hd hm
  have hgt_neg1 : transitionH d m (-2) < transitionH d m (-1) :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  have hge_lim : (kappa1 d m)⁻¹ ≤ transitionH d m (-2) := by
    refine le_of_tendsto (tendsto_transitionH_atBot hd hm1) ?_
    filter_upwards [Iic_mem_atBot (-2 : ℝ)] with η hη
    exact hmono.monotoneOn (mem_Iic.mpr (by linarith [mem_Iic.mp hη])) (by norm_num) hη
  have hk1_pos : 0 < (kappa1 d m)⁻¹ := by
    rw [kappa1_def]; have := TauCeti.roundSphereVolume_pos d; positivity
  rw [kappa2_def]
  simpa only [inv_inv] using inv_strictAnti₀ hk1_pos (hge_lim.trans_lt hgt_neg1)

end Papers.arxiv_2509_23227
