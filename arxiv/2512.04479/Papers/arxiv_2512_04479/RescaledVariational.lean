module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnav Gupta, "Irreversibility condition and
   stability of equilibria in the inverse-deformation approach to fracture", arXiv:2512.04479
   (v2), https://arxiv.org/abs/2512.04479. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04479.GlobalRegularity

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fixed-Domain Rescaled Variational Formulation and Periodic Extensions

Formalization of the fixed-domain rescaling and periodic extensions from Section 5.1 ("Numerical
implementation") of arXiv:2512.04479 (v2) under standard Lean axioms: the coordinate rescaling
$u(s) = h(\lambda s) - s$ on $\Omega_s = [0, 1]$, weak-derivative $H^2$ reconstruction
`exists_barH2_of_weakDerivs_Ioo`, the rescaled admissible and broken sets, the rescaled
Euler–Lagrange equation (`\eqref{uEL}`) and Kuhn–Tucker complementarity, and $2/n$-periodic odd
and even extensions from $[0, 1/n]$ to $[0, 1]$.

With unrescaled multiplier pullback $\mu_h(\lambda s)$, multiplying the physical Euler–Lagrange
equation by $\lambda^3$ produces a $\lambda^3$ prefactor on the right-hand side
(`rescaled_measure_eulerLagrange`), whereas absorbing one $1/\lambda$ Jacobian factor into the
rescaled Lagrange multiplier density $\tilde{\mu}(s) := \mu_h(\lambda s) / \lambda$ yields the
literal $\lambda^4$ prefactor of `\eqref{uEL}` (`rescaled_measure_eulerLagrange_normalized`).

## Main declarations

* `Papers.arxiv_2512_04479.exists_barH2_of_weakDerivs_Ioo`,
  `Papers.arxiv_2512_04479.rescaleTestToUnit`,
  `Papers.arxiv_2512_04479.unrescaleTestFromUnit`,
  `Papers.arxiv_2512_04479.rescaleToUnit`,
  `Papers.arxiv_2512_04479.unrescaleFromUnit`,
  `Papers.arxiv_2512_04479.rescaledAdmissibleSet`,
  `Papers.arxiv_2512_04479.rescaledBrokenSet`.
* `Papers.arxiv_2512_04479.rescaledFirstVariation`,
  `Papers.arxiv_2512_04479.rescaledFirstVariation_eq`,
  `Papers.arxiv_2512_04479.rescaled_measure_eulerLagrange`,
  `Papers.arxiv_2512_04479.rescaled_measure_eulerLagrange_normalized`,
  `Papers.arxiv_2512_04479.rescaled_kuhn_tucker_complementarity`.
* `Papers.arxiv_2512_04479.oddPeriodicExt`, `Papers.arxiv_2512_04479.evenPeriodicExt`,
  `Papers.arxiv_2512_04479.oddPeriodicExt_eq_on_fundamental`,
  `Papers.arxiv_2512_04479.oddPeriodicExt_reflect`,
  `Papers.arxiv_2512_04479.oddPeriodicExt_periodic`,
  `Papers.arxiv_2512_04479.oddPeriodicExt_zero`,
  `Papers.arxiv_2512_04479.oddPeriodicExt_one`,
  `Papers.arxiv_2512_04479.evenPeriodicExt_nonneg`.

## Source correspondence

* `1D_Dissipation.tex` (Section 5.1, lines 808–823):
  * Rescaled domain $\Omega_s = [0, 1]$, $u(s) = h(\lambda s) - s$, `\eqref{uEL}`, and Kuhn–Tucker
    conditions (lines 809–815): `rescaleToUnit`, `unrescaleFromUnit`, `rescaledAdmissibleSet`,
    `rescaledBrokenSet`, `rescaledFirstVariation_eq`, `rescaled_measure_eulerLagrange`,
    `rescaled_measure_eulerLagrange_normalized`, `rescaled_kuhn_tucker_complementarity`.
  * Fundamental domain $\Omega_n = [0, 1/n]$ and $2/n$-periodic odd/even extensions (lines
    816–823): `oddPeriodicExt`, `evenPeriodicExt`, `oddPeriodicExt_eq_on_fundamental`,
    `oddPeriodicExt_reflect`, `oddPeriodicExt_periodic`, `oddPeriodicExt_zero`,
    `oddPeriodicExt_one`, `evenPeriodicExt_nonneg`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2512_04479

/-! ### 1. Rescaled Coordinate Map `u(s) = h(λ s) - s` on `[0, 1]` -/

section RescaledCoordinates
variable {lam : ℝ}
private local instance instIsFiniteMeasureIooRescaled : IsFiniteMeasure (volume.restrict
    ((⟨Ioo 0 lam, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
private local instance instIsFiniteMeasureUnitIooRescaled : IsFiniteMeasure (volume.restrict
    ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h, Measure.ae_ne volume b] with x hx hb hI
  rw [uIoc_of_le hab] at hI; exact hx ⟨hI.1, lt_of_le_of_ne hI.2 hb⟩
private lemma derivW1pL_ae {d : ℝ} (hd : 0 < d) (v : BarH2 d) :
    (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 d 2 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 d)]
      invDefStrain hd v ∧
    (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 d 2 v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 d)]
      invDefCurv v :=
  ⟨by rw [TauCeti.Wkp.value_derivW1pL]; exact gradient_lowerOrder_ae_eq_invDefStrain hd v,
   by rw [funext (invDefCurv_def v)]; exact TauCeti.Wkp.gradient_derivW1pL_ae v⟩
private lemma measurePreserving_mul_left_Ioo {c b : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun t : ℝ ↦ c * t) (volume.restrict (Ioo 0 b))
      (ENNReal.ofReal c⁻¹ • volume.restrict (Ioo 0 (c * b))) := by
  refine ⟨measurable_const_mul c, Measure.ext fun S hS ↦ ?_⟩
  rw [Measure.map_apply (measurable_const_mul c) hS,
    Measure.restrict_apply ((measurable_const_mul c) hS), smul_apply, Measure.restrict_apply hS,
    smul_eq_mul]
  have hpre : (fun t : ℝ ↦ c * t) ⁻¹' S ∩ Ioo 0 b =
      (fun t : ℝ ↦ c * t) ⁻¹' (S ∩ Ioo 0 (c * b)) := by
    ext t; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    exact ⟨fun ⟨hs, h0, htb⟩ ↦ ⟨hs, mul_pos hc h0, mul_lt_mul_of_pos_left htb hc⟩,
      fun ⟨hs, h0, hcb⟩ ↦ ⟨hs, (mul_pos_iff_of_pos_left hc).1 h0,
        (mul_lt_mul_iff_right₀ hc).1 hcb⟩⟩
  rw [hpre, Real.volume_preimage_mul_left hc.ne', abs_of_nonneg (inv_nonneg.2 hc.le)]
private lemma integral_testFunction_Ioo {d : ℝ} (hd : 0 < d)
    (θ : TestFunction ⟨Ioo 0 d, isOpen_Ioo⟩ ℝ ⊤) (f g : ℝ → ℝ) :
    (∫ x, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • f x) =
      (∫ x in (0 : ℝ)..d, lineDeriv ℝ (θ : ℝ → ℝ) x 1 • f x) ∧
    (∫ x, (θ : ℝ → ℝ) x • g x) = ∫ x in (0 : ℝ)..d, (θ : ℝ → ℝ) x • g x := by
  have hsupp := θ.tsupport_subset
  refine ⟨?_, ?_⟩
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [Function.notMem_support.1 fun hm ↦ hx (hsupp (support_deriv_subset hm))],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hsupp hm)],
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd.le]

/-- Construct a `BarH2 b` representative on `[0, b]` from continuous value and derivative
functions `u₀`, `u₁` on `[0, b]` satisfying `HasDerivAt u₀ (u₁ t) t` on `(0, b)` and an
`L²(0, b)` weak second derivative `u₂` tested against `TestFunction`s on `(0, b)`. -/
theorem exists_barH2_of_weakDerivs_Ioo {b : ℝ} (hb : 0 < b) {u₀ u₁ u₂ : ℝ → ℝ}
    (hu₀_cont : ContinuousOn u₀ (Icc 0 b)) (hu₁_cont : ContinuousOn u₁ (Icc 0 b))
    (hu₂_lp : MemLp u₂ 2 (volume.restrict (Ioo 0 b)))
    (hd_u₀ : ∀ t ∈ Ioo 0 b, HasDerivAt u₀ (u₁ t) t)
    (hd₂_test : ∀ θ : TestFunction ⟨Ioo 0 b, isOpen_Ioo⟩ ℝ ⊤,
      (∫ t in (0 : ℝ)..b, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • u₁ t) =
        -∫ t in (0 : ℝ)..b, (θ : ℝ → ℝ) t • u₂ t) :
    ∃ v : BarH2 b, (∀ t ∈ Icc 0 b, invDefVal hb v t = u₀ t) ∧
      (∀ t ∈ Icc 0 b, invDefStrain hb v t = u₁ t) ∧
      invDefCurv v =ᵐ[volume.restrict (Ioo 0 b)] u₂ := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo 0 b)) := ⟨by simp⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀_cont
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₁_cont
  have hu₀_lp : MemLp u₀ 2 (volume.restrict (Ioo 0 b)) := MemLp.of_bound
    ((hu₀_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) |M₀|
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      (hM₀ t (Ioo_subset_Icc_self ht)).trans (le_abs_self M₀))
  have hu₁_lp : MemLp u₁ 2 (volume.restrict (Ioo 0 b)) := MemLp.of_bound
    ((hu₁_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) |M₁|
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
      (hM₁ t (Ioo_subset_Icc_self ht)).trans (le_abs_self M₁))
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 b, isOpen_Ioo⟩ u₀ u₁ 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hu₀_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hu₁_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo) fun t ht ↦ by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (hd_u₀ t ht).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 b, isOpen_Ioo⟩ u₁ u₂ 1 :=
    TauCeti.hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
      (hu₁_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo,
      IntegrableOn.locallyIntegrableOn (hu₂_lp.integrable one_le_two), fun θ ↦ by
      obtain ⟨hi1, hi2⟩ := integral_testFunction_Ioo hb θ u₁ u₂; rw [hi1, hi2]; exact hd₂_test θ⟩
  obtain ⟨v, hval, _, hcurv⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hu₀_lp hu₁_lp hu₂_lp hd₁ hd₂
  have hval_lo : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 v) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 b)] u₀ := by rwa [TauCeti.Wkp.value_lowerOrder_one]
  have hgrad_rep : (TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 b 2 v) : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo 0 b)] u₁ := by rwa [TauCeti.Wkp.value_derivW1pL]
  exact ⟨v, fun t ht ↦ (invDefVal_of_mem_Icc hb v ht).trans
      (TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hb _ hu₀_cont hval_lo ht),
    fun t ht ↦ (invDefStrain_of_mem_Icc hb v ht).trans
      ((DFunLike.congr_fun (TauCeti.Wkp.derivIntervalRepresentativeL_def hb v) ⟨t, ht⟩).trans
        (TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn hb _ hu₁_cont hgrad_rep ht)),
    funext (invDefCurv_def v) ▸ hcurv⟩

private lemma exists_rescaleBarH2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (η : BarH2 a) :
    ∃ v : BarH2 b, (∀ t ∈ Icc 0 b, invDefVal hb v t = invDefVal ha η ((a / b) * t)) ∧
      (∀ t ∈ Icc 0 b, invDefStrain hb v t = (a / b) * invDefStrain ha η ((a / b) * t)) ∧
      invDefCurv v =ᵐ[volume.restrict (Ioo 0 b)]
        fun t ↦ (a / b) ^ 2 * invDefCurv η ((a / b) * t) := by
  let c : ℝ := a / b
  have hc : 0 < c := div_pos ha hb
  have hcb : c * b = a := div_mul_cancel₀ a hb.ne'
  refine exists_barH2_of_weakDerivs_Ioo hb
    ((continuous_invDefVal ha η).comp (continuous_const.mul continuous_id)).continuousOn
    (continuous_const.mul ((continuous_invDefStrain ha η).comp
      (continuous_const.mul continuous_id))).continuousOn
    ((((memLp_invDefCurv η).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      (hcb ▸ measurePreserving_mul_left_Ioo hc)).const_mul (c ^ 2))
    (fun t ht ↦ ((hasDerivAt_invDefVal ha η ⟨mul_pos hc ht.1,
      hcb ▸ mul_lt_mul_of_pos_left ht.2 hc⟩).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv
      (by ring)) (fun θ ↦ ?_)
  have hθ_cd : ContDiff ℝ ∞ (θ : ℝ → ℝ) := θ.contDiff
  let φ : ℝ → ℝ := fun y ↦ (θ : ℝ → ℝ) (y / c)
  have hφ_tsupp : tsupport φ ⊆ Ioo 0 a := by
    have hpre : (fun y : ℝ ↦ y / c) ⁻¹' Ioo 0 b = Ioo 0 a := by
      ext y; simp only [mem_preimage, mem_Ioo, div_pos_iff_of_pos_right hc, div_lt_iff₀ hc]
      rw [mul_comm b c, hcb]
    exact (((isClosed_tsupport (f := (θ : ℝ → ℝ))).preimage
      (continuous_id.div_const c)).closure_subset_iff.2 fun y hy ↦
        subset_tsupport _ (by simpa [φ] using hy)).trans (hpre ▸ preimage_mono θ.tsupport_subset)
  let θ_a : TestFunction ⟨Ioo 0 a, isOpen_Ioo⟩ ℝ ⊤ :=
    { toFun := φ, contDiff' := hθ_cd.comp (contDiff_id.div_const c)
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        ((subset_tsupport φ).trans (hφ_tsupp.trans Ioo_subset_Icc_self))
      tsupport_subset' := hφ_tsupp }
  have hd_φ : ∀ y, deriv φ y = (1 / c) * deriv (θ : ℝ → ℝ) (y / c) := fun y ↦ by
    have hdθ := ((hθ_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero
      (y / c)).hasDerivAt
    have heq : (⇑θ ∘ fun x : ℝ ↦ id x / c) = φ := rfl
    rw [← heq, (hdθ.comp y ((hasDerivAt_id y).div_const c)).deriv]; ring
  let wη := TauCeti.Wkp.derivW1pL 0 a 2 η
  have hw_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 a, isOpen_Ioo⟩
      (TauCeti.W1p.value wη) (TauCeti.W1p.gradient wη) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn wη).hasWeakLineDerivOn (1 : ℝ)
  have hweak_a := (TauCeti.hasWeakLineDerivOn_iff_testFunction.1 hw_line).2.2.2 θ_a
  obtain ⟨ha1, ha2⟩ := integral_testFunction_Ioo ha θ_a
    (TauCeti.W1p.value wη) (TauCeti.W1p.gradient wη)
  rw [ha1, ha2] at hweak_a
  have hLHS : (∫ t in (0 : ℝ)..b, lineDeriv ℝ (θ : ℝ → ℝ) t 1 • (c * invDefStrain ha η (c * t))) =
      c * ∫ y in (0 : ℝ)..a,
        lineDeriv ℝ (θ_a : ℝ → ℝ) y 1 • (TauCeti.W1p.value wη : ℝ → ℝ) y := by
    have h1 : ∫ y in (0 : ℝ)..a,
        lineDeriv ℝ (θ_a : ℝ → ℝ) y 1 • (TauCeti.W1p.value wη : ℝ → ℝ) y =
        ∫ y in (0 : ℝ)..a, (1 / c) * deriv (θ : ℝ → ℝ) (y / c) * invDefStrain ha η y := by
      refine intervalIntegral_congr_Ioo ha.le ?_
      filter_upwards [(derivW1pL_ae ha η).1] with y hy
      have hld : lineDeriv ℝ (θ_a : ℝ → ℝ) y 1 = deriv φ y := by
        change lineDeriv ℝ φ y 1 = deriv φ y; simp
      rw [hld, hd_φ y, hy, smul_eq_mul]
    have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := b)
      (fun y ↦ (1 / c) * deriv (θ : ℝ → ℝ) (y / c) * invDefStrain ha η y) hc.ne'
    rw [mul_zero, hcb, smul_eq_mul] at h2
    rw [h1, show (∫ y in (0 : ℝ)..a, (1 / c) * deriv (θ : ℝ → ℝ) (y / c) * invDefStrain ha η y) =
        c * ∫ t in (0 : ℝ)..b,
          (1 / c) * deriv (θ : ℝ → ℝ) (c * t / c) * invDefStrain ha η (c * t) by
      rw [h2, mul_inv_cancel_left₀ hc.ne'], ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hld_t : lineDeriv ℝ (θ : ℝ → ℝ) t 1 = deriv (θ : ℝ → ℝ) t := by simp
    rw [smul_eq_mul, hld_t, mul_div_cancel_left₀ _ hc.ne']; field_simp [hc.ne']
  have hRHS : (∫ t in (0 : ℝ)..b, (θ : ℝ → ℝ) t • (c ^ 2 * invDefCurv η (c * t))) =
      c * ∫ y in (0 : ℝ)..a, (θ_a : ℝ → ℝ) y • (TauCeti.W1p.gradient wη : ℝ → ℝ) y := by
    have h1 : ∫ y in (0 : ℝ)..a, (θ_a : ℝ → ℝ) y • (TauCeti.W1p.gradient wη : ℝ → ℝ) y =
        ∫ y in (0 : ℝ)..a, (θ : ℝ → ℝ) (y / c) * invDefCurv η y := by
      refine intervalIntegral_congr_Ioo ha.le ?_
      filter_upwards [(derivW1pL_ae ha η).2] with y hy
      change φ y • _ = _; rw [hy, smul_eq_mul]
    have h2 := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := b)
      (fun y ↦ (θ : ℝ → ℝ) (y / c) * invDefCurv η y) hc.ne'
    rw [mul_zero, hcb, smul_eq_mul] at h2
    rw [h1, show (∫ y in (0 : ℝ)..a, (θ : ℝ → ℝ) (y / c) * invDefCurv η y) =
        c * ∫ t in (0 : ℝ)..b, (θ : ℝ → ℝ) (c * t / c) * invDefCurv η (c * t) by
      rw [h2, mul_inv_cancel_left₀ hc.ne'], ← mul_assoc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [smul_eq_mul, mul_div_cancel_left₀ _ hc.ne']; ring
  rw [hLHS, hweak_a, hRHS]; ring

/-- Rescale a test deformation `η ∈ BarH2 lam` on `[0, lam]` to `[0, 1]` via `v(s) = η(lam * s)`. -/
def rescaleTestToUnit (hlam : 0 < lam) (η : BarH2 lam) : BarH2 1 :=
  (exists_rescaleBarH2 hlam zero_lt_one η).choose
@[simp, grind =]
theorem invDefVal_rescaleTestToUnit (hlam : 0 < lam) (η : BarH2 lam) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    invDefVal zero_lt_one (rescaleTestToUnit hlam η) s = invDefVal hlam η (lam * s) := by
  simpa only [rescaleTestToUnit, div_one] using
    (exists_rescaleBarH2 hlam zero_lt_one η).choose_spec.1 s hs
@[simp, grind =]
theorem invDefStrain_rescaleTestToUnit (hlam : 0 < lam) (η : BarH2 lam) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    invDefStrain zero_lt_one (rescaleTestToUnit hlam η) s =
      lam * invDefStrain hlam η (lam * s) := by
  simpa only [rescaleTestToUnit, div_one] using
    (exists_rescaleBarH2 hlam zero_lt_one η).choose_spec.2.1 s hs
theorem invDefCurv_rescaleTestToUnit_ae (hlam : 0 < lam) (η : BarH2 lam) :
    invDefCurv (rescaleTestToUnit hlam η) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ lam ^ 2 * invDefCurv η (lam * s) :=
  (exists_rescaleBarH2 hlam zero_lt_one η).choose_spec.2.2.trans
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [div_one])

/-- Pull back a test function `v ∈ BarH2 1` on `[0, 1]` to `[0, lam]` via `ψ(y) = v(y / lam)`. -/
def unrescaleTestFromUnit (hlam : 0 < lam) (v : BarH2 1) : BarH2 lam :=
  (exists_rescaleBarH2 zero_lt_one hlam v).choose
@[simp, grind =]
theorem invDefVal_unrescaleTestFromUnit (hlam : 0 < lam) (v : BarH2 1) {y : ℝ}
    (hy : y ∈ Icc 0 lam) :
    invDefVal hlam (unrescaleTestFromUnit hlam v) y = invDefVal zero_lt_one v (y / lam) := by
  simpa only [unrescaleTestFromUnit, one_div_mul_eq_div] using
    (exists_rescaleBarH2 zero_lt_one hlam v).choose_spec.1 y hy
@[simp, grind =]
theorem invDefStrain_unrescaleTestFromUnit (hlam : 0 < lam) (v : BarH2 1) {y : ℝ}
    (hy : y ∈ Icc 0 lam) :
    invDefStrain hlam (unrescaleTestFromUnit hlam v) y =
      (1 / lam) * invDefStrain zero_lt_one v (y / lam) := by
  simpa only [unrescaleTestFromUnit, one_div_mul_eq_div] using
    (exists_rescaleBarH2 zero_lt_one hlam v).choose_spec.2.1 y hy
theorem invDefCurv_unrescaleTestFromUnit_ae (hlam : 0 < lam) (v : BarH2 1) :
    invDefCurv (unrescaleTestFromUnit hlam v) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ (1 / lam) ^ 2 * invDefCurv v (y / lam) :=
  (exists_rescaleBarH2 zero_lt_one hlam v).choose_spec.2.2.trans
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [one_div_mul_eq_div])
@[simp, grind =]
theorem unrescaleTestFromUnit_rescaleTestToUnit (hlam : 0 < lam) (η : BarH2 lam) :
    unrescaleTestFromUnit hlam (rescaleTestToUnit hlam η) = η :=
  invDefVal_injective hlam fun y hy ↦ by
    rw [invDefVal_unrescaleTestFromUnit hlam _ hy,
      invDefVal_rescaleTestToUnit hlam _ ⟨div_nonneg hy.1 hlam.le, (div_le_one hlam).2 hy.2⟩,
      mul_div_cancel₀ _ hlam.ne']
@[simp, grind =]
theorem rescaleTestToUnit_unrescaleTestFromUnit (hlam : 0 < lam) (v : BarH2 1) :
    rescaleTestToUnit hlam (unrescaleTestFromUnit hlam v) = v :=
  invDefVal_injective zero_lt_one fun s hs ↦ by
    rw [invDefVal_rescaleTestToUnit hlam _ hs,
      invDefVal_unrescaleTestFromUnit hlam _ ⟨mul_nonneg hlam.le hs.1, by nlinarith [hs.2]⟩,
      mul_div_cancel_left₀ _ hlam.ne']
theorem rescaleTestToUnit_mem_testSubmodule_iff (hlam : 0 < lam) (η : BarH2 lam) :
    η ∈ testSubmodule hlam ↔ rescaleTestToUnit hlam η ∈ testSubmodule zero_lt_one := by
  rw [mem_testSubmodule_iff, mem_testSubmodule_iff,
    invDefVal_rescaleTestToUnit hlam η (left_mem_Icc.2 zero_le_one),
    invDefVal_rescaleTestToUnit hlam η (right_mem_Icc.2 zero_le_one), mul_zero, mul_one]
theorem unrescaleTestFromUnit_mem_testSubmodule_iff (hlam : 0 < lam) (v : BarH2 1) :
    v ∈ testSubmodule zero_lt_one ↔ unrescaleTestFromUnit hlam v ∈ testSubmodule hlam := by
  rw [mem_testSubmodule_iff, mem_testSubmodule_iff,
    invDefVal_unrescaleTestFromUnit hlam v (left_mem_Icc.2 hlam.le),
    invDefVal_unrescaleTestFromUnit hlam v (right_mem_Icc.2 hlam.le), zero_div, div_self hlam.ne']

/-- Fixed-domain rescaled displacement `u(s) = h(lam * s) - s` on `[0, 1]`. -/
def rescaleToUnit (hlam : 0 < lam) (h : BarH2 lam) : BarH2 1 :=
  rescaleTestToUnit hlam h - homogeneousBar zero_lt_one
theorem rescaleToUnit_def (hlam : 0 < lam) (h : BarH2 lam) :
    rescaleToUnit hlam h = rescaleTestToUnit hlam h - homogeneousBar zero_lt_one := by rfl
@[simp, grind =]
theorem invDefVal_rescaleToUnit (hlam : 0 < lam) (h : BarH2 lam) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    invDefVal zero_lt_one (rescaleToUnit hlam h) s = invDefVal hlam h (lam * s) - s := by
  rw [rescaleToUnit_def, invDefVal_sub, invDefVal_rescaleTestToUnit hlam h hs,
    invDefVal_homogeneousBar zero_lt_one hs, div_one]
@[simp, grind =]
theorem invDefStrain_rescaleToUnit (hlam : 0 < lam) (h : BarH2 lam) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    invDefStrain zero_lt_one (rescaleToUnit hlam h) s =
      lam * invDefStrain hlam h (lam * s) - 1 := by
  rw [rescaleToUnit_def, invDefStrain_sub, invDefStrain_rescaleTestToUnit hlam h hs,
    invDefStrain_homogeneousBar zero_lt_one s, div_one]
theorem invDefCurv_rescaleToUnit_ae (hlam : 0 < lam) (h : BarH2 lam) :
    invDefCurv (rescaleToUnit hlam h) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun s ↦ lam ^ 2 * invDefCurv h (lam * s) := by
  have hneg := invDefCurv_smul_ae (-1 : ℝ) (homogeneousBar zero_lt_one); rw [neg_one_smul] at hneg
  have hadd := invDefCurv_add_ae (rescaleTestToUnit hlam h) (-homogeneousBar zero_lt_one)
  rw [← sub_eq_add_neg, ← rescaleToUnit_def] at hadd
  filter_upwards [hadd, invDefCurv_rescaleTestToUnit_ae hlam h, hneg,
    invDefCurv_homogeneousBar_ae zero_lt_one] with s hs1 hs2 hs3 hs0
  rw [hs1, hs2, hs3, hs0, mul_zero, add_zero]
@[simp, grind =]
theorem rescaleToUnit_homogeneousBar (hlam : 0 < lam) :
    rescaleToUnit hlam (homogeneousBar hlam) = 0 :=
  invDefVal_injective zero_lt_one fun s hs ↦ by
    rw [invDefVal_rescaleToUnit hlam _ hs,
      invDefVal_homogeneousBar hlam ⟨mul_nonneg hlam.le hs.1, by nlinarith [hs.2]⟩,
      mul_div_cancel_left₀ _ hlam.ne', sub_self, invDefVal_zero]

/-- Inverse coordinate map `h(y) = u(y / lam) + y / lam` from `[0, 1]` back to `[0, lam]`. -/
def unrescaleFromUnit (hlam : 0 < lam) (u : BarH2 1) : BarH2 lam :=
  unrescaleTestFromUnit hlam u + homogeneousBar hlam
theorem unrescaleFromUnit_def (hlam : 0 < lam) (u : BarH2 1) :
    unrescaleFromUnit hlam u = unrescaleTestFromUnit hlam u + homogeneousBar hlam := by rfl
@[simp, grind =]
theorem invDefVal_unrescaleFromUnit (hlam : 0 < lam) (u : BarH2 1) {y : ℝ} (hy : y ∈ Icc 0 lam) :
    invDefVal hlam (unrescaleFromUnit hlam u) y =
      invDefVal zero_lt_one u (y / lam) + y / lam := by
  rw [unrescaleFromUnit_def, invDefVal_add, invDefVal_unrescaleTestFromUnit hlam u hy,
    invDefVal_homogeneousBar hlam hy]
@[simp, grind =]
theorem invDefStrain_unrescaleFromUnit (hlam : 0 < lam) (u : BarH2 1) {y : ℝ}
    (hy : y ∈ Icc 0 lam) :
    invDefStrain hlam (unrescaleFromUnit hlam u) y =
      (1 + invDefStrain zero_lt_one u (y / lam)) / lam := by
  rw [unrescaleFromUnit_def, invDefStrain_add, invDefStrain_unrescaleTestFromUnit hlam u hy,
    invDefStrain_homogeneousBar hlam y]; ring
theorem invDefCurv_unrescaleFromUnit_ae (hlam : 0 < lam) (u : BarH2 1) :
    invDefCurv (unrescaleFromUnit hlam u) =ᵐ[volume.restrict (Ioo 0 lam)]
      fun y ↦ (1 / lam) ^ 2 * invDefCurv u (y / lam) := by
  have hadd := invDefCurv_add_ae (unrescaleTestFromUnit hlam u) (homogeneousBar hlam)
  rw [← unrescaleFromUnit_def] at hadd
  filter_upwards [hadd, invDefCurv_unrescaleTestFromUnit_ae hlam u,
    invDefCurv_homogeneousBar_ae hlam] with y hs1 hs2 hs3
  rw [hs1, hs2, hs3, add_zero]
@[simp, grind =]
theorem unrescaleFromUnit_rescaleToUnit (hlam : 0 < lam) (h : BarH2 lam) :
    unrescaleFromUnit hlam (rescaleToUnit hlam h) = h :=
  invDefVal_injective hlam fun y hy ↦ by
    rw [invDefVal_unrescaleFromUnit hlam _ hy,
      invDefVal_rescaleToUnit hlam _ ⟨div_nonneg hy.1 hlam.le, (div_le_one hlam).2 hy.2⟩,
      mul_div_cancel₀ _ hlam.ne', sub_add_cancel]
@[simp, grind =]
theorem rescaleToUnit_unrescaleFromUnit (hlam : 0 < lam) (u : BarH2 1) :
    rescaleToUnit hlam (unrescaleFromUnit hlam u) = u :=
  invDefVal_injective zero_lt_one fun s hs ↦ by
    rw [invDefVal_rescaleToUnit hlam _ hs,
      invDefVal_unrescaleFromUnit hlam _ ⟨mul_nonneg hlam.le hs.1, by nlinarith [hs.2]⟩,
      mul_div_cancel_left₀ _ hlam.ne', add_sub_cancel_right]

/-- Rescaled admissible set `{u ∈ H²(0, 1) ∩ H¹_0(0, 1) : 1 + u'(s) ≥ 0 on [0, 1]}`. -/
def rescaledAdmissibleSet : Set (BarH2 1) :=
  {u | u ∈ testSubmodule zero_lt_one ∧ ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + invDefStrain zero_lt_one u s}
theorem rescaledAdmissibleSet_def : rescaledAdmissibleSet = {u | u ∈ testSubmodule zero_lt_one ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + invDefStrain zero_lt_one u s} := by rfl
@[grind =]
theorem mem_rescaledAdmissibleSet_iff (u : BarH2 1) :
    u ∈ rescaledAdmissibleSet ↔ u ∈ testSubmodule zero_lt_one ∧
      ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ 1 + invDefStrain zero_lt_one u s := by rfl
theorem rescaleToUnit_mem_rescaledAdmissibleSet_iff (hlam : 0 < lam) (h : BarH2 lam) :
    rescaleToUnit hlam h ∈ rescaledAdmissibleSet ↔ h ∈ admissibleSet hlam := by
  rw [mem_rescaledAdmissibleSet_iff, mem_testSubmodule_iff, mem_admissibleSet_iff,
    invDefVal_rescaleToUnit hlam h (left_mem_Icc.2 zero_le_one),
    invDefVal_rescaleToUnit hlam h (right_mem_Icc.2 zero_le_one),
    mul_zero, sub_zero, mul_one, sub_eq_zero]
  refine ⟨fun ⟨⟨h0, hl⟩, hnn⟩ ↦ ⟨h0, hl, fun y hy ↦ ?_⟩,
    fun ⟨h0, hl, hnn⟩ ↦ ⟨⟨h0, hl⟩, fun s hs ↦ ?_⟩⟩
  · have hyl : y / lam ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.1 hlam.le, (div_le_one hlam).2 hy.2⟩
    have h1 := hnn (y / lam) hyl
    rw [invDefStrain_rescaleToUnit hlam h hyl, mul_div_cancel₀ _ hlam.ne', add_sub_cancel] at h1
    exact nonneg_of_mul_nonneg_right h1 hlam
  · rw [invDefStrain_rescaleToUnit hlam h hs, add_sub_cancel]
    exact mul_nonneg hlam.le (hnn (lam * s) ⟨mul_nonneg hlam.le hs.1, by nlinarith [hs.2]⟩)
theorem unrescaleFromUnit_mem_admissibleSet_iff (hlam : 0 < lam) (u : BarH2 1) :
    unrescaleFromUnit hlam u ∈ admissibleSet hlam ↔ u ∈ rescaledAdmissibleSet := by
  rw [← rescaleToUnit_mem_rescaledAdmissibleSet_iff hlam (unrescaleFromUnit hlam u),
    rescaleToUnit_unrescaleFromUnit]

/-- Rescaled broken set `B_u = {s ∈ [0, 1] : 1 + u'(s) = 0}`. -/
def rescaledBrokenSet (u : BarH2 1) : Set ℝ :=
  {s ∈ Icc (0 : ℝ) 1 | 1 + invDefStrain zero_lt_one u s = 0}
theorem rescaledBrokenSet_def (u : BarH2 1) :
    rescaledBrokenSet u = {s ∈ Icc (0 : ℝ) 1 | 1 + invDefStrain zero_lt_one u s = 0} := by rfl
@[grind =]
theorem mem_rescaledBrokenSet_iff (u : BarH2 1) (s : ℝ) :
    s ∈ rescaledBrokenSet u ↔ s ∈ Icc (0 : ℝ) 1 ∧ 1 + invDefStrain zero_lt_one u s = 0 := by rfl
theorem measurableSet_rescaledBrokenSet (u : BarH2 1) : MeasurableSet (rescaledBrokenSet u) :=
  measurableSet_Icc.inter (isClosed_eq ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)).add
      (continuous_invDefStrain zero_lt_one u)) continuous_const).measurableSet
theorem mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet (hlam : 0 < lam) (h : BarH2 lam) (s : ℝ) :
    s ∈ rescaledBrokenSet (rescaleToUnit hlam h) ↔ lam * s ∈ brokenSet hlam h := by
  rw [mem_rescaledBrokenSet_iff, mem_brokenSet_iff]
  refine ⟨fun ⟨hs, h0⟩ ↦ ?_, fun ⟨hls, h0⟩ ↦ ?_⟩
  · rw [invDefStrain_rescaleToUnit hlam h hs, add_sub_cancel, mul_eq_zero] at h0
    exact ⟨⟨mul_nonneg hlam.le hs.1, by nlinarith [hs.2]⟩, h0.resolve_left hlam.ne'⟩
  · have hs : s ∈ Icc (0 : ℝ) 1 := ⟨nonneg_of_mul_nonneg_right hls.1 hlam, by nlinarith [hls.2]⟩
    exact ⟨hs, by rw [invDefStrain_rescaleToUnit hlam h hs, h0, mul_zero]; ring⟩

/-- Rescaled first-variation functional
`∫_0^1 (ε^2 u'' φ'' + lam^3 S*((1 + u') / lam) φ') ds` on `BarH2 1`. -/
def rescaledFirstVariation (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) (u φ : BarH2 1) : ℝ :=
  ∫ s in (0 : ℝ)..1, (ε ^ 2 * invDefCurv u s * invDefCurv φ s +
      lam ^ 3 * invStress W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
        invDefStrain zero_lt_one φ s)
theorem rescaledFirstVariation_def (ε : ℝ) (W_star : ℝ → ℝ) (lam : ℝ) (u φ : BarH2 1) :
    rescaledFirstVariation ε W_star lam u φ = ∫ s in (0 : ℝ)..1,
        (ε ^ 2 * invDefCurv u s * invDefCurv φ s +
          lam ^ 3 * invStress W_star ((1 + invDefStrain zero_lt_one u s) / lam) *
            invDefStrain zero_lt_one φ s) := by rfl

/-- Exact scaling relation between the rescaled first variation on `[0, 1]` and `firstVariation` on
`[0, lam]`: `rescaledFirstVariation ε W_star lam u φ = lam ^ 3 * firstVariation ...`. -/
theorem rescaledFirstVariation_eq (ε : ℝ) (W_star : ℝ → ℝ) (hlam : 0 < lam) (u φ : BarH2 1) :
    rescaledFirstVariation ε W_star lam u φ =
      lam ^ 3 * firstVariation ε W_star hlam (unrescaleFromUnit hlam u)
        (unrescaleTestFromUnit hlam φ) := by
  let h := unrescaleFromUnit hlam u
  let ψ := unrescaleTestFromUnit hlam φ
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun y ↦ ε ^ 2 * invDefCurv h y * invDefCurv ψ y +
      invStress W_star (invDefStrain hlam h y) * invDefStrain hlam ψ y) hlam.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  rw [firstVariation_def, show (∫ y in (0 : ℝ)..lam, (ε ^ 2 * invDefCurv h y * invDefCurv ψ y +
        invStress W_star (invDefStrain hlam h y) * invDefStrain hlam ψ y)) =
      lam * ∫ s in (0 : ℝ)..1, (ε ^ 2 * invDefCurv h (lam * s) * invDefCurv ψ (lam * s) +
          invStress W_star (invDefStrain hlam h (lam * s)) * invDefStrain hlam ψ (lam * s)) by
    rw [hcomp, mul_inv_cancel_left₀ hlam.ne'],
    ← mul_assoc, ← intervalIntegral.integral_const_mul, rescaledFirstVariation_def]
  refine intervalIntegral_congr_Ioo zero_le_one ?_
  have hmp : MeasurePreserving (fun s : ℝ ↦ lam * s) (volume.restrict (Ioo (0 : ℝ) 1))
      (ENNReal.ofReal lam⁻¹ • volume.restrict (Ioo 0 lam)) := by
    simpa only [mul_one] using measurePreserving_mul_left_Ioo (b := (1 : ℝ)) hlam
  have hae_h := hmp.quasiMeasurePreserving.ae_eq_comp
    ((invDefCurv_unrescaleFromUnit_ae hlam u).filter_mono (Measure.ae_smul_measure_le _))
  have hae_ψ := hmp.quasiMeasurePreserving.ae_eq_comp
    ((invDefCurv_unrescaleTestFromUnit_ae hlam φ).filter_mono (Measure.ae_smul_measure_le _))
  filter_upwards [hae_h, hae_ψ, ae_restrict_mem measurableSet_Ioo] with s hch hcψ hsIoo
  have hslam : lam * s ∈ Icc 0 lam := ⟨mul_nonneg hlam.le hsIoo.1.le, by nlinarith [hsIoo.2]⟩
  dsimp only [Function.comp_apply] at hch hcψ; rw [mul_div_cancel_left₀ _ hlam.ne'] at hch hcψ
  dsimp only [h, ψ] at hch hcψ ⊢
  rw [hch, hcψ, invDefStrain_unrescaleFromUnit hlam u hslam,
    invDefStrain_unrescaleTestFromUnit hlam φ hslam, mul_div_cancel_left₀ _ hlam.ne']
  field_simp [hlam.ne']

/-- **Rescaled Euler–Lagrange equation (unrescaled multiplier)**: when `(h, μ)` solves
`IsMeasureEquilibrium` and `μ` has nonnegative integrable density `μ_h` on `brokenSet hlam h`,
the rescaled displacement `u = rescaleToUnit hlam h` with unrescaled pullback
`μ_u(s) = μ_h(lam * s)` satisfies
`rescaledFirstVariation ε W_star lam u φ = lam ^ 3 * ∫_{B_u} {μ_u φ' + ζ (1 + u')} ds`
for every `φ ∈ testSubmodule zero_lt_one` and `ζ : ℝ → ℝ`. -/
theorem rescaled_measure_eulerLagrange {ε : ℝ} {W_star : ℝ → ℝ} (hlam : 0 < lam)
    {h : BarH2 lam} {μ : Measure ℝ} {μ_h : ℝ → ℝ}
    (hμ_nonneg : ∀ y ∈ brokenSet hlam h, 0 ≤ μ_h y)
    (hμ_int : IntegrableOn μ_h (brokenSet hlam h) volume)
    (hμ_dens : μ.restrict (brokenSet hlam h) =
      (volume.restrict (brokenSet hlam h)).withDensity (fun y ↦ ENNReal.ofReal (μ_h y)))
    (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {φ : BarH2 1} (hφ : φ ∈ testSubmodule zero_lt_one) (ζ : ℝ → ℝ) :
    rescaledFirstVariation ε W_star lam (rescaleToUnit hlam h) φ =
      lam ^ 3 * ∫ s in rescaledBrokenSet (rescaleToUnit hlam h),
        ((fun t ↦ μ_h (lam * t)) s * invDefStrain zero_lt_one φ s +
          ζ s * (1 + invDefStrain zero_lt_one (rescaleToUnit hlam h) s)) := by
  let u := rescaleToUnit hlam h
  let ψ := unrescaleTestFromUnit hlam φ
  have hfv := ((isMeasureEquilibrium_def ε W_star hlam h μ).1 hm).2.2.2.2 ψ
    ((unrescaleTestFromUnit_mem_testSubmodule_iff hlam φ).1 hφ)
  have hdens : ∫ y in brokenSet hlam h, invDefStrain hlam ψ y ∂μ =
      ∫ y in brokenSet hlam h, μ_h y * invDefStrain hlam ψ y := by
    rw [hμ_dens, integral_withDensity_eq_integral_toReal_smul₀
      (f := fun y ↦ ENNReal.ofReal (μ_h y))
      (ENNReal.measurable_ofReal.comp_aemeasurable hμ_int.aemeasurable)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun (measurableSet_brokenSet hlam h) fun y hy ↦ by
      rw [ENNReal.toReal_ofReal (hμ_nonneg y hy), smul_eq_mul]
  have hset_int : ∫ y in brokenSet hlam h, μ_h y * invDefStrain hlam ψ y =
      ∫ y in (0 : ℝ)..lam, (brokenSet hlam h).indicator
        (fun t ↦ μ_h t * invDefStrain hlam ψ t) y := by
    rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator (measurableSet_brokenSet hlam h),
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume lam] with y hne0 hnel
    by_cases hyB : y ∈ brokenSet hlam h
    · have hyIoo : y ∈ Ioo 0 lam :=
        ⟨lt_of_le_of_ne (mem_brokenSet_iff hlam h y |>.1 hyB).1.1 hne0.symm,
          lt_of_le_of_ne (mem_brokenSet_iff hlam h y |>.1 hyB).1.2 hnel⟩
      simp [hyB, hyIoo]
    · by_cases hyIoo : y ∈ Ioo 0 lam <;> simp [hyB, hyIoo]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
    (fun y ↦ (brokenSet hlam h).indicator (fun t ↦ μ_h t * invDefStrain hlam ψ t) y) hlam.ne'
  rw [mul_zero, mul_one, smul_eq_mul] at hcomp
  have hunit : ∫ s in (0 : ℝ)..1,
      (brokenSet hlam h).indicator (fun t ↦ μ_h t * invDefStrain hlam ψ t) (lam * s) =
      (1 / lam) * ∫ s in rescaledBrokenSet u,
        ((fun t ↦ μ_h (lam * t)) s * invDefStrain zero_lt_one φ s +
          ζ s * (1 + invDefStrain zero_lt_one u s)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_indicator (measurableSet_rescaledBrokenSet u),
      ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume (1 : ℝ)] with s hne0 hne1
    by_cases hsB : s ∈ rescaledBrokenSet u
    · obtain ⟨hsIcc, hs0⟩ := (mem_rescaledBrokenSet_iff u s).1 hsB
      have hsIoo : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hsIcc.1 hne0.symm, lt_of_le_of_ne hsIcc.2 hne1⟩
      have hlsB := (mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet hlam h s).1 hsB
      simp only [hsIoo, hsB, hlsB, indicator_of_mem, hs0, mul_zero, add_zero]
      dsimp only [ψ]
      rw [invDefStrain_unrescaleTestFromUnit hlam φ ((mem_brokenSet_iff hlam h _).1 hlsB).1,
        mul_div_cancel_left₀ _ hlam.ne']; ring
    · have hlsB : lam * s ∉ brokenSet hlam h := fun hm' ↦
        hsB ((mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet hlam h s).2 hm')
      by_cases hsIoo : s ∈ Ioo (0 : ℝ) 1 <;> simp [hsB, hlsB, hsIoo]
  rw [rescaledFirstVariation_eq ε W_star hlam u φ, unrescaleFromUnit_rescaleToUnit]
  change lam ^ 3 * firstVariation ε W_star hlam h ψ = _
  rw [hfv, hdens, hset_int, show (∫ y in (0 : ℝ)..lam,
      (brokenSet hlam h).indicator (fun t ↦ μ_h t * invDefStrain hlam ψ t) y) =
      lam * ∫ s in (0 : ℝ)..1,
        (brokenSet hlam h).indicator (fun t ↦ μ_h t * invDefStrain hlam ψ t) (lam * s) by
    rw [hcomp, mul_inv_cancel_left₀ hlam.ne'], hunit]
  dsimp only [u]; field_simp [hlam.ne']

/-- **Normalized rescaled Euler–Lagrange equation (`\eqref{uEL}`)**: when `(h, μ)` solves
`IsMeasureEquilibrium` and `μ` has nonnegative integrable density `μ_h` on `brokenSet hlam h`,
rescaling the multiplier by `μ_tilde s := μ_h (lam * s) / lam` absorbs one `1 / lam` Jacobian
factor and gives the literal `lam ^ 4` prefactor of `\eqref{uEL}` together with `0 ≤ μ_tilde s`
and `μ_tilde s * (1 + u'(s)) = 0` on `rescaledBrokenSet (rescaleToUnit hlam h)` (holding for any
variation `ζ_u : ℝ → ℝ`, in particular `s ↦ ζ (lam * s)`). -/
theorem rescaled_measure_eulerLagrange_normalized {ε : ℝ} {W_star : ℝ → ℝ} (hlam : 0 < lam)
    {h : BarH2 lam} {μ : Measure ℝ} {μ_h : ℝ → ℝ}
    (hμ_nonneg : ∀ y ∈ brokenSet hlam h, 0 ≤ μ_h y)
    (hμ_int : IntegrableOn μ_h (brokenSet hlam h) volume)
    (hμ_dens : μ.restrict (brokenSet hlam h) =
      (volume.restrict (brokenSet hlam h)).withDensity (fun y ↦ ENNReal.ofReal (μ_h y)))
    (hm : IsMeasureEquilibrium ε W_star hlam h μ)
    {φ : BarH2 1} (hφ : φ ∈ testSubmodule zero_lt_one) (ζ_u : ℝ → ℝ) :
    let u := rescaleToUnit hlam h
    let μ_tilde : ℝ → ℝ := fun s ↦ μ_h (lam * s) / lam
    rescaledFirstVariation ε W_star lam u φ =
      lam ^ 4 * ∫ s in rescaledBrokenSet u,
        (μ_tilde s * invDefStrain zero_lt_one φ s +
          ζ_u s * (invDefStrain zero_lt_one u s + 1)) ∧
    ∀ s ∈ rescaledBrokenSet u,
      0 ≤ μ_tilde s ∧ μ_tilde s * (1 + invDefStrain zero_lt_one u s) = 0 := by
  intro u μ_tilde
  refine ⟨?_, fun s hsB ↦ ?_⟩
  · dsimp only [u]
    have h3 := rescaled_measure_eulerLagrange hlam hμ_nonneg hμ_int hμ_dens hm hφ (fun _ ↦ 0)
    have hcongr : ∫ s in rescaledBrokenSet (rescaleToUnit hlam h),
        ((fun t ↦ μ_h (lam * t)) s * invDefStrain zero_lt_one φ s +
          (0 : ℝ) * (1 + invDefStrain zero_lt_one (rescaleToUnit hlam h) s)) =
        lam * ∫ s in rescaledBrokenSet (rescaleToUnit hlam h),
          (μ_tilde s * invDefStrain zero_lt_one φ s +
            ζ_u s * (invDefStrain zero_lt_one (rescaleToUnit hlam h) s + 1)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun
        (measurableSet_rescaledBrokenSet (rescaleToUnit hlam h)) fun s hsB ↦ ?_
      have hs0 := ((mem_rescaledBrokenSet_iff (rescaleToUnit hlam h) s).1 hsB).2
      have hadd0 : invDefStrain zero_lt_one (rescaleToUnit hlam h) s + 1 = 0 := by linarith
      rw [hs0, hadd0]
      change μ_h (lam * s) * invDefStrain zero_lt_one φ s + (0 : ℝ) * 0 =
        lam * ((μ_h (lam * s) / lam) * invDefStrain zero_lt_one φ s + ζ_u s * 0)
      calc μ_h (lam * s) * invDefStrain zero_lt_one φ s + (0 : ℝ) * 0
          = μ_h (lam * s) * invDefStrain zero_lt_one φ s := by ring
        _ = lam * (μ_h (lam * s) / lam) * invDefStrain zero_lt_one φ s := by
            rw [mul_div_cancel₀ _ hlam.ne']
        _ = lam * ((μ_h (lam * s) / lam) * invDefStrain zero_lt_one φ s + ζ_u s * 0) := by ring
    rw [h3, hcongr]
    ring
  · have hlsB := (mem_rescaledBrokenSet_iff_lam_mul_mem_brokenSet hlam h s).1 hsB
    have hs0 := ((mem_rescaledBrokenSet_iff u s).1 hsB).2
    exact ⟨div_nonneg (hμ_nonneg (lam * s) hlsB) hlam.le, by rw [hs0, mul_zero]⟩

/-- **Kuhn–Tucker complementarity conditions**: for `u ∈ rescaledAdmissibleSet` and any multiplier
`μ_u ≥ 0` supported in `rescaledBrokenSet u`, `0 ≤ μ_u(s)`, `0 ≤ 1 + u'(s)`, and
`μ_u(s) * (1 + u'(s)) = 0` hold at every `s ∈ [0, 1]`. -/
theorem rescaled_kuhn_tucker_complementarity {u : BarH2 1} (hu : u ∈ rescaledAdmissibleSet)
    {μ_u : ℝ → ℝ} (hμ_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ_u s)
    (hμ_supp : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ rescaledBrokenSet u → μ_u s = 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ μ_u s ∧ 0 ≤ 1 + invDefStrain zero_lt_one u s ∧
      μ_u s * (1 + invDefStrain zero_lt_one u s) = 0 := fun s hs ↦ by
  refine ⟨hμ_nonneg s hs, ((mem_rescaledAdmissibleSet_iff u).1 hu).2 s hs, ?_⟩
  by_cases hsB : s ∈ rescaledBrokenSet u
  · rw [((mem_rescaledBrokenSet_iff u s).1 hsB).2, mul_zero]
  · rw [hμ_supp s hs hsB, zero_mul]

end RescaledCoordinates

/-! ### 2. Fundamental Domain `[0, 1/n]` and `2/n`-Periodic Odd/Even Extensions -/

section PeriodicExtensions

/-- `2/n`-periodic odd extension of a function `f` defined on `[0, 1/n]` (`1 ≤ n`) to `ℝ` via
reflection across `1/n`. -/
def oddPeriodicExt (n : ℕ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  let L : ℝ := 1 / n; let r : ℝ := Int.fract (s / (2 * L)) * (2 * L)
  if r ≤ L then f r else -f (2 * L - r)
theorem oddPeriodicExt_def (n : ℕ) (f : ℝ → ℝ) (s : ℝ) : oddPeriodicExt n f s =
      let L : ℝ := 1 / n; let r : ℝ := Int.fract (s / (2 * L)) * (2 * L)
      if r ≤ L then f r else -f (2 * L - r) := by rfl

/-- `2/n`-periodic even extension of a function `g` defined on `[0, 1/n]` (`1 ≤ n`) to `ℝ` via
reflection across `1/n`. -/
def evenPeriodicExt (n : ℕ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  let L : ℝ := 1 / n; let r : ℝ := Int.fract (s / (2 * L)) * (2 * L)
  if r ≤ L then g r else g (2 * L - r)
theorem evenPeriodicExt_def (n : ℕ) (g : ℝ → ℝ) (s : ℝ) : evenPeriodicExt n g s =
      let L : ℝ := 1 / n; let r : ℝ := Int.fract (s / (2 * L)) * (2 * L)
      if r ≤ L then g r else g (2 * L - r) := by rfl
private lemma fract_rescale_eq_of_mem_Ico {T s : ℝ} (hT : 0 < T) (hs0 : 0 ≤ s) (hsT : s < T) :
    Int.fract (s / T) * T = s := by
  rw [Int.fract_eq_self.2 ⟨div_nonneg hs0 hT.le, (div_lt_one hT).2 hsT⟩, div_mul_cancel₀ _ hT.ne']

/-- On the fundamental domain `[0, 1/n]`, `oddPeriodicExt n f` agrees with `f`. -/
theorem oddPeriodicExt_eq_on_fundamental {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / n)) : oddPeriodicExt n f s = f s := by
  have hL : (0 : ℝ) < 1 / n := one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn))
  rw [oddPeriodicExt_def]; dsimp only
  rw [fract_rescale_eq_of_mem_Ico (by linarith) hs.1 (by linarith [hs.2]),
    ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot]

/-- `oddPeriodicExt n f` is `2/n`-periodic on `ℝ`. -/
theorem oddPeriodicExt_periodic {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) (s : ℝ) :
    oddPeriodicExt n f (s + 2 / n) = oddPeriodicExt n f s := by
  have hLne : (1 : ℝ) / n ≠ 0 := (one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn))).ne'
  rw [oddPeriodicExt_def, oddPeriodicExt_def]; dsimp only
  rw [show (s + 2 / (n : ℝ)) / (2 * (1 / (n : ℝ))) = s / (2 * (1 / (n : ℝ))) + 1 by
    field_simp [hLne], Int.fract_add_one]

/-- Reflection anti-symmetry across `1/n`: for `f` vanishing at `0` and `1/n`,
`oddPeriodicExt n f (2 / n - s) = -oddPeriodicExt n f s`. -/
theorem oddPeriodicExt_reflect {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hfL : f (1 / n) = 0) (s : ℝ) :
    oddPeriodicExt n f (2 / n - s) = -oddPeriodicExt n f s := by
  let L : ℝ := 1 / n
  have hL : 0 < L := one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn))
  have h2L : 0 < 2 * L := by linarith
  let x : ℝ := s / (2 * L)
  have hx_sub : (2 / (n : ℝ) - s) / (2 * L) = 1 - x := by dsimp [x, L]; field_simp [hL.ne']
  rw [oddPeriodicExt_def, oddPeriodicExt_def]
  change (if Int.fract ((2 / (n : ℝ) - s) / (2 * L)) * (2 * L) ≤ L
    then f (Int.fract ((2 / (n : ℝ) - s) / (2 * L)) * (2 * L))
    else -f (2 * L - Int.fract ((2 / (n : ℝ) - s) / (2 * L)) * (2 * L))) =
    -(if Int.fract x * (2 * L) ≤ L then f (Int.fract x * (2 * L))
      else -f (2 * L - Int.fract x * (2 * L)))
  rw [hx_sub]
  rcases eq_or_lt_of_le (Int.fract_nonneg x) with hfx0 | hfx_pos
  · obtain ⟨k, hk⟩ := Int.fract_eq_zero_iff.1 hfx0.symm
    have h1x : Int.fract (1 - x) = 0 := Int.fract_eq_zero_iff.2 ⟨1 - k, by push_cast; linarith⟩
    rw [← hfx0, h1x, zero_mul, ite_eq_left_iff.mpr fun hnot ↦ absurd hL.le hnot, hf0, neg_zero]
  · have h1x : Int.fract (1 - x) = 1 - Int.fract x :=
      Int.fract_eq_iff.2 ⟨sub_nonneg.2 (Int.fract_lt_one x).le, by linarith,
        -⌊x⌋, by have hsf := Int.self_sub_floor x; push_cast; linarith⟩
    rw [h1x]; set r := Int.fract x * (2 * L)
    have hr_lt : r < 2 * L := mul_lt_of_lt_one_left h2L (Int.fract_lt_one x)
    rw [show (1 - Int.fract x) * (2 * L) = 2 * L - r by dsimp [r]; ring]
    rcases lt_trichotomy r L with hrL | hr_eq | hrL
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (by linarith),
        ite_eq_left_iff.mpr fun hnot ↦ absurd hrL.le hnot, show 2 * L - (2 * L - r) = r by ring]
    · rw [hr_eq, show 2 * L - L = L by ring,
        ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot, hfL, neg_zero]; simp
    · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (by linarith : 2 * L - r ≤ L) hnot,
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.2 hrL), neg_neg]
@[simp, grind =]
theorem oddPeriodicExt_zero {n : ℕ} (hn : 1 ≤ n) (f : ℝ → ℝ) : oddPeriodicExt n f 0 = f 0 :=
  oddPeriodicExt_eq_on_fundamental hn f
    ⟨le_rfl, (one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn))).le⟩

/-- At the right endpoint `s = 1`, `oddPeriodicExt n f 1 = 0` for every `n ≥ 1` whenever
`f 0 = 0` and `f (1 / n) = 0`. -/
theorem oddPeriodicExt_one {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hfL : f (1 / n) = 0) : oddPeriodicExt n f 1 = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.succ_le_iff.1 hn)
  have hLne : (1 : ℝ) / n ≠ 0 := (one_div_pos.2 hn_pos).ne'
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [oddPeriodicExt_def]
    change (if Int.fract ((1 : ℝ) / (2 * (1 / ((k + k : ℕ) : ℝ)))) *
        (2 * (1 / ((k + k : ℕ) : ℝ))) ≤ 1 / ((k + k : ℕ) : ℝ) then f _ else _) = 0
    rw [show (1 : ℝ) / (2 * (1 / ((k + k : ℕ) : ℝ))) = (k : ℝ) by
      push_cast; field_simp [hLne]; ring, Int.fract_natCast, zero_mul,
      ite_eq_left_iff.mpr fun hnot ↦ absurd (one_div_pos.2 hn_pos).le hnot, hf0]
  · rw [oddPeriodicExt_def]
    change (if Int.fract ((1 : ℝ) / (2 * (1 / ((2 * k + 1 : ℕ) : ℝ)))) *
        (2 * (1 / ((2 * k + 1 : ℕ) : ℝ))) ≤ 1 / ((2 * k + 1 : ℕ) : ℝ) then f _ else _) = 0
    rw [show (1 : ℝ) / (2 * (1 / ((2 * k + 1 : ℕ) : ℝ))) = (k : ℝ) + 1 / 2 by
      push_cast; field_simp [hLne], show Int.fract ((k : ℝ) + 1 / 2) = 1 / 2 by
        rw [add_comm, Int.fract_add_natCast, Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩],
      show (1 / 2 : ℝ) * (2 * (1 / ((2 * k + 1 : ℕ) : ℝ))) = 1 / ((2 * k + 1 : ℕ) : ℝ) by ring,
      ite_eq_left_iff.mpr fun hnot ↦ absurd le_rfl hnot, hfL]
theorem evenPeriodicExt_eq_on_fundamental {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) (1 / n)) : evenPeriodicExt n g s = g s := by
  have hL : (0 : ℝ) < 1 / n := one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn))
  rw [evenPeriodicExt_def]; dsimp only
  rw [fract_rescale_eq_of_mem_Ico (by linarith) hs.1 (by linarith [hs.2]),
    ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot]
theorem evenPeriodicExt_periodic {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) (s : ℝ) :
    evenPeriodicExt n g (s + 2 / n) = evenPeriodicExt n g s := by
  have hLne : (1 : ℝ) / n ≠ 0 := (one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn))).ne'
  rw [evenPeriodicExt_def, evenPeriodicExt_def]; dsimp only
  rw [show (s + 2 / (n : ℝ)) / (2 * (1 / (n : ℝ))) = s / (2 * (1 / (n : ℝ))) + 1 by
    field_simp [hLne], Int.fract_add_one]

/-- Nonnegativity preservation of `evenPeriodicExt n g`: if `g ≥ 0` on `[0, 1/n]`, then
`evenPeriodicExt n g s ≥ 0` for all `s : ℝ`. -/
theorem evenPeriodicExt_nonneg {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Icc (0 : ℝ) (1 / n), 0 ≤ g s) (s : ℝ) : 0 ≤ evenPeriodicExt n g s := by
  let L : ℝ := 1 / n
  have h2L : 0 < 2 * L := by
    have : 0 < L := one_div_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.1 hn)); linarith
  rw [evenPeriodicExt_def]; dsimp only
  set r := Int.fract (s / (2 * L)) * (2 * L)
  have hr0 : 0 ≤ r := mul_nonneg (Int.fract_nonneg _) h2L.le
  have hr2 : r < 2 * L := mul_lt_of_lt_one_left h2L (Int.fract_lt_one _)
  split_ifs with hrL
  · exact hg r ⟨hr0, hrL⟩
  · exact hg (2 * L - r) ⟨by linarith, by linarith⟩

end PeriodicExtensions

end Papers.arxiv_2512_04479
end
