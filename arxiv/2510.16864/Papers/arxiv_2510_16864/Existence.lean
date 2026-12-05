/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilard Csaba Laszlo, "Solving nonconvex optimization problems via a second order dynamical
system with unbounded damping", arXiv:2510.16864 (v1), https://arxiv.org/abs/2510.16864v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_16864.Defs

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Existence, Uniqueness, and Third-Order Regularity of Strong Global Solutions

Formalization of Section 3 (`Theorem \ref{uniq}` and `Lemma \ref{thirdderiv11}`) of
Szilárd Csaba László,
*Solving nonconvex optimization problems via a second order dynamical system with unbounded damping*
(`arXiv:2510.16864`).

## Main declarations

* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.eq_on_Ici`: any strong global solution
  satisfies the second-order differential equation pointwise everywhere on `[t₀, ∞)`.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.hasDerivAt_and_deriv`: for a strong global
  solution on `[t₀, ∞)`, both `x` and `deriv x` are differentiable at every `t > t₀`.
* `Papers.arxiv_2510_16864.existsUnique_isStrongGlobalSolution`: global existence and uniqueness
  (`Theorem \ref{uniq}`) of strong global solutions on `[t₀, ∞)` for every `t₀ > 0`, `λ > 0`,
  `γ > 0`, and initial data `(u₀, v₀)`.
* `Papers.arxiv_2510_16864.IsStrongGlobalSolution.ae_norm_thirdDeriv_le`: almost-everywhere
  third derivative bound (`Lemma \ref{thirdderiv11}`).

## Source correspondence

* `correctednewsys.tex`, Section 3:
  - `Theorem \ref{uniq}` (lines 302–335): `existsUnique_isStrongGlobalSolution`.
  - `Lemma \ref{thirdderiv11}` (lines 340–378): `IsStrongGlobalSolution.ae_norm_thirdDeriv_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2510_16864

section FirstOrderSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def firstOrderRHS (g : H → ℝ) (t₀ lam gamma : ℝ) (s : ℝ)
    (z : WithLp 2 (H × H)) : WithLp 2 (H × H) :=
  let t : ℝ := t₀ + s
  WithLp.toLp 2 (z.snd, (-(gamma * t / lam)) • z.snd + (-(t ^ 2 / lam)) • gradient g z.fst)

private def firstOrderLip (L t₀ lam gamma : ℝ) (s : ℝ) : ℝ :=
  let t : ℝ := t₀ + s
  Real.sqrt (1 + 2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2)

private lemma firstOrderLip_continuousOn (L t₀ lam gamma : ℝ) :
    ContinuousOn (firstOrderLip L t₀ lam gamma) (Ici 0) := by
  unfold firstOrderLip
  fun_prop

private lemma firstOrderRHS_continuousOn (g : H → ℝ) (t₀ lam gamma : ℝ) (z : WithLp 2 (H × H)) :
    ContinuousOn (fun s ↦ firstOrderRHS g t₀ lam gamma s z) (Ici 0) := by
  unfold firstOrderRHS
  have h1 : Continuous (fun s : ℝ ↦ (z.snd,
      (-(gamma * (t₀ + s) / lam)) • z.snd + (-((t₀ + s) ^ 2 / lam)) • gradient g z.fst)) := by
    refine continuous_const.prodMk ?_
    exact (((continuous_const.mul (continuous_const.add continuous_id)).div_const lam).neg.smul
      continuous_const).add
      ((((continuous_const.add continuous_id).pow 2).div_const lam).neg.smul continuous_const)
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp h1).continuousOn

private lemma norm_firstOrderRHS_sub_le {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) {t₀ lam gamma : ℝ} (hlam : 0 < lam)
    (s : ℝ) (z w : WithLp 2 (H × H)) :
    ‖firstOrderRHS g t₀ lam gamma s z - firstOrderRHS g t₀ lam gamma s w‖ ≤
      firstOrderLip L t₀ lam gamma s * ‖z - w‖ := by
  set t : ℝ := t₀ + s
  have hL0 : 0 ≤ L := hg.nonneg
  have hgrad_lip : ‖gradient g z.fst - gradient g w.fst‖ ≤ L * ‖z.fst - w.fst‖ := by
    rw [gradient_eq_of_hasLipschitzGrad hg, gradient_eq_of_hasLipschitzGrad hg]
    exact hg.lipschitz z.fst w.fst
  have hsq_nonneg : 0 ≤ 1 + 2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2 := by positivity
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, show firstOrderLip L t₀ lam gamma s ^ 2 =
      1 + 2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2 by
        exact Real.sq_sqrt hsq_nonneg,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  have hfst : (firstOrderRHS g t₀ lam gamma s z - firstOrderRHS g t₀ lam gamma s w).fst =
      z.snd - w.snd := rfl
  have hsnd : (firstOrderRHS g t₀ lam gamma s z - firstOrderRHS g t₀ lam gamma s w).snd =
      (-(gamma * t / lam)) • (z.snd - w.snd) +
        (-(t ^ 2 / lam)) • (gradient g z.fst - gradient g w.fst) := by
    change ((-(gamma * t / lam)) • z.snd + (-(t ^ 2 / lam)) • gradient g z.fst) -
      ((-(gamma * t / lam)) • w.snd + (-(t ^ 2 / lam)) • gradient g w.fst) = _
    rw [smul_sub, smul_sub]
    abel
  rw [hfst, hsnd]
  have hsnd_norm :
      ‖(-(gamma * t / lam)) • (z.snd - w.snd) +
        (-(t ^ 2 / lam)) • (gradient g z.fst - gradient g w.fst)‖ ≤
      |gamma * t / lam| * ‖z.snd - w.snd‖ + |t ^ 2 / lam| * (L * ‖z.fst - w.fst‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg]
    gcongr
  have hsnd_sq :
      ‖(-(gamma * t / lam)) • (z.snd - w.snd) +
        (-(t ^ 2 / lam)) • (gradient g z.fst - gradient g w.fst)‖ ^ 2 ≤
      2 * (gamma ^ 2 * t ^ 2 / lam ^ 2) * ‖z.snd - w.snd‖ ^ 2 +
        2 * (L ^ 2 * t ^ 4 / lam ^ 2) * ‖z.fst - w.fst‖ ^ 2 := by
    have hab : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
      nlinarith [sq_nonneg (a - b)]
    have h1 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsnd_norm
    have h2 := hab (|gamma * t / lam| * ‖z.snd - w.snd‖)
      (|t ^ 2 / lam| * (L * ‖z.fst - w.fst‖))
    have h3 : (|gamma * t / lam| * ‖z.snd - w.snd‖) ^ 2 =
        (gamma ^ 2 * t ^ 2 / lam ^ 2) * ‖z.snd - w.snd‖ ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    have h4 : (|t ^ 2 / lam| * (L * ‖z.fst - w.fst‖)) ^ 2 =
        (L ^ 2 * t ^ 4 / lam ^ 2) * ‖z.fst - w.fst‖ ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow]; ring
    linarith
  have hzl : ‖(z - w).fst‖ = ‖z.fst - w.fst‖ := rfl
  have hzr : ‖(z - w).snd‖ = ‖z.snd - w.snd‖ := rfl
  rw [hzl, hzr]
  have hA : 2 * (gamma ^ 2 * t ^ 2 / lam ^ 2) ≤
      2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2 := by
    have : 0 ≤ 2 * (L ^ 2 * t ^ 4) / lam ^ 2 := by positivity
    linarith [show 2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2 =
      2 * (gamma ^ 2 * t ^ 2 / lam ^ 2) + 2 * (L ^ 2 * t ^ 4) / lam ^ 2 by ring]
  have hB : 2 * (L ^ 2 * t ^ 4 / lam ^ 2) ≤
      1 + 2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2 := by
    have : 0 ≤ 1 + 2 * (gamma ^ 2 * t ^ 2) / lam ^ 2 := by positivity
    linarith [show 1 + 2 * (gamma ^ 2 * t ^ 2 + L ^ 2 * t ^ 4) / lam ^ 2 =
      2 * (L ^ 2 * t ^ 4 / lam ^ 2) + (1 + 2 * (gamma ^ 2 * t ^ 2) / lam ^ 2) by ring]
  nlinarith [sq_nonneg ‖z.fst - w.fst‖, sq_nonneg ‖z.snd - w.snd‖]

private lemma eq_of_continuousOn_ae_eq_Ici {E : Type*} [NormedAddCommGroup E]
    {f h : ℝ → E} {t₀ : ℝ} (hf : ContinuousOn f (Ici t₀)) (hh : ContinuousOn h (Ici t₀))
    (hae : ∀ᵐ t ∂volume.restrict (Ici t₀), f t = h t) :
    EqOn f h (Ici t₀) := by
  intro t ht
  by_contra hne
  have hdiff_cont : ContinuousOn (fun s ↦ ‖f s - h s‖) (Ici t₀) := (hf.sub hh).norm
  have hpos : 0 < ‖f t - h t‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hmem_nhds : {s : ℝ | 0 < ‖f s - h s‖} ∈ 𝓝[Ici t₀] t :=
    (hdiff_cont t ht) (Ioi_mem_nhds hpos)
  rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
  obtain ⟨δ, hδ, hsub⟩ := hmem_nhds
  have hIoo_sub : Ioo t (t + δ) ⊆ Metric.ball t δ ∩ Ici t₀ := fun s hs ↦ by
    refine ⟨?_, (mem_Ici.1 ht).trans hs.1.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
    linarith [hs.2]
  have hpos_on : ∀ s ∈ Ioo t (t + δ), f s ≠ h s := fun s hs hEq ↦ by
    have hgt : 0 < ‖f s - h s‖ := hsub (hIoo_sub hs)
    rw [hEq, sub_self, norm_zero] at hgt
    exact lt_irrefl 0 hgt
  have hIoo_Ici : Ioo t (t + δ) ⊆ Ici t₀ := fun s hs ↦ (mem_Ici.1 ht).trans hs.1.le
  have hae_Ioo : ∀ᵐ s ∂volume.restrict (Ioo t (t + δ)), f s = h s :=
    ae_restrict_of_ae_restrict_of_subset hIoo_Ici hae
  have hzero_vol : volume (Ioo t (t + δ)) = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_Ioo
    have hsub_null : Ioo t (t + δ) ⊆ {s | ¬ (s ∈ Ioo t (t + δ) → f s = h s)} := fun s hs h1 ↦
      hpos_on s hs (h1 hs)
    exact measure_mono_null hsub_null (ae_iff.1 hae_Ioo)
  rw [Real.volume_Ioo] at hzero_vol
  have hδ0 : δ ≤ 0 := by
    simpa [sub_eq_add_neg, ENNReal.ofReal_eq_zero] using hzero_vol
  linarith

private lemma hasDerivAt_of_Iic_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {x : ℝ}
    (hleft : HasDerivWithinAt f f' (Iic x) x) (hright : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  have hunion : Iic x ∪ Ici x = univ := Iic_union_Ici
  rw [← hasDerivWithinAt_univ, ← hunion]
  exact hleft.union hright

/-- Any strong global solution of `(λ / t^2) x'' + (γ / t) x' + ∇g(x) = 0` on `[t₀, ∞)` for
`t₀ > 0` and an `L`-smooth objective `g` satisfies the differential equation pointwise everywhere
on `[t₀, ∞)`. -/
theorem IsStrongGlobalSolution.eq_on_Ici {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    ∀ t ∈ Ici t₀,
      (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) = 0 := by
  have hcont_lhs : ContinuousOn
      (fun t ↦ (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t))
      (Ici t₀) := by
    have ht_ne : ∀ t ∈ Ici t₀, t ≠ 0 := fun t ht ↦ (ht₀.trans_le ht).ne'
    have h1 : ContinuousOn (fun t : ℝ ↦ lam / t ^ 2) (Ici t₀) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (ht_ne t ht)
    have h2 : ContinuousOn (fun t : ℝ ↦ gamma / t) (Ici t₀) :=
      continuousOn_const.div continuousOn_id ht_ne
    have h3 : ContinuousOn (fun t ↦ gradient g (x t)) (Ici t₀) := by
      have hgrad_cont : Continuous (gradient g) := by
        have heq : gradient g = grad := funext (gradient_eq_of_hasLipschitzGrad hg)
        rw [heq]
        exact hg.continuous_grad
      exact hgrad_cont.comp_continuousOn hx.absCont.continuousOn
    exact ((h1.smul hx.absCont_secondDeriv.continuousOn).add
      (h2.smul hx.absCont_deriv.continuousOn)).add h3
  exact eq_of_continuousOn_ae_eq_Ici hcont_lhs continuousOn_const hx.ae_eq

/-- Explicit formula for the second derivative of a strong global solution on `[t₀, ∞)`. -/
theorem IsStrongGlobalSolution.secondDeriv_eq {L : ℝ} {g : H → ℝ} {grad : H → H}
    (hg : TauCeti.HasLipschitzGrad L g grad) {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x)
    {t : ℝ} (ht : t ∈ Ici t₀) :
    deriv (deriv x) t =
      (-(gamma * t / lam)) • deriv x t + (-(t ^ 2 / lam)) • gradient g (x t) := by
  have ht_pos : 0 < t := ht₀.trans_le ht
  have heq := hx.eq_on_Ici hg ht₀ t ht
  have hscaled := congrArg (fun w : H ↦ (t ^ 2 / lam) • w) heq
  simp only [smul_add, smul_smul, smul_zero] at hscaled
  have hc1 : (t ^ 2 / lam) * (lam / t ^ 2) = 1 := by field_simp [ht_pos.ne', hlam.ne']
  have hc2 : (t ^ 2 / lam) * (gamma / t) = gamma * t / lam := by field_simp [ht_pos.ne', hlam.ne']
  rw [hc1, hc2, one_smul] at hscaled
  rw [neg_smul, neg_smul]
  apply eq_of_sub_eq_zero
  calc deriv (deriv x) t -
        (-((gamma * t / lam) • deriv x t) + -((t ^ 2 / lam) • gradient g (x t)))
      = deriv (deriv x) t + (gamma * t / lam) • deriv x t + (t ^ 2 / lam) • gradient g (x t) := by
        abel
    _ = 0 := hscaled

end FirstOrderSystem

section FirstOrderSystemFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma hasDerivAt_of_absCont_continuousOn_deriv
    {f : ℝ → H} {t₀ : ℝ} (hfac : IsLocallyAbsContOn t₀ f)
    (hcont : ContinuousOn (deriv f) (Ici t₀)) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt f (deriv f t) t := by
  have hbase : ∀ τ ∈ Ici t₀, f τ = f t₀ + ∫ s in t₀..τ, deriv f s := fun τ hτ ↦ by
    have hftc := (hfac t₀ τ le_rfl hτ).integral_deriv_eq_sub_of_finiteDimensional
    rw [hftc, add_sub_cancel]
  have hprim : HasDerivAt (fun τ ↦ f t₀ + ∫ s in t₀..τ, deriv f s) (deriv f t) t := by
    apply HasDerivAt.const_add
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (by rw [uIcc_of_le ht.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hcont.continuousAt (Ici_mem_nhds ht))
  exact hprim.congr_of_eventuallyEq <|
    Filter.mem_of_superset (Ici_mem_nhds ht) fun τ hτ ↦ hbase τ hτ

private lemma hasDerivWithinAt_of_absCont_continuousOn_deriv
    {f : ℝ → H} {t₀ : ℝ} (hfac : IsLocallyAbsContOn t₀ f)
    (hcont : ContinuousOn (deriv f) (Ici t₀)) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt f (deriv f t) (Ici t₀) t := by
  have hbase : ∀ τ ∈ Ici t₀, f τ = f t₀ + ∫ s in t₀..τ, deriv f s := fun τ hτ ↦ by
    have hftc := (hfac t₀ τ le_rfl hτ).integral_deriv_eq_sub_of_finiteDimensional
    rw [hftc, add_sub_cancel]
  let T : ℝ := t + 1
  have ht_mem : t ∈ Icc t₀ T := ⟨ht, by linarith⟩
  have : Fact (t ∈ Icc t₀ T) := ⟨ht_mem⟩
  have hprim : HasDerivWithinAt (fun τ ↦ f t₀ + ∫ s in t₀..τ, deriv f s)
      (deriv f t) (Icc t₀ T) t := by
    apply HasDerivWithinAt.const_add
    exact intervalIntegral.integral_hasDerivWithinAt_right
      ((hcont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((hcont.mono Icc_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      ((hcont.mono Icc_subset_Ici_self) t ht_mem)
  have hmem : Icc t₀ T ∈ 𝓝[Ici t₀] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici t₀) (Iio_mem_nhds (by dsimp [T]; linarith)))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  exact (hprim.congr (fun τ hτ ↦ hbase τ hτ.1) (hbase t ht)).mono_of_mem_nhdsWithin hmem

/-- For a strong global solution on `[t₀, ∞)` in finite dimension, `x` and `deriv x` are
differentiable at every `t > t₀`. -/
theorem IsStrongGlobalSolution.hasDerivAt_and_deriv
    {g : H → ℝ} {t₀ lam gamma : ℝ} {u₀ v₀ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (deriv x t) t ∧ HasDerivAt (deriv x) (deriv (deriv x) t) t :=
  ⟨hasDerivAt_of_absCont_continuousOn_deriv hx.absCont hx.absCont_deriv.continuousOn ht,
   hasDerivAt_of_absCont_continuousOn_deriv hx.absCont_deriv hx.absCont_secondDeriv.continuousOn ht⟩

/-- **Global existence and uniqueness of strong global solutions (`Theorem \ref{uniq}`)**:
for an `L`-smooth function `g : H → ℝ` on a finite-dimensional real Hilbert space `H` and
parameters `t₀ > 0`, `λ > 0`, `γ > 0`, for every initial state `(u₀, v₀) : H × H` there exists a
strong global solution `x : ℝ → H` on `[t₀, ∞)`, and any two strong global solutions with the same
initial data coincide on `[t₀, ∞)`. -/
theorem existsUnique_isStrongGlobalSolution
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (u₀ v₀ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ y → EqOn y x (Ici t₀) := by
  let F := firstOrderRHS g t₀ lam gamma
  let Lip := firstOrderLip L t₀ lam gamma
  let z₀ : WithLp 2 (H × H) := WithLp.toLp 2 (u₀, v₀)
  obtain ⟨Z, hZ_sol, hZ_uniq⟩ := ODE.existsUnique_isGlobalODESolutionIci (E := WithLp 2 (H × H))
    (f := F) (L := Lip) (firstOrderLip_continuousOn L t₀ lam gamma)
    (firstOrderRHS_continuousOn g t₀ lam gamma)
    (fun s _ u v ↦ norm_firstOrderRHS_sub_le hg hlam s u v) z₀
  let a₀ : H := (-(gamma * t₀ / lam)) • v₀ + (-(t₀ ^ 2 / lam)) • gradient g u₀
  let x : ℝ → H := fun t ↦
    if t₀ ≤ t then (Z (t - t₀)).fst else u₀ + (t - t₀) • v₀ + ((1 / 2 : ℝ) * (t - t₀) ^ 2) • a₀
  let v : ℝ → H := fun t ↦
    if t₀ ≤ t then (Z (t - t₀)).snd else v₀ + (t - t₀) • a₀
  let a : ℝ → H := fun t ↦
    (-(gamma * t / lam)) • v t + (-(t ^ 2 / lam)) • gradient g (x t)
  have hZ_fst_eq : ∀ t ∈ Ici t₀, x t = (Z (t - t₀)).fst := fun t ht ↦ by
    simp [x, mem_Ici.1 ht]
  have hZ_snd_eq : ∀ t ∈ Ici t₀, v t = (Z (t - t₀)).snd := fun t ht ↦ by
    simp [v, mem_Ici.1 ht]
  have hx_t₀ : x t₀ = u₀ := by simp [x, hZ_sol.apply_zero, z₀]
  have hv_t₀ : v t₀ = v₀ := by simp [v, hZ_sol.apply_zero, z₀]
  have ha_t₀ : a t₀ = a₀ := by simp [a, hx_t₀, hv_t₀, a₀]
  have hquad_deriv : ∀ t : ℝ,
      HasDerivAt (fun τ : ℝ ↦ (1 / 2 : ℝ) * (τ - t₀) ^ 2) (t - t₀) t := fun t ↦ by
    have h0 : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const t₀
    have h1 : HasDerivAt (fun τ : ℝ ↦ (τ - t₀) ^ 2) (2 * (t - t₀) ^ (2 - 1) * 1) t := h0.pow 2
    exact (h1.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hx_hasDeriv_Ioi : ∀ t : ℝ, t₀ < t → HasDerivAt x (v t) t := fun t ht ↦ by
    have hZd := hZ_sol.hasDerivAt (sub_pos.2 ht)
    have hshift : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const t₀
    have hZcomp : HasDerivAt (fun τ ↦ Z (τ - t₀)) (F (t - t₀) (Z (t - t₀))) t := by
      simpa [Function.comp_def, one_smul] using hZd.scomp t hshift
    have hfst_d : HasDerivAt (fun τ ↦ (Z (τ - t₀)).fst) ((F (t - t₀) (Z (t - t₀))).fst) t :=
      (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t hZcomp
    have hfeq : (F (t - t₀) (Z (t - t₀))).fst = v t := by
      simp [F, firstOrderRHS, v, ht.le]
    rw [hfeq] at hfst_d
    exact hfst_d.congr_of_eventuallyEq <|
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun τ hτ ↦ hZ_fst_eq τ (mem_Ioi.1 hτ).le
  have hx_hasDeriv_Iio : ∀ t : ℝ, t < t₀ → HasDerivAt x (v t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ u₀ + (τ - t₀) • v₀) v₀ t := by
      simpa using (((hasDerivAt_id' t).sub_const t₀).smul_const v₀).const_add u₀
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * (τ - t₀) ^ 2) • a₀) ((t - t₀) • a₀) t :=
      (hquad_deriv t).smul_const a₀
    have hquad : HasDerivAt
        (fun τ : ℝ ↦ u₀ + (τ - t₀) • v₀ + ((1 / 2 : ℝ) * (τ - t₀) ^ 2) • a₀) (v t) t := by
      have hvt : v₀ + (t - t₀) • a₀ = v t := by simp [v, not_le.2 ht]
      rw [← hvt]
      exact h1.fun_add h2
    exact hquad.congr_of_eventuallyEq <|
      Filter.mem_of_superset (Iio_mem_nhds ht) fun τ hτ ↦ by
        simp [x, not_le.2 (mem_Iio.1 hτ)]
  have hx_hasDeriv_t₀ : HasDerivAt x v₀ t₀ := by
    have hright : HasDerivWithinAt x v₀ (Ici t₀) t₀ := by
      have hZd := hZ_sol.hasDerivWithinAt (mem_Ici.2 le_rfl)
      have hshift : HasDerivWithinAt (fun τ : ℝ ↦ τ - t₀) 1 (Ici t₀) t₀ :=
        ((hasDerivAt_id' t₀).sub_const t₀).hasDerivWithinAt
      have hmap : MapsTo (fun τ : ℝ ↦ τ - t₀) (Ici t₀) (Ici 0) := fun τ hτ ↦
        mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 hτ))
      have hcomp : HasDerivWithinAt (fun τ ↦ Z (τ - t₀)) (F 0 (Z 0)) (Ici t₀) t₀ := by
        simpa [Function.comp_def, one_smul] using hZd.scomp_of_eq t₀ hshift hmap (sub_self t₀).symm
      have hfst : HasDerivWithinAt (fun τ ↦ (Z (τ - t₀)).fst) ((F 0 (Z 0)).fst) (Ici t₀) t₀ :=
        (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t₀ hcomp
      have hval : (F 0 (Z 0)).fst = v₀ := by rw [hZ_sol.apply_zero]; rfl
      rw [hval] at hfst
      exact hfst.congr (fun τ hτ ↦ hZ_fst_eq τ hτ) (hZ_fst_eq t₀ le_rfl)
    have hleft : HasDerivWithinAt x v₀ (Iic t₀) t₀ := by
      have hd_lin := (((hasDerivAt_id' t₀).sub_const t₀).smul_const v₀).const_add u₀
      have h1 : HasDerivWithinAt (fun τ : ℝ ↦ u₀ + (τ - t₀) • v₀) v₀ (Iic t₀) t₀ :=
        hd_lin.hasDerivWithinAt.congr_deriv (by simp)
      have h2 : HasDerivWithinAt (fun τ : ℝ ↦ ((1 / 2 : ℝ) * (τ - t₀) ^ 2) • a₀) (0 : H)
          (Iic t₀) t₀ := by
        simpa [sub_self] using ((hquad_deriv t₀).smul_const a₀).hasDerivWithinAt
      have hsum : HasDerivWithinAt
          (fun τ : ℝ ↦ u₀ + (τ - t₀) • v₀ + ((1 / 2 : ℝ) * (τ - t₀) ^ 2) • a₀) v₀ (Iic t₀) t₀ := by
        simpa using h1.fun_add h2
      refine hsum.congr (fun τ hτ ↦ ?_) ?_
      · rcases eq_or_lt_of_le (mem_Iic.1 hτ) with rfl | hlt
        · simp [x, hZ_sol.apply_zero, z₀]
        · simp [x, not_le.2 hlt]
      · simp [x, hZ_sol.apply_zero, z₀]
    exact hasDerivAt_of_Iic_Ici hleft hright
  have hderiv_x_all : deriv x = v := by
    ext t
    rcases lt_trichotomy t t₀ with hlt | rfl | hgt
    · exact (hx_hasDeriv_Iio t hlt).deriv
    · rw [hx_hasDeriv_t₀.deriv, hv_t₀]
    · exact (hx_hasDeriv_Ioi t hgt).deriv
  have hv_hasDeriv_Ioi : ∀ t : ℝ, t₀ < t → HasDerivAt v (a t) t := fun t ht ↦ by
    have hZd := hZ_sol.hasDerivAt (sub_pos.2 ht)
    have hshift : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := by
      simpa using (hasDerivAt_id' t).sub_const t₀
    have hZcomp : HasDerivAt (fun τ ↦ Z (τ - t₀)) (F (t - t₀) (Z (t - t₀))) t := by
      simpa [Function.comp_def, one_smul] using hZd.scomp t hshift
    have hsnd_d : HasDerivAt (fun τ ↦ (Z (τ - t₀)).snd) ((F (t - t₀) (Z (t - t₀))).snd) t :=
      (WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t hZcomp
    have hval : (F (t - t₀) (Z (t - t₀))).snd = a t := by
      simp [F, firstOrderRHS, a, x, v, ht.le, add_sub_cancel]
    rw [hval] at hsnd_d
    exact hsnd_d.congr_of_eventuallyEq <|
      Filter.mem_of_superset (Ioi_mem_nhds ht) fun τ hτ ↦ hZ_snd_eq τ (mem_Ioi.1 hτ).le
  have hv_hasDeriv_t₀ : HasDerivAt v a₀ t₀ := by
    have hright : HasDerivWithinAt v a₀ (Ici t₀) t₀ := by
      have hZd := hZ_sol.hasDerivWithinAt (mem_Ici.2 le_rfl)
      have hshift : HasDerivWithinAt (fun τ : ℝ ↦ τ - t₀) 1 (Ici t₀) t₀ :=
        ((hasDerivAt_id' t₀).sub_const t₀).hasDerivWithinAt
      have hmap : MapsTo (fun τ : ℝ ↦ τ - t₀) (Ici t₀) (Ici 0) := fun τ hτ ↦
        mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 hτ))
      have hcomp : HasDerivWithinAt (fun τ ↦ Z (τ - t₀)) (F 0 (Z 0)) (Ici t₀) t₀ := by
        simpa [Function.comp_def, one_smul] using hZd.scomp_of_eq t₀ hshift hmap (sub_self t₀).symm
      have hsnd : HasDerivWithinAt (fun τ ↦ (Z (τ - t₀)).snd) ((F 0 (Z 0)).snd) (Ici t₀) t₀ :=
        (WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivWithinAt t₀ hcomp
      have hval : (F 0 (Z 0)).snd = a₀ := by
        rw [hZ_sol.apply_zero]; simp [F, firstOrderRHS, z₀, a₀]
      rw [hval] at hsnd
      exact hsnd.congr (fun τ hτ ↦ hZ_snd_eq τ hτ) (hZ_snd_eq t₀ le_rfl)
    have hleft : HasDerivWithinAt v a₀ (Iic t₀) t₀ := by
      have hd_lin := (((hasDerivAt_id' t₀).sub_const t₀).smul_const a₀).const_add v₀
      have hlin : HasDerivWithinAt (fun τ : ℝ ↦ v₀ + (τ - t₀) • a₀) a₀ (Iic t₀) t₀ :=
        hd_lin.hasDerivWithinAt.congr_deriv (by simp)
      refine hlin.congr (fun τ hτ ↦ ?_) ?_
      · rcases eq_or_lt_of_le (mem_Iic.1 hτ) with rfl | hlt
        · simp [v, hZ_sol.apply_zero, z₀]
        · simp [v, not_le.2 hlt]
      · simp [v, hZ_sol.apply_zero, z₀]
    exact hasDerivAt_of_Iic_Ici hleft hright
  have hderiv2_eq : ∀ t ∈ Ici t₀, deriv (deriv x) t = a t := fun t ht ↦ by
    rw [hderiv_x_all]
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | hgt
    · rw [hv_hasDeriv_t₀.deriv, ha_t₀]
    · exact (hv_hasDeriv_Ioi t hgt).deriv
  have hx_cont : ContinuousOn x (Ici t₀) := by
    have hZcont : ContinuousOn (fun τ ↦ (Z (τ - t₀)).fst) (Ici t₀) :=
      (WithLp.fstL 2 ℝ H H).continuous.comp_continuousOn
        (hZ_sol.continuousOn.comp (continuousOn_id.sub continuousOn_const) fun τ hτ ↦
          sub_nonneg.2 hτ)
    exact hZcont.congr hZ_fst_eq
  have hv_cont : ContinuousOn v (Ici t₀) := by
    have hZcont : ContinuousOn (fun τ ↦ (Z (τ - t₀)).snd) (Ici t₀) :=
      (WithLp.sndL 2 ℝ H H).continuous.comp_continuousOn
        (hZ_sol.continuousOn.comp (continuousOn_id.sub continuousOn_const) fun τ hτ ↦
          sub_nonneg.2 hτ)
    exact hZcont.congr hZ_snd_eq
  have ha_cont : ContinuousOn a (Ici t₀) := by
    have hgrad_cont : Continuous (gradient g) := by
      rw [show gradient g = grad from funext (gradient_eq_of_hasLipschitzGrad hg)]
      exact hg.continuous_grad
    refine (((continuousOn_const.mul continuousOn_id).div_const lam).neg.smul hv_cont).add ?_
    exact ((continuousOn_id.pow 2).div_const lam).neg.smul (hgrad_cont.comp_continuousOn hx_cont)
  have hx_ac : IsLocallyAbsContOn t₀ x := fun c d hc hcd ↦ by
    have hsub : uIcc c d ⊆ Ici t₀ := by
      rw [uIcc_of_le hcd]; exact fun τ hτ ↦ hc.trans hτ.1
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := {t₀}) (hx_cont.mono hsub) (countable_singleton t₀)
      (fun τ hτ ↦ hx_hasDeriv_Ioi τ (lt_of_le_of_ne
        (hc.trans (by rw [min_eq_left hcd] at hτ; exact hτ.1.1.le)) (Ne.symm hτ.2)))
      (hv_cont.mono hsub).intervalIntegrable
  have hv_ac : IsLocallyAbsContOn t₀ v := fun c d hc hcd ↦ by
    have hsub : uIcc c d ⊆ Ici t₀ := by
      rw [uIcc_of_le hcd]; exact fun τ hτ ↦ hc.trans hτ.1
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      (s := {t₀}) (hv_cont.mono hsub) (countable_singleton t₀)
      (fun τ hτ ↦ hv_hasDeriv_Ioi τ (lt_of_le_of_ne
        (hc.trans (by rw [min_eq_left hcd] at hτ; exact hτ.1.1.le)) (Ne.symm hτ.2)))
      (ha_cont.mono hsub).intervalIntegrable
  have ha_ac : IsLocallyAbsContOn t₀ a := fun c d hc hcd ↦ by
    have hc1 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ -(gamma * t / lam)) c d := by
      refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
        (f' := fun _ ↦ -(gamma / lam)) (by fun_prop) countable_empty (fun τ _ ↦ ?_)
        (continuous_const.intervalIntegrable c d)
      have h0 : HasDerivAt (fun t : ℝ ↦ gamma * t / lam) (gamma / lam) τ := by
        simpa [mul_one] using ((hasDerivAt_id' τ).const_mul gamma).div_const lam
      exact h0.fun_neg
    have hc2 : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ -(t ^ 2 / lam)) c d := by
      refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
        (f' := fun τ ↦ -(2 * τ / lam)) (by fun_prop) countable_empty (fun τ _ ↦ ?_)
        ((by fun_prop : Continuous fun τ : ℝ ↦ -(2 * τ / lam)).intervalIntegrable c d)
      have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / lam) (2 * τ / lam) τ := by
        exact ((hasDerivAt_pow 2 τ).div_const lam).congr_deriv (by ring)
      exact h0.fun_neg
    have hgrad_lip : LipschitzWith (Real.toNNReal L) (gradient g) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hg.nonneg,
          gradient_eq_of_hasLipschitzGrad hg, gradient_eq_of_hasLipschitzGrad hg]
        exact hg.lipschitz p q
    have hgx_ac : AbsolutelyContinuousOnInterval (fun t ↦ gradient g (x t)) c d :=
      hgrad_lip.comp_absolutelyContinuousOnInterval (hx_ac c d hc hcd)
    exact (hc1.smul (hv_ac c d hc hcd)).add (hc2.smul hgx_ac)
  have hddx_ac : IsLocallyAbsContOn t₀ (deriv (deriv x)) := fun c d hc hcd ↦
    (ha_ac c d hc hcd).congr fun τ hτ ↦
      (hderiv2_eq τ (hc.trans (uIcc_of_le hcd ▸ hτ).1)).symm
  have hx_sol : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x := by
    refine ⟨hx_ac, hderiv_x_all.symm ▸ hv_ac, hddx_ac, ?_, hx_t₀, by rw [hderiv_x_all, hv_t₀]⟩
    refine (ae_restrict_mem measurableSet_Ici).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := ht₀.trans_le ht
    rw [hderiv2_eq t ht, hderiv_x_all]
    dsimp only [a]
    simp only [smul_add, smul_smul]
    have hc1 : (lam / t ^ 2) * -(gamma * t / lam) = -(gamma / t) := by
      field_simp [ht_pos.ne', hlam.ne']
    have hc2 : (lam / t ^ 2) * -(t ^ 2 / lam) = -1 := by
      field_simp [ht_pos.ne', hlam.ne']
    rw [hc1, hc2, neg_smul, neg_smul, one_smul]
    abel
  refine ⟨x, hx_sol, fun y hy t ht ↦ ?_⟩
  let Y : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (y (t₀ + s), deriv y (t₀ + s))
  have hY_sol : ODE.IsGlobalODESolutionIci F z₀ Y := by
    refine ⟨?_, ?_, fun s hs ↦ ?_⟩
    · have h1 : ContinuousOn (fun s ↦ y (t₀ + s)) (Ici 0) :=
        hy.absCont.continuousOn.comp (continuousOn_const.add continuousOn_id)
          fun s hs ↦ mem_Ici.2 (by linarith [mem_Ici.1 hs])
      have h2 : ContinuousOn (fun s ↦ deriv y (t₀ + s)) (Ici 0) :=
        hy.absCont_deriv.continuousOn.comp (continuousOn_const.add continuousOn_id)
          fun s hs ↦ mem_Ici.2 (by linarith [mem_Ici.1 hs])
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp_continuousOn
        (h1.prodMk h2)
    · simp [Y, z₀, hy.apply_t₀, hy.deriv_t₀]
    · have hshift : HasDerivWithinAt (fun τ : ℝ ↦ t₀ + τ) 1 (Ici 0) s :=
        ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
      have hmap : MapsTo (fun τ : ℝ ↦ t₀ + τ) (Ici 0) (Ici t₀) := fun τ hτ ↦
        mem_Ici.2 (by linarith [mem_Ici.1 hτ])
      have ht_mem : t₀ + s ∈ Ici t₀ := hmap hs
      have hd1 : HasDerivWithinAt (fun τ ↦ y (t₀ + τ)) (deriv y (t₀ + s)) (Ici 0) s := by
        simpa [Function.comp_def, one_smul] using
          (hasDerivWithinAt_of_absCont_continuousOn_deriv hy.absCont hy.absCont_deriv.continuousOn
            ht_mem).scomp s hshift hmap
      have hd2 : HasDerivWithinAt (fun τ ↦ deriv y (t₀ + τ)) (deriv (deriv y) (t₀ + s))
          (Ici 0) s := by
        simpa [Function.comp_def, one_smul] using
          (hasDerivWithinAt_of_absCont_continuousOn_deriv hy.absCont_deriv
            hy.absCont_secondDeriv.continuousOn ht_mem).scomp s hshift hmap
      have hpair : HasDerivWithinAt Y
          (WithLp.toLp 2 (deriv y (t₀ + s), deriv (deriv y) (t₀ + s))) (Ici 0) s :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.hasFDerivAt.comp_hasDerivWithinAt s
          (HasDerivWithinAt.prodMk hd1 hd2)
      have hfeq : F s (Y s) = WithLp.toLp 2 (deriv y (t₀ + s), deriv (deriv y) (t₀ + s)) := by
        apply WithLp.ofLp_injective 2
        apply Prod.ext
        · rfl
        · change (-(gamma * (t₀ + s) / lam)) • deriv y (t₀ + s) +
              (-((t₀ + s) ^ 2 / lam)) • gradient g (y (t₀ + s)) = deriv (deriv y) (t₀ + s)
          exact (hy.secondDeriv_eq hg ht₀ hlam ht_mem).symm
      rw [hfeq]
      exact hpair
  have hY_eq := hZ_uniq Y hY_sol (sub_nonneg.2 (mem_Ici.1 ht))
  have hfst_eq := congrArg (fun w : WithLp 2 (H × H) ↦ w.fst) hY_eq
  simpa [Y, x, mem_Ici.1 ht, add_sub_cancel] using hfst_eq

/-- **Third-derivative a.e. bound (`Lemma \ref{thirdderiv11}`)**: for any strong global solution
`x` of the dynamical system on `[t₀, ∞)` (`t₀ > 0`, `λ > 0`, `γ > 0`) with `L`-smooth objective
`g`, the third derivative exists almost everywhere on `[t₀, ∞)` and satisfies
`‖deriv (deriv (deriv x)) t‖ ≤ (3 * γ / λ + L * t ^ 2 / λ) * ‖deriv x t‖ +`
`(γ / λ * t + 2 / t) * ‖deriv (deriv x) t‖` for almost every `t ∈ [t₀, ∞)`. -/
theorem IsStrongGlobalSolution.ae_norm_thirdDeriv_le
    {L : ℝ} {g : H → ℝ} {grad : H → H} (hg : TauCeti.HasLipschitzGrad L g grad)
    {t₀ lam gamma : ℝ} (ht₀ : 0 < t₀) (hlam : 0 < lam) (hgamma : 0 < gamma)
    {u₀ v₀ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution g t₀ lam gamma u₀ v₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      ‖deriv (deriv (deriv x)) t‖ ≤
        (3 * gamma / lam + L * t ^ 2 / lam) * ‖deriv x t‖ +
          (gamma / lam * t + 2 / t) * ‖deriv (deriv x) t‖ := by
  have hgrad_lip : LipschitzWith (Real.toNNReal L) (gradient g) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hg.nonneg,
        gradient_eq_of_hasLipschitzGrad hg, gradient_eq_of_hasLipschitzGrad hg]
      exact hg.lipschitz p q
  have hgx_ac : IsLocallyAbsContOn t₀ (gradient g ∘ x) := hx.absCont.comp_lipschitzWith hgrad_lip
  have hgx_bound : ∀ᵐ t ∂volume.restrict (Ici t₀),
      ‖deriv (gradient g ∘ x) t‖ ≤ L * ‖deriv x t‖ := by
    simpa [Real.coe_toNNReal L hg.nonneg] using hx.absCont.ae_norm_deriv_comp_le hgrad_lip
  have hgx_diff : ∀ᵐ t ∂volume.restrict (Ioi t₀), DifferentiableAt ℝ (gradient g ∘ x) t := by
    have hS_eq : (⋃ N : ℕ, Ioo t₀ (t₀ + ((N : ℝ) + 1))) = Ioi t₀ := by
      ext t
      simp only [mem_iUnion, mem_Ioo, mem_Ioi]
      refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun ht ↦ ?_⟩
      obtain ⟨N, hN⟩ := exists_nat_gt (t - t₀)
      exact ⟨N, ht, by linarith⟩
    rw [← hS_eq, ae_restrict_iUnion_iff]
    intro N
    let b : ℝ := t₀ + ((N : ℝ) + 1)
    have hlt : t₀ < b := by dsimp [b]; linarith [show (0 : ℝ) < (N : ℝ) + 1 by positivity]
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact (hgx_ac t₀ b le_rfl hlt.le).boundedVariationOn.ae_differentiableAt_of_mem_uIcc.mono
      fun t ht hmem ↦ ht (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hmem)
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at hgx_bound ⊢
  filter_upwards [hgx_bound, hgx_diff, ae_restrict_mem measurableSet_Ioi] with t hgx_le hgx_d ht
  have ht_pos : 0 < t := ht₀.trans ht
  have ⟨_, hd_dx⟩ := hx.hasDerivAt_and_deriv ht
  have h1 : HasDerivAt (fun τ ↦ (-(gamma * τ / lam)) • deriv x τ)
      ((-(gamma / lam)) • deriv x t + (-(gamma * t / lam)) • deriv (deriv x) t) t := by
    have hsc : HasDerivAt (fun τ : ℝ ↦ -(gamma * τ / lam)) (-(gamma / lam)) t := by
      have h0 : HasDerivAt (fun τ : ℝ ↦ gamma * τ / lam) (gamma / lam) t := by
        simpa [mul_one] using ((hasDerivAt_id' t).const_mul gamma).div_const lam
      exact h0.fun_neg
    exact (hsc.fun_smul hd_dx).congr_deriv (by abel)
  have h2 : HasDerivAt (fun τ ↦ (-(τ ^ 2 / lam)) • (gradient g ∘ x) τ)
      ((-(2 * t / lam)) • gradient g (x t) + (-(t ^ 2 / lam)) • deriv (gradient g ∘ x) t) t := by
    have hsc : HasDerivAt (fun τ : ℝ ↦ -(τ ^ 2 / lam)) (-(2 * t / lam)) t := by
      have h0 : HasDerivAt (fun τ : ℝ ↦ τ ^ 2 / lam) (2 * t / lam) t :=
        ((hasDerivAt_pow 2 t).div_const lam).congr_deriv (by ring)
      exact h0.fun_neg
    exact (hsc.fun_smul hgx_d.hasDerivAt).congr_deriv (by simp [Function.comp_apply]; abel)
  have hddx_deriv : HasDerivAt (deriv (deriv x))
      (((-(gamma / lam)) • deriv x t + (-(gamma * t / lam)) • deriv (deriv x) t) +
        ((-(2 * t / lam)) • gradient g (x t) + (-(t ^ 2 / lam)) • deriv (gradient g ∘ x) t)) t := by
    refine (h1.fun_add h2).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with τ hτ
    exact hx.secondDeriv_eq hg ht₀ hlam (mem_Ioi.1 hτ).le
  rw [hddx_deriv.deriv]
  have hgrad_eq : gradient g (x t) =
      (-(lam / t ^ 2)) • deriv (deriv x) t + (-(gamma / t)) • deriv x t := by
    have heq := hx.eq_on_Ici hg ht₀ t ht.le
    rw [neg_smul, neg_smul]
    apply eq_of_sub_eq_zero
    calc gradient g (x t) - (-((lam / t ^ 2) • deriv (deriv x) t) + -((gamma / t) • deriv x t))
        = (lam / t ^ 2) • deriv (deriv x) t + (gamma / t) • deriv x t + gradient g (x t) := by abel
      _ = 0 := heq
  have hgrad_norm : ‖gradient g (x t)‖ ≤
      (lam / t ^ 2) * ‖deriv (deriv x) t‖ + (gamma / t) * ‖deriv x t‖ := by
    rw [hgrad_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg,
      abs_of_pos (div_pos hlam (sq_pos_of_pos ht_pos)), abs_of_pos (div_pos hgamma ht_pos)]
  have htri1 := norm_add_le
    ((-(gamma / lam)) • deriv x t + (-(gamma * t / lam)) • deriv (deriv x) t)
    ((-(2 * t / lam)) • gradient g (x t) + (-(t ^ 2 / lam)) • deriv (gradient g ∘ x) t)
  have htri2 := norm_add_le ((-(gamma / lam)) • deriv x t)
    ((-(gamma * t / lam)) • deriv (deriv x) t)
  have htri3 := norm_add_le ((-(2 * t / lam)) • gradient g (x t))
    ((-(t ^ 2 / lam)) • deriv (gradient g ∘ x) t)
  have hn1 : ‖(-(gamma / lam)) • deriv x t‖ = (gamma / lam) * ‖deriv x t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hgamma hlam)]
  have hn2 : ‖(-(gamma * t / lam)) • deriv (deriv x) t‖ =
      (gamma * t / lam) * ‖deriv (deriv x) t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (mul_pos hgamma ht_pos) hlam)]
  have hn3 : ‖(-(2 * t / lam)) • gradient g (x t)‖ = (2 * t / lam) * ‖gradient g (x t)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos (mul_pos two_pos ht_pos) hlam)]
  have hn4 : ‖(-(t ^ 2 / lam)) • deriv (gradient g ∘ x) t‖ =
      (t ^ 2 / lam) * ‖deriv (gradient g ∘ x) t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (sq_pos_of_pos ht_pos) hlam)]
  have hmul_grad : (2 * t / lam) * ‖gradient g (x t)‖ ≤
      (2 / t) * ‖deriv (deriv x) t‖ + (2 * gamma / lam) * ‖deriv x t‖ := by
    have hmul := mul_le_mul_of_nonneg_left hgrad_norm
      (div_pos (mul_pos two_pos ht_pos) hlam).le
    have heq_rhs : (2 * t / lam) * ((lam / t ^ 2) * ‖deriv (deriv x) t‖ +
        (gamma / t) * ‖deriv x t‖) =
        (2 / t) * ‖deriv (deriv x) t‖ + (2 * gamma / lam) * ‖deriv x t‖ := by
      field_simp [ht_pos.ne', hlam.ne']
    linarith
  have hmul_lip : (t ^ 2 / lam) * ‖deriv (gradient g ∘ x) t‖ ≤
      (L * t ^ 2 / lam) * ‖deriv x t‖ := by
    have hmul := mul_le_mul_of_nonneg_left hgx_le (div_pos (sq_pos_of_pos ht_pos) hlam).le
    have heq_rhs : (t ^ 2 / lam) * (L * ‖deriv x t‖) = (L * t ^ 2 / lam) * ‖deriv x t‖ := by ring
    linarith
  have hsum_eq :
      (gamma / lam) * ‖deriv x t‖ + (gamma * t / lam) * ‖deriv (deriv x) t‖ +
        ((2 / t) * ‖deriv (deriv x) t‖ + (2 * gamma / lam) * ‖deriv x t‖) +
        (L * t ^ 2 / lam) * ‖deriv x t‖ =
      (3 * gamma / lam + L * t ^ 2 / lam) * ‖deriv x t‖ +
        (gamma / lam * t + 2 / t) * ‖deriv (deriv x) t‖ := by ring
  linarith

end FirstOrderSystemFiniteDim

end Papers.arxiv_2510_16864

end
