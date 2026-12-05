module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyang Liu,
"Stability of parabolic equations in non-cylindrical domains", arXiv:2511.05783,
https://arxiv.org/abs/2511.05783.
Original paper copyright (c) 2025 Lingyang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_05783.Definitions
public import Papers.arxiv_2511_05783.MaximumPrinciple

import PaperLib.Analysis.SturmLiouville.WeightedHardy
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cylindrical $L^\infty$ Estimates, Pullback Transformation, and Upper Decay Bounds

This module formalizes Section 3.1 (`Proposition \ref{p2.3}` and `Remark 3.2`), the coordinate
transformation `\eqref{eq}`–`\eqref{n}`, and the $L^\infty$ upper decay bounds of
`Theorem \ref{t1.2}` ((1) and (2)) from Lingyang Liu,
*"Stability of parabolic equations in non-cylindrical domains"* (`arXiv:2511.05783`),
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_05783.cylindrical_max_norm_antitone`: nonincreasing spatial $L^\infty$ norm
  `\eqref{3.1}` on `[0, T]` via `cylindrical_extremum_principle`.
- `Papers.arxiv_2511_05783.cylindrical_max_norm_sq_le`: weighted $L^\infty$ Sobolev bound
  `\eqref{M(t)}` for `0 ≤ α < 1`.
- `Papers.arxiv_2511_05783.cylindrical_weighted_energy_deriv_le`,
  `Papers.arxiv_2511_05783.cylindrical_weighted_energy_deriv_le_of_nonpos`: weighted energy
  differential inequalities `\eqref{3.2}`–`\eqref{3.5}` and the `Remark 3.2` variant for `q ≤ 0`.
- `Papers.arxiv_2511_05783.cylindrical_degenerate_linfty_estimate`,
  `Papers.arxiv_2511_05783.cylindrical_degenerate_linfty_estimate_of_nonpos`: cylindrical
  $L^\infty$ estimates (`Proposition \ref{p2.3}`, `\eqref{4.6}`, and `Remark 3.2`).
- `Papers.arxiv_2511_05783.pullbackToUnit`,
  `Papers.arxiv_2511_05783.spatialSupNorm_pullbackToUnit`,
  `Papers.arxiv_2511_05783.isCylindricalDegenerateSol_pullbackToUnit`: spatial normalization
  `\eqref{p}`–`\eqref{n}` transforming `\eqref{eq}` to `\eqref{4.0}`.
- `Papers.arxiv_2511_05783.degenerate_exponential_stable`,
  `Papers.arxiv_2511_05783.degenerate_subexponential_stable`,
  `Papers.arxiv_2511_05783.degenerate_polynomial_stable_at_crit`: exponential (`γ ≤ 0`),
  subexponential (`0 < γ < 1 / (2 - α)`), and critical polynomial (`γ = 1 / (2 - α)`) decay
  upper bounds of `Theorem \ref{t1.2}`.

## Source correspondence

- `Manuscript.tex`, Section 3.1:
  - Equations `\eqref{3.1}`, `\eqref{M(t)}`, `\eqref{3.2}`, `\eqref{3.5}` (lines 813–842):
    `cylindrical_max_norm_antitone`, `cylindrical_max_norm_sq_le`,
    `cylindrical_weighted_energy_deriv_le`.
  - Proposition 3.1 (`\label{p2.3}`, `\eqref{4.6}`, lines 783–792):
    `cylindrical_degenerate_linfty_estimate`.
  - Remark 3.2 (lines 861–866): `cylindrical_weighted_energy_deriv_le_of_nonpos`,
    `cylindrical_degenerate_linfty_estimate_of_nonpos`.
- `Manuscript.tex`, Section 3.2:
  - Equations `\eqref{eq}`–`\eqref{n}` (lines 873–898): `pullbackToUnit`,
    `spatialSupNorm_pullbackToUnit`, `isCylindricalDegenerateSol_pullbackToUnit`.
  - Theorem 1.2 (1), (2) upper decay (lines 900–933):
    `degenerate_exponential_stable`, `degenerate_subexponential_stable`,
    `degenerate_polynomial_stable_at_crit`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Real Set Topology

namespace Papers.arxiv_2511_05783

/-! ### Auxiliary Bounds, Scaling Integrals, and Gronwall Integration -/

/-- Upper bound for `|f x|` on `(0, b)` when `f` is continuous on `[0, b]`. -/
private theorem bddAbove_abs_Ioo {f : ℝ → ℝ} {b : ℝ}
    (hf : ContinuousOn f (Icc 0 b)) :
    BddAbove (range fun x : Ioo 0 b ↦ |f x.1|) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨M, ?_⟩
  rintro _ ⟨x, rfl⟩
  simpa only [Real.norm_eq_abs] using hM x.1 (Ioo_subset_Icc_self x.2)

/-- Change of variables for `IntegrableOn` under `x ↦ L * x` (`0 < L`) on `(0, 1)`. -/
private theorem integrableOn_Ioo_comp_mul_left {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 L)) :
    IntegrableOn (fun x ↦ f (L * x)) (Ioo 0 1) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hf_int : IntervalIntegrable f volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hf
  have hcomp := hf_int.comp_mul_left (c := L)
  rwa [zero_div, div_self hL.ne'] at hcomp

/-- Change of variables `L * ∫ x in Ioo 0 1, f (L * x) = ∫ ξ in Ioo 0 L, f ξ` for `0 < L`. -/
private theorem mul_integral_Ioo_comp_mul_left {L : ℝ} (hL : 0 < L) (f : ℝ → ℝ) :
    L * ∫ x in Ioo 0 1, f (L * x) = ∫ ξ in Ioo 0 L, f ξ := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have h := intervalIntegral.mul_integral_comp_mul_left (f := f) (a := 0) (b := 1) (c := L)
  rwa [mul_zero, mul_one] at h

/-- Logarithmic derivative `l'(t) / l(t) = k γ (1 + k t)⁻¹` of `l(t) = L₀ (1 + k t)^γ`. -/
private theorem movingBoundary_log_deriv {L₀ k γ t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t) :
    deriv (movingBoundary L₀ k γ) t * (movingBoundary L₀ k γ t)⁻¹ =
      k * γ * (1 + k * t)⁻¹ := by
  have h1kt : 0 < 1 + k * t := by nlinarith
  rw [deriv_movingBoundary hk ht, movingBoundary_def,
    mul_inv, ← rpow_neg h1kt.le]
  have hrpow : (1 + k * t) ^ (γ - 1) * (1 + k * t) ^ (-γ) = (1 + k * t)⁻¹ := by
    rw [← rpow_add h1kt, show γ - 1 + -γ = -1 by ring, rpow_neg_one]
  calc L₀ * γ * k * (1 + k * t) ^ (γ - 1) * (L₀⁻¹ * (1 + k * t) ^ (-γ))
      = (L₀ * L₀⁻¹) * (k * γ) * ((1 + k * t) ^ (γ - 1) * (1 + k * t) ^ (-γ)) := by ring
    _ = k * γ * (1 + k * t)⁻¹ := by rw [mul_inv_cancel₀ hL₀.ne', one_mul, hrpow]

/-- Continuity of `t ↦ ∫ x in Ioo 0 1, u x t ^ 2` on `[t₀, T]`. -/
private theorem continuousOn_integral_Ioo_sq_unit {u : ℝ → ℝ → ℝ} {t₀ T : ℝ}
    (hu_cont : ContinuousOn (fun z : ℝ × ℝ ↦ u z.1 z.2) (Icc 0 1 ×ˢ Icc t₀ T)) :
    ContinuousOn (fun t ↦ ∫ x in Ioo (0 : ℝ) 1, u x t ^ 2) (Icc t₀ T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hu_cont
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun _ : ℝ ↦ M ^ 2) ?_ ?_
    (integrableOn_const (hs := measure_Ioo_lt_top.ne)) ?_
  · intro t ht
    have hxt : ContinuousOn (fun x : ℝ ↦ u x t ^ 2) (Icc 0 1) :=
      (hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ mk_mem_prod hx ht).pow 2
    exact (hxt.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  · intro t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxM : |u x t| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM (x, t) (mk_mem_prod (Ioo_subset_Icc_self hx) ht)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc u x t ^ 2 = |u x t| ^ 2 := (sq_abs _).symm
      _ ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxM 2
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ mk_mem_prod (Ioo_subset_Icc_self hx) ht).pow 2

/-- Common differential-inequality integration step for `exp(β(t)) F(t)` on `[t₀, T]` when `S(t)`
is antitone. -/
private theorem exp_mul_energy_linfty_bound {α t₀ T : ℝ} {β p F S : ℝ → ℝ}
    (ht₀T : t₀ < T) (hα1 : α < 1)
    (hp_pos : ∀ t ∈ Ioo t₀ T, 0 < p t)
    (hp_cont : ContinuousOn p (Icc t₀ T))
    (hβ_cont : ContinuousOn β (Icc t₀ T))
    (hβ_diff : ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ β t)
    (hF_cont : ContinuousOn F (Icc t₀ T))
    (hF_diff : ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ F t)
    (hF_nonneg : 0 ≤ F T)
    (hS_anti : AntitoneOn S (Icc t₀ T))
    (hS_nonneg : 0 ≤ S T)
    (h_ineq : ∀ t ∈ Ioo t₀ T,
      deriv (fun s ↦ Real.exp (β s) * F s) t ≤ -(1 - α) * Real.exp (β t) * p t * S t ^ 2) :
    S T ≤ Real.sqrt (F t₀) *
      ((1 - α) * Real.exp (-β t₀) * ∫ t in t₀..T, Real.exp (β t) * p t) ^ (-(1 / 2 : ℝ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let c : ℝ := (1 - α) * S T ^ 2
  have hc_nonneg : 0 ≤ c := mul_nonneg h1α.le (sq_nonneg _)
  let g : ℝ → ℝ := fun t ↦ Real.exp (β t) * p t
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (Real.continuous_exp.comp_continuousOn hβ_cont).mul hp_cont
  let H : ℝ → ℝ := fun t ↦ Real.exp (β t) * F t + c * ∫ s in t₀..t, g s
  have hG_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, g s) (Icc t₀ T) :=
    (intervalIntegral.continuousOn_primitive_Icc hg_cont.integrableOn_Icc).congr fun t ht ↦ by
      rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  have hH_cont : ContinuousOn H (Icc t₀ T) :=
    ((Real.continuous_exp.comp_continuousOn hβ_cont).mul hF_cont).add
      (continuousOn_const.mul hG_cont)
  have hG_hasDeriv : ∀ t ∈ Ioo t₀ T, HasDerivAt (fun s ↦ ∫ r in t₀..s, g r) (g t) t := by
    intro t ht
    have hcont_at : ContinuousAt g t := hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hint1 : IntervalIntegrable g volume t₀ t :=
      (hg_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hmeas : StronglyMeasurableAtFilter g (𝓝 t) :=
      ⟨Icc t₀ T, Icc_mem_nhds ht.1 ht.2, hg_cont.aestronglyMeasurable measurableSet_Icc⟩
    exact intervalIntegral.integral_hasDerivAt_right hint1 hmeas hcont_at
  have hH_diff : DifferentiableOn ℝ H (interior (Icc t₀ T)) := by
    rw [interior_Icc]
    intro t ht
    have h1 : DifferentiableAt ℝ (fun s ↦ Real.exp (β s) * F s) t :=
      ((hβ_diff t ht).exp).mul (hF_diff t ht)
    exact (h1.add ((hG_hasDeriv t ht).differentiableAt.const_mul c)).differentiableWithinAt
  have hH_nonpos : ∀ t ∈ interior (Icc t₀ T), deriv H t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    have h1 : DifferentiableAt ℝ (fun s ↦ Real.exp (β s) * F s) t :=
      ((hβ_diff t ht).exp).mul (hF_diff t ht)
    have h2 : HasDerivAt (fun s ↦ c * ∫ r in t₀..s, g r) (c * g t) t :=
      (hG_hasDeriv t ht).const_mul c
    have hderiv : deriv H t = deriv (fun s ↦ Real.exp (β s) * F s) t + c * g t :=
      (h1.hasDerivAt.add h2).deriv
    rw [hderiv]
    have hST_le : S T ≤ S t := hS_anti (Ioo_subset_Icc_self ht) ⟨ht₀T.le, le_rfl⟩ ht.2.le
    have hST_sq : S T ^ 2 ≤ S t ^ 2 := pow_le_pow_left₀ hS_nonneg hST_le 2
    have hgp_pos : 0 < g t := mul_pos (Real.exp_pos _) (hp_pos t ht)
    have hstep := h_ineq t ht
    have hcmp : c * g t ≤ (1 - α) * S t ^ 2 * g t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hST_sq h1α.le) hgp_pos.le
    have hrearr : (1 - α) * S t ^ 2 * g t = (1 - α) * Real.exp (β t) * p t * S t ^ 2 := by
      dsimp [g]; ring
    linarith
  have hH_anti : AntitoneOn H (Icc t₀ T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ T) hH_cont hH_diff hH_nonpos
  have hHT_le : H T ≤ H t₀ := hH_anti ⟨le_rfl, ht₀T.le⟩ ⟨ht₀T.le, le_rfl⟩ ht₀T.le
  dsimp [H] at hHT_le
  rw [intervalIntegral.integral_same, mul_zero, add_zero] at hHT_le
  have hET_nonneg : 0 ≤ Real.exp (β T) * F T := mul_nonneg (Real.exp_pos _).le hF_nonneg
  have hprod_le : c * ∫ s in t₀..T, g s ≤ Real.exp (β t₀) * F t₀ := by linarith
  have hI_pos : 0 < ∫ s in t₀..T, g s := by
    have hmid : (t₀ + T) / 2 ∈ Ioo t₀ T := ⟨by linarith, by linarith⟩
    have hnonneg : ∀ t ∈ Ioc t₀ T, 0 ≤ g t := by
      intro t ht
      rcases ht.2.eq_or_lt with hEq | hlt
      · rw [hEq]
        let seq : ℕ → ℝ := fun n ↦ T - (T - t₀) / (n + 2 : ℝ)
        have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo t₀ T := by
          intro n
          have hn2 : (1 : ℝ) < n + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hdiv_pos : 0 < (T - t₀) / (n + 2 : ℝ) := div_pos (sub_pos.mpr ht₀T) (by linarith)
          have hdiv_lt : (T - t₀) / (n + 2 : ℝ) < T - t₀ := div_lt_self (sub_pos.mpr ht₀T) hn2
          exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
        have hseq_tendsto : Tendsto seq atTop (𝓝 T) := by
          have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
          simpa [seq] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
        have hseq_within : Tendsto seq atTop (𝓝[Icc t₀ T] T) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
            (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))
        exact ge_of_tendsto' ((hg_cont T ⟨ht₀T.le, le_rfl⟩).tendsto.comp hseq_within)
          fun n ↦ mul_nonneg (Real.exp_pos _).le (hp_pos (seq n) (hseq_mem n)).le
      · exact mul_nonneg (Real.exp_pos _).le (hp_pos t ⟨ht.1, hlt⟩).le
    exact intervalIntegral.integral_pos ht₀T hg_cont hnonneg
      ⟨(t₀ + T) / 2, Ioo_subset_Icc_self hmid, mul_pos (Real.exp_pos _) (hp_pos _ hmid)⟩
  let D : ℝ := (1 - α) * Real.exp (-β t₀) * ∫ s in t₀..T, g s
  have hD_pos : 0 < D := mul_pos (mul_pos h1α (Real.exp_pos _)) hI_pos
  have hF0_nonneg : 0 ≤ F t₀ := by
    have h1 : 0 ≤ Real.exp (β t₀) * F t₀ := (mul_nonneg hc_nonneg hI_pos.le).trans hprod_le
    exact nonneg_of_mul_nonneg_right h1 (Real.exp_pos _)
  have hmul_exp := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos (-β t₀)).le
  have hexp_cancel : Real.exp (-β t₀) * (Real.exp (β t₀) * F t₀) = F t₀ := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hleft_eq : Real.exp (-β t₀) * (c * ∫ s in t₀..T, g s) = S T ^ 2 * D := by
    dsimp [c, D]; ring
  rw [hexp_cancel, hleft_eq] at hmul_exp
  have hST_sqrt : S T ≤ Real.sqrt (F t₀ / D) :=
    Real.le_sqrt_of_sq_le ((le_div_iff₀ hD_pos).mpr hmul_exp)
  rw [Real.sqrt_div hF0_nonneg, div_eq_mul_inv, Real.sqrt_eq_rpow D, ← Real.rpow_neg hD_pos.le]
    at hST_sqrt
  exact hST_sqrt

/-! ### Section 3.1: Cylindrical Degenerate Estimates (`Proposition \ref{p2.3}`, `Remark 3.2`) -/

/-- Time-shifted cylindrical degenerate solution on `[0, t₂ - t₁]`. -/
private theorem isCylindricalDegenerateSol_shift {α T t₁ t₂ : ℝ} {p q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₂T : t₂ ≤ T)
    (husol : IsCylindricalDegenerateSol α p q T u) :
    IsCylindricalDegenerateSol α (fun s ↦ p (t₁ + s)) (fun s ↦ q (t₁ + s)) (t₂ - t₁)
      (fun x s ↦ u x (t₁ + s)) := by
  obtain ⟨hu_cont, hubdry, hupde, hupde_int, hu_energy⟩ := husol
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine hu_cont.comp
      (continuous_fst.prodMk (continuous_const.add continuous_snd)).continuousOn ?_
    rintro z ⟨hx, hs⟩
    dsimp only [Pi.add_apply, Prod.fst, Prod.snd] at hx hs ⊢
    exact ⟨hx, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · intro s hs
    exact hubdry (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hts : t₁ + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hc2, htd, haxd, hpde⟩ := hupde (x, t₁ + s) ⟨hx, hts⟩
    have hshift : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    have htd_shift : DifferentiableAt ℝ (fun r ↦ u x (t₁ + r)) s :=
      (htd.hasDerivAt.comp s hshift).differentiableAt
    have hd_eq : deriv (fun r ↦ u x (t₁ + r)) s = deriv (fun t ↦ u x t) (t₁ + s) := by
      have h1 := (htd.hasDerivAt.comp s hshift).deriv
      change deriv (fun r ↦ u x (t₁ + r)) s = deriv (fun t ↦ u x t) (t₁ + s) * 1 at h1
      rwa [mul_one] at h1
    refine ⟨hc2, htd_shift, haxd, ?_⟩
    rw [hd_eq]
    exact hpde
  · intro s hs
    exact hupde_int (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · intro s hs
    have hts : t₁ + s ∈ Ioo 0 T := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨hEd, hEderiv⟩ := hu_energy (t₁ + s) hts
    have hshift : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    refine ⟨(hEd.hasDerivAt.comp s hshift).differentiableAt, ?_⟩
    have hd_eq : deriv (fun r ↦ ∫ x in Ioo 0 1, u x (t₁ + r) ^ 2) s =
        deriv (fun t ↦ ∫ x in Ioo 0 1, u x t ^ 2) (t₁ + s) := by
      have h1 := (hEd.hasDerivAt.comp s hshift).deriv
      change deriv (fun r ↦ ∫ x in Ioo 0 1, u x (t₁ + r) ^ 2) s =
        deriv (fun t ↦ ∫ x in Ioo 0 1, u x t ^ 2) (t₁ + s) * 1 at h1
      rwa [mul_one] at h1
    rw [hd_eq]
    exact hEderiv

/-- **Equation `\eqref{3.1}`**: for a cylindrical degenerate solution `u` with `p > 0` on `(0, T)`,
the spatial supremum norm `S(t) = sup_{x ∈ (0, 1)} |u(x, t)|` is antitone on `[0, T]`. -/
theorem cylindrical_max_norm_antitone {α T : ℝ} {p q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hp_pos : ∀ t ∈ Ioo 0 T, 0 < p t)
    (husol : IsCylindricalDegenerateSol α p q T u) :
    AntitoneOn (fun t ↦ ⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) (Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht₁t₂
  rcases ht₁t₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hshift := isCylindricalDegenerateSol_shift ht₁.1 ht₂.2 husol
  have hsubT : 0 < t₂ - t₁ := sub_pos.mpr hlt
  have hp_shift : ∀ s ∈ Ioo 0 (t₂ - t₁), 0 < p (t₁ + s) := fun s hs ↦
    hp_pos (t₁ + s) ⟨by linarith [ht₁.1, hs.1], by linarith [hs.2, ht₂.2]⟩
  have hcont_t₁ : ContinuousOn (fun x : ℝ ↦ u x t₁) (Icc 0 1) :=
    husol.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mk_mem_prod hx ht₁
  have hbdd : BddAbove (range fun x : Ioo (0 : ℝ) 1 ↦ |u x.1 t₁|) :=
    bddAbove_abs_Ioo hcont_t₁
  let M : ℝ := ⨆ x : Ioo (0 : ℝ) 1, |u x.1 t₁|
  have hM_nonneg : 0 ≤ M := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hinit : ∀ x ∈ Icc (0 : ℝ) 1, -M ≤ u x (t₁ + 0) ∧ u x (t₁ + 0) ≤ M := by
    intro x hx
    rw [add_zero]
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [(husol.2.1 t₁ ht₁).1]
      exact ⟨neg_nonpos.mpr hM_nonneg, hM_nonneg⟩
    · rcases hx.2.eq_or_lt with rfl | hx1
      · rw [(husol.2.1 t₁ ht₁).2]
        exact ⟨neg_nonpos.mpr hM_nonneg, hM_nonneg⟩
      · exact abs_le.mp (le_ciSup hbdd ⟨x, hx0, hx1⟩)
  have hext := cylindrical_extremum_principle hsubT hp_shift hshift hinit
    (neg_nonpos.mpr hM_nonneg) hM_nonneg (t₂ - t₁) ⟨hsubT.le, le_rfl⟩
  have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  refine ciSup_le fun x ↦ ?_
  have hx := hext x.1 (Ioo_subset_Icc_self x.2)
  rw [add_sub_cancel] at hx
  exact abs_le.mpr hx

/-- **Equation `\eqref{M(t)}`**: for `0 ≤ α < 1`,
`(1 - α) * (sup_{x ∈ (0, 1)} |u(x, t)|)^2 ≤ ∫_0^1 x^α |u_x(x, t)|^2 dx`. -/
theorem cylindrical_max_norm_sq_le {α T : ℝ} {p q : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (husol : IsCylindricalDegenerateSol α p q T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (1 - α) * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 ≤
      ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu_cont : ContinuousOn (fun x : ℝ ↦ u x t) (Icc 0 1) :=
    husol.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mk_mem_prod hx (Ioo_subset_Icc_self ht)
  have hu1 : u 1 t = 0 := (husol.2.1 t (Ioo_subset_Icc_self ht)).2
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun ξ ↦ u ξ t) (deriv (fun ξ ↦ u ξ t) x) x := fun x hx ↦
    ((husol.2.2.1 (x, t) ⟨hx, ht⟩).1.differentiableAt two_ne_zero).hasDerivAt
  have hu'_int := husol.2.2.2.1 t ht
  let J : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have hS_nonneg : 0 ≤ ⨆ x : Ioo (0 : ℝ) 1, |u x.1 t| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hS_le : (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ≤ Real.sqrt (J / (1 - α)) := by
    refine ciSup_le fun x ↦ ?_
    have hpt := MeasureTheory.one_sub_mul_sq_le_integral_rpow_mul_sq_of_right_zero
      hα0 hα1 hu_cont hu1 hu_deriv hu'_int (Ioo_subset_Icc_self x.2)
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact (le_div_iff₀' h1α).mpr hpt
  have hS_sq : (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 ≤ J / (1 - α) := by
    calc (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2
        ≤ Real.sqrt (J / (1 - α)) ^ 2 := pow_le_pow_left₀ hS_nonneg hS_le 2
      _ = J / (1 - α) := Real.sq_sqrt (div_nonneg hJ_nonneg h1α.le)
  exact (le_div_iff₀' h1α).mp hS_sq

/-- Shared weighted energy differential inequality under `deriv β t + q t ≤ B` and
`4 * B ≤ (1 - α)^2 * p t`. -/
private theorem cylindrical_weighted_energy_deriv_le_aux {α T B : ℝ} {p q β : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (husol : IsCylindricalDegenerateSol α p q T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hβ_diff : DifferentiableAt ℝ β t)
    (hB_nonneg : 0 ≤ B) (hsum_le : deriv β t + q t ≤ B)
    (hB_bound : 4 * B ≤ (1 - α) ^ 2 * p t) :
    deriv (fun s ↦ Real.exp (β s) * ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t ≤
      -(1 - α) * Real.exp (β t) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_sq : 0 < (1 - α) ^ 2 := sq_pos_of_pos h1α
  have hp_nonneg : 0 ≤ p t := by nlinarith
  obtain ⟨hE_diff, hE_deriv⟩ := husol.2.2.2.2 t ht
  let E : ℝ := ∫ x in Ioo (0 : ℝ) 1, u x t ^ 2
  let J : ℝ := ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2
  have hE_nonneg : 0 ≤ E := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  have hu_cont : ContinuousOn (fun x : ℝ ↦ u x t) (Icc 0 1) :=
    husol.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ mk_mem_prod hx (Ioo_subset_Icc_self ht)
  have hu0 : u 0 t = 0 := (husol.2.1 t (Ioo_subset_Icc_self ht)).1
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun ξ ↦ u ξ t) (deriv (fun ξ ↦ u ξ t) x) x := fun x hx ↦
    ((husol.2.2.1 (x, t) ⟨hx, ht⟩).1.differentiableAt two_ne_zero).hasDerivAt
  have hhardy : E ≤ hardyConstAlpha α * J :=
    MeasureTheory.integral_sq_le_weighted_hardy hα1 hu_cont hu0 hu_deriv (husol.2.2.2.1 t ht)
  have hBE_le : (deriv β t + q t) * E ≤ p t * J := by
    calc (deriv β t + q t) * E ≤ B * E := mul_le_mul_of_nonneg_right hsum_le hE_nonneg
      _ ≤ B * (hardyConstAlpha α * J) := mul_le_mul_of_nonneg_left hhardy hB_nonneg
      _ = (4 * B) * ((1 - α) ^ 2)⁻¹ * J := by rw [hardyConstAlpha_def]; ring
      _ ≤ ((1 - α) ^ 2 * p t) * ((1 - α) ^ 2)⁻¹ * J :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hB_bound (inv_nonneg.mpr h1α_sq.le)) hJ_nonneg
      _ = p t * J := by field_simp [h1α_sq.ne']
  have hprod_deriv : deriv (fun s ↦ Real.exp (β s) * ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t =
      Real.exp (β t) * (-2 * p t * J + (deriv β t + q t) * E) := by
    have hd := (hβ_diff.hasDerivAt.exp.mul hE_diff.hasDerivAt).deriv
    change deriv (fun s ↦ Real.exp (β s) * ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t = _ at hd
    rw [hd, hE_deriv]
    dsimp [E, J]
    ring
  have hmax_sq := cylindrical_max_norm_sq_le hα0 hα1 husol ht
  have hpJ : (1 - α) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 ≤ p t * J := by
    calc (1 - α) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2
        = p t * ((1 - α) * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2) := by ring
      _ ≤ p t * J := mul_le_mul_of_nonneg_left hmax_sq hp_nonneg
  rw [hprod_deriv]
  have hexp_pos : 0 < Real.exp (β t) := Real.exp_pos _
  calc Real.exp (β t) * (-2 * p t * J + (deriv β t + q t) * E)
      ≤ Real.exp (β t) * (-(p t * J)) :=
        mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
    _ ≤ Real.exp (β t) * (-((1 - α) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2)) :=
        mul_le_mul_of_nonneg_left (neg_le_neg hpJ) hexp_pos.le
    _ = -(1 - α) * Real.exp (β t) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 := by ring

/-- **Equations `\eqref{3.2}`–`\eqref{3.5}`**: weighted energy differential inequality under
`4 (|β_t(t)| + |q(t)|) ≤ (1 - α)^2 p(t)`. -/
theorem cylindrical_weighted_energy_deriv_le {α T : ℝ} {p q β : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (husol : IsCylindricalDegenerateSol α p q T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hβ_diff : DifferentiableAt ℝ β t)
    (hβ_bound : 4 * (|deriv β t| + |q t|) ≤ (1 - α) ^ 2 * p t) :
    deriv (fun s ↦ Real.exp (β s) * ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t ≤
      -(1 - α) * Real.exp (β t) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 :=
  cylindrical_weighted_energy_deriv_le_aux hα0 hα1 husol ht hβ_diff
    (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (add_le_add (le_abs_self _) (le_abs_self _))
    hβ_bound

/-- **Remark 3.2 (differential inequality)**: when `q(t) ≤ 0`, the weighted energy differential
inequality holds under `4 |β_t(t)| ≤ (1 - α)^2 p(t)`. -/
theorem cylindrical_weighted_energy_deriv_le_of_nonpos {α T : ℝ} {p q β : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (husol : IsCylindricalDegenerateSol α p q T u)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hβ_diff : DifferentiableAt ℝ β t)
    (hq_nonpos : q t ≤ 0)
    (hβ_bound : 4 * |deriv β t| ≤ (1 - α) ^ 2 * p t) :
    deriv (fun s ↦ Real.exp (β s) * ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t ≤
      -(1 - α) * Real.exp (β t) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2 :=
  cylindrical_weighted_energy_deriv_le_aux hα0 hα1 husol ht hβ_diff
    (abs_nonneg _)
    (by linarith [le_abs_self (deriv β t)])
    hβ_bound

/-- Shared integration of the cylindrical weighted energy differential inequality on `[t₀, T]`. -/
private theorem cylindrical_degenerate_linfty_estimate_aux {α t₀ T : ℝ} {p q β : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T) (hα1 : α < 1)
    (hp_pos : ∀ t ∈ Ioo 0 T, 0 < p t)
    (hp_cont : ContinuousOn p (Icc t₀ T))
    (husol : IsCylindricalDegenerateSol α p q T u)
    (hβ_cont : ContinuousOn β (Icc t₀ T))
    (hβ_diff : ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ β t)
    (h_step : ∀ t ∈ Ioo t₀ T,
      deriv (fun s ↦ Real.exp (β s) * ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t ≤
        -(1 - α) * Real.exp (β t) * p t * (⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) ^ 2) :
    ⨆ x : Ioo (0 : ℝ) 1, |u x.1 T| ≤
      Real.sqrt (∫ x in Ioo (0 : ℝ) 1, u x t₀ ^ 2) *
        ((1 - α) * Real.exp (-β t₀) * ∫ t in t₀..T, Real.exp (β t) * p t) ^ (-(1 / 2 : ℝ)) := by
  have hsub : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀0
  have hsub_oo : Ioo t₀ T ⊆ Ioo 0 T := Ioo_subset_Ioo_left ht₀0
  have hE_cont : ContinuousOn (fun t ↦ ∫ x in Ioo (0 : ℝ) 1, u x t ^ 2) (Icc t₀ T) :=
    continuousOn_integral_Ioo_sq_unit (husol.1.mono (prod_mono Subset.rfl hsub))
  have hE_diff : ∀ t ∈ Ioo t₀ T,
      DifferentiableAt ℝ (fun s ↦ ∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) t :=
    fun t ht ↦ (husol.2.2.2.2 t (hsub_oo ht)).1
  have hE_nonneg : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, u x T ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  have hS_anti : AntitoneOn (fun t ↦ ⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|) (Icc t₀ T) :=
    (cylindrical_max_norm_antitone hp_pos husol).mono hsub
  have hS_nonneg : 0 ≤ ⨆ x : Ioo (0 : ℝ) 1, |u x.1 T| :=
    Real.iSup_nonneg fun _ ↦ abs_nonneg _
  exact exp_mul_energy_linfty_bound ht₀T hα1 (fun t ht ↦ hp_pos t (hsub_oo ht))
    hp_cont hβ_cont hβ_diff hE_cont hE_diff hE_nonneg hS_anti hS_nonneg h_step

/-- **Proposition 3.1 (`\label{p2.3}`, `\eqref{4.6}`)**: for `0 ≤ α < 1`, if `β : [t₀, T] → ℝ`
satisfies `4 (|β_t(t)| + |q(t)|) ≤ (1 - α)^2 p(t)` on `(t₀, T)`, then any cylindrical degenerate
solution `u` satisfies
`sup_{x ∈ (0, 1)} |u(x, T)| ≤ ‖u(·, t₀)‖_{L²(0, 1)}
((1 - α) e^{-β(t₀)} ∫_{t₀}^T e^{β(t)} p(t) dt)^{-1/2}`. -/
theorem cylindrical_degenerate_linfty_estimate {α t₀ T : ℝ} {p q β : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp_pos : ∀ t ∈ Ioo 0 T, 0 < p t)
    (hp_cont : ContinuousOn p (Icc t₀ T))
    (husol : IsCylindricalDegenerateSol α p q T u)
    (hβ_cont : ContinuousOn β (Icc t₀ T))
    (hβ_diff : ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ β t)
    (hβ_bound : ∀ t ∈ Ioo t₀ T, 4 * (|deriv β t| + |q t|) ≤ (1 - α) ^ 2 * p t) :
    ⨆ x : Ioo (0 : ℝ) 1, |u x.1 T| ≤
      Real.sqrt (∫ x in Ioo (0 : ℝ) 1, u x t₀ ^ 2) *
        ((1 - α) * Real.exp (-β t₀) * ∫ t in t₀..T, Real.exp (β t) * p t) ^ (-(1 / 2 : ℝ)) :=
  cylindrical_degenerate_linfty_estimate_aux ht₀0 ht₀T hα1 hp_pos hp_cont husol hβ_cont hβ_diff
    fun t ht ↦ cylindrical_weighted_energy_deriv_le hα0 hα1 husol
      (Ioo_subset_Ioo_left ht₀0 ht) (hβ_diff t ht) (hβ_bound t ht)

/-- **Remark 3.2**: when `q(t) ≤ 0` on `(t₀, T)`, Proposition 3.1 holds under the weaker condition
`4 |β_t(t)| ≤ (1 - α)^2 p(t)`. -/
theorem cylindrical_degenerate_linfty_estimate_of_nonpos {α t₀ T : ℝ} {p q β : ℝ → ℝ}
    {u : ℝ → ℝ → ℝ} (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ < T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hp_pos : ∀ t ∈ Ioo 0 T, 0 < p t)
    (hp_cont : ContinuousOn p (Icc t₀ T))
    (husol : IsCylindricalDegenerateSol α p q T u)
    (hβ_cont : ContinuousOn β (Icc t₀ T))
    (hβ_diff : ∀ t ∈ Ioo t₀ T, DifferentiableAt ℝ β t)
    (hq_nonpos : ∀ t ∈ Ioo t₀ T, q t ≤ 0)
    (hβ_bound : ∀ t ∈ Ioo t₀ T, 4 * |deriv β t| ≤ (1 - α) ^ 2 * p t) :
    ⨆ x : Ioo (0 : ℝ) 1, |u x.1 T| ≤
      Real.sqrt (∫ x in Ioo (0 : ℝ) 1, u x t₀ ^ 2) *
        ((1 - α) * Real.exp (-β t₀) * ∫ t in t₀..T, Real.exp (β t) * p t) ^ (-(1 / 2 : ℝ)) :=
  cylindrical_degenerate_linfty_estimate_aux ht₀0 ht₀T hα1 hp_pos hp_cont husol hβ_cont hβ_diff
    fun t ht ↦ cylindrical_weighted_energy_deriv_le_of_nonpos hα0 hα1 husol
      (Ioo_subset_Ioo_left ht₀0 ht) (hβ_diff t ht) (hq_nonpos t ht) (hβ_bound t ht)

/-! ### Section 3.2: Coordinate Normalization (`\eqref{eq}`–`\eqref{n}`) -/

/-- Coordinate pullback `u(x, t) = y(l(t) x, t)` mapping the moving domain `(0, l(t))` to `(0, 1)`
(`Manuscript.tex`, line 882). -/
noncomputable def pullbackToUnit (L₀ k γ : ℝ) (y : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  y (movingBoundary L₀ k γ t * x) t

theorem pullbackToUnit_def (L₀ k γ : ℝ) (y : ℝ → ℝ → ℝ) (x t : ℝ) :
    pullbackToUnit L₀ k γ y x t = y (movingBoundary L₀ k γ t * x) t :=
  rfl

/-- **Equation `\eqref{n}`**: `‖y(·, t)‖_{L∞(0, l(t))} = ‖u(·, t)‖_{L∞(0, 1)}` for all `t ≥ 0`. -/
theorem spatialSupNorm_pullbackToUnit {L₀ k γ t : ℝ} (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t)
    (y : ℝ → ℝ → ℝ) :
    spatialSupNorm (movingBoundary L₀ k γ) y t =
      ⨆ x : Ioo (0 : ℝ) 1, |pullbackToUnit L₀ k γ y x.1 t| := by
  have hlt : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht
  have hrange : (range fun ξ : Ioo 0 (movingBoundary L₀ k γ t) ↦ |y ξ.1 t|) =
      range fun x : Ioo (0 : ℝ) 1 ↦ |pullbackToUnit L₀ k γ y x.1 t| := by
    ext r
    constructor
    · rintro ⟨⟨ξ, hξ0, hξl⟩, rfl⟩
      refine ⟨⟨ξ / movingBoundary L₀ k γ t, div_pos hξ0 hlt, (div_lt_one hlt).mpr hξl⟩, ?_⟩
      simp [pullbackToUnit_def, mul_div_cancel₀ _ hlt.ne']
    · rintro ⟨⟨x, hx0, hx1⟩, rfl⟩
      refine ⟨⟨movingBoundary L₀ k γ t * x, mul_pos hlt hx0,
        (mul_lt_iff_lt_one_right hlt).mpr hx1⟩, rfl⟩
  change (⨆ x : Ioo 0 (movingBoundary L₀ k γ t), |y x.1 t|) =
      ⨆ x : Ioo (0 : ℝ) 1, |pullbackToUnit L₀ k γ y x.1 t|
  rw [iSup, iSup, hrange]

/-- Space-time continuity of the shifted pullback `(x, s) ↦ pullbackToUnit L₀ k γ y x (t₁ + s)`
on `[0, 1] × [0, T - t₁]`. -/
private theorem continuousOn_pullbackToUnit_shift {α L₀ k γ t₁ T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁T : t₁ ≤ T)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y) :
    ContinuousOn (fun z : ℝ × ℝ ↦ pullbackToUnit L₀ k γ y z.1 (t₁ + z.2))
      (Icc 0 1 ×ˢ Icc 0 (T - t₁)) := by
  have hmap : ContinuousOn (fun z : ℝ × ℝ ↦ (movingBoundary L₀ k γ (t₁ + z.2) * z.1, t₁ + z.2))
      (Icc 0 1 ×ˢ Icc 0 (T - t₁)) := by
    refine ContinuousOn.prodMk ?_ (continuous_const.add continuous_snd).continuousOn
    refine ContinuousOn.mul ?_ continuous_fst.continuousOn
    intro z hz
    have ht : 0 ≤ t₁ + z.2 := by linarith [ht₁, hz.2.1]
    have h1 : ContinuousAt (fun r : ℝ ↦ movingBoundary L₀ k γ (t₁ + r)) z.2 :=
      (differentiableAt_movingBoundary hk ht).continuousAt.comp
        (continuous_const.add continuous_id).continuousAt
    exact (h1.comp continuous_snd.continuousAt).continuousWithinAt
  refine (hsol.1 t₁ T ht₁ ht₁T).comp hmap fun z hz ↦ ?_
  have ht : 0 ≤ t₁ + z.2 := by linarith [ht₁, hz.2.1]
  have hlt : 0 < movingBoundary L₀ k γ (t₁ + z.2) := movingBoundary_pos hL₀ hk ht
  exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
    ⟨mul_nonneg hlt.le hz.1.1, mul_le_of_le_one_right hlt.le hz.1.2⟩⟩

/-- Scaling identities for the spatial `L²` energy and weighted gradient energy of `pullbackToUnit`
on `(0, 1)` for `t > 0`. -/
private theorem pullback_slice_energy_identities {α L₀ k γ t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 < t)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y) :
    let l := movingBoundary L₀ k γ
    let u := pullbackToUnit L₀ k γ y
    IntegrableOn (fun x ↦ x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2) (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2) =
      (l t) ^ (1 - α) * ∫ ξ in Ioo 0 (l t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 ∧
    (∫ x in Ioo (0 : ℝ) 1, u x t ^ 2) =
      (l t)⁻¹ * ∫ ξ in Ioo 0 (l t), y ξ t ^ 2 := by
  intro l u
  have hlt : 0 < l t := movingBoundary_pos hL₀ hk ht.le
  have hderiv_eq : ∀ x ∈ Ioo (0 : ℝ) 1,
      deriv (fun ξ ↦ u ξ t) x = deriv (fun ζ ↦ y ζ t) (l t * x) * l t := by
    intro x hx
    have hξ : l t * x ∈ Ioo 0 (l t) := ⟨mul_pos hlt hx.1, (mul_lt_iff_lt_one_right hlt).mpr hx.2⟩
    have hc2 := (hsol.2.2.1 (l t * x, t) ⟨ht, hξ⟩).1
    have hdy : HasDerivAt (fun ζ ↦ y ζ t) (deriv (fun ζ ↦ y ζ t) (l t * x)) (l t * x) :=
      (hc2.differentiableAt two_ne_zero).hasDerivAt
    have hmul : HasDerivAt (fun ξ : ℝ ↦ l t * ξ) (l t) x := by
      simpa using (hasDerivAt_id x).const_mul (l t)
    exact (hdy.comp x hmul).deriv
  have hpt_eq : EqOn (fun x ↦ x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2)
      (fun x ↦ (l t) ^ (2 - α) *
        ((l t * x) ^ α * deriv (fun ζ ↦ y ζ t) (l t * x) ^ 2)) (Ioo 0 1) := by
    intro x hx
    dsimp only
    rw [hderiv_eq x hx, mul_rpow hlt.le hx.1.le]
    have hpow : (l t) ^ (2 - α) * (l t) ^ α = l t ^ 2 := by
      rw [← rpow_add hlt, show 2 - α + α = (2 : ℝ) by ring, rpow_two]
    calc x ^ α * (deriv (fun ζ ↦ y ζ t) (l t * x) * l t) ^ 2
        = (l t ^ 2) * (x ^ α * deriv (fun ζ ↦ y ζ t) (l t * x) ^ 2) := by ring
      _ = ((l t) ^ (2 - α) * (l t) ^ α) *
            (x ^ α * deriv (fun ζ ↦ y ζ t) (l t * x) ^ 2) := by rw [hpow]
      _ = (l t) ^ (2 - α) * ((l t) ^ α * x ^ α * deriv (fun ζ ↦ y ζ t) (l t * x) ^ 2) := by ring
  have hint_scaled : IntegrableOn
      (fun x ↦ (l t) ^ (2 - α) * ((l t * x) ^ α * deriv (fun ζ ↦ y ζ t) (l t * x) ^ 2))
      (Ioo 0 1) :=
    (integrableOn_Ioo_comp_mul_left hlt (hsol.2.2.2.1 t ht).1).const_mul _
  refine ⟨hint_scaled.congr_fun hpt_eq.symm measurableSet_Ioo, ?_, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioo hpt_eq, integral_const_mul]
    have hcov := mul_integral_Ioo_comp_mul_left hlt
      (fun ξ ↦ ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2)
    have hint_eq : ∫ x in Ioo (0 : ℝ) 1, (l t * x) ^ α * deriv (fun ζ ↦ y ζ t) (l t * x) ^ 2 =
        (l t)⁻¹ * ∫ ξ in Ioo 0 (l t), ξ ^ α * deriv (fun ζ ↦ y ζ t) ξ ^ 2 := by
      rw [← hcov, inv_mul_cancel_left₀ hlt.ne']
    rw [hint_eq, ← mul_assoc, ← rpow_neg_one, ← rpow_add hlt,
      show 2 - α + -1 = 1 - α by ring]
  · have hcov := mul_integral_Ioo_comp_mul_left hlt (fun ξ ↦ y ξ t ^ 2)
    dsimp [u, pullbackToUnit]
    rw [← hcov, inv_mul_cancel_left₀ hlt.ne']

/-- Differentiability and dissipation identity for the unit-interval `L²` energy of the
time-shifted pullback `s ↦ ∫ x in (0, 1), pullbackToUnit L₀ k γ y x (t₁ + s) ^ 2`. -/
private theorem pullback_energy_deriv_identity {α L₀ k γ t₁ T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (_ht₁T : t₁ < T)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y)
    {s : ℝ} (hs : s ∈ Ioo 0 (T - t₁)) :
    let l := movingBoundary L₀ k γ
    let u := fun x r ↦ pullbackToUnit L₀ k γ y x (t₁ + r)
    let p := fun r ↦ (l (t₁ + r)) ^ (α - 2)
    let q := fun r ↦ -k * γ * (1 + k * (t₁ + r))⁻¹
    DifferentiableAt ℝ (fun r ↦ ∫ x in Ioo (0 : ℝ) 1, u x r ^ 2) s ∧
    deriv (fun r ↦ ∫ x in Ioo (0 : ℝ) 1, u x r ^ 2) s =
      -2 * p s * (∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ s) x ^ 2) +
        q s * (∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) := by
  intro l u p q
  have hts : 0 < t₁ + s := by linarith [ht₁, hs.1]
  have hlt : 0 < l (t₁ + s) := movingBoundary_pos hL₀ hk hts.le
  obtain ⟨hdEy, hderivEy⟩ := (hsol.2.2.2.1 (t₁ + s) hts).2
  have hshift : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
    simpa using (hasDerivAt_id s).const_add t₁
  have hld : HasDerivAt (fun r ↦ l (t₁ + r)) (deriv l (t₁ + s)) s :=
    ((differentiableAt_movingBoundary hk hts.le).hasDerivAt.comp s hshift).congr_deriv
      (mul_one _)
  have hlinv : HasDerivAt (fun r ↦ (l (t₁ + r))⁻¹)
      (-(deriv l (t₁ + s) / l (t₁ + s) ^ 2)) s :=
    (hld.inv hlt.ne').congr_deriv (neg_div _ _)
  have hEy_comp : HasDerivAt (fun r ↦ ∫ ξ in Ioo 0 (l (t₁ + r)), y ξ (t₁ + r) ^ 2)
      (deriv (fun t ↦ ∫ ξ in Ioo 0 (l t), y ξ t ^ 2) (t₁ + s)) s :=
    (hdEy.hasDerivAt.comp s hshift).congr_deriv (mul_one _)
  have heq_fn : (fun r ↦ ∫ x in Ioo (0 : ℝ) 1, u x r ^ 2) =ᶠ[𝓝 s]
      fun r ↦ (l (t₁ + r))⁻¹ * ∫ ξ in Ioo 0 (l (t₁ + r)), y ξ (t₁ + r) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hs.1] with r hr
    have hr0 : 0 < t₁ + r := by
      have : 0 < r := hr
      linarith
    exact (pullback_slice_energy_identities hL₀ hk hr0 hsol).2.2
  have hprod := (hlinv.mul hEy_comp).congr_of_eventuallyEq heq_fn
  refine ⟨hprod.differentiableAt, ?_⟩
  rw [hprod.deriv, hderivEy]
  obtain ⟨_, hJ_eq, hE_eq⟩ := pullback_slice_energy_identities hL₀ hk hts hsol
  have hlog : deriv l (t₁ + s) * (l (t₁ + s))⁻¹ = k * γ * (1 + k * (t₁ + s))⁻¹ :=
    movingBoundary_log_deriv hL₀ hk hts.le
  have hpJ : p s * (∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ s) x ^ 2) =
      (l (t₁ + s))⁻¹ * ∫ ξ in Ioo 0 (l (t₁ + s)), ξ ^ α * deriv (fun ζ ↦ y ζ (t₁ + s)) ξ ^ 2 := by
    dsimp [p]
    rw [hJ_eq, ← mul_assoc, ← rpow_add hlt, show α - 2 + (1 - α) = -1 by ring, rpow_neg_one]
  have hqE : q s * (∫ x in Ioo (0 : ℝ) 1, u x s ^ 2) =
      -(deriv l (t₁ + s) / l (t₁ + s) ^ 2) * ∫ ξ in Ioo 0 (l (t₁ + s)), y ξ (t₁ + s) ^ 2 := by
    dsimp [q]
    rw [hE_eq, neg_mul, neg_mul, ← hlog]
    dsimp [l]
    field_simp [hlt.ne']
  rw [mul_assoc (-2 : ℝ), hpJ, hqE]
  ring

/-- **Equations `\eqref{eq}`–`\eqref{4.0}`**: if `y` solves `\eqref{eq}` on `Q_t` and is jointly
differentiable on `Q_t`, then for any `0 < t₁ < T`, the time-shifted spatial pullback
`u(x, s) = pullbackToUnit L₀ k γ y x (t₁ + s)` solves the cylindrical degenerate problem
`\eqref{4.0}` on `(0, 1) × (0, T - t₁)` with `p(s) = (l(t₁ + s))^{α - 2}` and
`q(s) = -k γ (1 + k (t₁ + s))⁻¹`. -/
theorem isCylindricalDegenerateSol_pullbackToUnit {α L₀ k γ t₁ T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁T : t₁ < T)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y)
    (hy_diff : ∀ p ∈ nonCylindricalRegion (movingBoundary L₀ k γ),
      DifferentiableAt ℝ (Function.uncurry y) p) :
    IsCylindricalDegenerateSol α
      (fun s ↦ (movingBoundary L₀ k γ (t₁ + s)) ^ (α - 2))
      (fun s ↦ -k * γ * (1 + k * (t₁ + s))⁻¹)
      (T - t₁)
      (fun x s ↦ pullbackToUnit L₀ k γ y x (t₁ + s)) := by
  let l := movingBoundary L₀ k γ
  let u := fun x s ↦ pullbackToUnit L₀ k γ y x (t₁ + s)
  let p := fun s ↦ (l (t₁ + s)) ^ (α - 2)
  let q := fun s ↦ -k * γ * (1 + k * (t₁ + s))⁻¹
  refine ⟨continuousOn_pullbackToUnit_shift hL₀ hk ht₁ ht₁T.le hsol, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hts : 0 < t₁ + s := by linarith [ht₁, hs.1]
    obtain ⟨hy0, hyl⟩ := hsol.2.1 (t₁ + s) hts
    dsimp [u, pullbackToUnit, l]
    rw [mul_zero, mul_one]
    exact ⟨hy0, hyl⟩
  · rintro ⟨x, s⟩ ⟨hx, hs⟩
    have hts : 0 < t₁ + s := by linarith [ht₁, hs.1]
    have hL : 0 < l (t₁ + s) := movingBoundary_pos hL₀ hk hts.le
    have hξ : l (t₁ + s) * x ∈ Ioo 0 (l (t₁ + s)) :=
      ⟨mul_pos hL hx.1, (mul_lt_iff_lt_one_right hL).mpr hx.2⟩
    obtain ⟨hc2, htd, haxd, hpde⟩ := hsol.2.2.1 (l (t₁ + s) * x, t₁ + s) ⟨hts, hξ⟩
    have hc2_u : ContDiffAt ℝ 2 (fun w ↦ u w s) x := by
      change ContDiffAt ℝ 2 ((fun η ↦ y η (t₁ + s)) ∘ (fun w ↦ l (t₁ + s) * w)) x
      exact hc2.comp x (contDiff_const.mul contDiff_id).contDiffAt
    have hshift : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add t₁
    have hld : HasDerivAt (fun r ↦ l (t₁ + r)) (deriv l (t₁ + s)) s :=
      ((differentiableAt_movingBoundary hk hts.le).hasDerivAt.comp s hshift).congr_deriv
        (mul_one _)
    have hφ : HasDerivAt (fun r ↦ (l (t₁ + r) * x, t₁ + r)) (deriv l (t₁ + s) * x, 1) s :=
      (hld.mul_const x).prodMk hshift
    have hy_joint := (hy_diff (l (t₁ + s) * x, t₁ + s) ⟨hts, hξ⟩).hasFDerivAt
    have hcomp_t : HasDerivAt (fun r ↦ u x r)
        (fderiv ℝ (Function.uncurry y) (l (t₁ + s) * x, t₁ + s) (deriv l (t₁ + s) * x, 1)) s :=
      hy_joint.comp_hasDerivAt (f := fun r ↦ (l (t₁ + r) * x, t₁ + r)) s hφ
    have hdx_y : deriv (fun η ↦ y η (t₁ + s)) (l (t₁ + s) * x) =
        fderiv ℝ (Function.uncurry y) (l (t₁ + s) * x, t₁ + s) (1, 0) :=
      (hy_joint.comp_hasDerivAt (f := fun η ↦ (η, t₁ + s)) (l (t₁ + s) * x)
        ((hasDerivAt_id (l (t₁ + s) * x)).prodMk (hasDerivAt_const _ (t₁ + s)))).deriv
    have hdt_y : deriv (fun r ↦ y (l (t₁ + s) * x) r) (t₁ + s) =
        fderiv ℝ (Function.uncurry y) (l (t₁ + s) * x, t₁ + s) (0, 1) :=
      (hy_joint.comp_hasDerivAt (f := fun r ↦ (l (t₁ + s) * x, r)) (t₁ + s)
        ((hasDerivAt_const (t₁ + s) (l (t₁ + s) * x)).prodMk (hasDerivAt_id (t₁ + s)))).deriv
    have hu_t_deriv : deriv (fun r ↦ u x r) s =
        (deriv l (t₁ + s) * x) * deriv (fun η ↦ y η (t₁ + s)) (l (t₁ + s) * x) +
          deriv (fun r ↦ y (l (t₁ + s) * x) r) (t₁ + s) := by
      rw [hcomp_t.deriv]
      have hv : (deriv l (t₁ + s) * x, (1 : ℝ)) =
          (deriv l (t₁ + s) * x) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, hdx_y, hdt_y]
    have hux_fn : EqOn (fun w ↦ p s * w ^ α * deriv (fun ζ ↦ u ζ s) w)
        (fun w ↦ (l (t₁ + s))⁻¹ *
          ((l (t₁ + s) * w) ^ α * deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w))) (Ioo 0 1) := by
      intro w hw
      have hξw : l (t₁ + s) * w ∈ Ioo 0 (l (t₁ + s)) :=
        ⟨mul_pos hL hw.1, (mul_lt_iff_lt_one_right hL).mpr hw.2⟩
      have hc2w := (hsol.2.2.1 (l (t₁ + s) * w, t₁ + s) ⟨hts, hξw⟩).1
      have hdyw : HasDerivAt (fun ζ ↦ y ζ (t₁ + s))
          (deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w)) (l (t₁ + s) * w) :=
        (hc2w.differentiableAt two_ne_zero).hasDerivAt
      have hmulw : HasDerivAt (fun ζ : ℝ ↦ l (t₁ + s) * ζ) (l (t₁ + s)) w := by
        simpa using (hasDerivAt_id w).const_mul (l (t₁ + s))
      have hduw : deriv (fun ζ ↦ u ζ s) w =
          deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w) * l (t₁ + s) :=
        (hdyw.comp w hmulw).deriv
      have hpow : (l (t₁ + s)) ^ (α - 2) * l (t₁ + s) = (l (t₁ + s))⁻¹ * (l (t₁ + s)) ^ α := by
        calc (l (t₁ + s)) ^ (α - 2) * l (t₁ + s)
            = (l (t₁ + s)) ^ (α - 2) * (l (t₁ + s)) ^ (1 : ℝ) := by rw [rpow_one]
          _ = (l (t₁ + s)) ^ (-1 + α) := by rw [← rpow_add hL]; congr 1; ring
          _ = (l (t₁ + s))⁻¹ * (l (t₁ + s)) ^ α := by rw [rpow_add hL, rpow_neg_one]
      dsimp [p]
      rw [hduw, mul_rpow hL.le hw.1.le]
      calc (l (t₁ + s)) ^ (α - 2) * w ^ α *
              (deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w) * l (t₁ + s))
          = ((l (t₁ + s)) ^ (α - 2) * l (t₁ + s)) * w ^ α *
              deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w) := by ring
        _ = ((l (t₁ + s))⁻¹ * (l (t₁ + s)) ^ α) * w ^ α *
              deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w) := by rw [hpow]
        _ = (l (t₁ + s))⁻¹ * ((l (t₁ + s)) ^ α * w ^ α *
              deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w)) := by ring
    have hmul_x : HasDerivAt (fun w : ℝ ↦ l (t₁ + s) * w) (l (t₁ + s)) x := by
      simpa using (hasDerivAt_id x).const_mul (l (t₁ + s))
    have hchain_ax : HasDerivAt
        (fun w ↦ (l (t₁ + s))⁻¹ *
          ((l (t₁ + s) * w) ^ α * deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * w)))
        ((l (t₁ + s))⁻¹ *
          (deriv (fun η ↦ η ^ α * deriv (fun ζ ↦ y ζ (t₁ + s)) η) (l (t₁ + s) * x) *
            l (t₁ + s))) x :=
      (haxd.hasDerivAt.comp x hmul_x).const_mul _
    have hax_u : HasDerivAt (fun w ↦ p s * w ^ α * deriv (fun ζ ↦ u ζ s) w)
        (deriv (fun η ↦ η ^ α * deriv (fun ζ ↦ y ζ (t₁ + s)) η) (l (t₁ + s) * x)) x := by
      refine (hchain_ax.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) hux_fn)).congr_deriv ?_
      rw [mul_left_comm, inv_mul_cancel₀ hL.ne', mul_one]
    have hdu_x : deriv (fun ζ ↦ u ζ s) x =
        deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * x) * l (t₁ + s) := by
      have hdy : HasDerivAt (fun ζ ↦ y ζ (t₁ + s))
          (deriv (fun ζ ↦ y ζ (t₁ + s)) (l (t₁ + s) * x)) (l (t₁ + s) * x) :=
        (hc2.differentiableAt two_ne_zero).hasDerivAt
      exact (hdy.comp x hmul_x).deriv
    refine ⟨hc2_u, hcomp_t.differentiableAt, hax_u.differentiableAt, ?_⟩
    rw [hu_t_deriv, hax_u.deriv, hdu_x]
    have hlog := movingBoundary_log_deriv (γ := γ) hL₀ hk hts.le
    have hdl_eq : deriv l (t₁ + s) = k * γ * (1 + k * (t₁ + s))⁻¹ * l (t₁ + s) := by
      calc deriv l (t₁ + s) = (deriv l (t₁ + s) * (l (t₁ + s))⁻¹) * l (t₁ + s) := by
              rw [mul_assoc, inv_mul_cancel₀ hL.ne', mul_one]
        _ = k * γ * (1 + k * (t₁ + s))⁻¹ * l (t₁ + s) := by rw [hlog]
    dsimp [q]
    rw [hdl_eq]
    linarith
  · intro s hs
    exact (pullback_slice_energy_identities hL₀ hk (by linarith [ht₁, hs.1]) hsol).1
  · intro s hs
    exact pullback_energy_deriv_identity hL₀ hk ht₁ ht₁T hsol hs

/-- Nonincreasing spatial supremum norm of a global system solution `y` on `[t₁, T]` for `t₁ > 0`
via `noncylindrical_le_of_parabolicBoundary_le` and `noncylindrical_ge_of_parabolicBoundary_ge`. -/
private theorem systemSolution_spatialSupNorm_antitone {α L₀ k γ t₁ T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (_ht₁T : t₁ ≤ T)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y) :
    AntitoneOn (spatialSupNorm (movingBoundary L₀ k γ) y) (Icc t₁ T) := by
  let l := movingBoundary L₀ k γ
  intro s₁ hs₁ s₂ hs₂ hs₁s₂
  rcases hs₁s₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hs₁_pos : 0 < s₁ := by linarith [ht₁, hs₁.1]
  let M := spatialSupNorm l y s₁
  have hM_nonneg : 0 ≤ M := Real.iSup_nonneg fun _ ↦ abs_nonneg _
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ y p.1 p.2)
      {p : ℝ × ℝ | p.2 ∈ Icc s₁ s₂ ∧ p.1 ∈ Icc 0 (l p.2)} :=
    hsol.1 s₁ s₂ hs₁_pos hlt.le
  have hl_cont : ContinuousOn l (Icc s₁ s₂) := fun t ht ↦
    (differentiableAt_movingBoundary hk
      (by linarith [hs₁_pos, ht.1])).continuousAt.continuousWithinAt
  have hl_pos : ∀ t ∈ Icc s₁ s₂, 0 < l t := fun t ht ↦
    movingBoundary_pos hL₀ hk (by linarith [hs₁_pos, ht.1])
  have ha_pos : ∀ p : ℝ × ℝ, p.2 ∈ Ioo s₁ s₂ → p.1 ∈ Ioo 0 (l p.2) → 0 < p.1 ^ α :=
    fun p _ hx ↦ rpow_pos_of_pos hx.1 α
  have ha_cont : ∀ p : ℝ × ℝ, p.2 ∈ Ioo s₁ s₂ → p.1 ∈ Ioo 0 (l p.2) →
      ContinuousAt (fun x : ℝ ↦ x ^ α) p.1 :=
    fun p _ hx ↦ Real.continuousAt_rpow_const p.1 α (Or.inl hx.1.ne')
  have hpde : ∀ p : ℝ × ℝ, p.2 ∈ Ioo s₁ s₂ → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun x ↦ y x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ y p.1 t) p.2 ∧
      deriv (fun t ↦ y p.1 t) p.2 -
        deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ p.2) x) p.1 +
        0 * deriv (fun ξ ↦ y ξ p.2) p.1 ≤ 0 := by
    intro p ht hx
    obtain ⟨hc2, htd, _, heq⟩ := hsol.2.2.1 p ⟨by linarith [hs₁_pos, ht.1], hx⟩
    exact ⟨hc2, htd, by linarith⟩
  have hpde_ge : ∀ p : ℝ × ℝ, p.2 ∈ Ioo s₁ s₂ → p.1 ∈ Ioo 0 (l p.2) →
      ContDiffAt ℝ 2 (fun x ↦ y x p.2) p.1 ∧
      DifferentiableAt ℝ (fun t ↦ y p.1 t) p.2 ∧
      0 ≤ deriv (fun t ↦ y p.1 t) p.2 -
        deriv (fun x ↦ x ^ α * deriv (fun ξ ↦ y ξ p.2) x) p.1 +
        0 * deriv (fun ξ ↦ y ξ p.2) p.1 := by
    intro p ht hx
    obtain ⟨hc2, htd, _, heq⟩ := hsol.2.2.1 p ⟨by linarith [hs₁_pos, ht.1], hx⟩
    exact ⟨hc2, htd, by linarith⟩
  have hcont_s₁ : ContinuousOn (fun x ↦ y x s₁) (Icc 0 (l s₁)) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨⟨le_rfl, hlt.le⟩, hx⟩
  have hbdd : BddAbove (range fun x : Ioo 0 (l s₁) ↦ |y x.1 s₁|) :=
    bddAbove_abs_Ioo hcont_s₁
  have hinit_le : ∀ x ∈ Icc 0 (l s₁), y x s₁ ≤ M := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [(hsol.2.1 s₁ hs₁_pos).1]; exact hM_nonneg
    · rcases hx.2.eq_or_lt with rfl | hxl
      · rw [(hsol.2.1 s₁ hs₁_pos).2]; exact hM_nonneg
      · exact (le_abs_self _).trans (le_ciSup hbdd ⟨x, hx0, hxl⟩)
  have hinit_ge : ∀ x ∈ Icc 0 (l s₁), -M ≤ y x s₁ := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hx0
    · rw [(hsol.2.1 s₁ hs₁_pos).1]; exact neg_nonpos.mpr hM_nonneg
    · rcases hx.2.eq_or_lt with rfl | hxl
      · rw [(hsol.2.1 s₁ hs₁_pos).2]; exact neg_nonpos.mpr hM_nonneg
      · exact (abs_le.mp (le_ciSup hbdd ⟨x, hx0, hxl⟩)).1
  have hlat_le : ∀ t ∈ Icc s₁ s₂, y 0 t ≤ M ∧ y (l t) t ≤ M := fun t ht ↦ by
    obtain ⟨h0, hl⟩ := hsol.2.1 t (by linarith [hs₁_pos, ht.1])
    rw [h0, hl]; exact ⟨hM_nonneg, hM_nonneg⟩
  have hlat_ge : ∀ t ∈ Icc s₁ s₂, -M ≤ y 0 t ∧ -M ≤ y (l t) t := fun t ht ↦ by
    obtain ⟨h0, hl⟩ := hsol.2.1 t (by linarith [hs₁_pos, ht.1])
    rw [h0, hl]; exact ⟨neg_nonpos.mpr hM_nonneg, neg_nonpos.mpr hM_nonneg⟩
  have hle := noncylindrical_le_of_parabolicBoundary_le (a := fun x _ ↦ x ^ α) (b := fun _ _ ↦ 0)
    hlt hl_cont hl_pos hu_cont ha_pos ha_cont hpde hinit_le hlat_le s₂ ⟨hlt.le, le_rfl⟩
  have hge := noncylindrical_ge_of_parabolicBoundary_ge (a := fun x _ ↦ x ^ α) (b := fun _ _ ↦ 0)
    hlt hl_cont hl_pos hu_cont ha_pos ha_cont hpde_ge hinit_ge hlat_ge s₂ ⟨hlt.le, le_rfl⟩
  have hne : Nonempty (Ioo 0 (l s₂)) :=
    ⟨⟨l s₂ / 2, half_pos (hl_pos s₂ ⟨hlt.le, le_rfl⟩), half_lt_self (hl_pos s₂ ⟨hlt.le, le_rfl⟩)⟩⟩
  refine ciSup_le fun x ↦ abs_le.mpr ⟨hge x.1 (Ioo_subset_Icc_self x.2),
    hle x.1 (Ioo_subset_Icc_self x.2)⟩

/-- Continuity of `t ↦ (movingBoundary L₀ k γ t) ^ r` on `[t₁, T]` for `0 < L₀`, `0 < k`, and
`0 < t₁`. -/
private theorem continuousOn_movingBoundary_rpow {L₀ k γ r t₁ T : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) :
    ContinuousOn (fun t ↦ (movingBoundary L₀ k γ t) ^ r) (Icc t₁ T) := by
  intro t ht
  have ht0 : 0 ≤ t := by linarith [ht₁, ht.1]
  have hlt : 0 < movingBoundary L₀ k γ t := movingBoundary_pos hL₀ hk ht0
  exact ((Real.continuousAt_rpow_const (movingBoundary L₀ k γ t) r
    (Or.inl hlt.ne')).comp (differentiableAt_movingBoundary hk ht0).continuousAt).continuousWithinAt

/-- Expansion `(movingBoundary L₀ k γ t) ^ (α - 2) = L₀ ^ (α - 2) * (1 + k * t) ^ (γ * (α - 2))`. -/
private theorem movingBoundary_rpow_alpha_sub_two {α L₀ k γ t : ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht : 0 ≤ t) :
    (movingBoundary L₀ k γ t) ^ (α - 2) =
      L₀ ^ (α - 2) * (1 + k * t) ^ (γ * (α - 2)) := by
  have h1kt : 0 < 1 + k * t := by nlinarith
  rw [movingBoundary_def, mul_rpow hL₀.le (rpow_nonneg h1kt.le _), ← rpow_mul h1kt.le]

/-- Shared $L^\infty$ decay estimate for any global system solution `IsSystemSolution α L₀ k γ y₀ y`
on `[t₁, T]` (`0 < t₁ < T`) via the cylindrical pullback energy inequality. -/
theorem systemSolution_pullback_linfty_bound {α L₀ k γ t₁ T : ℝ} {β : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁T : t₁ < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y)
    (hβ_cont : ContinuousOn β (Icc t₁ T))
    (hβ_diff : ∀ t ∈ Ioo t₁ T, DifferentiableAt ℝ β t)
    (hβ_step : ∀ t ∈ Ioo t₁ T,
      deriv β t + (-k * γ * (1 + k * t)⁻¹) ≤
        ((1 - α) ^ 2 / 4) * (movingBoundary L₀ k γ t) ^ (α - 2)) :
    spatialSupNorm (movingBoundary L₀ k γ) y T ≤
      Real.sqrt ((movingBoundary L₀ k γ t₁)⁻¹) * ‖y₀‖ *
        ((1 - α) * Real.exp (-β t₁) *
          ∫ t in t₁..T, Real.exp (β t) * (movingBoundary L₀ k γ t) ^ (α - 2)) ^ (-(1 / 2 : ℝ)) := by
  let l := movingBoundary L₀ k γ
  let u := pullbackToUnit L₀ k γ y
  let p := fun t ↦ (l t) ^ (α - 2)
  let q := fun t ↦ -k * γ * (1 + k * t)⁻¹
  let E := fun t ↦ ∫ x in Ioo (0 : ℝ) 1, u x t ^ 2
  let S := fun t ↦ ⨆ x : Ioo (0 : ℝ) 1, |u x.1 t|
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_sq : 0 < (1 - α) ^ 2 := sq_pos_of_pos h1α
  have hp_pos : ∀ t ∈ Ioo t₁ T, 0 < p t := fun t ht ↦
    rpow_pos_of_pos (movingBoundary_pos hL₀ hk (by linarith [ht₁, ht.1])) _
  have hp_cont : ContinuousOn p (Icc t₁ T) :=
    continuousOn_movingBoundary_rpow hL₀ hk ht₁
  have hE_cont : ContinuousOn E (Icc t₁ T) := by
    have hE0 := continuousOn_integral_Ioo_sq_unit
      (u := fun x r ↦ pullbackToUnit L₀ k γ y x (t₁ + r)) (t₀ := 0) (T := T - t₁)
      (continuousOn_pullbackToUnit_shift hL₀ hk ht₁ ht₁T.le hsol)
    have hmap : ContinuousOn (fun t : ℝ ↦ t - t₁) (Icc t₁ T) :=
      (continuous_id.sub continuous_const).continuousOn
    refine (hE0.comp hmap fun t ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₁⟩).congr ?_
    intro t _
    dsimp [E, u]
    simp [add_sub_cancel]
  have hE_diff : ∀ t ∈ Ioo t₁ T, DifferentiableAt ℝ E t := by
    intro t ht
    have hs : t - t₁ ∈ Ioo 0 (T - t₁) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 t₁⟩
    obtain ⟨hd, _⟩ := pullback_energy_deriv_identity hL₀ hk ht₁ ht₁T hsol hs
    have hshift : HasDerivAt (fun r : ℝ ↦ r - t₁) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₁
    have hd' := (hd.hasDerivAt.comp t hshift).differentiableAt
    have hshift_fn :
        (fun r ↦ ∫ x in Ioo (0 : ℝ) 1,
          (fun x r ↦ pullbackToUnit L₀ k γ y x (t₁ + r)) x r ^ 2) ∘
        (fun r ↦ r - t₁) = E := by
      ext r; dsimp [E, u]; simp [add_sub_cancel]
    rwa [hshift_fn] at hd'
  have hE_deriv : ∀ t ∈ Ioo t₁ T,
      deriv E t = -2 * p t * (∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2) +
        q t * E t := by
    intro t ht
    have hs : t - t₁ ∈ Ioo 0 (T - t₁) := ⟨sub_pos.mpr ht.1, sub_lt_sub_right ht.2 t₁⟩
    obtain ⟨hd, hderiv⟩ := pullback_energy_deriv_identity hL₀ hk ht₁ ht₁T hsol hs
    have hshift : HasDerivAt (fun r : ℝ ↦ r - t₁) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₁
    have hd' := hd.hasDerivAt.comp t hshift
    have hshift_fn :
        (fun r ↦ ∫ x in Ioo (0 : ℝ) 1,
          (fun x r ↦ pullbackToUnit L₀ k γ y x (t₁ + r)) x r ^ 2) ∘
        (fun r ↦ r - t₁) = E := by
      ext r; dsimp [E, u]; simp [add_sub_cancel]
    have h1 : deriv E t =
        deriv (fun r ↦ ∫ x in Ioo (0 : ℝ) 1,
          (fun x r ↦ pullbackToUnit L₀ k γ y x (t₁ + r)) x r ^ 2) (t - t₁) := by
      rw [← hshift_fn, hd'.deriv, mul_one]
    rw [h1, hderiv]
    dsimp [E, u, p, q, l]
    simp [add_sub_cancel]
  have hS_anti : AntitoneOn S (Icc t₁ T) := by
    intro s₁ hs₁ s₂ hs₂ hs₁s₂
    have h1 := spatialSupNorm_pullbackToUnit (γ := γ) (t := s₁) hL₀ hk (by linarith [ht₁, hs₁.1]) y
    have h2 := spatialSupNorm_pullbackToUnit (γ := γ) (t := s₂) hL₀ hk (by linarith [ht₁, hs₂.1]) y
    dsimp [S, u]; rw [← h1, ← h2]
    exact systemSolution_spatialSupNorm_antitone hL₀ hk ht₁ ht₁T.le hsol hs₁ hs₂ hs₁s₂
  have h_ineq : ∀ t ∈ Ioo t₁ T,
      deriv (fun s ↦ Real.exp (β s) * E s) t ≤ -(1 - α) * Real.exp (β t) * p t * S t ^ 2 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht₁, ht.1]
    have hlt : 0 < l t := movingBoundary_pos hL₀ hk ht0.le
    let J := ∫ x in Ioo (0 : ℝ) 1, x ^ α * deriv (fun ξ ↦ u ξ t) x ^ 2
    have hJ_nonneg : 0 ≤ J := setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
    have hu_cont : ContinuousOn (fun x ↦ u x t) (Icc 0 1) :=
      (hsol.1 t t ht0 le_rfl).comp
        ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨mul_nonneg hlt.le hx.1, mul_le_of_le_one_right hlt.le hx.2⟩⟩
    obtain ⟨hy0, hyl⟩ := hsol.2.1 t ht0
    have hu0 : u 0 t = 0 := by dsimp [u, pullbackToUnit, l]; rw [mul_zero]; exact hy0
    have hu1 : u 1 t = 0 := by dsimp [u, pullbackToUnit, l]; rw [mul_one]; exact hyl
    have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun ξ ↦ u ξ t) (deriv (fun ξ ↦ u ξ t) x) x := by
      intro x hx
      have hξ : l t * x ∈ Ioo 0 (l t) := ⟨mul_pos hlt hx.1, (mul_lt_iff_lt_one_right hlt).mpr hx.2⟩
      have hc2 := (hsol.2.2.1 (l t * x, t) ⟨ht0, hξ⟩).1
      have hdy := (hc2.differentiableAt two_ne_zero).hasDerivAt
      have hmul : HasDerivAt (fun ξ : ℝ ↦ l t * ξ) (l t) x := by
        simpa using (hasDerivAt_id x).const_mul (l t)
      exact (hdy.comp x hmul).congr_deriv (hdy.comp x hmul).deriv.symm
    have hint_J := (pullback_slice_energy_identities hL₀ hk ht0 hsol).1
    have hhardy : E t ≤ hardyConstAlpha α * J :=
      MeasureTheory.integral_sq_le_weighted_hardy hα1 hu_cont hu0 hu_deriv hint_J
    have hmax_sq : (1 - α) * S t ^ 2 ≤ J := by
      have hne : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
      have hS_nonneg : 0 ≤ S t := Real.iSup_nonneg fun _ ↦ abs_nonneg _
      have hS_le : S t ≤ Real.sqrt (J / (1 - α)) := by
        refine ciSup_le fun x ↦ ?_
        have hpt := MeasureTheory.one_sub_mul_sq_le_integral_rpow_mul_sq_of_right_zero
          hα0 hα1 hu_cont hu1 hu_deriv hint_J (Ioo_subset_Icc_self x.2)
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs]
        exact (le_div_iff₀' h1α).mpr hpt
      have hS_sq : S t ^ 2 ≤ J / (1 - α) := by
        calc S t ^ 2 ≤ Real.sqrt (J / (1 - α)) ^ 2 := pow_le_pow_left₀ hS_nonneg hS_le 2
          _ = J / (1 - α) := Real.sq_sqrt (div_nonneg hJ_nonneg h1α.le)
      exact (le_div_iff₀' h1α).mp hS_sq
    have hcoeff_le : (deriv β t + q t) * E t ≤ p t * J := by
      have hE_nonneg : 0 ≤ E t := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
      have hB_nonneg : 0 ≤ ((1 - α) ^ 2 / 4) * p t := by
        have := (hp_pos t ht).le; positivity
      calc (deriv β t + q t) * E t ≤ (((1 - α) ^ 2 / 4) * p t) * E t :=
            mul_le_mul_of_nonneg_right (hβ_step t ht) hE_nonneg
        _ ≤ (((1 - α) ^ 2 / 4) * p t) * (hardyConstAlpha α * J) :=
            mul_le_mul_of_nonneg_left hhardy hB_nonneg
        _ = p t * J := by rw [hardyConstAlpha_def]; field_simp [h1α_sq.ne']
    have hd_prod : deriv (fun s ↦ Real.exp (β s) * E s) t =
        Real.exp (β t) * (-2 * p t * J + (deriv β t + q t) * E t) := by
      have hd := ((hβ_diff t ht).hasDerivAt.exp.mul (hE_diff t ht).hasDerivAt).deriv
      change deriv (fun s ↦ Real.exp (β s) * E s) t = _ at hd
      rw [hd, hE_deriv t ht]
      ring
    rw [hd_prod]
    have hexp_pos : 0 < Real.exp (β t) := Real.exp_pos _
    have hpJ : (1 - α) * p t * S t ^ 2 ≤ p t * J := by
      calc (1 - α) * p t * S t ^ 2 = p t * ((1 - α) * S t ^ 2) := by ring
        _ ≤ p t * J := mul_le_mul_of_nonneg_left hmax_sq (hp_pos t ht).le
    calc Real.exp (β t) * (-2 * p t * J + (deriv β t + q t) * E t)
        ≤ Real.exp (β t) * (-(p t * J)) := mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
      _ ≤ Real.exp (β t) * (-((1 - α) * p t * S t ^ 2)) :=
          mul_le_mul_of_nonneg_left (neg_le_neg hpJ) hexp_pos.le
      _ = -(1 - α) * Real.exp (β t) * p t * S t ^ 2 := by ring
  have hbound := exp_mul_energy_linfty_bound ht₁T hα1 hp_pos hp_cont hβ_cont hβ_diff
    hE_cont hE_diff (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
    hS_anti (Real.iSup_nonneg fun _ ↦ abs_nonneg _) h_ineq
  have hST_eq : spatialSupNorm l y T = S T :=
    spatialSupNorm_pullbackToUnit hL₀ hk (by linarith [ht₁, ht₁T]) y
  have hE_t₁ : E t₁ ≤ (l t₁)⁻¹ * ‖y₀‖ ^ 2 := by
    have hlt₁ : 0 < l t₁ := movingBoundary_pos hL₀ hk ht₁.le
    change ∫ x in Ioo (0 : ℝ) 1, u x t₁ ^ 2 ≤ (l t₁)⁻¹ * ‖y₀‖ ^ 2
    rw [(pullback_slice_energy_identities hL₀ hk ht₁ hsol).2.2]
    exact mul_le_mul_of_nonneg_left (hsol.2.2.2.2.1 t₁ ht₁) (inv_nonneg.mpr hlt₁.le)
  have hsqrt_le : Real.sqrt (E t₁) ≤ Real.sqrt ((l t₁)⁻¹) * ‖y₀‖ := by
    have hlt₁ : 0 < l t₁ := movingBoundary_pos hL₀ hk ht₁.le
    calc Real.sqrt (E t₁) ≤ Real.sqrt ((l t₁)⁻¹ * ‖y₀‖ ^ 2) := Real.sqrt_le_sqrt hE_t₁
      _ = Real.sqrt ((l t₁)⁻¹) * Real.sqrt (‖y₀‖ ^ 2) :=
          Real.sqrt_mul (inv_nonneg.mpr hlt₁.le) _
      _ = Real.sqrt ((l t₁)⁻¹) * ‖y₀‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hST_eq]
  set D := ((1 - α) * Real.exp (-β t₁) * ∫ t in t₁..T, Real.exp (β t) * p t) ^ (-(1 / 2 : ℝ))
  have hD_nonneg : 0 ≤ D := rpow_nonneg (mul_nonneg (mul_nonneg h1α.le (Real.exp_pos _).le)
    (intervalIntegral.integral_nonneg ht₁T.le fun t ht ↦
      mul_nonneg (Real.exp_pos _).le (rpow_nonneg (movingBoundary_pos hL₀ hk
        (by linarith [ht₁, ht.1])).le _))) _
  exact hbound.trans (mul_le_mul_of_nonneg_right hsqrt_le hD_nonneg)

/-! ### Section 3.2: Upper Decay Bounds (`Theorem \ref{t1.2}` (1) and (2)) -/

/-- Integrating `exp(β(t)) p(t)` when `β'(t) = c p(t)` (`c > 0`) and `β(T) ≥ β(t₁) + log 2`. -/
private theorem integral_exp_mul_p_rpow_neg_half_le {α c t₁ T : ℝ} {p β : ℝ → ℝ}
    (ht₁T : t₁ < T) (hα1 : α < 1) (hc : 0 < c)
    (hp_cont : ContinuousOn p (Icc t₁ T))
    (hβ_cont : ContinuousOn β (Icc t₁ T))
    (hβ_deriv : ∀ t ∈ Icc t₁ T, HasDerivAt β (c * p t) t)
    (hβ_large : β t₁ + Real.log 2 ≤ β T) :
    ((1 - α) * Real.exp (-β t₁) * ∫ t in t₁..T, Real.exp (β t) * p t) ^ (-(1 / 2 : ℝ)) ≤
      ((1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 2) * β T) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hftc : ∀ t ∈ uIcc t₁ T,
      HasDerivAt (fun s ↦ c⁻¹ * Real.exp (β s)) (Real.exp (β t) * p t) t := by
    intro t ht
    rw [uIcc_of_le ht₁T.le] at ht
    refine (((hβ_deriv t ht).exp).const_mul c⁻¹).congr_deriv ?_
    calc c⁻¹ * (Real.exp (β t) * (c * p t)) = (c⁻¹ * c) * (Real.exp (β t) * p t) := by ring
      _ = Real.exp (β t) * p t := by rw [inv_mul_cancel₀ hc.ne', one_mul]
  have hint : IntervalIntegrable (fun t ↦ Real.exp (β t) * p t) volume t₁ T :=
    ((Real.continuous_exp.comp_continuousOn hβ_cont).mul hp_cont).intervalIntegrable_of_Icc
      ht₁T.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
  have hexp2 : 2 * Real.exp (β t₁) ≤ Real.exp (β T) := by
    calc 2 * Real.exp (β t₁) = Real.exp (Real.log 2) * Real.exp (β t₁) := by
          rw [Real.exp_log zero_lt_two]
      _ = Real.exp (β t₁ + Real.log 2) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp (β T) := Real.exp_le_exp.mpr hβ_large
  have hdiff_ge : (1 / 2 : ℝ) * Real.exp (β T) ≤ Real.exp (β T) - Real.exp (β t₁) := by linarith
  have hI_low : (1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹ * Real.exp (β T) ≤
      (1 - α) * Real.exp (-β t₁) * (c⁻¹ * (Real.exp (β T) - Real.exp (β t₁))) := by
    have hpre : 0 ≤ (1 - α) * Real.exp (-β t₁) := mul_nonneg h1α.le (Real.exp_pos _).le
    calc (1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹ * Real.exp (β T)
        = (1 - α) * Real.exp (-β t₁) * (c⁻¹ * ((1 / 2 : ℝ) * Real.exp (β T))) := by ring
      _ ≤ (1 - α) * Real.exp (-β t₁) * (c⁻¹ * (Real.exp (β T) - Real.exp (β t₁))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_ge (inv_nonneg.mpr hc.le)) hpre
  set L := (1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹
  have hL_pos : 0 < L := by positivity
  have hLE_pos : 0 < L * Real.exp (β T) := mul_pos hL_pos (Real.exp_pos _)
  rw [← mul_sub]
  calc ((1 - α) * Real.exp (-β t₁) * (c⁻¹ * (Real.exp (β T) - Real.exp (β t₁)))) ^ (-(1 / 2 : ℝ))
      ≤ (L * Real.exp (β T)) ^ (-(1 / 2 : ℝ)) :=
        rpow_le_rpow_of_nonpos hLE_pos hI_low (by norm_num)
    _ = L ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2) * β T) := by
        rw [mul_rpow hL_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
        ring_nf

/-- Combined `exp(-(1/2) β(T))` spatial $L^\infty$ bound when `β'(t) = c p(t)` for `t ≥ 0`. -/
private theorem systemSolution_pullback_exp_half_bound {α L₀ k γ c t₁ T : ℝ} {β : ℝ → ℝ}
    (hL₀ : 0 < L₀) (hk : 0 < k) (ht₁ : 0 < t₁) (ht₁T : t₁ < T)
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hc : 0 < c)
    {y₀ : Lp ℝ 2 (volume.restrict (Ioo 0 L₀))} {y : ℝ → ℝ → ℝ}
    (hsol : IsSystemSolution α L₀ k γ y₀ y)
    (hβ_deriv : ∀ t ≥ 0, HasDerivAt β (c * (movingBoundary L₀ k γ t) ^ (α - 2)) t)
    (hβ_step : ∀ t ∈ Ioo t₁ T,
      deriv β t + (-k * γ * (1 + k * t)⁻¹) ≤
        ((1 - α) ^ 2 / 4) * (movingBoundary L₀ k γ t) ^ (α - 2))
    (hβ_large : β t₁ + Real.log 2 ≤ β T) :
    spatialSupNorm (movingBoundary L₀ k γ) y T ≤
      Real.sqrt ((movingBoundary L₀ k γ t₁)⁻¹) *
        ((1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ)) *
        ‖y₀‖ * Real.exp (-(1 / 2) * β T) := by
  have hβ_cont : ContinuousOn β (Icc t₁ T) := fun t ht ↦
    (hβ_deriv t (by linarith [ht₁, ht.1])).continuousAt.continuousWithinAt
  have hp_cont : ContinuousOn (fun t ↦ (movingBoundary L₀ k γ t) ^ (α - 2)) (Icc t₁ T) :=
    continuousOn_movingBoundary_rpow hL₀ hk ht₁
  have hmain := systemSolution_pullback_linfty_bound hL₀ hk ht₁ ht₁T hα0 hα1 hsol
    hβ_cont (fun t ht ↦ (hβ_deriv t (by linarith [ht₁, ht.1])).differentiableAt) hβ_step
  have hint_est := integral_exp_mul_p_rpow_neg_half_le ht₁T hα1 hc hp_cont hβ_cont
    (fun t ht ↦ hβ_deriv t (by linarith [ht₁, ht.1])) hβ_large
  calc spatialSupNorm (movingBoundary L₀ k γ) y T
      ≤ Real.sqrt ((movingBoundary L₀ k γ t₁)⁻¹) * ‖y₀‖ *
          ((1 - α) * Real.exp (-β t₁) *
            ∫ t in t₁..T, Real.exp (β t) * (movingBoundary L₀ k γ t) ^ (α - 2)) ^ (-(1 / 2 : ℝ)) :=
        hmain
    _ ≤ Real.sqrt ((movingBoundary L₀ k γ t₁)⁻¹) * ‖y₀‖ *
          (((1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(1 / 2) * β T)) :=
        mul_le_mul_of_nonneg_left hint_est (by positivity)
    _ = Real.sqrt ((movingBoundary L₀ k γ t₁)⁻¹) *
          ((1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ)) *
          ‖y₀‖ * Real.exp (-(1 / 2) * β T) := by ring

/-- Derivative of `t ↦ (a / (k * m)) * (1 + k * t) ^ m` for `0 < k` and `0 ≤ t`. -/
private theorem hasDerivAt_power_weight {a k m t : ℝ} (hk : 0 < k) (hm : m ≠ 0) (ht : 0 ≤ t) :
    HasDerivAt (fun s : ℝ ↦ (a / (k * m)) * (1 + k * s) ^ m) (a * (1 + k * t) ^ (m - 1)) t := by
  have h1kt : 0 < 1 + k * t := by nlinarith
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
    simpa using ((hasDerivAt_id t).const_mul k).const_add 1
  have hrpow := (hbase.rpow_const (p := m) (Or.inl h1kt.ne')).const_mul (a / (k * m))
  refine hrpow.congr_deriv ?_
  field_simp [hk.ne', hm]

/-- **Theorem 1.2 (1), exponential regime (`γ ≤ 0`)**: for `0 < α < 1`, `0 < L₀`, `0 < k`, and
`γ ≤ 0`, system `\eqref{eq}` is exponentially stable in the `L∞` sense. -/
theorem degenerate_exponential_stable {α L₀ k γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) (hγ : γ ≤ 0) :
    IsExponentiallyStable α L₀ k γ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hγα2 : 0 ≤ γ * (α - 2) := mul_nonneg_of_nonpos_of_nonpos hγ (by linarith)
  set m : ℝ := γ * (α - 2) + 1
  have hm1 : 1 ≤ m := by dsimp [m]; linarith
  have hm_pos : 0 < m := by linarith
  set A : ℝ := (1 - α) ^ 2 * L₀ ^ (α - 2)
  have hA_pos : 0 < A := mul_pos (sq_pos_of_pos h1α) (rpow_pos_of_pos hL₀ _)
  set t₁ : ℝ := max 1 (8 * (-γ) / A)
  have ht₁_pos : 0 < t₁ := by linarith [le_max_left (1 : ℝ) (8 * (-γ) / A)]
  set β : ℝ → ℝ := fun t ↦ (A / (8 * k * m)) * (1 + k * t) ^ m
  set Ctilde : ℝ := (1 / 2) * ((A * k ^ m) / (8 * k * m))
  have hCtilde_pos : 0 < Ctilde := by positivity
  set t₀ : ℝ := max (t₁ + 1) (max 0 (β t₁ + Real.log 2) / (A / (8 * m)))
  have ht₀_gt_t₁ : t₁ < t₀ := by
    have h1 : t₁ + 1 ≤ t₀ := le_max_left (t₁ + 1) (max 0 (β t₁ + Real.log 2) / (A / (8 * m)))
    linarith
  have ht₀_pos : 0 < t₀ := by linarith
  set c : ℝ := (A / 8) / L₀ ^ (α - 2)
  have hc_pos : 0 < c := by positivity
  set K : ℝ := ((1 - α) * Real.exp (-β t₁) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ))
  set C₀ : ℝ := Real.sqrt ((movingBoundary L₀ k γ t₁)⁻¹) * K
  have hK_pos : 0 < K := rpow_pos_of_pos (by positivity) _
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr (movingBoundary_pos hL₀ hk ht₁_pos.le))) hK_pos
  refine ⟨C₀, hC₀_pos, Ctilde, hCtilde_pos, t₀, ht₀_pos, m, hm1, ?_⟩
  intro y₀ y hsol T hT
  have ht₁T : t₁ < T := lt_of_lt_of_le ht₀_gt_t₁ hT
  have hβ_deriv : ∀ t ≥ 0, HasDerivAt β (c * (movingBoundary L₀ k γ t) ^ (α - 2)) t := by
    intro t ht
    have hd := hasDerivAt_power_weight (a := A / 8) hk hm_pos.ne' ht
    rw [show (A / 8) / (k * m) = A / (8 * k * m) by ring] at hd
    refine hd.congr_deriv ?_
    rw [movingBoundary_rpow_alpha_sub_two hL₀ hk ht, show m - 1 = γ * (α - 2) by dsimp [m]; ring]
    dsimp [c]; field_simp [(rpow_pos_of_pos hL₀ (α - 2)).ne']
  have hβ_step : ∀ t ∈ Ioo t₁ T,
      deriv β t + (-k * γ * (1 + k * t)⁻¹) ≤
        ((1 - α) ^ 2 / 4) * (movingBoundary L₀ k γ t) ^ (α - 2) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht₁_pos, ht.1]
    have h1kt : 0 < 1 + k * t := by nlinarith
    have hpow_ge1 : 1 ≤ (1 + k * t) ^ (γ * (α - 2)) := one_le_rpow (by nlinarith) hγα2
    have hq_le : -k * γ * (1 + k * t)⁻¹ ≤ (1 / 2) * (A / 4) * (1 + k * t) ^ (γ * (α - 2)) := by
      have ht_ge : 8 * (-γ) / A ≤ t := (le_max_right 1 (8 * (-γ) / A)).trans ht.1.le
      have hkt_ge : 8 * (-γ) * k / A ≤ k * t := by
        calc 8 * (-γ) * k / A = k * (8 * (-γ) / A) := by ring
          _ ≤ k * t := mul_le_mul_of_nonneg_left ht_ge hk.le
      have hprod : 8 * (-γ) * k ≤ A * (1 + k * t) := by
        have h1 : 8 * (-γ) * k ≤ k * t * A := (div_le_iff₀ hA_pos).mp hkt_ge
        nlinarith [mul_nonneg hA_pos.le (zero_le_one : (0 : ℝ) ≤ 1)]
      have hq_inv : -k * γ * (1 + k * t)⁻¹ ≤ A / 8 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
        calc -k * γ * (1 + k * t)⁻¹ * 8 = (8 * (-γ) * k) * (1 + k * t)⁻¹ := by ring
          _ ≤ (A * (1 + k * t)) * (1 + k * t)⁻¹ :=
              mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr h1kt.le)
          _ = A := by rw [mul_assoc, mul_inv_cancel₀ h1kt.ne', mul_one]
      calc -k * γ * (1 + k * t)⁻¹ ≤ A / 8 := hq_inv
        _ = (1 / 2) * (A / 4) * 1 := by ring
        _ ≤ (1 / 2) * (A / 4) * (1 + k * t) ^ (γ * (α - 2)) :=
            mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)
    rw [(hβ_deriv t ht0).deriv, movingBoundary_rpow_alpha_sub_two hL₀ hk ht0]
    have hcL : c * L₀ ^ (α - 2) = A / 8 := by
      dsimp [c]; field_simp [(rpow_pos_of_pos hL₀ (α - 2)).ne']
    have hA_eq : ((1 - α) ^ 2 / 4) * L₀ ^ (α - 2) = A / 4 := by dsimp [A]; ring
    calc c * (L₀ ^ (α - 2) * (1 + k * t) ^ (γ * (α - 2))) + -k * γ * (1 + k * t)⁻¹
        = (c * L₀ ^ (α - 2)) * (1 + k * t) ^ (γ * (α - 2)) + -k * γ * (1 + k * t)⁻¹ := by ring
      _ ≤ (A / 8) * (1 + k * t) ^ (γ * (α - 2)) +
            (1 / 2) * (A / 4) * (1 + k * t) ^ (γ * (α - 2)) := by rw [hcL]; linarith
      _ = (A / 4) * (1 + k * t) ^ (γ * (α - 2)) := by ring
      _ = ((1 - α) ^ 2 / 4) * (L₀ ^ (α - 2) * (1 + k * t) ^ (γ * (α - 2))) := by
            rw [← hA_eq]; ring
  have hβ_large : β t₁ + Real.log 2 ≤ β T := by
    have hT_ge : max 0 (β t₁ + Real.log 2) / (A / (8 * m)) ≤ T := (le_max_right _ _).trans hT
    have h1kT : 1 ≤ 1 + k * T := by nlinarith [ht₀_pos, hT]
    have hpow_ge : k * T ≤ (1 + k * T) ^ m := by
      calc k * T ≤ 1 + k * T := by linarith
        _ = (1 + k * T) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (1 + k * T) ^ m := rpow_le_rpow_of_exponent_le h1kT hm1
    have h1 : max 0 (β t₁ + Real.log 2) ≤ (A / (8 * m)) * T :=
      (div_le_iff₀' (by positivity)).mp hT_ge
    calc β t₁ + Real.log 2 ≤ max 0 (β t₁ + Real.log 2) := le_max_right _ _
      _ ≤ (A / (8 * m)) * T := h1
      _ = (A / (8 * k * m)) * (k * T) := by field_simp [hk.ne']
      _ ≤ β T := mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  have hmain := systemSolution_pullback_exp_half_bound hL₀ hk ht₁_pos ht₁T hα0.le hα1 hc_pos
    hsol hβ_deriv hβ_step hβ_large
  have hexp_decay : Real.exp (-(1 / 2) * β T) ≤ Real.exp (-Ctilde * T ^ m) := by
    refine Real.exp_le_exp.mpr ?_
    have hT0 : 0 ≤ T := by linarith [ht₀_pos, hT]
    have hpow_kT : k ^ m * T ^ m ≤ (1 + k * T) ^ m := by
      rw [← mul_rpow hk.le hT0]; exact rpow_le_rpow (by positivity) (by linarith) hm_pos.le
    have hβT_ge : 2 * Ctilde * T ^ m ≤ β T := by
      calc 2 * Ctilde * T ^ m = (A / (8 * k * m)) * (k ^ m * T ^ m) := by dsimp [Ctilde]; ring
        _ ≤ β T := mul_le_mul_of_nonneg_left hpow_kT (by positivity)
    linarith
  calc spatialSupNorm (movingBoundary L₀ k γ) y T
      ≤ C₀ * ‖y₀‖ * Real.exp (-(1 / 2) * β T) := hmain
    _ ≤ C₀ * ‖y₀‖ * Real.exp (-Ctilde * T ^ m) :=
        mul_le_mul_of_nonneg_left hexp_decay (by positivity)

/-- **Theorem 1.2 (1), subexponential regime (`0 < γ < 1 / (2 - α)`)**: for `0 < α < 1`,
`0 < L₀`, `0 < k`, and `0 < γ < 1 / (2 - α)`, system `\eqref{eq}` is subexponentially stable in
the `L∞` sense. -/
theorem degenerate_subexponential_stable {α L₀ k γ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k)
    (hγ0 : 0 < γ) (hγ_lt : γ < 1 / (2 - α)) :
    IsSubexponentiallyStable α L₀ k γ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  have hγα2_neg : γ * (α - 2) < 0 := mul_neg_of_pos_of_neg hγ0 (by linarith)
  have hγα2_gt : -1 < γ * (α - 2) := by
    have h1 : γ * (2 - α) < 1 := (lt_div_iff₀ h2α).mp hγ_lt
    linarith
  set σ : ℝ := γ * (α - 2) + 1
  have hσ_mem : σ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩
  set A : ℝ := (1 - α) ^ 2 * L₀ ^ (α - 2)
  have hA_pos : 0 < A := mul_pos (sq_pos_of_pos h1α) (rpow_pos_of_pos hL₀ _)
  set β : ℝ → ℝ := fun t ↦ (A / (4 * k * σ)) * (1 + k * t) ^ σ
  set Ctilde : ℝ := (1 / 2) * ((A * k ^ σ) / (4 * k * σ))
  have hCtilde_pos : 0 < Ctilde := by have := hσ_mem.1; positivity
  set M₀ : ℝ := max 0 (β 1 + Real.log 2) / (A / (4 * k * σ))
  have hM₀_nonneg : 0 ≤ M₀ := by have := hσ_mem.1; positivity
  set t₀ : ℝ := max 2 (M₀ ^ σ⁻¹ / k + 1)
  have ht₀_gt1 : 1 < t₀ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have ht₀_pos : 0 < t₀ := by linarith
  set c : ℝ := (A / 4) / L₀ ^ (α - 2)
  have hc_pos : 0 < c := by positivity
  set K : ℝ := ((1 - α) * Real.exp (-β 1) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ))
  set C₀ : ℝ := Real.sqrt ((movingBoundary L₀ k γ 1)⁻¹) * K
  have hK_pos : 0 < K := rpow_pos_of_pos (by positivity) _
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr (movingBoundary_pos hL₀ hk zero_le_one))) hK_pos
  refine ⟨C₀, hC₀_pos, Ctilde, hCtilde_pos, t₀, ht₀_pos, σ, hσ_mem, ?_⟩
  intro y₀ y hsol T hT
  have h1T : 1 < T := lt_of_lt_of_le ht₀_gt1 hT
  have hβ_deriv : ∀ t ≥ 0, HasDerivAt β (c * (movingBoundary L₀ k γ t) ^ (α - 2)) t := by
    intro t ht
    have hd := hasDerivAt_power_weight (a := A / 4) hk hσ_mem.1.ne' ht
    rw [show (A / 4) / (k * σ) = A / (4 * k * σ) by ring] at hd
    refine hd.congr_deriv ?_
    rw [movingBoundary_rpow_alpha_sub_two hL₀ hk ht, show σ - 1 = γ * (α - 2) by dsimp [σ]; ring]
    dsimp [c]; field_simp [(rpow_pos_of_pos hL₀ (α - 2)).ne']
  have hβ_step : ∀ t ∈ Ioo 1 T,
      deriv β t + (-k * γ * (1 + k * t)⁻¹) ≤
        ((1 - α) ^ 2 / 4) * (movingBoundary L₀ k γ t) ^ (α - 2) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have h1kt : 0 < 1 + k * t := by nlinarith
    have hq_nonpos : -k * γ * (1 + k * t)⁻¹ ≤ 0 := by
      have : 0 < k * γ * (1 + k * t)⁻¹ := by positivity
      linarith
    have hc_eq : c = (1 - α) ^ 2 / 4 := by
      dsimp [c, A]; field_simp [(rpow_pos_of_pos hL₀ (α - 2)).ne']
    rw [(hβ_deriv t ht0).deriv, hc_eq]; linarith
  have hβ_large : β 1 + Real.log 2 ≤ β T := by
    have hT_ge : M₀ ^ σ⁻¹ / k + 1 ≤ T := (le_max_right _ _).trans hT
    have hkT_ge : M₀ ^ σ⁻¹ ≤ k * T := by
      have h1 : M₀ ^ σ⁻¹ / k ≤ T := by linarith
      calc M₀ ^ σ⁻¹ = k * (M₀ ^ σ⁻¹ / k) := by field_simp [hk.ne']
        _ ≤ k * T := mul_le_mul_of_nonneg_left h1 hk.le
    have hpow_ge : M₀ ≤ (1 + k * T) ^ σ := by
      calc M₀ = (M₀ ^ σ⁻¹) ^ σ := by
            rw [← rpow_mul hM₀_nonneg, inv_mul_cancel₀ hσ_mem.1.ne', rpow_one]
        _ ≤ (k * T) ^ σ := rpow_le_rpow (rpow_nonneg hM₀_nonneg _) hkT_ge hσ_mem.1.le
        _ ≤ (1 + k * T) ^ σ := rpow_le_rpow (by positivity) (by linarith) hσ_mem.1.le
    have hM₀_mul : max 0 (β 1 + Real.log 2) = (A / (4 * k * σ)) * M₀ := by
      have hden : 0 < A / (4 * k * σ) := by have := hσ_mem.1; positivity
      dsimp [M₀]; rw [mul_div_cancel₀ _ hden.ne']
    calc β 1 + Real.log 2 ≤ max 0 (β 1 + Real.log 2) := le_max_right _ _
      _ = (A / (4 * k * σ)) * M₀ := hM₀_mul
      _ ≤ β T := mul_le_mul_of_nonneg_left hpow_ge (by have := hσ_mem.1; positivity)
  have hmain := systemSolution_pullback_exp_half_bound hL₀ hk zero_lt_one h1T hα0.le hα1 hc_pos
    hsol hβ_deriv hβ_step hβ_large
  have hexp_decay : Real.exp (-(1 / 2) * β T) ≤ Real.exp (-Ctilde * T ^ σ) := by
    refine Real.exp_le_exp.mpr ?_
    have hT0 : 0 ≤ T := by linarith [h1T]
    have hpow_kT : k ^ σ * T ^ σ ≤ (1 + k * T) ^ σ := by
      rw [← mul_rpow hk.le hT0]; exact rpow_le_rpow (by positivity) (by linarith) hσ_mem.1.le
    have hβT_ge : 2 * Ctilde * T ^ σ ≤ β T := by
      calc 2 * Ctilde * T ^ σ = (A / (4 * k * σ)) * (k ^ σ * T ^ σ) := by dsimp [Ctilde]; ring
        _ ≤ β T := mul_le_mul_of_nonneg_left hpow_kT (by have := hσ_mem.1; positivity)
    linarith
  calc spatialSupNorm (movingBoundary L₀ k γ) y T
      ≤ C₀ * ‖y₀‖ * Real.exp (-(1 / 2) * β T) := hmain
    _ ≤ C₀ * ‖y₀‖ * Real.exp (-Ctilde * T ^ σ) :=
        mul_le_mul_of_nonneg_left hexp_decay (by positivity)

/-- **Theorem 1.2 (2), critical polynomial regime (`γ = 1 / (2 - α)`)**: for `0 < α < 1`,
`0 < L₀`, `0 < k`, and `γ = 1 / (2 - α)`, system `\eqref{eq}` is polynomially stable in the
`L∞` sense with polynomial weight `ψ(t) = 1 + k t`. -/
theorem degenerate_polynomial_stable_at_crit {α L₀ k : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hL₀ : 0 < L₀) (hk : 0 < k) :
    IsPolynomiallyStable α L₀ k (1 / (2 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have h2α : 0 < 2 - α := by linarith
  set γ : ℝ := 1 / (2 - α)
  have hγ_pos : 0 < γ := by positivity
  set A : ℝ := (1 - α) ^ 2 * L₀ ^ (α - 2)
  have hA_pos : 0 < A := mul_pos (sq_pos_of_pos h1α) (rpow_pos_of_pos hL₀ _)
  set ε : ℝ := A / 4
  have hε_pos : 0 < ε := by positivity
  set β : ℝ → ℝ := fun t ↦ (ε / k) * Real.log (1 + k * t)
  set τ : ℝ := ε / (2 * k)
  have hτ_pos : 0 < τ := by positivity
  set t₀ : ℝ := max 2 ((Real.exp ((k / ε) * (β 1 + Real.log 2)) - 1) / k + 1)
  have ht₀_gt1 : 1 < t₀ := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have ht₀_pos : 0 < t₀ := by linarith
  set c : ℝ := ε / L₀ ^ (α - 2)
  have hc_pos : 0 < c := by positivity
  set K : ℝ := ((1 - α) * Real.exp (-β 1) * (2 * c)⁻¹) ^ (-(1 / 2 : ℝ))
  set C₀ : ℝ := Real.sqrt ((movingBoundary L₀ k γ 1)⁻¹) * K
  have hK_pos : 0 < K := rpow_pos_of_pos (by positivity) _
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Real.sqrt_pos.mpr (inv_pos.mpr (movingBoundary_pos hL₀ hk zero_le_one))) hK_pos
  set ψ : ℝ[X] := Polynomial.C 1 + Polynomial.C k * Polynomial.X
  have hψ_deg : 0 < ψ.natDegree := by
    have h1 : (Polynomial.C k * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X k hk.ne'
    have h2 : (Polynomial.C (1 : ℝ)).natDegree < (Polynomial.C k * Polynomial.X).natDegree := by
      simp [h1]
    have hdeg : ψ.natDegree = 1 := by
      dsimp [ψ]; rw [add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
    omega
  have hψ_pos : ∀ t ≥ t₀, 0 < ψ.eval t := by
    intro t ht
    have ht1 : 1 ≤ t := (le_of_lt ht₀_gt1).trans ht
    simp only [ψ, eval_add, eval_C, eval_mul, eval_X]; nlinarith
  refine ⟨C₀, hC₀_pos, τ, hτ_pos, t₀, ht₀_pos, ψ, hψ_deg, hψ_pos, ?_⟩
  intro y₀ y hsol T hT
  have h1T : 1 < T := lt_of_lt_of_le ht₀_gt1 hT
  have hp_eq : ∀ t ≥ 0, (movingBoundary L₀ k γ t) ^ (α - 2) = L₀ ^ (α - 2) * (1 + k * t)⁻¹ := by
    intro t ht
    have hexp : γ * (α - 2) = -1 := by dsimp [γ]; field_simp [h2α.ne']; ring
    rw [movingBoundary_rpow_alpha_sub_two hL₀ hk ht, hexp, rpow_neg_one]
  have hβ_deriv : ∀ t ≥ 0, HasDerivAt β (c * (movingBoundary L₀ k γ t) ^ (α - 2)) t := by
    intro t ht
    have h1kt : 0 < 1 + k * t := by nlinarith
    have hbase : HasDerivAt (fun s : ℝ ↦ 1 + k * s) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add 1
    refine ((hbase.log h1kt.ne').const_mul (ε / k)).congr_deriv ?_
    rw [hp_eq t ht]; dsimp [c]; field_simp [hk.ne', (rpow_pos_of_pos hL₀ (α - 2)).ne']
  have hβ_step : ∀ t ∈ Ioo 1 T,
      deriv β t + (-k * γ * (1 + k * t)⁻¹) ≤
        ((1 - α) ^ 2 / 4) * (movingBoundary L₀ k γ t) ^ (α - 2) := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have h1kt : 0 < 1 + k * t := by nlinarith
    have hq_nonpos : -k * γ * (1 + k * t)⁻¹ ≤ 0 := by
      have : 0 < k * γ * (1 + k * t)⁻¹ := by positivity
      linarith
    have hc_eq : c = (1 - α) ^ 2 / 4 := by
      dsimp [c, ε, A]; field_simp [(rpow_pos_of_pos hL₀ (α - 2)).ne']
    rw [(hβ_deriv t ht0).deriv, hc_eq]; linarith
  have hβ_large : β 1 + Real.log 2 ≤ β T := by
    have hT_ge : (Real.exp ((k / ε) * (β 1 + Real.log 2)) - 1) / k + 1 ≤ T :=
      (le_max_right _ _).trans hT
    have h1kT : 0 < 1 + k * T := by nlinarith [h1T]
    have hexp_le : Real.exp ((k / ε) * (β 1 + Real.log 2)) ≤ 1 + k * T := by
      have h1 : (Real.exp ((k / ε) * (β 1 + Real.log 2)) - 1) / k ≤ T := by linarith
      have h2 : Real.exp ((k / ε) * (β 1 + Real.log 2)) - 1 ≤ k * T := by
        calc Real.exp ((k / ε) * (β 1 + Real.log 2)) - 1
            = k * ((Real.exp ((k / ε) * (β 1 + Real.log 2)) - 1) / k) := by field_simp [hk.ne']
          _ ≤ k * T := mul_le_mul_of_nonneg_left h1 hk.le
      linarith
    have hlog_le : (k / ε) * (β 1 + Real.log 2) ≤ Real.log (1 + k * T) :=
      (Real.le_log_iff_exp_le h1kT).mpr hexp_le
    calc β 1 + Real.log 2 = (ε / k) * ((k / ε) * (β 1 + Real.log 2)) := by
          field_simp [hε_pos.ne', hk.ne']
      _ ≤ (ε / k) * Real.log (1 + k * T) := mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hmain := systemSolution_pullback_exp_half_bound hL₀ hk zero_lt_one h1T hα0.le hα1 hc_pos
    hsol hβ_deriv hβ_step hβ_large
  have hexp_eq : Real.exp (-(1 / 2) * β T) = (ψ.eval T) ^ (-τ) := by
    have h1kT : 0 < 1 + k * T := by nlinarith [h1T]
    have hψ_eval : ψ.eval T = 1 + k * T := by simp only [ψ, eval_add, eval_C, eval_mul, eval_X]
    rw [hψ_eval, rpow_def_of_pos h1kT]; congr 1; dsimp [β, τ]; ring
  calc spatialSupNorm (movingBoundary L₀ k γ) y T
      ≤ C₀ * ‖y₀‖ * Real.exp (-(1 / 2) * β T) := hmain
    _ = C₀ * ‖y₀‖ * (ψ.eval T) ^ (-τ) := by rw [hexp_eq]

end Papers.arxiv_2511_05783
