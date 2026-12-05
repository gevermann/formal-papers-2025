module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2505_15618.MacroscopicFluctuation
public import Papers.arxiv_2505_15618.SSEPTransport

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Non-Local SSEP Density Rate Functional and Backward-Heat MFT Trajectory (`arXiv:2505.15618v1`)

Formalization of Subsection 14.3 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms.

## Main declarations

- Section 14.3 (`\label{F-SSEP}`, backward-heat MFT trajectory, stationary
  Hamilton–Jacobi equation, and Green's-function expansion): `ssepDensityRateTrial`,
  `ssepDensityRateTrial_steady_eq_zero`, `hasDerivAt_ssepDensityRateTrial`,
  `ssepDensityRateTrial_stationary_ode`, `ssepBackwardHeatDensity`, `ssepBackwardHeatField`,
  `satisfiesMFTHamilton1D_ssepBackwardHeat`, `integral_mftHJIntegrand_ssepBackwardHeat_eq_zero`,
  `ssepProfileGreen`, `ssepProfileGreen_boundaries_and_deriv2`, `ssepPerturbF`,
  `ssepPerturbF_boundaries_and_residual`, `ssepPerturbFPrinted`,
  `ssepPerturbFPrinted_boundary_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Subsection 14.3 (`\label{SSEP}`, and Remark on small
    `ρ₁ - ρ₂`, lines 1692–1736).

## Formalization Notes

- `main.tex` (`arXiv:2505.15618v1`), Section 14.3, line 1723: in the
  small-`(ρ₁ - ρ₂)` Green's-function expansion of `F(x)` on `[0, 1]`, the first integral is printed
  with upper limit `∞` (`x ∫_x^∞ (1 - y) (ρ(y) - ρ*(y)) dy`) instead of `1` (`x ∫_x^1 ...`, cf.
  Derrida, Lebowitz, Speer, *J. Stat. Phys.* **107** (2002), eq. (1.13)). With upper limit `1`
  (`ssepProfileGreen`, `ssepPerturbF`), `F(0) = ρ₁`, `F(1) = ρ₂`, and the ODE `\label{F(x)}` holds
  to order `(ρ₁ - ρ₂)^3` (`ssepPerturbF_boundaries_and_residual`), whereas upper limit `∞`
  (`ssepPerturbFPrinted`) violates `F(1) = ρ₂` (`ssepPerturbFPrinted_boundary_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Internal Calculus, Integration-by-Parts, and Variational Helpers -/

private lemma int_unit {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf

private lemma ibp_unit_zero_left {u u' v v' : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = -∫ x in (0 : ℝ)..1, u' x * v x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hu)
    (by rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hv)
    (int_unit hu') (int_unit hv')
  simpa [hu0, hu1] using h

private lemma hasDerivAt_param_unit {F Ft : ℝ → ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (F x) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t) (∫ x in (0 : ℝ)..1, Ft x t₀) t₀ :=
  (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF hFt hd
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ (1 : ℝ))).congr_deriv (by ring)

private lemma exists_pos_band_unit {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1))
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < G x 0) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (-δ) δ, 0 < G x ε := by
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)}
  obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hG (Ioi 0) isOpen_Ioi
  have hsub : K ⊆ U := fun ⟨x, ε⟩ ⟨hx, hε⟩ ↦ by
    have hε0 : ε = 0 := mem_singleton_iff.mp hε
    exact (Set.ext_iff.mp hU_eq (x, ε) |>.mp
      ⟨by simpa [Function.uncurry, hε0] using hpos x hx, hx, by simp [hε0]⟩).1
  obtain ⟨r, hr, hthick⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    hU_open hsub
  refine ⟨min (1 / 2) (r / 2), by positivity, (min_le_left _ _).trans (by norm_num),
    fun x hx ε hε ↦ ((Set.ext_iff.mp hU_eq (x, ε)).mpr ⟨hthick (Metric.mem_thickening_iff.mpr
      ⟨(x, 0), ⟨hx, rfl⟩, ?_⟩), hx, by
        constructor <;> linarith [hε.1, hε.2, min_le_left (1 / 2 : ℝ) (r / 2)]⟩).1⟩
  rw [Prod.dist_eq, dist_self, Real.dist_0_eq_abs, max_eq_right (abs_nonneg ε)]
  linarith [abs_le.mpr hε, min_le_right (1 / 2 : ℝ) (r / 2)]

private lemma contDiff_posSq_one : ContDiff ℝ 1 (fun u : ℝ ↦ (max 0 u) ^ 2) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ (max 0 v) ^ 2) (2 * max 0 u) u := fun u ↦ by
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · simpa [max_eq_left hu.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hu] with v hv; simp [max_eq_left hv.le])
    · have hl : HasDerivWithinAt (fun v : ℝ ↦ (max 0 v) ^ 2) 0 (Iic 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
          (fun v hv ↦ by simp [max_eq_left (mem_Iic.mp hv)]) (by simp)
      have hr : HasDerivWithinAt (fun v : ℝ ↦ (max 0 v) ^ 2) 0 (Ici 0) 0 :=
        (((hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt).congr
          (fun v hv ↦ by simp [max_eq_right (mem_Ici.mp hv)]) (by simp)).congr_deriv (by ring)
      have hun := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hun; simpa using hun
    · simpa [max_eq_right hu.le] using ((hasDerivAt_pow 2 u).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hu] with v hv; simp [max_eq_right hv.le])).congr_deriv
        (by ring)
  rw [contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hd u).differentiableAt, (funext fun u ↦ (hd u).deriv) ▸
    continuous_const.mul (continuous_const.max continuous_id)⟩

private lemma eq_zero_on_Ioo_of_test {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 1))
    (hvar : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
      ∫ x in (0 : ℝ)..1, η x * R x = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) : R x₀ = 0 := by
  by_contra hne
  suffices ∀ S : ℝ → ℝ, ContinuousOn S (Icc 0 1) →
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 → ∫ x in (0 : ℝ)..1, η x * S x = 0) →
      0 < S x₀ → False by
    rcases lt_or_gt_of_ne hne with hn | hp
    · refine this (fun x ↦ -R x) hR.neg (fun η hη h0 h1 ↦ ?_) (neg_pos.mpr hn)
      have hneg : (∫ x in (0 : ℝ)..1, η x * (-R x)) = -∫ x in (0 : ℝ)..1, η x * R x := by
        simp [mul_neg]
      linarith [hvar η hη h0 h1]
    · exact this R hR hvar hp
  intro S hS hSvar hSx₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hS.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)).eventually (lt_mem_nhds hSx₀))
  let a : ℝ := max (x₀ - δ / 2) (x₀ / 2)
  let b : ℝ := min (x₀ + δ / 2) ((1 + x₀) / 2)
  have hx0_pos : 0 < x₀ := hx₀.1
  have hx0_lt1 : x₀ < 1 := hx₀.2
  have ha0 : 0 < a := lt_of_lt_of_le (by linarith only [hx0_pos]) (le_max_right _ _)
  have hb1 : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith only [hx0_lt1])
  have hab : a < b :=
    (max_lt (by linarith only [hδ] : x₀ - δ / 2 < x₀)
      (by linarith only [hx0_pos] : x₀ / 2 < x₀)).trans
      (lt_min (by linarith only [hδ] : x₀ < x₀ + δ / 2)
        (by linarith only [hx0_lt1] : x₀ < (1 + x₀) / 2))
  let η : ℝ → ℝ := fun x ↦ (max 0 ((x - a) * (b - x))) ^ 2
  have hη_cd : ContDiff ℝ 1 η := contDiff_posSq_one.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))
  have hη_out : ∀ x, (x ≤ a ∨ b ≤ x) → η x = 0 := fun x hx ↦ by
    have hle : (x - a) * (b - x) ≤ 0 := hx.elim
      (fun h ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) (by linarith only [h, hab]))
      (fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith only [h, hab]) (by linarith only [h]))
    simp [η, max_eq_left hle]
  have hzero := hSvar η hη_cd (hη_out 0 (Or.inl ha0.le)) (hη_out 1 (Or.inr hb1.le))
  have hInt : ContinuousOn (fun x ↦ η x * S x) (Icc 0 1) := hη_cd.continuous.continuousOn.mul hS
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ContinuousOn.intervalIntegrable_of_Icc ha0.le (hInt.mono (Icc_subset_Icc_right
      (hab.trans hb1).le)))
    (ContinuousOn.intervalIntegrable_of_Icc (hab.trans hb1).le (hInt.mono
      (Icc_subset_Icc_left ha0.le)))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (ContinuousOn.intervalIntegrable_of_Icc hab.le (hInt.mono (Icc_subset_Icc ha0.le hb1.le)))
    (ContinuousOn.intervalIntegrable_of_Icc hb1.le (hInt.mono
      (Icc_subset_Icc_left (ha0.trans hab).le)))
  have hz1 : ∫ x in (0 : ℝ)..a, η x * S x = 0 := intervalIntegral.integral_zero_ae
    (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le ha0.le] at hx; simp [hη_out x (Or.inl hx.2)])
  have hz2 : ∫ x in b..1, η x * S x = 0 := intervalIntegral.integral_zero_ae
    (Eventually.of_forall fun x hx ↦ by
      rw [uIoc_of_le hb1.le] at hx; simp [hη_out x (Or.inr hx.1.le)])
  have hmid : 0 < ∫ x in a..b, η x * S x := intervalIntegral.intervalIntegral_pos_of_pos_on
    (ContinuousOn.intervalIntegrable_of_Icc hab.le (hInt.mono (Icc_subset_Icc ha0.le hb1.le)))
    (fun x hx ↦ mul_pos (by
      have hp := mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
      rw [show η x = ((x - a) * (b - x)) ^ 2 by simp [η, max_eq_right hp.le]]
      positivity) (hball (by
      rw [Real.dist_eq, abs_lt]
      have hl1 := le_max_left (x₀ - δ / 2) (x₀ / 2)
      have hr1 := min_le_left (x₀ + δ / 2) ((1 + x₀) / 2)
      have hx1 := hx.1; have hx2 := hx.2
      constructor <;> linarith only [hx1, hx2, hl1, hr1]))) hab
  linarith only [hzero, hsp1, hsp2, hz1, hz2, hmid]

/-! ### Section 14.3: Non-Local Density Rate Functional for the SSEP -/

/-- Derrida–Lebowitz–Speer trial density rate functional for the open SSEP (`\label{F-SSEP}`,
`main.tex` line 1700):
`∫_{0..1} (ρ log(ρ / F) + (1 - ρ) log((1 - ρ) / (1 - F)) + log(F' / (ρ₂ - ρ₁))) dx`. -/
def ssepDensityRateTrial (ρ₁ ρ₂ : ℝ) (ρ F : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (ρ x * Real.log (ρ x / F x) + (1 - ρ x) * Real.log ((1 - ρ x) / (1 - F x)) +
      Real.log (deriv F x / (ρ₂ - ρ₁)))

theorem ssepDensityRateTrial_def (ρ₁ ρ₂ : ℝ) (ρ F : ℝ → ℝ) :
    ssepDensityRateTrial ρ₁ ρ₂ ρ F =
      ∫ x in (0 : ℝ)..1,
        (ρ x * Real.log (ρ x / F x) + (1 - ρ x) * Real.log ((1 - ρ x) / (1 - F x)) +
          Real.log (deriv F x / (ρ₂ - ρ₁))) := rfl

/-- At the affine steady profile `ρ*(x) = (1 - x) ρ₁ + x ρ₂` (`ρ₁ ≠ ρ₂`, `ρ₁, ρ₂ ∈ (0, 1)`),
`ssepDensityRateTrial ρ₁ ρ₂ ρ* ρ* = 0`. -/
theorem ssepDensityRateTrial_steady_eq_zero {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    (hρ₂ : ρ₂ ∈ Ioo (0 : ℝ) 1) (hne : ρ₁ ≠ ρ₂) :
    let ρStar : ℝ → ℝ := fun x ↦ (1 - x) * ρ₁ + x * ρ₂
    ssepDensityRateTrial ρ₁ ρ₂ ρStar ρStar = 0 := by
  intro ρStar
  rw [ssepDensityRateTrial_def]
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx ↦ ?_)
  rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
  have hmem : ρStar x ∈ Ioo (0 : ℝ) 1 := by
    dsimp [ρStar]; constructor <;> nlinarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2, hx.1, hx.2]
  have hd : deriv ρStar x = ρ₂ - ρ₁ :=
    (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const ρ₁).add
      ((hasDerivAt_id x).mul_const ρ₂)).congr_deriv (by ring)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hsub_ne : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [hd, div_self hmem.1.ne', div_self (sub_pos.mpr hmem.2).ne', div_self hsub_ne,
    Real.log_one, mul_zero, mul_zero, zero_add, zero_add]

/-- First variation of `ssepDensityRateTrial` with respect to `F ↦ F + ε η` (`η(0) = η(1) = 0`,
`main.tex` lines 1700–1707): the directional derivative at `ε = 0` pairs `η` with
`(F - ρ) / (F (1 - F)) + F'' / (F')^2`. -/
theorem hasDerivAt_ssepDensityRateTrial {ρ₁ ρ₂ : ℝ} {ρ F η : ℝ → ℝ}
    (hρ_c : ContinuousOn ρ (Icc 0 1)) (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ∈ Ioo (0 : ℝ) 1)
    (hF : ContDiff ℝ 2 F) (hF_mem : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Ioo (0 : ℝ) 1)
    (hmon : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F x / (ρ₂ - ρ₁))
    (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hη1 : η 1 = 0) :
    HasDerivAt (fun ε : ℝ ↦ ssepDensityRateTrial ρ₁ ρ₂ ρ (fun x ↦ F x + ε * η x))
      (∫ x in (0 : ℝ)..1,
        η x * ((F x - ρ x) / (F x * (1 - F x)) + deriv (deriv F) x / (deriv F x) ^ 2)) 0 := by
  have hF_d : Differentiable ℝ F := hF.differentiable (by decide)
  have hF1_cd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hF'_d : Differentiable ℝ (deriv F) := hF1_cd.differentiable one_ne_zero
  have hF''_c : Continuous (deriv (deriv F)) := (contDiff_one_iff_deriv.mp hF1_cd).2
  have hη_d : Differentiable ℝ η := hη.differentiable one_ne_zero
  have hη'_c : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη).2
  let d : ℝ := ρ₂ - ρ₁
  have hd_ne : d ≠ 0 := fun h0 ↦ by have := hmon 0 ⟨le_rfl, zero_le_one⟩; simp [d, h0] at this
  have hF'_ne : ∀ x ∈ Icc (0 : ℝ) 1, deriv F x ≠ 0 := fun x hx h0 ↦ by
    have := hmon x hx; simp [h0] at this
  let G : ℝ → ℝ → ℝ := fun x ε ↦
    min (min (F x + ε * η x) (1 - (F x + ε * η x))) ((deriv F x + ε * deriv η x) / d)
  have hG_c : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ F p.1 + p.2 * η p.1) :=
      (hF.continuous.comp continuous_fst).add
        (continuous_snd.mul (hη.continuous.comp continuous_fst))
    have h2 : Continuous (fun p : ℝ × ℝ ↦ (deriv F p.1 + p.2 * deriv η p.1) / d) :=
      ((hF1_cd.continuous.comp continuous_fst).add
        (continuous_snd.mul (hη'_c.comp continuous_fst))).div_const d
    exact ((h1.min (continuous_const.sub h1)).min h2).continuousOn
  obtain ⟨δ, hδ, _, hG_pos⟩ := exists_pos_band_unit hG_c fun x hx ↦ by
    simp only [G, zero_mul, add_zero]
    exact lt_min (lt_min (hF_mem x hx).1 (sub_pos.mpr (hF_mem x hx).2)) (hmon x hx)
  let rect : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 - δ) (0 + δ)
  have hFε_pos : ∀ p ∈ rect, 0 < F p.1 + p.2 * η p.1 ∧ F p.1 + p.2 * η p.1 < 1 ∧
      0 < (deriv F p.1 + p.2 * deriv η p.1) / d := fun p hp ↦ by
    have hg := hG_pos p.1 hp.1 p.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    dsimp [G] at hg
    exact ⟨lt_of_lt_of_le hg ((min_le_left _ _).trans (min_le_left _ _)),
      sub_pos.mp (lt_of_lt_of_le hg ((min_le_left _ _).trans (min_le_right _ _))),
      lt_of_lt_of_le hg (min_le_right _ _)⟩
  let K : ℝ → ℝ → ℝ := fun x ε ↦
    ρ x * Real.log (ρ x / (F x + ε * η x)) +
      (1 - ρ x) * Real.log ((1 - ρ x) / (1 - (F x + ε * η x))) +
      Real.log ((deriv F x + ε * deriv η x) / d)
  let K' : ℝ → ℝ → ℝ := fun x ε ↦
    η x * ((F x + ε * η x - ρ x) / ((F x + ε * η x) * (1 - (F x + ε * η x)))) +
      deriv η x / (deriv F x + ε * deriv η x)
  have hρ_p : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.1) rect :=
    hρ_c.comp continuousOn_fst fun (p : ℝ × ℝ) (hp : p ∈ rect) ↦ hp.1
  have hFε_c : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 + p.2 * η p.1) rect :=
    ((hF.continuous.comp continuous_fst).add
      (continuous_snd.mul (hη.continuous.comp continuous_fst))).continuousOn
  have hUε_c : ContinuousOn (fun p : ℝ × ℝ ↦ (deriv F p.1 + p.2 * deriv η p.1) / d) rect :=
    (((hF1_cd.continuous.comp continuous_fst).add
      (continuous_snd.mul (hη'_c.comp continuous_fst))).div_const d).continuousOn
  have hK_c : ContinuousOn (Function.uncurry K) rect := by
    have hq1 : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.1 / (F p.1 + p.2 * η p.1)) rect :=
      hρ_p.div hFε_c fun p hp ↦ (hFε_pos p hp).1.ne'
    have hq2 : ContinuousOn (fun p : ℝ × ℝ ↦ (1 - ρ p.1) / (1 - (F p.1 + p.2 * η p.1))) rect :=
      (continuousOn_const.sub hρ_p).div (continuousOn_const.sub hFε_c)
        fun p hp ↦ (sub_pos.mpr (hFε_pos p hp).2.1).ne'
    exact ((((hρ_p.mul (hq1.log fun (p : ℝ × ℝ) (hp : p ∈ rect) ↦
      (div_pos (hρ_mem p.1 hp.1).1 (hFε_pos p hp).1).ne')).add
      ((continuousOn_const.sub hρ_p).mul (hq2.log fun (p : ℝ × ℝ) (hp : p ∈ rect) ↦
        (div_pos (sub_pos.mpr (hρ_mem p.1 hp.1).2)
          (sub_pos.mpr (hFε_pos p hp).2.1)).ne'))).add
      (hUε_c.log fun (p : ℝ × ℝ) (hp : p ∈ rect) ↦ (hFε_pos p hp).2.2.ne')).congr
      fun ⟨_, _⟩ _ ↦ rfl)
  have hK'_c : ContinuousOn (Function.uncurry K') rect := by
    have hη_p : ContinuousOn (fun p : ℝ × ℝ ↦ η p.1) rect :=
      (hη.continuous.comp continuous_fst).continuousOn
    have hη'_p : ContinuousOn (fun p : ℝ × ℝ ↦ deriv η p.1) rect :=
      (hη'_c.comp continuous_fst).continuousOn
    have hden1 : ContinuousOn
        (fun p : ℝ × ℝ ↦ (F p.1 + p.2 * η p.1) * (1 - (F p.1 + p.2 * η p.1))) rect :=
      hFε_c.mul (continuousOn_const.sub hFε_c)
    have hden2 : ContinuousOn (fun p : ℝ × ℝ ↦ deriv F p.1 + p.2 * deriv η p.1) rect :=
      ((hF1_cd.continuous.comp continuous_fst).add
        (continuous_snd.mul (hη'_c.comp continuous_fst))).continuousOn
    exact (((hη_p.mul ((hFε_c.sub hρ_p).div hden1 fun p hp ↦ mul_ne_zero (hFε_pos p hp).1.ne'
      (sub_pos.mpr (hFε_pos p hp).2.1).ne')).add (hη'_p.div hden2 fun p hp ↦ by
        intro h0; have := (hFε_pos p hp).2.2; simp [h0] at this)).congr fun ⟨_, _⟩ _ ↦ rfl)
  have hd_K : ∀ x ∈ Icc (0 : ℝ) 1, ∀ ε ∈ Icc (0 - δ) (0 + δ), HasDerivAt (K x) (K' x ε) ε :=
    fun x hx ε hε ↦ by
      obtain ⟨hu_pos, hu_lt1, hdu_pos⟩ := hFε_pos (x, ε) ⟨hx, hε⟩
      dsimp only at hu_pos hu_lt1 hdu_pos
      have hρ0 := (hρ_mem x hx).1; have hρ1 := sub_pos.mpr (hρ_mem x hx).2
      have hu1 := sub_pos.mpr hu_lt1
      have hdu_ne : deriv F x + ε * deriv η x ≠ 0 := fun h0 ↦ by simp [h0] at hdu_pos
      have hlin1 : HasDerivAt (fun r ↦ F x + r * η x) (η x) ε :=
        (((hasDerivAt_const ε (F x)).add ((hasDerivAt_id ε).mul_const (η x))).congr_deriv (by ring))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hlin2 : HasDerivAt (fun r ↦ 1 - (F x + r * η x)) (-η x) ε :=
        (((hasDerivAt_const ε (1 : ℝ)).sub hlin1).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have ht1 : HasDerivAt (fun r ↦ ρ x * Real.log (ρ x / (F x + r * η x)))
          (-(ρ x * η x / (F x + ε * η x))) ε :=
        ((((((hasDerivAt_const ε (ρ x)).div hlin1 hu_pos.ne').log
          (div_pos hρ0 hu_pos).ne').const_mul (ρ x)).congr_deriv
          (by
            have h1 : ρ x ≠ 0 := hρ0.ne'
            have h2 : F x + ε * η x ≠ 0 := hu_pos.ne'
            dsimp only [Pi.div_apply]; field_simp; ring))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
      have ht2 : HasDerivAt (fun r ↦ (1 - ρ x) * Real.log ((1 - ρ x) / (1 - (F x + r * η x))))
          ((1 - ρ x) * η x / (1 - (F x + ε * η x))) ε :=
        ((((((hasDerivAt_const ε (1 - ρ x)).div hlin2 hu1.ne').log
          (div_pos hρ1 hu1).ne').const_mul (1 - ρ x)).congr_deriv
          (by
            have h1 : 1 - ρ x ≠ 0 := hρ1.ne'
            have h2 : 1 - (F x + ε * η x) ≠ 0 := hu1.ne'
            dsimp only [Pi.div_apply]; field_simp; ring))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
      have hlin3 : HasDerivAt (fun r ↦ (deriv F x + r * deriv η x) / d) (deriv η x / d) ε :=
        (((((hasDerivAt_const ε (deriv F x)).add
          ((hasDerivAt_id ε).mul_const (deriv η x))).div_const d).congr_deriv (by ring))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
      have ht3 : HasDerivAt (fun r ↦ Real.log ((deriv F x + r * deriv η x) / d))
          (deriv η x / (deriv F x + ε * deriv η x)) ε :=
        ((hlin3.log hdu_pos.ne').congr_deriv (by field_simp))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      exact ((((ht1.add ht2).add ht3).congr_deriv (by
        dsimp only [K']
        rw [← neg_div, div_add_div _ _ hu_pos.ne' hu1.ne']
        congr 1; rw [mul_div_assoc']; congr 1; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
  have hleib := hasDerivAt_param_unit hδ hK_c hK'_c hd_K
  have hfeq : (fun ε : ℝ ↦ ssepDensityRateTrial ρ₁ ρ₂ ρ (fun x ↦ F x + ε * η x)) =
      fun ε ↦ ∫ x in (0 : ℝ)..1, K x ε := funext fun ε ↦ by
    rw [ssepDensityRateTrial_def]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hadd : deriv (fun y ↦ F y + ε * η y) x = deriv F x + ε * deriv η x :=
      (((hF_d x).hasDerivAt.add ((hη_d x).hasDerivAt.const_mul ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    dsimp [K, d]; rw [hadd]
  have hibp := ibp_unit_zero_left hη0 hη1
    (fun x _ ↦ (hη_d x).hasDerivAt)
    (fun x hx ↦ (hF'_d x).hasDerivAt.inv (hF'_ne x hx))
    hη'_c.continuousOn
    ((hF''_c.continuousOn.neg).div (hF1_cd.continuous.continuousOn.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx))
  have i1 : IntervalIntegrable (fun x ↦ η x * ((F x - ρ x) / (F x * (1 - F x)))) volume 0 1 :=
    int_unit ((hη.continuous.continuousOn.mul
      ((hF.continuous.continuousOn.sub hρ_c).div
        (hF.continuous.continuousOn.mul (continuousOn_const.sub hF.continuous.continuousOn))
        fun x hx ↦ mul_ne_zero (hF_mem x hx).1.ne'
          (sub_pos.mpr (hF_mem x hx).2).ne')).congr fun _ _ ↦ rfl)
  have i2 : IntervalIntegrable (fun x ↦ deriv η x * (deriv F x)⁻¹) volume 0 1 :=
    int_unit ((hη'_c.continuousOn.mul
      (hF1_cd.continuous.continuousOn.inv₀ hF'_ne)).congr fun _ _ ↦ rfl)
  have i3 : IntervalIntegrable (fun x ↦ η x * (deriv (deriv F) x / (deriv F x) ^ 2)) volume 0 1 :=
    int_unit ((hη.continuous.continuousOn.mul
      (hF''_c.continuousOn.div (hF1_cd.continuous.continuousOn.pow 2)
        fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx))).congr fun _ _ ↦ rfl)
  have hd_val : (∫ x in (0 : ℝ)..1, K' x 0) =
      ∫ x in (0 : ℝ)..1,
        η x * ((F x - ρ x) / (F x * (1 - F x)) + deriv (deriv F) x / (deriv F x) ^ 2) := by
    have h0 : (∫ x in (0 : ℝ)..1, K' x 0) =
        (∫ x in (0 : ℝ)..1, η x * ((F x - ρ x) / (F x * (1 - F x)))) +
          ∫ x in (0 : ℝ)..1, deriv η x * (deriv F x)⁻¹ := by
      rw [← intervalIntegral.integral_add i1 i2]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp [K']; simp [div_eq_mul_inv]
    have hibp' : (∫ x in (0 : ℝ)..1, deriv η x * (deriv F x)⁻¹) =
        ∫ x in (0 : ℝ)..1, η x * (deriv (deriv F) x / (deriv F x) ^ 2) := by
      have h' : (∫ x in (0 : ℝ)..1, deriv η x * (deriv F x)⁻¹) =
          -∫ x in (0 : ℝ)..1, η x * (-deriv (deriv F) x / (deriv F x) ^ 2) := by
        have hibp0 : (∫ x in (0 : ℝ)..1, η x * (-deriv (deriv F) x / (deriv F x) ^ 2)) =
            -∫ x in (0 : ℝ)..1, deriv η x * (deriv F x)⁻¹ := hibp
        linarith [hibp0]
      rw [h', ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [h0, hibp', ← intervalIntegral.integral_add i1 i3]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  exact (hleib.congr_deriv hd_val).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦
    congrFun hfeq ε)

/-- Euler–Lagrange ODE for `\label{F-SSEP}` (`\label{F(x)}`, `main.tex` lines 1704–1708): if `F` is
stationary for `ssepDensityRateTrial` under smooth boundary-vanishing perturbations `η`, then
`ρ(x) = F(x) + F(x) (1 - F(x)) F''(x) / (F'(x))^2` on `(0, 1)`. -/
theorem ssepDensityRateTrial_stationary_ode {ρ₁ ρ₂ : ℝ} {ρ F : ℝ → ℝ}
    (hρ_c : ContinuousOn ρ (Icc 0 1)) (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ∈ Ioo (0 : ℝ) 1)
    (hF : ContDiff ℝ 2 F) (hF_mem : ∀ x ∈ Icc (0 : ℝ) 1, F x ∈ Ioo (0 : ℝ) 1)
    (hmon : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F x / (ρ₂ - ρ₁))
    (hstat : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
      deriv (fun ε : ℝ ↦ ssepDensityRateTrial ρ₁ ρ₂ ρ (fun x ↦ F x + ε * η x)) 0 = 0) :
    ∀ x ∈ Ioo (0 : ℝ) 1, ρ x = F x + F x * (1 - F x) * deriv (deriv F) x / (deriv F x) ^ 2 := by
  have hF1_cd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hF''_c : Continuous (deriv (deriv F)) := (contDiff_one_iff_deriv.mp hF1_cd).2
  have hF'_ne : ∀ x ∈ Icc (0 : ℝ) 1, deriv F x ≠ 0 := fun x hx h0 ↦ by
    have := hmon x hx; simp [h0] at this
  let R : ℝ → ℝ := fun x ↦
    (F x - ρ x) / (F x * (1 - F x)) + deriv (deriv F) x / (deriv F x) ^ 2
  have hR_c : ContinuousOn R (Icc 0 1) :=
    (((hF.continuous.continuousOn.sub hρ_c).div
      (hF.continuous.continuousOn.mul (continuousOn_const.sub hF.continuous.continuousOn))
      fun x hx ↦ mul_ne_zero (hF_mem x hx).1.ne' (sub_pos.mpr (hF_mem x hx).2).ne').add
      (hF''_c.continuousOn.div (hF1_cd.continuous.continuousOn.pow 2)
        fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx))).congr fun _ _ ↦ rfl
  have hvar : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
      ∫ x in (0 : ℝ)..1, η x * R x = 0 := fun η hη h0 h1 ↦ by
    have hd := hasDerivAt_ssepDensityRateTrial hρ_c hρ_mem hF hF_mem hmon hη h0 h1
    linarith [hd.deriv, hstat η hη h0 h1]
  intro x hx
  have hx_cc : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have h0 := eq_zero_on_Ioo_of_test hR_c hvar hx
  dsimp [R] at h0
  have h1 := (hF_mem x hx_cc).1.ne'
  have h2 := (sub_pos.mpr (hF_mem x hx_cc).2).ne'
  have h3 := hF'_ne x hx_cc
  have hlin : (F x - ρ x) * (deriv F x) ^ 2 + F x * (1 - F x) * deriv (deriv F) x = 0 := by
    have hmul : ((F x - ρ x) / (F x * (1 - F x)) + deriv (deriv F) x / (deriv F x) ^ 2) *
        (F x * (1 - F x) * (deriv F x) ^ 2) = 0 := by rw [h0, zero_mul]
    calc (F x - ρ x) * (deriv F x) ^ 2 + F x * (1 - F x) * deriv (deriv F) x
        = ((F x - ρ x) / (F x * (1 - F x)) + deriv (deriv F) x / (deriv F x) ^ 2) *
            (F x * (1 - F x) * (deriv F x) ^ 2) := by field_simp [h1, h2, h3]
      _ = 0 := hmul
  have hdiv : F x - ρ x + F x * (1 - F x) * deriv (deriv F) x / (deriv F x) ^ 2 = 0 := by
    field_simp [h3]; linarith
  linarith

/-- Optimal SSEP density trajectory `ρ = F + F(1 - F) F_{xx} / F_x^2` generated by a backward-heat
potential `F(x, t)` (`main.tex` line 1713). -/
def ssepBackwardHeatDensity (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  F x t + F x t * (1 - F x t) * deriv (fun y ↦ deriv (fun z ↦ F z t) y) x /
    (deriv (fun z ↦ F z t) x) ^ 2

theorem ssepBackwardHeatDensity_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    ssepBackwardHeatDensity F x t =
      F x t + F x t * (1 - F x t) * deriv (fun y ↦ deriv (fun z ↦ F z t) y) x /
        (deriv (fun z ↦ F z t) x) ^ 2 := rfl

/-- Conjugate momentum field `H(x, t) = log(ρ(1 - F) / (F(1 - ρ)))` along `ssepBackwardHeatDensity`
(`main.tex` line 1714). -/
def ssepBackwardHeatField (F : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  let ρ := ssepBackwardHeatDensity F x t
  Real.log (ρ * (1 - F x t) / (F x t * (1 - ρ)))

theorem ssepBackwardHeatField_def (F : ℝ → ℝ → ℝ) (x t : ℝ) :
    ssepBackwardHeatField F x t =
      Real.log (ssepBackwardHeatDensity F x t * (1 - F x t) /
        (F x t * (1 - ssepBackwardHeatDensity F x t))) := rfl

/-- Bertini–De Sole–Gabrielli–Jona-Lasinio–Landim backward-heat trajectory theorem (`main.tex` lines
1711–1718): when `∂_t F = -∂_{xx} F` (together with its spatial derivatives `∂_t F_x = -F_{xxx}`,
`∂_t F_{xx} = -F_{xxxx}`), `(ssepBackwardHeatDensity F, ssepBackwardHeatField F)` solves BOTH
coupled MFT Hamilton PDEs `SatisfiesMFTHamilton1D ssepDiffusivity ssepMobility`. -/
theorem satisfiesMFTHamilton1D_ssepBackwardHeat {F : ℝ → ℝ → ℝ} {τ₀ τ : ℝ}
    (hF_mem : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ, F x t ∈ Ioo (0 : ℝ) 1)
    (hFx_ne : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ, deriv (fun z ↦ F z t) x ≠ 0)
    (hρ_mem : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      ssepBackwardHeatDensity F x t ∈ Ioo (0 : ℝ) 1)
    (hF1 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun z ↦ F z t) (deriv (fun z ↦ F z t) x) x)
    (hF2 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun y ↦ deriv (fun z ↦ F z t) y)
        (deriv (fun y ↦ deriv (fun z ↦ F z t) y) x) x)
    (hF3 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun w ↦ deriv (fun y ↦ deriv (fun z ↦ F z t) y) w)
        (deriv (fun w ↦ deriv (fun y ↦ deriv (fun z ↦ F z t) y) w) x) x)
    (hF4 : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun u ↦ deriv (fun w ↦ deriv (fun y ↦ deriv (fun z ↦ F z t) y) w) u)
        (deriv (fun u ↦ deriv (fun w ↦ deriv (fun y ↦ deriv (fun z ↦ F z t) y) w) u) x) x)
    (hFt : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (F x) (-deriv (fun y ↦ deriv (fun z ↦ F z t) y) x) t)
    (hF1t : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun s ↦ deriv (fun z ↦ F z s) x)
        (-deriv (fun w ↦ deriv (fun y ↦ deriv (fun z ↦ F z t) y) w) x) t)
    (hF2t : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo τ₀ τ,
      HasDerivAt (fun s ↦ deriv (fun y ↦ deriv (fun z ↦ F z s) y) x)
        (-deriv (fun u ↦ deriv (fun w ↦ deriv (fun y ↦ deriv (fun z ↦ F z t) y) w) u) x) t) :
    SatisfiesMFTHamilton1D ssepDiffusivity ssepMobility
      (ssepBackwardHeatDensity F) (ssepBackwardHeatField F) τ₀ τ := by
  intro x hx t ht
  let f₀ : ℝ → ℝ := fun y ↦ F y t
  let f₁ : ℝ → ℝ := deriv f₀
  let f₂ : ℝ → ℝ := deriv f₁
  let f₃ : ℝ → ℝ := deriv f₂
  let f₄ : ℝ → ℝ := deriv f₃
  let rfn : ℝ → ℝ := fun y ↦ ssepBackwardHeatDensity F y t
  let r'fn : ℝ → ℝ := fun y ↦
    f₁ y + ((1 - 2 * f₀ y) * f₁ y * f₂ y + f₀ y * (1 - f₀ y) * f₃ y) / (f₁ y) ^ 2 -
      2 * f₀ y * (1 - f₀ y) * (f₂ y) ^ 2 / (f₁ y) ^ 3
  have hd_r_on : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt rfn (r'fn y) y := fun y hy ↦ by
    have hf0 : HasDerivAt f₀ (f₁ y) y := hF1 y hy t ht
    have hf1 : HasDerivAt f₁ (f₂ y) y := hF2 y hy t ht
    have hf2 : HasDerivAt f₂ (f₃ y) y := hF3 y hy t ht
    have hne : f₁ y ≠ 0 := hFx_ne y hy t ht
    have hnum : HasDerivAt (fun z ↦ f₀ z * (1 - f₀ z) * f₂ z)
        ((1 - 2 * f₀ y) * f₁ y * f₂ y + f₀ y * (1 - f₀ y) * f₃ y) y :=
      ((((hf0.mul ((hasDerivAt_const y (1 : ℝ)).sub hf0)).mul hf2).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have hden : HasDerivAt (fun z ↦ (f₁ z) ^ 2) (2 * f₁ y * f₂ y) y :=
      ((hf1.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (((hf0.add (hnum.div hden (pow_ne_zero 2 hne))).congr_deriv (by
      dsimp only [r'fn, Pi.pow_apply]; field_simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hd_H_on : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun z ↦ ssepBackwardHeatField F z t)
      (r'fn y / (rfn y * (1 - rfn y)) - f₁ y / (f₀ y * (1 - f₀ y))) y := fun y hy ↦ by
    have hr := hd_r_on y hy
    have hf0 : HasDerivAt f₀ (f₁ y) y := hF1 y hy t ht
    have hr0 : 0 < rfn y := (hρ_mem y hy t ht).1
    have hr1 : 0 < 1 - rfn y := sub_pos.mpr (hρ_mem y hy t ht).2
    have hF0 : 0 < f₀ y := (hF_mem y hy t ht).1
    have hF01 : 0 < 1 - f₀ y := sub_pos.mpr (hF_mem y hy t ht).2
    have hnum := (hr.mul ((hasDerivAt_const y (1 : ℝ)).sub hf0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hden := (hf0.mul ((hasDerivAt_const y (1 : ℝ)).sub hr)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hq := (hnum.div hden (mul_ne_zero hF0.ne' hr1.ne')).log
      (div_pos (mul_pos hr0 hF01) (mul_pos hF0 hr1)).ne'
    exact (hq.congr_deriv (by
      have n1 : rfn y ≠ 0 := hr0.ne'; have n2 : 1 - rfn y ≠ 0 := hr1.ne'
      have n3 : f₀ y ≠ 0 := hF0.ne'; have n4 : 1 - f₀ y ≠ 0 := hF01.ne'
      dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hflux_id : ∀ y ∈ Ioo (0 : ℝ) 1,
      ssepDiffusivity (rfn y) * deriv rfn y -
        ssepMobility (rfn y) * deriv (fun z ↦ ssepBackwardHeatField F z t) y =
      f₁ y + (1 - 2 * f₀ y) * f₂ y / f₁ y - f₀ y * (1 - f₀ y) * f₃ y / (f₁ y) ^ 2 := fun y hy ↦ by
    rw [(hd_r_on y hy).deriv, (hd_H_on y hy).deriv, ssepDiffusivity_apply, ssepMobility_apply]
    have hr0 : rfn y ≠ 0 := (hρ_mem y hy t ht).1.ne'
    have hr1 : 1 - rfn y ≠ 0 := (sub_pos.mpr (hρ_mem y hy t ht).2).ne'
    have hF0 : f₀ y ≠ 0 := (hF_mem y hy t ht).1.ne'
    have hF01 : 1 - f₀ y ≠ 0 := (sub_pos.mpr (hF_mem y hy t ht).2).ne'
    have hne : f₁ y ≠ 0 := hFx_ne y hy t ht
    have hdef : rfn y = f₀ y + f₀ y * (1 - f₀ y) * f₂ y / (f₁ y) ^ 2 := rfl
    dsimp only [r'fn]
    field_simp
    rw [hdef]; field_simp; ring
  have hf0x : HasDerivAt f₀ (f₁ x) x := hF1 x hx t ht
  have hf1x : HasDerivAt f₁ (f₂ x) x := hF2 x hx t ht
  have hf2x : HasDerivAt f₂ (f₃ x) x := hF3 x hx t ht
  have hf3x : HasDerivAt f₃ (f₄ x) x := hF4 x hx t ht
  have hnex : f₁ x ≠ 0 := hFx_ne x hx t ht
  have hd_comb : HasDerivAt
      (fun y ↦ f₁ y + (1 - 2 * f₀ y) * f₂ y / f₁ y - f₀ y * (1 - f₀ y) * f₃ y / (f₁ y) ^ 2)
      (-f₂ x - ((1 - 2 * f₀ x) * (f₂ x) ^ 2 + f₀ x * (1 - f₀ x) * f₄ x) / (f₁ x) ^ 2 +
        2 * f₀ x * (1 - f₀ x) * f₂ x * f₃ x / (f₁ x) ^ 3) x := by
    have htA : HasDerivAt (fun y ↦ (1 - 2 * f₀ y) * f₂ y / f₁ y)
        ((-2 * f₁ x * f₂ x + (1 - 2 * f₀ x) * f₃ x) / f₁ x -
          (1 - 2 * f₀ x) * (f₂ x) ^ 2 / (f₁ x) ^ 2) x :=
      (((((((hasDerivAt_const x (1 : ℝ)).sub (hf0x.const_mul 2)).mul hf2x).div hf1x hnex)
        |>.congr_deriv (by dsimp only [Pi.sub_apply, Pi.mul_apply]; field_simp; ring)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have htB : HasDerivAt (fun y ↦ f₀ y * (1 - f₀ y) * f₃ y / (f₁ y) ^ 2)
        (((1 - 2 * f₀ x) * f₁ x * f₃ x + f₀ x * (1 - f₀ x) * f₄ x) / (f₁ x) ^ 2 -
          2 * f₀ x * (1 - f₀ x) * f₂ x * f₃ x / (f₁ x) ^ 3) x :=
      ((((((hf0x.mul ((hasDerivAt_const x (1 : ℝ)).sub hf0x)).mul hf3x).div
        (hf1x.pow 2) (pow_ne_zero 2 hnex)).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; field_simp; ring)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    exact ((((hf1x.add htA).sub htB).congr_deriv
      (by field_simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hd_rt : HasDerivAt (fun s ↦ ssepBackwardHeatDensity F x s)
      (-f₂ x - ((1 - 2 * f₀ x) * (f₂ x) ^ 2 + f₀ x * (1 - f₀ x) * f₄ x) / (f₁ x) ^ 2 +
        2 * f₀ x * (1 - f₀ x) * f₂ x * f₃ x / (f₁ x) ^ 3) t := by
    have hft : HasDerivAt (F x) (-f₂ x) t := hFt x hx t ht
    have hf1t : HasDerivAt (fun s ↦ deriv (fun z ↦ F z s) x) (-f₃ x) t := hF1t x hx t ht
    have hf2t : HasDerivAt (fun s ↦ deriv (fun y ↦ deriv (fun z ↦ F z s) y) x) (-f₄ x) t :=
      hF2t x hx t ht
    have hFx0 : F x t = f₀ x := rfl
    have hFx1 : deriv (fun z ↦ F z t) x = f₁ x := rfl
    have hnum_t : HasDerivAt
        (fun s ↦ F x s * (1 - F x s) * deriv (fun y ↦ deriv (fun z ↦ F z s) y) x)
        (-((1 - 2 * f₀ x) * (f₂ x) ^ 2 + f₀ x * (1 - f₀ x) * f₄ x)) t :=
      ((((hft.mul ((hasDerivAt_const t (1 : ℝ)).sub hft)).mul hf2t).congr_deriv
        (by
          dsimp only [Pi.sub_apply, Pi.mul_apply]
          rw [hFx0, show deriv (fun y ↦ deriv (fun z ↦ F z t) y) x = f₂ x from rfl]
          ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    have hden_t : HasDerivAt (fun s ↦ (deriv (fun z ↦ F z s) x) ^ 2) (-2 * f₁ x * f₃ x) t :=
      ((hf1t.pow 2).congr_deriv (by rw [hFx1]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (((hft.add (hnum_t.div hden_t (pow_ne_zero 2 hnex))).congr_deriv
      (by rw [hFx1]; field_simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hpde1 : deriv (fun s ↦ ssepBackwardHeatDensity F x s) t =
      deriv (fun y ↦ ssepDiffusivity (rfn y) * deriv rfn y) x -
        deriv (fun y ↦ ssepMobility (rfn y) * deriv (fun z ↦ ssepBackwardHeatField F z t) y) x := by
    have hd_dflux : HasDerivAt (fun y ↦ ssepDiffusivity (rfn y) * deriv rfn y)
        (deriv (fun y ↦ ssepDiffusivity (rfn y) * deriv rfn y) x) x := by
      have hn1 := (((((hasDerivAt_const x (1 : ℝ)).sub (hf0x.const_mul 2)).mul hf1x).mul hf2x)
        |>.add ((hf0x.mul ((hasDerivAt_const x (1 : ℝ)).sub hf0x)).mul hf3x))
      have hn2 := (((hf0x.const_mul 2).mul ((hasDerivAt_const x (1 : ℝ)).sub hf0x)).mul
        (hf2x.pow 2))
      have hd_r' := ((hf1x.add (hn1.div (hf1x.pow 2) (pow_ne_zero 2 hnex))).sub
        (hn2.div (hf1x.pow 3) (pow_ne_zero 3 hnex))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hev : (fun y ↦ ssepDiffusivity (rfn y) * deriv rfn y) =ᶠ[𝓝 x] r'fn := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [ssepDiffusivity_apply, one_mul, (hd_r_on y hy).deriv]
      exact (hd_r'.congr_of_eventuallyEq hev).differentiableAt.hasDerivAt
    have hev_diff : (fun y ↦ ssepMobility (rfn y) *
        deriv (fun z ↦ ssepBackwardHeatField F z t) y) =ᶠ[𝓝 x]
        fun y ↦ ssepDiffusivity (rfn y) * deriv rfn y -
          (f₁ y + (1 - 2 * f₀ y) * f₂ y / f₁ y - f₀ y * (1 - f₀ y) * f₃ y / (f₁ y) ^ 2) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      linarith [hflux_id y hy]
    have hd_mflux := ((hd_dflux.sub hd_comb).congr_of_eventuallyEq hev_diff)
    rw [hd_rt.deriv, hd_mflux.deriv]; ring
  have hd_Ht : HasDerivAt (ssepBackwardHeatField F x)
      (deriv (fun s ↦ ssepBackwardHeatDensity F x s) t / (rfn x * (1 - rfn x)) +
        f₂ x / (f₀ x * (1 - f₀ x))) t := by
    have hft : HasDerivAt (F x) (-f₂ x) t := hFt x hx t ht
    have hr0 : 0 < rfn x := (hρ_mem x hx t ht).1
    have hr1 : 0 < 1 - rfn x := sub_pos.mpr (hρ_mem x hx t ht).2
    have hF0 : 0 < f₀ x := (hF_mem x hx t ht).1
    have hF01 : 0 < 1 - f₀ x := sub_pos.mpr (hF_mem x hx t ht).2
    have hrt : HasDerivAt (ssepBackwardHeatDensity F x)
        (deriv (fun s ↦ ssepBackwardHeatDensity F x s) t) t :=
      hd_rt.congr_deriv hd_rt.deriv.symm
    have hnum := (hrt.mul ((hasDerivAt_const t (1 : ℝ)).sub hft)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hden := (hft.mul ((hasDerivAt_const t (1 : ℝ)).sub hrt)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hq := (hnum.div hden (mul_ne_zero hF0.ne' hr1.ne')).log
      (div_pos (mul_pos hr0 hF01) (mul_pos hF0 hr1)).ne'
    exact (hq.congr_deriv (by
      have n1 : rfn x ≠ 0 := hr0.ne'; have n2 : 1 - rfn x ≠ 0 := hr1.ne'
      have n3 : f₀ x ≠ 0 := hF0.ne'; have n4 : 1 - f₀ x ≠ 0 := hF01.ne'
      have hFx0 : F x t = f₀ x := rfl
      have hrx0 : ssepBackwardHeatDensity F x t = rfn x := rfl
      dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
      rw [hFx0, hrx0]; field_simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hHx_id : ∀ y ∈ Ioo (0 : ℝ) 1,
      deriv (fun z ↦ ssepBackwardHeatField F z t) y =
        f₀ y * (1 - f₀ y) * (f₃ y * f₁ y - (f₂ y) ^ 2) /
          ((f₁ y) ^ 3 * rfn y * (1 - rfn y)) := fun y hy ↦ by
    rw [(hd_H_on y hy).deriv]
    have hr0 : rfn y ≠ 0 := (hρ_mem y hy t ht).1.ne'
    have hr1 : 1 - rfn y ≠ 0 := (sub_pos.mpr (hρ_mem y hy t ht).2).ne'
    have hF0 : f₀ y ≠ 0 := (hF_mem y hy t ht).1.ne'
    have hF01 : 1 - f₀ y ≠ 0 := (sub_pos.mpr (hF_mem y hy t ht).2).ne'
    have hne : f₁ y ≠ 0 := hFx_ne y hy t ht
    have hdef : rfn y = f₀ y + f₀ y * (1 - f₀ y) * f₂ y / (f₁ y) ^ 2 := rfl
    dsimp only [r'fn]
    field_simp
    rw [hdef]; field_simp; ring
  have hd_Hxx : HasDerivAt (fun y ↦ deriv (fun z ↦ ssepBackwardHeatField F z t) y)
      (((1 - 2 * f₀ x) * f₁ x * (f₃ x * f₁ x - (f₂ x) ^ 2) +
          f₀ x * (1 - f₀ x) * (f₄ x * f₁ x - f₃ x * f₂ x)) /
        ((f₁ x) ^ 3 * rfn x * (1 - rfn x)) -
        f₀ x * (1 - f₀ x) * (f₃ x * f₁ x - (f₂ x) ^ 2) *
          (3 * (f₁ x) ^ 2 * f₂ x * rfn x * (1 - rfn x) +
            (f₁ x) ^ 3 * (1 - 2 * rfn x) * r'fn x) /
          ((f₁ x) ^ 3 * rfn x * (1 - rfn x)) ^ 2) x := by
    have hr := hd_r_on x hx
    have hr0 : rfn x ≠ 0 := (hρ_mem x hx t ht).1.ne'
    have hr1 : 1 - rfn x ≠ 0 := (sub_pos.mpr (hρ_mem x hx t ht).2).ne'
    have hn_d : HasDerivAt (fun y ↦ f₀ y * (1 - f₀ y) * (f₃ y * f₁ y - (f₂ y) ^ 2))
        ((1 - 2 * f₀ x) * f₁ x * (f₃ x * f₁ x - (f₂ x) ^ 2) +
          f₀ x * (1 - f₀ x) * (f₄ x * f₁ x - f₃ x * f₂ x)) x :=
      (((((hf0x.mul ((hasDerivAt_const x (1 : ℝ)).sub hf0x)).mul
        ((hf3x.mul hf1x).sub (hf2x.pow 2)))).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    have hd_d : HasDerivAt (fun y ↦ (f₁ y) ^ 3 * rfn y * (1 - rfn y))
        (3 * (f₁ x) ^ 2 * f₂ x * rfn x * (1 - rfn x) +
          (f₁ x) ^ 3 * (1 - 2 * rfn x) * r'fn x) x :=
      ((((((hf1x.pow 3).mul hr).mul ((hasDerivAt_const x (1 : ℝ)).sub hr))).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl))
    have hden_ne : (f₁ x) ^ 3 * rfn x * (1 - rfn x) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hnex) hr0) hr1
    have hev : deriv (fun z ↦ ssepBackwardHeatField F z t) =ᶠ[𝓝 x]
        fun y ↦ f₀ y * (1 - f₀ y) * (f₃ y * f₁ y - (f₂ y) ^ 2) /
          ((f₁ y) ^ 3 * rfn y * (1 - rfn y)) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hHx_id y hy
    exact (((hn_d.div hd_d hden_ne).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      |>.congr_of_eventuallyEq hev).congr_deriv (by field_simp))
  have hd_σ_ssep : deriv ssepMobility (rfn x) = 2 * (1 - 2 * rfn x) := by
    have hd : HasDerivAt ssepMobility (2 * (1 - 2 * rfn x)) (rfn x) :=
      ((((hasDerivAt_id (rfn x)).const_mul 2).sub
        ((hasDerivAt_pow 2 (rfn x)).const_mul 2)).congr_deriv (by ring))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          dsimp [Pi.sub_apply]; ring)
    exact hd.deriv
  refine ⟨hpde1, ?_⟩
  rw [hd_Ht.deriv, hd_rt.deriv, hd_Hxx.deriv, hHx_id x hx, ssepDiffusivity_apply, hd_σ_ssep]
  have hr0 : rfn x ≠ 0 := (hρ_mem x hx t ht).1.ne'
  have hr1 : 1 - rfn x ≠ 0 := (sub_pos.mpr (hρ_mem x hx t ht).2).ne'
  have hF0 : f₀ x ≠ 0 := (hF_mem x hx t ht).1.ne'
  have hF01 : 1 - f₀ x ≠ 0 := (sub_pos.mpr (hF_mem x hx t ht).2).ne'
  have hdef : rfn x = f₀ x + f₀ x * (1 - f₀ x) * f₂ x / (f₁ x) ^ 2 := rfl
  dsimp only [r'fn]
  field_simp
  rw [hdef]; field_simp; ring

/-- Stationary Hamilton–Jacobi equation for `\label{F-SSEP}` (`\label{hj-equation}`, `main.tex`
line 1719): whenever `F''(0) = F''(1) = 0`, the spatial integral of `mftHJIntegrand` along
`(ρ, H)` vanishes identically (`mftHJIntegrand = d/dx (F'' / F')`). -/
theorem integral_mftHJIntegrand_ssepBackwardHeat_eq_zero {f₀ : ℝ → ℝ}
    (hf : ContDiff ℝ 3 f₀) (hf_mem : ∀ x ∈ Icc (0 : ℝ) 1, f₀ x ∈ Ioo (0 : ℝ) 1)
    (hf1_ne : ∀ x ∈ Icc (0 : ℝ) 1, deriv f₀ x ≠ 0)
    (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1,
      f₀ x + f₀ x * (1 - f₀ x) * deriv (deriv f₀) x / (deriv f₀ x) ^ 2 ∈ Ioo (0 : ℝ) 1)
    (hbc2 : deriv (deriv f₀) 0 = 0 ∧ deriv (deriv f₀) 1 = 0) :
    let ρ : ℝ → ℝ := fun x ↦
      f₀ x + f₀ x * (1 - f₀ x) * deriv (deriv f₀) x / (deriv f₀ x) ^ 2
    let H : ℝ → ℝ := fun x ↦ Real.log (ρ x * (1 - f₀ x) / (f₀ x * (1 - ρ x)))
    ∫ x in (0 : ℝ)..1, mftHJIntegrand ssepDiffusivity ssepMobility (ρ x) (deriv ρ x) (deriv H x) =
      0 := by
  intro ρ H
  have hf_d : Differentiable ℝ f₀ := hf.differentiable (by decide)
  have hf1_cd : ContDiff ℝ 2 (deriv f₀) := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl] at hf
    exact (contDiff_succ_iff_deriv.mp hf).2.2
  have hf1_d : Differentiable ℝ (deriv f₀) := hf1_cd.differentiable (by decide)
  have hf2_cd : ContDiff ℝ 1 (deriv (deriv f₀)) := (contDiff_succ_iff_deriv.mp hf1_cd).2.2
  have hf2_d : Differentiable ℝ (deriv (deriv f₀)) := hf2_cd.differentiable one_ne_zero
  have hf3_c : Continuous (deriv (deriv (deriv f₀))) := (contDiff_one_iff_deriv.mp hf2_cd).2
  let f₁ := deriv f₀; let f₂ := deriv f₁; let f₃ := deriv f₂
  let r' : ℝ → ℝ := fun x ↦
    f₁ x + ((1 - 2 * f₀ x) * f₁ x * f₂ x + f₀ x * (1 - f₀ x) * f₃ x) / (f₁ x) ^ 2 -
      2 * f₀ x * (1 - f₀ x) * (f₂ x) ^ 2 / (f₁ x) ^ 3
  have hd_ρ : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt ρ (r' x) x := fun x hx ↦ by
    have hf0 : HasDerivAt f₀ (f₁ x) x := (hf_d x).hasDerivAt
    have hf1 : HasDerivAt f₁ (f₂ x) x := (hf1_d x).hasDerivAt
    have hf2 : HasDerivAt f₂ (f₃ x) x := (hf2_d x).hasDerivAt
    have hne : f₁ x ≠ 0 := hf1_ne x hx
    have hn : HasDerivAt (fun z ↦ f₀ z * (1 - f₀ z) * f₂ z)
        ((1 - 2 * f₀ x) * f₁ x * f₂ x + f₀ x * (1 - f₀ x) * f₃ x) x :=
      (((((hf0.mul ((hasDerivAt_const x (1 : ℝ)).sub hf0)).mul hf2).congr_deriv
        (by dsimp only [Pi.sub_apply, Pi.mul_apply]; ring)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
    have hd : HasDerivAt (fun z ↦ (f₁ z) ^ 2) (2 * f₁ x * f₂ x) x :=
      (((hf1.pow 2).congr_deriv (by ring)))
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact ((((hf0.add (hn.div hd (pow_ne_zero 2 hne))).congr_deriv
      (by dsimp only [r', Pi.pow_apply]; field_simp; ring))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hd_H : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt H (r' x / (ρ x * (1 - ρ x)) - f₁ x / (f₀ x * (1 - f₀ x))) x := fun x hx ↦ by
    have hr := hd_ρ x hx
    have hf0 : HasDerivAt f₀ (f₁ x) x := (hf_d x).hasDerivAt
    have hr0 : 0 < ρ x := (hρ_mem x hx).1
    have hr1 : 0 < 1 - ρ x := sub_pos.mpr (hρ_mem x hx).2
    have hF0 := (hf_mem x hx).1; have hF01 := sub_pos.mpr (hf_mem x hx).2
    have hn := (hr.mul ((hasDerivAt_const x (1 : ℝ)).sub hf0)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hd := (hf0.mul ((hasDerivAt_const x (1 : ℝ)).sub hr)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hq := (hn.div hd (mul_ne_zero hF0.ne' hr1.ne')).log
      (div_pos (mul_pos hr0 hF01) (mul_pos hF0 hr1)).ne'
    exact (hq.congr_deriv (by
      have n1 : ρ x ≠ 0 := hr0.ne'; have n2 : 1 - ρ x ≠ 0 := hr1.ne'
      have n3 : f₀ x ≠ 0 := hF0.ne'; have n4 : 1 - f₀ x ≠ 0 := hF01.ne'
      dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
      field_simp; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      mftHJIntegrand ssepDiffusivity ssepMobility (ρ x) (deriv ρ x) (deriv H x) =
        (f₃ x * f₁ x - (f₂ x) ^ 2) / (f₁ x) ^ 2 := fun x hx ↦ by
    have hxc := Ioo_subset_Icc_self hx
    rw [(hd_ρ x hxc).deriv, (hd_H x hxc).deriv, mftHJIntegrand_def, ssepDiffusivity_apply,
      ssepMobility_apply]
    have hr0 : ρ x ≠ 0 := (hρ_mem x hxc).1.ne'
    have hr1 : 1 - ρ x ≠ 0 := (sub_pos.mpr (hρ_mem x hxc).2).ne'
    have hF0 : f₀ x ≠ 0 := (hf_mem x hxc).1.ne'
    have hF01 : 1 - f₀ x ≠ 0 := (sub_pos.mpr (hf_mem x hxc).2).ne'
    have hne : f₁ x ≠ 0 := hf1_ne x hxc
    have hdef : ρ x = f₀ x + f₀ x * (1 - f₀ x) * f₂ x / (f₁ x) ^ 2 := rfl
    dsimp only [r']
    field_simp
    rw [hdef]; field_simp; ring
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 →
      mftHJIntegrand ssepDiffusivity ssepMobility (ρ x) (deriv ρ x) (deriv H x) =
        (f₃ x * f₁ x - (f₂ x) ^ 2) / (f₁ x) ^ 2 := by
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by simp [ae_iff]
    exact hne1.mono fun x hx1 hm ↦ hpt x ⟨hm.1, lt_of_le_of_ne hm.2 hx1⟩
  have hd_quot : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ f₂ y / f₁ y) ((f₃ x * f₁ x - (f₂ x) ^ 2) / (f₁ x) ^ 2) x := by
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; intro x hx
    have hf1 : HasDerivAt f₁ (f₂ x) x := (hf1_d x).hasDerivAt
    have hf2 : HasDerivAt f₂ (f₃ x) x := (hf2_d x).hasDerivAt
    have hne : f₁ x ≠ 0 := hf1_ne x hx
    exact (((hf2.div hf1 hne).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl))
  have hint : IntervalIntegrable (fun x ↦ (f₃ x * f₁ x - (f₂ x) ^ 2) / (f₁ x) ^ 2) volume 0 1 :=
    int_unit ((((hf3_c.mul hf1_cd.continuous).sub (hf2_cd.continuous.pow 2)).continuousOn.div
      (hf1_cd.continuous.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hf1_ne x hx)).congr
      fun _ _ ↦ rfl)
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd_quot hint]
  simp [f₂, f₁, hbc2.1, hbc2.2]

/-- Dirichlet Green's operator `x ∫_x^1 (1 - y) δρ(y) dy + (1 - x) ∫_0^x y δρ(y) dy` on `[0, 1]`
governing the small-`(ρ₁ - ρ₂)` expansion of `F(x)` (`main.tex` lines 1723–1724, repaired). -/
def ssepProfileGreen (δρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * (∫ y in x..1, (1 - y) * δρ y) + (1 - x) * ∫ y in (0 : ℝ)..x, y * δρ y

theorem ssepProfileGreen_def (δρ : ℝ → ℝ) (x : ℝ) :
    ssepProfileGreen δρ x =
      x * (∫ y in x..1, (1 - y) * δρ y) + (1 - x) * ∫ y in (0 : ℝ)..x, y * δρ y := rfl

/-- Boundary values and second derivative of `ssepProfileGreen`: `G(0) = G(1) = 0`,
`G'(x) = ∫_x^1 (1 - y) δρ(y) dy - ∫_0^x y δρ(y) dy`, and `G''(x) = -δρ(x)`. -/
theorem ssepProfileGreen_boundaries_and_deriv2 {δρ : ℝ → ℝ} (hδρ : Continuous δρ) :
    ssepProfileGreen δρ 0 = 0 ∧
      ssepProfileGreen δρ 1 = 0 ∧
      (∀ x : ℝ, HasDerivAt (ssepProfileGreen δρ)
        ((∫ y in x..1, (1 - y) * δρ y) - ∫ y in (0 : ℝ)..x, y * δρ y) x) ∧
      ∀ x : ℝ, HasDerivAt (deriv (ssepProfileGreen δρ)) (-δρ x) x := by
  have hc1 : Continuous (fun y : ℝ ↦ (1 - y) * δρ y) :=
    (continuous_const.sub continuous_id).mul hδρ
  have hc2 : Continuous (fun y : ℝ ↦ y * δρ y) := continuous_id.mul hδρ
  have hi1 : ∀ a b : ℝ, IntervalIntegrable (fun y ↦ (1 - y) * δρ y) volume a b :=
    fun a b ↦ (hc1.continuousOn.congr fun _ _ ↦ rfl).intervalIntegrable
  have hd_I1 : ∀ x : ℝ, HasDerivAt (fun z ↦ ∫ y in z..1, (1 - y) * δρ y) (-(1 - x) * δρ x) x :=
    fun x ↦ by
      have heq : (fun z ↦ ∫ y in z..1, (1 - y) * δρ y) =
          fun z ↦ (∫ y in (0 : ℝ)..1, (1 - y) * δρ y) - ∫ y in (0 : ℝ)..z, (1 - y) * δρ y :=
        funext fun z ↦ by
          linarith [intervalIntegral.integral_add_adjacent_intervals (hi1 0 z) (hi1 z 1)]
      have hd0 : HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, (1 - y) * δρ y) ((1 - x) * δρ x) x :=
        ((hc1.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact ((((hasDerivAt_const x (∫ y in (0 : ℝ)..1, (1 - y) * δρ y)).sub hd0).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ congrFun heq z))
  have hd_I2 : ∀ x : ℝ, HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, y * δρ y) (x * δρ x) x :=
    fun x ↦ ((hc2.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hd1 : ∀ x : ℝ, HasDerivAt (ssepProfileGreen δρ)
      ((∫ y in x..1, (1 - y) * δρ y) - ∫ y in (0 : ℝ)..x, y * δρ y) x := fun x ↦
    (((((hasDerivAt_id x).mul (hd_I1 x)).add
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul (hd_I2 x))).congr_deriv
      (by dsimp only [id_eq, Pi.sub_apply]; ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv (ssepProfileGreen δρ)) (-δρ x) x := fun x ↦ by
    have heq : deriv (ssepProfileGreen δρ) =
        fun z ↦ (∫ y in z..1, (1 - y) * δρ y) - ∫ y in (0 : ℝ)..z, y * δρ y :=
      funext fun z ↦ (hd1 z).deriv
    exact ((((hd_I1 x).sub (hd_I2 x)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ congrFun heq z))
  exact ⟨by simp [ssepProfileGreen_def], by simp [ssepProfileGreen_def], hd1, hd2⟩

/-- Perturbative solution `F_Δ(x) = (ρ₁ - Δ x) - (Δ^2 / (ρ₁(1 - ρ₁))) ssepProfileGreen δρ x` for
`Δ = ρ₁ - ρ₂` (`main.tex` lines 1723–1724, repaired with upper limit `1`). -/
def ssepPerturbF (ρ₁ Δ : ℝ) (δρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ρ₁ - Δ * x) - (Δ ^ 2 / (ρ₁ * (1 - ρ₁))) * ssepProfileGreen δρ x

theorem ssepPerturbF_def (ρ₁ Δ : ℝ) (δρ : ℝ → ℝ) (x : ℝ) :
    ssepPerturbF ρ₁ Δ δρ x =
      (ρ₁ - Δ * x) - (Δ ^ 2 / (ρ₁ * (1 - ρ₁))) * ssepProfileGreen δρ x := rfl

/-- `ssepPerturbF` satisfies exact boundary conditions `F(0) = ρ₁`, `F(1) = ρ₁ - Δ` (`= ρ₂`), and
solves the nonlinear ODE `(F')^2 (ρ - F) - F(1 - F) F'' = O(Δ^3)` (`main.tex` lines 1722–1724). -/
theorem ssepPerturbF_boundaries_and_residual {ρ₁ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) {δρ : ℝ → ℝ}
    (hδρ : Continuous δρ) (x : ℝ) :
    (∀ Δ : ℝ, ssepPerturbF ρ₁ Δ δρ 0 = ρ₁) ∧
      (∀ Δ : ℝ, ssepPerturbF ρ₁ Δ δρ 1 = ρ₁ - Δ) ∧
      ∃ r₀ r₁ r₂ r₃ : ℝ, ∀ Δ : ℝ,
        let F := ssepPerturbF ρ₁ Δ δρ
        (deriv F x) ^ 2 * ((ρ₁ - Δ * x + δρ x) - F x) -
          F x * (1 - F x) * deriv (deriv F) x =
          Δ ^ 3 * (r₀ + r₁ * Δ + r₂ * Δ ^ 2 + r₃ * Δ ^ 3) := by
  obtain ⟨hg0, hg1, hdg1, hdg2⟩ := ssepProfileGreen_boundaries_and_deriv2 hδρ
  have hc0 : ρ₁ * (1 - ρ₁) ≠ 0 := mul_ne_zero hρ₁.1.ne' (sub_pos.mpr hρ₁.2).ne'
  let c : ℝ := 1 / (ρ₁ * (1 - ρ₁))
  let G := ssepProfileGreen δρ
  let g := G x
  let g' := deriv G x
  refine ⟨fun _ ↦ by simp [ssepPerturbF_def, hg0], fun _ ↦ by simp [ssepPerturbF_def, hg1], ?_⟩
  refine ⟨2 * c * g' * δρ x + (1 - 2 * ρ₁) * x * c * δρ x,
    c * g + (c * g') ^ 2 * δρ x + (1 - 2 * ρ₁) * c ^ 2 * g * δρ x + x ^ 2 * c * δρ x,
    2 * c ^ 2 * g * g' + 2 * x * c ^ 2 * g * δρ x,
    c ^ 3 * g * g' ^ 2 + c ^ 3 * g ^ 2 * δρ x, fun Δ ↦ ?_⟩
  intro F
  have hdF : ∀ z : ℝ, HasDerivAt F (-Δ - Δ ^ 2 * c * deriv G z) z := fun z ↦
    (((((hasDerivAt_const z ρ₁).sub ((hasDerivAt_id z).const_mul Δ)).sub
      (((hdg1 z).deriv ▸ hdg1 z).const_mul (Δ ^ 2 / (ρ₁ * (1 - ρ₁))))).congr_deriv
      (by dsimp [c]; ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))
  have hd2F : HasDerivAt (deriv F) (Δ ^ 2 * c * δρ x) x := by
    have heq : deriv F = fun z ↦ -Δ - Δ ^ 2 * c * deriv G z := funext fun z ↦ (hdF z).deriv
    exact (((((hasDerivAt_const x (-Δ)).sub ((hdg2 x).const_mul (Δ ^ 2 * c))).congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ congrFun heq z)))
  rw [(hdF x).deriv, hd2F.deriv]
  have hFx : F x = (ρ₁ - Δ * x) - Δ ^ 2 * c * g := by
    dsimp [F, ssepPerturbF, c, g, G]; ring
  rw [hFx]
  have hc_mul : ρ₁ * (1 - ρ₁) * c = 1 := mul_one_div_cancel hc0
  linear_combination -(Δ ^ 2 * δρ x) * hc_mul

/-- Printed perturbation formula in `main.tex` line 1723 with upper limit `∞` (`Ioi x`) instead of
`1`. -/
def ssepPerturbFPrinted (ρ₁ Δ : ℝ) (δρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (ρ₁ - Δ * x) - (Δ ^ 2 / (ρ₁ * (1 - ρ₁))) *
    (x * (∫ y in Ioi x, (1 - y) * δρ y) + (1 - x) * ∫ y in (0 : ℝ)..x, y * δρ y)

theorem ssepPerturbFPrinted_def (ρ₁ Δ : ℝ) (δρ : ℝ → ℝ) (x : ℝ) :
    ssepPerturbFPrinted ρ₁ Δ δρ x =
      (ρ₁ - Δ * x) - (Δ ^ 2 / (ρ₁ * (1 - ρ₁))) *
        (x * (∫ y in Ioi x, (1 - y) * δρ y) + (1 - x) * ∫ y in (0 : ℝ)..x, y * δρ y) := rfl

/-- **Source Erratum (`main.tex:1723`)**: for `δρ(y) = (max 0 ((y - 1)(2 - y)))^2` (`C^1` and
vanishing identically on `[0, 1]`), `ssepPerturbF` equals `ρ₁ - Δ x` on `[0, 1]` and satisfies
`F(1) = ρ₁ - Δ`, whereas `ssepPerturbFPrinted` evaluates at `x = 1` to
`(ρ₁ - Δ) + Δ^2 / (60 ρ₁(1 - ρ₁)) ≠ ρ₁ - Δ` for every `ρ₁ ∈ (0, 1)` and `Δ ≠ 0`. -/
theorem ssepPerturbFPrinted_boundary_counterexample {ρ₁ Δ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    (hΔ : Δ ≠ 0) :
    let δρ : ℝ → ℝ := fun y ↦ (max 0 ((y - 1) * (2 - y))) ^ 2
    ContDiff ℝ 1 δρ ∧
      (∀ x ∈ Icc (0 : ℝ) 1, δρ x = 0) ∧
      ssepPerturbF ρ₁ Δ δρ 1 = ρ₁ - Δ ∧
      ssepPerturbFPrinted ρ₁ Δ δρ 1 = (ρ₁ - Δ) + Δ ^ 2 / (60 * ρ₁ * (1 - ρ₁)) ∧
      ssepPerturbFPrinted ρ₁ Δ δρ 1 ≠ ρ₁ - Δ := by
  intro δρ
  have hcd : ContDiff ℝ 1 δρ := contDiff_posSq_one.comp
    ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id))
  have hz_unit : ∀ x ∈ Icc (0 : ℝ) 1, δρ x = 0 := fun x hx ↦ by
    have hnp : (x - 1) * (2 - x) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith [hx.2])
    simp [δρ, max_eq_left hnp]
  have htrue1 : ssepPerturbF ρ₁ Δ δρ 1 = ρ₁ - Δ :=
    (ssepPerturbF_boundaries_and_residual hρ₁ hcd.continuous 1).2.1 Δ
  have hIoi : (∫ y in Ioi (1 : ℝ), (1 - y) * δρ y) = -1 / 60 := by
    have hsupp : Function.support (fun y : ℝ ↦ (1 - y) * δρ y) ⊆ Ioc 1 2 := fun y hy ↦ by
      rw [Function.mem_support] at hy
      by_contra hnm
      have hout : y ≤ 1 ∨ 2 ≤ y := by
        rcases le_or_gt y 1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (le_of_not_ge fun h2 ↦ hnm ⟨h1, h2⟩)
      have hnp : (y - 1) * (2 - y) ≤ 0 := hout.elim
        (fun h ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        (fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      exact hy (by simp [δρ, max_eq_left hnp])
    have heq_set : (∫ y in Ioi (1 : ℝ), (1 - y) * δρ y) =
        ∫ y in Ioc (1 : ℝ) 2, (1 - y) * δρ y :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
        fun y hy ↦ Function.notMem_support.mp fun hm ↦ hy.2 (hsupp hm)
    rw [heq_set, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    have hpoly : (∫ y in (1 : ℝ)..2, (1 - y) * δρ y) =
        ∫ y in (1 : ℝ)..2, (-(y - 1) ^ 3 * (2 - y) ^ 2) := by
      refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]; intro y hy; dsimp only [δρ]
      have hnn : 0 ≤ (y - 1) * (2 - y) :=
        mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
      rw [max_eq_right hnn]; ring
    have hd : ∀ y ∈ uIcc (1 : ℝ) 2,
        HasDerivAt (fun z ↦ -(z - 1) ^ 6 / 6 + (z - 1) ^ 5 * (2 / 5) - (z - 1) ^ 4 / 4)
          (-(y - 1) ^ 3 * (2 - y) ^ 2) y := fun y _ ↦ by
      have hl : HasDerivAt (fun z : ℝ ↦ z - 1) 1 y := (hasDerivAt_id y).sub_const (1 : ℝ)
      have hp6 := ((hl.pow 6).neg.div_const 6).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hp5 := ((hl.pow 5).mul_const (2 / 5 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      have hp4 := ((hl.pow 4).div_const 4).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
      exact (((hp6.add hp5).sub hp4).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hint : IntervalIntegrable (fun y : ℝ ↦ -(y - 1) ^ 3 * (2 - y) ^ 2) volume 1 2 :=
      (((((continuous_id.sub continuous_const).pow 3).neg).mul
        ((continuous_const.sub continuous_id).pow 2)).continuousOn.congr
        fun _ _ ↦ rfl).intervalIntegrable
    rw [hpoly, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]; norm_num
  have hval : ssepPerturbFPrinted ρ₁ Δ δρ 1 = (ρ₁ - Δ) + Δ ^ 2 / (60 * ρ₁ * (1 - ρ₁)) := by
    rw [ssepPerturbFPrinted_def, hIoi]
    have hρ0 := hρ₁.1.ne'; have hρ1 := (sub_pos.mpr hρ₁.2).ne'
    field_simp [hρ0, hρ1]; ring
  have hpos_ex : 0 < Δ ^ 2 / (60 * ρ₁ * (1 - ρ₁)) :=
    div_pos (sq_pos_of_ne_zero hΔ) (mul_pos (mul_pos (by norm_num) hρ₁.1) (sub_pos.mpr hρ₁.2))
  exact ⟨hcd, hz_unit, htrue1, hval, by rw [hval]; linarith⟩

end

end Papers.arxiv_2505_15618
