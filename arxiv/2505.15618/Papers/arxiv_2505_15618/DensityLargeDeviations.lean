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
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2505_15618.MacroscopicFluctuation
public import Papers.arxiv_2505_15618.OpenSSEP

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Steady-State Density Large Deviations in Equilibrium, ZRP, and SSEP (`arXiv:2505.15618v1`)

Formalization of Section 13 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Internal Calculus, Integration-by-Parts, and Variational Helpers -/

private lemma int_unit (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    IntervalIntegrable f volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one hf

private lemma ibp_unit_zero {u u' v v' : ℝ → ℝ} (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = -∫ x in (0 : ℝ)..1, u' x * v x := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu hv
  simpa [hu0, hu1] using
    intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv (int_unit _ hu') (int_unit _ hv')

private lemma hasDerivAt_unit_integral (F Ft : ℝ → ℝ → ℝ) (t₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hFt : ContinuousOn (Function.uncurry Ft) (Icc (0 : ℝ) 1 ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), HasDerivAt (F x) (Ft x t) t) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..1, F x t) (∫ x in (0 : ℝ)..1, Ft x t₀) t₀ :=
  (intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF hFt hderiv
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    (Eventually.of_forall fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hasDerivAt_const t₀ (0 : ℝ)) (hasDerivAt_const t₀ (1 : ℝ))).congr_deriv (by ring)

private lemma exists_pos_band_of_continuousOn {G : ℝ → ℝ → ℝ}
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

private lemma contDiff_posSq : ContDiff ℝ 1 (fun u : ℝ ↦ (max 0 u) ^ 2) := by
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
      have hu := hl.union hr; rw [Iic_union_Ici, hasDerivWithinAt_univ] at hu; simpa using hu
    · simpa [max_eq_right hu.le] using ((hasDerivAt_pow 2 u).congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds hu] with v hv; simp [max_eq_right hv.le])).congr_deriv
        (by ring)
  rw [contDiff_one_iff_deriv]
  exact ⟨fun u ↦ (hd u).differentiableAt, (funext fun u ↦ (hd u).deriv) ▸
    continuous_const.mul (continuous_const.max continuous_id)⟩

private lemma eq_zero_on_Ioo_of_contDiff_test {R : ℝ → ℝ} (hR : ContinuousOn R (Icc 0 1))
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
  have hη_cd : ContDiff ℝ 1 η := contDiff_posSq.comp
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

private lemma hasDerivAt_integral_log_deriv {F η : ℝ → ℝ} {d : ℝ} (hF : ContDiff ℝ 2 F)
    (hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F x / d)
    (hη : ContDiff ℝ 1 η) (hη0 : η 0 = 0) (hη1 : η 1 = 0) :
    HasDerivAt (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1, Real.log (deriv (fun y ↦ F y + ε * η y) x / d))
      (∫ x in (0 : ℝ)..1, η x * (deriv (deriv F) x / (deriv F x) ^ 2)) 0 := by
  have hF_d : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF'_cd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hF'_d : Differentiable ℝ (deriv F) := hF'_cd.differentiable one_ne_zero
  have hF''_c : Continuous (deriv (deriv F)) := (contDiff_one_iff_deriv.mp hF'_cd).2
  have hη_d : Differentiable ℝ η := hη.differentiable one_ne_zero
  have hη'_c : Continuous (deriv η) := (contDiff_one_iff_deriv.mp hη).2
  have hF'_ne : ∀ x ∈ Icc (0 : ℝ) 1, deriv F x ≠ 0 := fun x hx h0 ↦ by
    have := hpos x hx; simp [h0] at this
  have hd_ne : d ≠ 0 := fun h0 ↦ by have := hpos 0 ⟨le_rfl, zero_le_one⟩; simp [h0] at this
  let U : ℝ → ℝ → ℝ := fun x ε ↦ (deriv F x + ε * deriv η x) / d
  have hU_c : ContinuousOn (Function.uncurry U) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) :=
    ((((hF'_cd.continuous.comp continuous_fst).add
      (continuous_snd.mul (hη'_c.comp continuous_fst))).div_const d)).continuousOn
  obtain ⟨δ, hδ, hδ_le, hU_pos⟩ := exists_pos_band_of_continuousOn hU_c
    (fun x hx ↦ by simpa [U] using hpos x hx)
  have hsub : Icc (0 - δ) (0 + δ) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
  have hUc : ContinuousOn (Function.uncurry U) (Icc (0 : ℝ) 1 ×ˢ Icc (0 - δ) (0 + δ)) :=
    hU_c.mono (prod_mono Subset.rfl hsub)
  have hleib := hasDerivAt_unit_integral (fun x ε ↦ Real.log (U x ε))
    (fun x ε ↦ deriv η x / d / U x ε) (0 : ℝ) hδ
    ((hUc.log fun (p : ℝ × ℝ) hp ↦ (hU_pos p.1 hp.1 p.2 (by simpa using hp.2)).ne').congr
      fun ⟨_, _⟩ _ ↦ rfl)
    ((((hη'_c.comp continuous_fst).div_const d).continuousOn.div hUc
      fun (p : ℝ × ℝ) hp ↦ (hU_pos p.1 hp.1 p.2 (by simpa using hp.2)).ne').congr
      fun ⟨_, _⟩ _ ↦ rfl)
    (fun x hx ε hε ↦ ((((hasDerivAt_id ε).mul_const (deriv η x)).const_add (deriv F x)).div_const
      d).log (hU_pos x hx ε (by simpa using hε)).ne' |>.congr_deriv (by dsimp [U]; ring))
  have hfeq : (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1, Real.log (U x ε)) =
      fun ε : ℝ ↦ ∫ x in (0 : ℝ)..1, Real.log (deriv (fun y ↦ F y + ε * η y) x / d) := by
    ext ε; refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hadd : deriv (fun y ↦ F y + ε * η y) x = deriv F x + ε * deriv η x :=
      (((hF_d x).hasDerivAt.add ((hη_d x).hasDerivAt.const_mul ε)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    simp [U, hadd]
  rw [hfeq] at hleib
  refine hleib.congr_deriv ?_
  have hibp := ibp_unit_zero hη0 hη1 (fun x _ ↦ (hη_d x).hasDerivAt)
    (fun x hx ↦ (hF'_d x).hasDerivAt.inv (hF'_ne x hx)) hη'_c.continuousOn
    ((hF''_c.continuousOn.neg).div (hF'_cd.continuous.continuousOn.pow 2)
      fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx))
  have h0 : (∫ x in (0 : ℝ)..1, deriv η x / d / U x 0) =
      ∫ x in (0 : ℝ)..1, deriv η x * (deriv F x)⁻¹ := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; dsimp [U]; have hf' := hF'_ne x hx; field_simp [hf', hd_ne]; ring
  have h0' : (∫ x in (0 : ℝ)..1, deriv η x * (deriv F x)⁻¹) =
      ∫ x in (0 : ℝ)..1, deriv η x * (deriv F)⁻¹ x := rfl
  have hibp' : (∫ x in (0 : ℝ)..1, deriv η x * (deriv F)⁻¹ x) =
      -∫ x in (0 : ℝ)..1, η x * (-deriv (deriv F) x / (deriv F x) ^ 2) := by linarith [hibp]
  rw [h0, h0', hibp', ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun x _ ↦ by ring

/-! ### Section 13.1: Equilibrium Density Rate Functional, Locality, and Legendre Duality -/

/-- Pointwise scalar Bregman free-energy excess `f(r) - f(ρStar) - (r - ρStar) * f'(ρStar)`. -/
def bregmanDensity (f : ℝ → ℝ) (ρStar r : ℝ) : ℝ :=
  f r - f ρStar - (r - ρStar) * deriv f ρStar

theorem bregmanDensity_def (f : ℝ → ℝ) (ρStar r : ℝ) :
    bregmanDensity f ρStar r = f r - f ρStar - (r - ρStar) * deriv f ρStar := rfl

/-- At `r = ρStar`, the Bregman free-energy excess vanishes. -/
@[simp] theorem bregmanDensity_self (f : ℝ → ℝ) (ρStar : ℝ) :
    bregmanDensity f ρStar ρStar = 0 := by simp [bregmanDensity_def]

/-- For a convex free energy `f` on `s` differentiable at `ρStar ∈ s`, the Bregman excess is
nonnegative for all `r ∈ s`. -/
theorem bregmanDensity_nonneg {f : ℝ → ℝ} {s : Set ℝ} {ρStar r : ℝ} (hconv : ConvexOn ℝ s f)
    (hρ : ρStar ∈ s) (hr : r ∈ s) (hd : HasDerivAt f (deriv f ρStar) ρStar) :
    0 ≤ bregmanDensity f ρStar r := by
  rw [bregmanDensity_def]
  rcases lt_trichotomy r ρStar with hlt | rfl | hgt
  · have hsl := hconv.slope_le_of_hasDerivAt hr hρ hlt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · simp
  · have hsl := hconv.le_slope_of_hasDerivAt hρ hr hgt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

/-- For a strictly convex free energy `f` on `s` differentiable at `ρStar ∈ s`, the Bregman excess
is strictly positive whenever `r ∈ s` and `r ≠ ρStar`. -/
theorem bregmanDensity_pos {f : ℝ → ℝ} {s : Set ℝ} {ρStar r : ℝ} (hconv : StrictConvexOn ℝ s f)
    (hρ : ρStar ∈ s) (hr : r ∈ s) (hd : HasDerivAt f (deriv f ρStar) ρStar) (hne : r ≠ ρStar) :
    0 < bregmanDensity f ρStar r := by
  rw [bregmanDensity_def]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsl := hconv.slope_lt_of_hasDerivAt hr hρ hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl; linarith
  · have hsl := hconv.lt_slope_of_hasDerivAt hρ hr hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl; linarith

/-- Discrete mesoscopic-box equilibrium density rate function
`(1 / k) * ∑ m : Fin k, bregmanDensity f ρStar (r m)`. -/
def eqBoxRate (f : ℝ → ℝ) (ρStar : ℝ) {k : ℕ} (r : Fin k → ℝ) : ℝ :=
  (k : ℝ)⁻¹ * ∑ m : Fin k, bregmanDensity f ρStar (r m)

theorem eqBoxRate_def (f : ℝ → ℝ) (ρStar : ℝ) {k : ℕ} (r : Fin k → ℝ) :
    eqBoxRate f ρStar r = (k : ℝ)⁻¹ * ∑ m : Fin k, bregmanDensity f ρStar (r m) := rfl

/-- Partition-function log-ratio reduction: for a system of `L = k * l` sites (`k ≠ 0`, `l ≠ 0`)
partitioned into `k` boxes of length `l`, rescaling the extensive canonical log-weight by `1 / L`
yields `-eqBoxRate f ρStar r`. -/
theorem eqBoxLogProb_div_eq_neg_eqBoxRate (f : ℝ → ℝ) (ρStar : ℝ) {L k l : ℕ}
    (hL : L = k * l) (hk : k ≠ 0) (hl : l ≠ 0) (r : Fin k → ℝ) :
    (l : ℝ)⁻¹ * (k : ℝ)⁻¹ * ((L : ℝ) * f ρStar - (L : ℝ) * ρStar * deriv f ρStar +
      (l : ℝ) * ∑ m : Fin k, (r m * deriv f ρStar - f (r m))) = -eqBoxRate f ρStar r := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl
  have hsum : ∑ m : Fin k, bregmanDensity f ρStar (r m) =
      (∑ m : Fin k, (f (r m) - r m * deriv f ρStar)) -
        (k : ℝ) * (f ρStar - ρStar * deriv f ρStar) := by
    rw [Finset.sum_congr rfl fun m (_ : m ∈ Finset.univ) ↦ (by rw [bregmanDensity_def]; ring :
      bregmanDensity f ρStar (r m) =
        (f (r m) - r m * deriv f ρStar) - (f ρStar - ρStar * deriv f ρStar)),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hneg : ∑ m : Fin k, (r m * deriv f ρStar - f (r m)) =
      -∑ m : Fin k, (f (r m) - r m * deriv f ρStar) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [eqBoxRate_def, hsum, hneg, hL, Nat.cast_mul]; field_simp [hk0, hl0]; ring

/-- Continuum equilibrium steady-state density large-deviation rate functional
`∫ x in 0..1, bregmanDensity f ρStar (ρ x)`. -/
def eqDensityRate (f : ℝ → ℝ) (ρStar : ℝ) (ρ : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, bregmanDensity f ρStar (ρ x)

theorem eqDensityRate_def (f : ℝ → ℝ) (ρStar : ℝ) (ρ : ℝ → ℝ) :
    eqDensityRate f ρStar ρ = ∫ x in (0 : ℝ)..1, bregmanDensity f ρStar (ρ x) := rfl

/-- At the uniform equilibrium profile `ρ(x) = ρStar`, `eqDensityRate` vanishes. -/
@[simp] theorem eqDensityRate_const (f : ℝ → ℝ) (ρStar : ℝ) :
    eqDensityRate f ρStar (fun _ ↦ ρStar) = 0 := by simp [eqDensityRate_def]

/-- Under convexity of the free energy `f` on `s`, `eqDensityRate f ρStar ρ` is nonnegative for any
profile `ρ` taking values in `s` on `[0, 1]`. -/
theorem eqDensityRate_nonneg {f : ℝ → ℝ} {s : Set ℝ} {ρStar : ℝ} {ρ : ℝ → ℝ}
    (hconv : ConvexOn ℝ s f) (hρStar : ρStar ∈ s) (hρ : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ∈ s)
    (hd : HasDerivAt f (deriv f ρStar) ρStar) :
    0 ≤ eqDensityRate f ρStar ρ :=
  intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    bregmanDensity_nonneg hconv hρStar (hρ x hx) hd

/-- Spatial locality of `eqDensityRate`: for any continuous free energy `f` on an open domain `U`,
profile `ρ` taking values in `U`, and continuous perturbations `η₁, η₂` with disjoint support
`η₁ x * η₂ x = 0` on `[0, 1]`, the mixed second directional variation vanishes identically. -/
theorem deriv_mixed_eqDensityRate_eq_zero {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (ρStar : ℝ) {ρ η₁ η₂ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc 0 1)) (hη₁ : ContinuousOn η₁ (Icc 0 1))
    (hη₂ : ContinuousOn η₂ (Icc 0 1)) (hmem : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ∈ U)
    (hdisj : ∀ x ∈ Icc (0 : ℝ) 1, η₁ x * η₂ x = 0) :
    deriv (fun s ↦ deriv (fun t ↦
      eqDensityRate f ρStar (fun x ↦ ρ x + s * η₁ x + t * η₂ x)) 0) 0 = 0 := by
  obtain ⟨ε, hε, hthick⟩ := (isCompact_Icc.image_of_continuousOn hρ).exists_thickening_subset_open
    hU (by rintro _ ⟨x, hx, rfl⟩; exact hmem x hx)
  let g : ℝ → ℝ := fun x ↦ |η₁ x| + |η₂ x| + 1
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (((hη₁.norm.add hη₂.norm).add continuousOn_const).congr fun _ _ ↦ rfl :
      ContinuousOn g (Icc 0 1))).bddAbove
  have hM_pos : 0 < M := lt_of_lt_of_le (by dsimp [g]; positivity)
    (hM ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  let δ : ℝ := ε / M
  have hδ : 0 < δ := div_pos hε hM_pos
  have hb_c : ∀ {s t : ℝ}, s ∈ Ioo (-δ) δ → t ∈ Ioo (-δ) δ →
      ContinuousOn (fun x ↦ bregmanDensity f ρStar (ρ x + s * η₁ x + t * η₂ x)) (Icc 0 1) := by
    intro s t hs ht
    have hψ : ContinuousOn (fun x ↦ ρ x + s * η₁ x + t * η₂ x) (Icc 0 1) :=
      (hρ.add (continuousOn_const.mul hη₁)).add (continuousOn_const.mul hη₂)
    refine ((hf.comp hψ fun x hx ↦ hthick (Metric.mem_thickening_iff.mpr ⟨ρ x, ⟨x, hx, rfl⟩, ?_⟩)
      ).sub continuousOn_const).sub ((hψ.sub continuousOn_const).mul continuousOn_const)
    rw [Real.dist_eq, show ρ x + s * η₁ x + t * η₂ x - ρ x = s * η₁ x + t * η₂ x by ring]
    have hgx : g x ≤ M := hM ⟨x, hx, rfl⟩
    have h1 : |s * η₁ x + t * η₂ x| ≤ δ * (|η₁ x| + |η₂ x|) := by
      have hs_le : |s| ≤ δ := (abs_lt.mpr hs).le
      have ht_le : |t| ≤ δ := (abs_lt.mpr ht).le
      calc |s * η₁ x + t * η₂ x|
          ≤ |s * η₁ x| + |t * η₂ x| := abs_add_le _ _
        _ = |s| * |η₁ x| + |t| * |η₂ x| := by rw [abs_mul, abs_mul]
        _ ≤ δ * |η₁ x| + δ * |η₂ x| :=
            add_le_add (mul_le_mul_of_nonneg_right hs_le (abs_nonneg _))
              (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _))
        _ = δ * (|η₁ x| + |η₂ x|) := by ring
    exact h1.trans_lt (by
      simpa [δ, div_mul_cancel₀ _ hM_pos.ne'] using
        mul_lt_mul_of_pos_left (by dsimp [g] at hgx; linarith : |η₁ x| + |η₂ x| < M) hδ)
  have h0m : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have houter : (fun s ↦ deriv (fun t ↦
      eqDensityRate f ρStar (fun x ↦ ρ x + s * η₁ x + t * η₂ x)) 0) =ᶠ[𝓝 0]
      fun _ ↦ deriv (fun t ↦ eqDensityRate f ρStar (fun x ↦ ρ x + t * η₂ x)) 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with s hs
    have hev : (fun t ↦ eqDensityRate f ρStar (fun x ↦ ρ x + s * η₁ x + t * η₂ x)) =ᶠ[𝓝 0]
        fun t ↦ (eqDensityRate f ρStar (fun x ↦ ρ x + s * η₁ x) - eqDensityRate f ρStar ρ) +
          eqDensityRate f ρStar (fun x ↦ ρ x + t * η₂ x) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with t ht
      have i_s := int_unit _ (by simpa using hb_c hs h0m)
      have i_t := int_unit _ (by simpa using hb_c h0m ht)
      have i_0 := int_unit _ (by simpa using hb_c h0m h0m)
      have hcongr : eqDensityRate f ρStar (fun x ↦ ρ x + s * η₁ x + t * η₂ x) =
          ∫ x in (0 : ℝ)..1, ((bregmanDensity f ρStar (ρ x + s * η₁ x) +
            bregmanDensity f ρStar (ρ x + t * η₂ x)) - bregmanDensity f ρStar (ρ x)) := by
        rw [eqDensityRate_def]; refine intervalIntegral.integral_congr ?_
        rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; intro x hx; dsimp only
        rcases mul_eq_zero.mp (hdisj x hx) with h0 | h0 <;> simp [h0]
      rw [hcongr, intervalIntegral.integral_sub (i_s.add i_t) i_0,
        intervalIntegral.integral_add i_s i_t, eqDensityRate_def, eqDensityRate_def,
        eqDensityRate_def]; ring
    rw [hev.deriv_eq, deriv_const_add]
  rw [houter.deriv_eq, deriv_const]

/-- Pointwise three-point Bregman Legendre identity: when `A = f'(rOpt) - f'(ρStar)`, the tilted
free-energy shortfall equals `bregmanDensity f rOpt r`. -/
theorem bregmanDensity_legendre_sub_eq (f : ℝ → ℝ) {ρStar rOpt r A : ℝ}
    (hA : deriv f rOpt - deriv f ρStar = A) :
    (A * rOpt - bregmanDensity f ρStar rOpt) - (A * r - bregmanDensity f ρStar r) =
      bregmanDensity f rOpt r := by
  rw [← hA, bregmanDensity_def, bregmanDensity_def, bregmanDensity_def]; ring

/-- Equilibrium Legendre duality: when `f` is convex on `s` and `f'(ρOpt(x)) - f'(ρStar) = A(x)` on
`[0, 1]`, `ρOpt` maximizes the tilted functional `∫ x in 0..1, A(x) ρ(x) - eqDensityRate f ρStar ρ`
over all continuous profiles `ρ` taking values in `s`. -/
theorem integral_sub_eqDensityRate_le {f : ℝ → ℝ} {s : Set ℝ} {ρStar : ℝ} {A ρ ρOpt : ℝ → ℝ}
    (hconv : ConvexOn ℝ s f) (hf_cont : ContinuousOn f s)
    (hA_cont : ContinuousOn A (Icc 0 1)) (hρ_cont : ContinuousOn ρ (Icc 0 1))
    (hρOpt_cont : ContinuousOn ρOpt (Icc 0 1))
    (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1, ρ x ∈ s) (hρOpt_mem : ∀ x ∈ Icc (0 : ℝ) 1, ρOpt x ∈ s)
    (hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (deriv f (ρOpt x)) (ρOpt x))
    (hstat : ∀ x ∈ Icc (0 : ℝ) 1, deriv f (ρOpt x) - deriv f ρStar = A x) :
    ∫ x in (0 : ℝ)..1, (A x * ρ x - bregmanDensity f ρStar (ρ x)) ≤
      ∫ x in (0 : ℝ)..1, (A x * ρOpt x - bregmanDensity f ρStar (ρOpt x)) := by
  have hb_int (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (hgm : ∀ x ∈ Icc (0 : ℝ) 1, g x ∈ s) :=
    int_unit (fun x ↦ A x * g x - bregmanDensity f ρStar (g x))
      ((hA_cont.mul hg).sub (((hf_cont.comp hg hgm).sub continuousOn_const).sub
        ((hg.sub continuousOn_const).mul continuousOn_const)))
  refine intervalIntegral.integral_mono_on zero_le_one (hb_int ρ hρ_cont hρ_mem)
    (hb_int ρOpt hρOpt_cont hρOpt_mem) fun x hx ↦ ?_
  linarith [bregmanDensity_legendre_sub_eq f (r := ρ x) (hstat x hx),
    bregmanDensity_nonneg hconv (hρOpt_mem x hx) (hρ_mem x hx) (hd x hx)]

/-! ### Section 13.2: Microscopic Cumulants, Macroscopic Non-Locality, and Exact SSEP CGF -/

/-- Microscopic lattice-gas density log-moment generating function
`log (∑ c : Fin L → Bool, p c * exp (∑ i : Fin L, α i * occInd (c i)))`. -/
def latticeDensityLogMGF {L : ℕ} (p : (Fin L → Bool) → ℝ) (α : Fin L → ℝ) : ℝ :=
  Real.log (∑ c : Fin L → Bool, p c * Real.exp (∑ i : Fin L, α i * occInd (c i)))

theorem latticeDensityLogMGF_def {L : ℕ} (p : (Fin L → Bool) → ℝ) (α : Fin L → ℝ) :
    latticeDensityLogMGF p α =
      Real.log (∑ c : Fin L → Bool, p c * Real.exp (∑ i : Fin L, α i * occInd (c i))) := rfl

private lemma sum_prob_mul_exp_pos {L : ℕ} {p : (Fin L → Bool) → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hsum : ∑ c : Fin L → Bool, p c = 1) (w : (Fin L → Bool) → ℝ) :
    0 < ∑ c : Fin L → Bool, p c * Real.exp (w c) := by
  have hnn : ∀ c : Fin L → Bool, 0 ≤ p c * Real.exp (w c) := fun c ↦
    mul_nonneg (hp c) (Real.exp_pos _).le
  by_contra hle
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦ hnn c).mp
    (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun c _ ↦ hnn c))
  have hp0 : ∀ c : Fin L → Bool, p c = 0 := fun c ↦
    (mul_eq_zero.mp (hall c (Finset.mem_univ c))).resolve_right (Real.exp_pos _).ne'
  simp [hp0] at hsum

private lemma sum_single_occInd {L : ℕ} (i : Fin L) (s : ℝ) (c : Fin L → Bool) :
    ∑ k : Fin L, s * Pi.single (M := fun _ : Fin L ↦ ℝ) i (1 : ℝ) k * occInd (c k) =
      s * occInd (c i) := by simp [Pi.single_apply, mul_ite]

/-- At zero tilt `α = 0`, the microscopic density log-MGF of a normalized state vanishes. -/
@[simp] theorem latticeDensityLogMGF_zero {L : ℕ} {p : (Fin L → Bool) → ℝ}
    (hsum : ∑ c : Fin L → Bool, p c = 1) :
    latticeDensityLogMGF p 0 = 0 := by simp [latticeDensityLogMGF_def, hsum]

/-- First cumulant identity: the coordinate derivative of `latticeDensityLogMGF p` along site `i`
at `α = 0` equals the mean occupation `∑ c, occInd (c i) * p c`. -/
theorem deriv_latticeDensityLogMGF_zero {L : ℕ} {p : (Fin L → Bool) → ℝ}
    (hsum : ∑ c : Fin L → Bool, p c = 1) (i : Fin L) :
    deriv (fun s : ℝ ↦ latticeDensityLogMGF p (s • Pi.single i (1 : ℝ))) 0 =
      ∑ c : Fin L → Bool, occInd (c i) * p c := by
  have heq : (fun s : ℝ ↦ latticeDensityLogMGF p (s • Pi.single i (1 : ℝ))) =
      fun s ↦ Real.log (∑ c : Fin L → Bool, p c * Real.exp (s * occInd (c i))) := by
    ext s; simp [latticeDensityLogMGF_def, sum_single_occInd]
  rw [heq]
  have hd_sum : HasDerivAt (fun s : ℝ ↦ ∑ c : Fin L → Bool, p c * Real.exp (s * occInd (c i)))
      (∑ c : Fin L → Bool, p c * (occInd (c i) * Real.exp 0)) 0 :=
    HasDerivAt.fun_sum fun c _ ↦
      (((hasDerivAt_id (0 : ℝ)).mul_const (occInd (c i))).exp.const_mul (p c)).congr_deriv
        (by simp [mul_comm])
  rw [(hd_sum.log (by simp [hsum])).deriv]
  simp only [Real.exp_zero, mul_one, zero_mul, hsum, div_one]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Second cumulant identity: the mixed coordinate derivative of `latticeDensityLogMGF p` along
sites `i, j` at `α = 0` equals the connected two-point correlation `⟨n_i n_j⟩ - ⟨n_i⟩ ⟨n_j⟩`. -/
theorem deriv_mixed_latticeDensityLogMGF_zero {L : ℕ} {p : (Fin L → Bool) → ℝ} (hp : ∀ c, 0 ≤ p c)
    (hsum : ∑ c : Fin L → Bool, p c = 1) (i j : Fin L) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      latticeDensityLogMGF p (s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))) 0) 0 =
      (∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * p c) -
        (∑ c : Fin L → Bool, occInd (c i) * p c) *
          (∑ c : Fin L → Bool, occInd (c j) * p c) := by
  have hlin : ∀ (s t : ℝ) (c : Fin L → Bool),
      ∑ k : Fin L, (s * Pi.single (M := fun _ : Fin L ↦ ℝ) i (1 : ℝ) k +
        t * Pi.single (M := fun _ : Fin L ↦ ℝ) j (1 : ℝ) k) * occInd (c k) =
        s * occInd (c i) + t * occInd (c j) := fun s t c ↦ by
    simp_rw [add_mul, Finset.sum_add_distrib, sum_single_occInd]
  have hinner : ∀ s : ℝ, deriv (fun t : ℝ ↦
      latticeDensityLogMGF p (s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))) 0 =
      (∑ c : Fin L → Bool, p c * occInd (c j) * Real.exp (s * occInd (c i))) /
        (∑ c : Fin L → Bool, p c * Real.exp (s * occInd (c i))) := fun s ↦ by
    have heq : (fun t : ℝ ↦
        latticeDensityLogMGF p (s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ))) =
        fun t ↦ Real.log (∑ c : Fin L → Bool,
          p c * Real.exp (s * occInd (c i) + t * occInd (c j))) := by
      ext t; simp [latticeDensityLogMGF_def, hlin]
    rw [heq]
    have hd_t : HasDerivAt (fun t : ℝ ↦ ∑ c : Fin L → Bool,
        p c * Real.exp (s * occInd (c i) + t * occInd (c j)))
        (∑ c : Fin L → Bool, p c * occInd (c j) * Real.exp (s * occInd (c i))) 0 :=
      HasDerivAt.fun_sum fun c _ ↦ (((((hasDerivAt_id (0 : ℝ)).mul_const
        (occInd (c j))).const_add (s * occInd (c i))).exp).const_mul (p c)).congr_deriv
        (by simp; ring)
    have hpos := sum_prob_mul_exp_pos hp hsum (fun c ↦ s * occInd (c i) + (0 : ℝ) * occInd (c j))
    simpa using (hd_t.log (by simpa using hpos.ne')).deriv
  simp_rw [hinner]
  have hd_num : HasDerivAt (fun s : ℝ ↦
      ∑ c : Fin L → Bool, p c * occInd (c j) * Real.exp (s * occInd (c i)))
      (∑ c : Fin L → Bool, occInd (c i) * occInd (c j) * p c) 0 :=
    HasDerivAt.fun_sum fun c _ ↦ (((hasDerivAt_id (0 : ℝ)).mul_const
      (occInd (c i))).exp.const_mul (p c * occInd (c j))).congr_deriv (by simp; ring)
  have hd_den : HasDerivAt (fun s : ℝ ↦
      ∑ c : Fin L → Bool, p c * Real.exp (s * occInd (c i)))
      (∑ c : Fin L → Bool, occInd (c i) * p c) 0 :=
    HasDerivAt.fun_sum fun c _ ↦ (((hasDerivAt_id (0 : ℝ)).mul_const
      (occInd (c i))).exp.const_mul (p c)).congr_deriv (by simp; ring)
  have hden0 : (∑ c : Fin L → Bool, p c * Real.exp ((0 : ℝ) * occInd (c i))) = 1 := by simp [hsum]
  have hd_quot := hd_num.div hd_den (by rw [hden0]; exact one_ne_zero)
  change deriv ((fun s ↦ ∑ c : Fin L → Bool, p c * occInd (c j) * Real.exp (s * occInd (c i))) /
    (fun s ↦ ∑ c : Fin L → Bool, p c * Real.exp (s * occInd (c i)))) 0 = _
  rw [hd_quot.deriv, hden0]
  simp only [zero_mul, Real.exp_zero, mul_one, one_pow, div_one]
  rw [Finset.sum_congr rfl fun c (_ : c ∈ Finset.univ) ↦ mul_comm (p c) (occInd (c j))]; ring

/-- Second-order macroscopic density cumulant generating functional
`∫ x in 0..1, (A(x) ρStar(x) + A(x) ^ 2 / (2 f2(x)) + ∫ y in 0..1, A(x) A(y) C(x, y) / 2)`. -/
def quadDensityCGF (ρStar f2 : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (A : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (A x * ρStar x + A x ^ 2 / (2 * f2 x) +
    ∫ y in (0 : ℝ)..1, A x * A y * C x y / 2)

theorem quadDensityCGF_def (ρStar f2 : ℝ → ℝ) (C : ℝ → ℝ → ℝ) (A : ℝ → ℝ) :
    quadDensityCGF ρStar f2 C A = ∫ x in (0 : ℝ)..1, (A x * ρStar x + A x ^ 2 / (2 * f2 x) +
      ∫ y in (0 : ℝ)..1, A x * A y * C x y / 2) := rfl

private lemma continuousOn_inner_integral {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..1, K x y) (Icc 0 1) :=
  intervalIntegral.continuousOn_integral_of_continuousOn
    ((hK.comp continuous_swap.continuousOn
      fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ ⟨hp.2, hp.1⟩).congr
      fun ⟨_, _⟩ _ ↦ rfl)
    continuousOn_const continuousOn_const (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)

private lemma integrableOn_unit_square {K : ℝ → ℝ → ℝ}
    (hK : ContinuousOn (Function.uncurry K) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    IntegrableOn (Function.uncurry K) (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) := by
  refine (hK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
  rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

/-- Non-locality of `quadDensityCGF` out of equilibrium: for a symmetric continuous correlation
kernel `C` and disjointly supported continuous perturbations `η₁, η₂` on `[0, 1]`, the mixed second
variation equals `∫ x in 0..1, ∫ y in 0..1, η₁ x * η₂ y * C x y`. -/
theorem deriv_mixed_quadDensityCGF_disjoint {ρStar f2 : ℝ → ℝ} {C : ℝ → ℝ → ℝ} {η₁ η₂ : ℝ → ℝ}
    (hρ : ContinuousOn ρStar (Icc 0 1)) (hf2 : ContinuousOn f2 (Icc 0 1))
    (hf2_ne : ∀ x ∈ Icc (0 : ℝ) 1, f2 x ≠ 0)
    (hC : ContinuousOn (Function.uncurry C) (Icc 0 1 ×ˢ Icc 0 1))
    (hC_symm : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, C x y = C y x)
    (hη₁ : ContinuousOn η₁ (Icc 0 1)) (hη₂ : ContinuousOn η₂ (Icc 0 1))
    (hdisj : ∀ x ∈ Icc (0 : ℝ) 1, η₁ x * η₂ x = 0) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ quadDensityCGF ρStar f2 C (s • η₁ + t • η₂)) 0) 0 =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, η₁ x * η₂ y * C x y := by
  have h2f2 : ∀ x ∈ Icc (0 : ℝ) 1, 2 * f2 x ≠ 0 := fun x hx ↦ mul_ne_zero two_ne_zero (hf2_ne x hx)
  let K (u v : ℝ → ℝ) : ℝ → ℝ → ℝ := fun x y ↦ u x * v y * C x y
  have hK_c (u v : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1)) :
      ContinuousOn (Function.uncurry (K u v)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (((hu.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hp.1).mul
      (hv.comp continuousOn_snd fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hp.2)).mul
      hC).congr fun ⟨_, _⟩ _ ↦ rfl
  let c₁ : ℝ := ∫ x in (0 : ℝ)..1, η₁ x * ρStar x
  let c₂ : ℝ := ∫ x in (0 : ℝ)..1, η₂ x * ρStar x
  let q₁ : ℝ := ∫ x in (0 : ℝ)..1,
    (η₁ x ^ 2 / (2 * f2 x) + (1 / 2) * ∫ y in (0 : ℝ)..1, K η₁ η₁ x y)
  let q₂ : ℝ := ∫ x in (0 : ℝ)..1,
    (η₂ x ^ 2 / (2 * f2 x) + (1 / 2) * ∫ y in (0 : ℝ)..1, K η₂ η₂ x y)
  let c₁₂ : ℝ := (1 / 2) * ((∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, K η₁ η₂ x y) +
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, K η₂ η₁ x y)
  have hpoly : ∀ s t : ℝ, quadDensityCGF ρStar f2 C (s • η₁ + t • η₂) =
      s * c₁ + t * c₂ + s ^ 2 * q₁ + t ^ 2 * q₂ + (s * t) * c₁₂ := fun s t ↦ by
    have hinner_eq : ∀ x ∈ Icc (0 : ℝ) 1,
        (∫ y in (0 : ℝ)..1, (s * η₁ x + t * η₂ x) * (s * η₁ y + t * η₂ y) * C x y / 2) =
          s ^ 2 * ((1 / 2) * ∫ y in (0 : ℝ)..1, K η₁ η₁ x y) +
            t ^ 2 * ((1 / 2) * ∫ y in (0 : ℝ)..1, K η₂ η₂ x y) +
            (s * t) * ((1 / 2) * ((∫ y in (0 : ℝ)..1, K η₁ η₂ x y) +
              ∫ y in (0 : ℝ)..1, K η₂ η₁ x y)) := fun x hx ↦ by
      have ik (u v : ℝ → ℝ) (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1)) :=
        int_unit (fun y ↦ K u v x y) ((hK_c u v hu hv).comp
          (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩)
      have i11 := ik η₁ η₁ hη₁ hη₁; have i22 := ik η₂ η₂ hη₂ hη₂
      have i12 := ik η₁ η₂ hη₁ hη₂; have i21 := ik η₂ η₁ hη₂ hη₁
      have hcongr : (∫ y in (0 : ℝ)..1,
          (s * η₁ x + t * η₂ x) * (s * η₁ y + t * η₂ y) * C x y / 2) =
          ∫ y in (0 : ℝ)..1, ((s ^ 2 / 2) * K η₁ η₁ x y + (t ^ 2 / 2) * K η₂ η₂ x y +
            (s * t / 2) * K η₁ η₂ x y + (s * t / 2) * K η₂ η₁ x y) :=
        intervalIntegral.integral_congr fun y _ ↦ by dsimp [K]; ring
      rw [hcongr, intervalIntegral.integral_add (((i11.const_mul _).add (i22.const_mul _)).add
          (i12.const_mul _)) (i21.const_mul _),
        intervalIntegral.integral_add ((i11.const_mul _).add (i22.const_mul _)) (i12.const_mul _),
        intervalIntegral.integral_add (i11.const_mul _) (i22.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
    have i_l1 := int_unit (fun x ↦ η₁ x * ρStar x) (hη₁.mul hρ)
    have i_l2 := int_unit (fun x ↦ η₂ x * ρStar x) (hη₂.mul hρ)
    have i_q1 := int_unit
      (fun x ↦ η₁ x ^ 2 / (2 * f2 x) + (1 / 2) * ∫ y in (0 : ℝ)..1, K η₁ η₁ x y)
      ((((hη₁.pow 2).div ((continuousOn_const (c := (2 : ℝ))).mul hf2) h2f2).add
        ((continuousOn_const (c := (1 / 2 : ℝ))).mul
          (continuousOn_inner_integral (hK_c η₁ η₁ hη₁ hη₁)))).congr fun _ _ ↦ rfl)
    have i_q2 := int_unit
      (fun x ↦ η₂ x ^ 2 / (2 * f2 x) + (1 / 2) * ∫ y in (0 : ℝ)..1, K η₂ η₂ x y)
      ((((hη₂.pow 2).div ((continuousOn_const (c := (2 : ℝ))).mul hf2) h2f2).add
        ((continuousOn_const (c := (1 / 2 : ℝ))).mul
          (continuousOn_inner_integral (hK_c η₂ η₂ hη₂ hη₂)))).congr fun _ _ ↦ rfl)
    have i_12 := int_unit _ (continuousOn_inner_integral (hK_c η₁ η₂ hη₁ hη₂))
    have i_21 := int_unit _ (continuousOn_inner_integral (hK_c η₂ η₁ hη₂ hη₁))
    have houter : quadDensityCGF ρStar f2 C (s • η₁ + t • η₂) =
        ∫ x in (0 : ℝ)..1, (s * (η₁ x * ρStar x) + t * (η₂ x * ρStar x) +
          s ^ 2 * (η₁ x ^ 2 / (2 * f2 x) + (1 / 2) * ∫ y in (0 : ℝ)..1, K η₁ η₁ x y) +
          t ^ 2 * (η₂ x ^ 2 / (2 * f2 x) + (1 / 2) * ∫ y in (0 : ℝ)..1, K η₂ η₂ x y) +
          (s * t / 2) * ((∫ y in (0 : ℝ)..1, K η₁ η₂ x y) + ∫ y in (0 : ℝ)..1, K η₂ η₁ x y)) := by
      rw [quadDensityCGF_def]; refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; intro x hx
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsq : (s * η₁ x + t * η₂ x) ^ 2 = s ^ 2 * η₁ x ^ 2 + t ^ 2 * η₂ x ^ 2 := by
        linear_combination 2 * s * t * hdisj x hx
      rw [hsq, hinner_eq x hx]; ring
    rw [houter, intervalIntegral.integral_add ((((i_l1.const_mul _).add (i_l2.const_mul _)).add
        (i_q1.const_mul _)).add (i_q2.const_mul _)) ((i_12.add i_21).const_mul _),
      intervalIntegral.integral_add (((i_l1.const_mul _).add (i_l2.const_mul _)).add
        (i_q1.const_mul _)) (i_q2.const_mul _),
      intervalIntegral.integral_add ((i_l1.const_mul _).add (i_l2.const_mul _)) (i_q1.const_mul _),
      intervalIntegral.integral_add (i_l1.const_mul _) (i_l2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_add i_12 i_21]
    dsimp [c₁, c₂, q₁, q₂, c₁₂]; ring
  simp_rw [hpoly]
  have hd_t : ∀ s : ℝ, deriv (fun t : ℝ ↦
      s * c₁ + t * c₂ + s ^ 2 * q₁ + t ^ 2 * q₂ + (s * t) * c₁₂) 0 = c₂ + s * c₁₂ := fun s ↦
    ((((((hasDerivAt_const (0 : ℝ) (s * c₁)).add ((hasDerivAt_id (0 : ℝ)).mul_const c₂)).add
      (hasDerivAt_const (0 : ℝ) (s ^ 2 * q₁))).add ((hasDerivAt_pow 2 (0 : ℝ)).mul_const q₂)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul s).mul_const c₁₂)).congr_deriv (by ring)).deriv
  simp_rw [hd_t]
  have hd_s : deriv (fun s : ℝ ↦ c₂ + s * c₁₂) 0 = c₁₂ :=
    (((hasDerivAt_id (0 : ℝ)).mul_const c₁₂).const_add c₂ |>.congr_deriv (by ring)).deriv
  rw [hd_s]
  have hswap : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, K η₂ η₁ x y) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, K η₁ η₂ x y := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (integrableOn_unit_square (hK_c η₂ η₁ hη₂ hη₁))]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; dsimp only; refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro y hy; dsimp [K]; rw [hC_symm y hy x hx]; ring
  dsimp [c₁₂, K] at hswap ⊢; linarith

/-- Long-range equal-time SSEP pair correlation kernel
`-(ρ₁ - ρ₂) ^ 2 * min x y * (1 - max x y)` on `[0, 1] × [0, 1]`. -/
def ssepCorrKernel (ρ₁ ρ₂ x y : ℝ) : ℝ :=
  -(ρ₁ - ρ₂) ^ 2 * min x y * (1 - max x y)

theorem ssepCorrKernel_def (ρ₁ ρ₂ x y : ℝ) :
    ssepCorrKernel ρ₁ ρ₂ x y = -(ρ₁ - ρ₂) ^ 2 * min x y * (1 - max x y) := rfl

private lemma continuous_ssepCorrKernel (ρ₁ ρ₂ : ℝ) :
    Continuous (Function.uncurry (ssepCorrKernel ρ₁ ρ₂)) :=
  ((continuous_const.mul (continuous_fst.min continuous_snd)).mul
    (continuous_const.sub (continuous_fst.max continuous_snd)))

/-- Piecewise representation of `ssepCorrKernel` matching the ordered Green-function kernel. -/
theorem ssepCorrKernel_eq_ite (ρ₁ ρ₂ x y : ℝ) :
    ssepCorrKernel ρ₁ ρ₂ x y =
      -(ρ₁ - ρ₂) ^ 2 * (if x ≤ y then x * (1 - y) else y * (1 - x)) := by
  rw [ssepCorrKernel_def]; split_ifs with hxy
  · rw [min_eq_left hxy, max_eq_right hxy, mul_assoc]
  · have hyx := le_of_not_ge hxy; rw [min_eq_right hyx, max_eq_left hyx, mul_assoc]

/-- Strict non-locality witness for SSEP out of equilibrium (`ρ₁ ≠ ρ₂`): on the disjointly
supported continuous perturbations `max 0 (1 / 2 - x)` and `max 0 (y - 1 / 2)`, the mixed
variation against `ssepCorrKernel ρ₁ ρ₂` equals `-(ρ₁ - ρ₂) ^ 2 / 2304 < 0`. -/
theorem integral_ssepCorrKernel_disjoint_witness {ρ₁ ρ₂ : ℝ} (hne : ρ₁ ≠ ρ₂) :
    (∀ x : ℝ, max 0 (1 / 2 - x) * max 0 (x - 1 / 2) = 0) ∧
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        max 0 (1 / 2 - x) * max 0 (y - 1 / 2) * ssepCorrKernel ρ₁ ρ₂ x y) =
        -(ρ₁ - ρ₂) ^ 2 / 2304 ∧
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        max 0 (1 / 2 - x) * max 0 (y - 1 / 2) * ssepCorrKernel ρ₁ ρ₂ x y) < 0 := by
  have hdisj : ∀ x : ℝ, max 0 (1 / 2 - x) * max 0 (x - 1 / 2) = 0 := fun x ↦ by
    rcases le_total x (1 / 2) with hx | hx
    · rw [max_eq_left (by linarith : x - 1 / 2 ≤ 0), mul_zero]
    · rw [max_eq_left (by linarith : 1 / 2 - x ≤ 0), zero_mul]
  let η₁ : ℝ → ℝ := fun x ↦ max 0 (1 / 2 - x)
  let η₂ : ℝ → ℝ := fun y ↦ max 0 (y - 1 / 2)
  have hη₁_c : Continuous η₁ := continuous_const.max (continuous_const.sub continuous_id)
  have hη₂_c : Continuous η₂ := continuous_const.max (continuous_id.sub continuous_const)
  have hI₂ : ∀ x ∈ Icc (0 : ℝ) (1 / 2),
      (∫ y in (0 : ℝ)..1, η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) =
        -(ρ₁ - ρ₂) ^ 2 * ((1 / 2 - x) * x) * (1 / 48) := fun x hx ↦ by
    have hcont : Continuous (fun y ↦ η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) :=
      (continuous_const.mul hη₂_c).mul
        ((continuous_ssepCorrKernel ρ₁ ρ₂).comp (continuous_const.prodMk continuous_id))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
    have hz : ∫ y in (0 : ℝ)..(1 / 2), η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y = 0 :=
      intervalIntegral.integral_zero_ae (Eventually.of_forall fun y hy ↦ by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hy
        have h0 : η₂ y = 0 := max_eq_left (by linarith [hy.2] : y - 1 / 2 ≤ 0)
        rw [h0, mul_zero, zero_mul])
    have hr : (∫ y in (1 / 2 : ℝ)..1, η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) =
        (-(ρ₁ - ρ₂) ^ 2 * ((1 / 2 - x) * x)) * ∫ y in (1 / 2 : ℝ)..1, (y - 1 / 2) * (1 - y) := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; intro y hy
      have hxy := hx.2.trans hy.1
      simp only [η₁, η₂, ssepCorrKernel_def, max_eq_right (by linarith [hx.2] : 0 ≤ 1 / 2 - x),
        max_eq_right (by linarith [hy.1] : 0 ≤ y - 1 / 2), min_eq_left hxy, max_eq_right hxy]
      ring
    have hv2 : ∫ y in (1 / 2 : ℝ)..1, (y - 1 / 2) * (1 - y) = 1 / 48 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun y : ℝ ↦ (y - 1 / 2) * (1 - y))
          (fun y _ ↦ (((((hasDerivAt_pow 3 y).neg.div_const 3).add
            ((hasDerivAt_pow 2 y).const_mul (3 / 4))).sub
            ((hasDerivAt_id y).div_const 2)).congr_deriv (by ring)))
        ((by continuity : Continuous fun y : ℝ ↦ (y - 1 / 2) * (1 - y)).intervalIntegrable _ _)]
      norm_num
    rw [hz, zero_add, hr, hv2]
  have houter_c : Continuous
      (Function.uncurry fun x y ↦ η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) :=
    ((hη₁_c.comp continuous_fst).mul (hη₂_c.comp continuous_snd)).mul
      (continuous_ssepCorrKernel ρ₁ ρ₂)
  have hslice_c := continuousOn_inner_integral houter_c.continuousOn
  have heval : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) =
      -(ρ₁ - ρ₂) ^ 2 / 2304 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (1 / 2 : ℝ))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
        (hslice_c.mono (Icc_subset_Icc_right (by norm_num))))
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
        (hslice_c.mono (Icc_subset_Icc_left (by norm_num))))]
    have hz : (∫ x in (1 / 2 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) = 0 :=
      intervalIntegral.integral_zero_ae (Eventually.of_forall fun x hx ↦ by
        rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        have h0 : η₁ x = 0 := max_eq_left (by linarith [hx.1] : 1 / 2 - x ≤ 0)
        simp [h0])
    have hl : (∫ x in (0 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..1,
        η₁ x * η₂ y * ssepCorrKernel ρ₁ ρ₂ x y) =
        (-(ρ₁ - ρ₂) ^ 2 * (1 / 48)) * ∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - x) * x := by
      rw [← intervalIntegral.integral_const_mul]; refine intervalIntegral.integral_congr ?_
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      intro x hx; dsimp only; rw [hI₂ x hx]; ring
    have hv1 : ∫ x in (0 : ℝ)..(1 / 2), (1 / 2 - x) * x = 1 / 48 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ ↦ (1 / 2 - x) * x)
          (fun x _ ↦ (((hasDerivAt_pow 2 x).div_const 4).sub
            ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv (by ring))
        ((by continuity : Continuous fun x : ℝ ↦ (1 / 2 - x) * x).intervalIntegrable _ _)]
      norm_num
    rw [hl, hz, add_zero, hv1]; ring
  exact ⟨hdisj, heval, heval ▸ by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]⟩

private lemma integral_triangle_swap {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, G x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in y..1, G x y := by
  let S : Set (ℝ × ℝ) := {p | p.2 < p.1}
  let K : ℝ → ℝ → ℝ := fun x y ↦ S.indicator (Function.uncurry G) (x, y)
  have hK_int : IntegrableOn (Function.uncurry K) (uIoc (0 : ℝ) 1 ×ˢ uIoc (0 : ℝ) 1) :=
    (integrableOn_unit_square hG).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h1 : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..x, G x y) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, K x y := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; dsimp only
    have hae_l : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) x → G x y = K x y := by
      rw [uIoc_of_le hx.1]
      have hne_ae : ∀ᵐ y ∂volume, y ≠ x := by simp [ae_iff]
      refine hne_ae.mono fun y hy hm ↦ ?_
      have hmem : (x, y) ∈ S := lt_of_le_of_ne hm.2 hy
      dsimp [K]; rw [Set.indicator_of_mem hmem]; rfl
    have hae_r : ∀ᵐ y ∂volume, y ∈ uIoc x 1 → (0 : ℝ) = K x y := by
      rw [uIoc_of_le hx.2]
      refine Eventually.of_forall fun y hm ↦ ?_
      have hnmem : (x, y) ∉ S := not_lt.mpr hm.1.le
      dsimp [K]; rw [Set.indicator_of_notMem hnmem]
    have hae_l' : (fun y ↦ G x y) =ᵐ[volume.restrict (uIoc (0 : ℝ) x)] fun y ↦ K x y :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae_l
    have hae_r' : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (uIoc x 1)] fun y ↦ K x y :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae_r
    have hi_l := (ContinuousOn.intervalIntegrable_of_Icc hx.1
      ((hG.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨hx, hy⟩).mono (Icc_subset_Icc_right hx.2))).congr_ae hae_l'
    have hi_r := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae_r'
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r,
      ← intervalIntegral.integral_congr_ae hae_l,
      intervalIntegral.integral_zero_ae (hae_r.mono fun y hy hm ↦ (hy hm).symm), add_zero]
  have h2 : (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, K x y) =
      ∫ y in (0 : ℝ)..1, ∫ x in y..1, G x y := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro y hy; dsimp only
    have hae_l : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) y → (0 : ℝ) = K x y := by
      rw [uIoc_of_le hy.1]
      refine Eventually.of_forall fun x hm ↦ ?_
      have hnmem : (x, y) ∉ S := not_lt.mpr hm.2
      dsimp [K]; rw [Set.indicator_of_notMem hnmem]
    have hae_r : ∀ᵐ x ∂volume, x ∈ uIoc y 1 → G x y = K x y := by
      rw [uIoc_of_le hy.2]
      refine Eventually.of_forall fun x hm ↦ ?_
      have hmem : (x, y) ∈ S := hm.1
      dsimp [K]; rw [Set.indicator_of_mem hmem]; rfl
    have hae_l' : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (uIoc (0 : ℝ) y)] fun x ↦ K x y :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae_l
    have hae_r' : (fun x ↦ G x y) =ᵐ[volume.restrict (uIoc y 1)] fun x ↦ K x y :=
      (ae_restrict_iff' measurableSet_uIoc).mpr hae_r
    have hi_l := (intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae_l'
    have hi_r := (ContinuousOn.intervalIntegrable_of_Icc hy.2
      ((hG.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hy⟩).mono (Icc_subset_Icc_left hy.1))).congr_ae hae_r'
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r,
      intervalIntegral.integral_zero_ae (hae_l.mono fun x hx hm ↦ (hx hm).symm), zero_add,
      intervalIntegral.integral_congr_ae (hae_r.mono fun x hx hm ↦ (hx hm).symm)]
  rw [h1, MeasureTheory.intervalIntegral_intervalIntegral_swap hK_int, h2]

/-- Explicit second-order SSEP density CGF expansion: for the affine steady profile
`ρStar(x) = (1 - x) ρ₁ + x ρ₂` (`ρ₁, ρ₂ ∈ (0, 1)`), `f2(x) = (ρStar(x)(1 - ρStar(x)))⁻¹`, and
`ssepCorrKernel ρ₁ ρ₂`, the double integral folds onto the upper triangle `0 ≤ x ≤ y ≤ 1`. -/
theorem quadDensityCGF_ssep_eq {ρ₁ ρ₂ : ℝ} (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (hρ₂ : ρ₂ ∈ Ioo (0 : ℝ) 1)
    {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 1)) :
    let ρStar : ℝ → ℝ := fun x ↦ (1 - x) * ρ₁ + x * ρ₂
    quadDensityCGF ρStar (fun x ↦ (ρStar x * (1 - ρStar x))⁻¹) (ssepCorrKernel ρ₁ ρ₂) A =
      (∫ x in (0 : ℝ)..1, (A x * ρStar x + A x ^ 2 * (ρStar x * (1 - ρStar x)) / 2)) -
        (ρ₁ - ρ₂) ^ 2 * ∫ x in (0 : ℝ)..1, ∫ y in x..1, A x * A y * x * (1 - y) := by
  intro ρStar
  have hρStar_mem : ∀ x ∈ Icc (0 : ℝ) 1, ρStar x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦ by
    dsimp [ρStar]
    rcases eq_or_lt_of_le hx.1 with rfl | hx0; · simpa using hρ₁
    rcases eq_or_lt_of_le hx.2 with rfl | hx1; · simpa using hρ₂
    constructor <;> nlinarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2]
  have hρStar_c : ContinuousOn ρStar (Icc 0 1) :=
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)).continuousOn
  let G : ℝ → ℝ → ℝ := fun x y ↦ A x * A y * y * (1 - x)
  let U : ℝ → ℝ → ℝ := fun x y ↦ A x * A y * x * (1 - y)
  have hA2 : ContinuousOn (fun p : ℝ × ℝ ↦ A p.1 * A p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (hA.comp continuousOn_fst fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hp.1).mul
      (hA.comp continuousOn_snd fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ hp.2)
  have hG_c : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hA2.mul continuousOn_snd).mul (continuousOn_const.sub continuousOn_fst)).congr
      fun ⟨_, _⟩ _ ↦ rfl
  have hU_c : ContinuousOn (Function.uncurry U) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hA2.mul continuousOn_fst).mul (continuousOn_const.sub continuousOn_snd)).congr
      fun ⟨_, _⟩ _ ↦ rfl
  have hK_c : ContinuousOn (Function.uncurry fun x y ↦ A x * A y * ssepCorrKernel ρ₁ ρ₂ x y / 2)
      (Icc 0 1 ×ˢ Icc 0 1) :=
    ((hA2.mul (continuous_ssepCorrKernel ρ₁ ρ₂).continuousOn).div_const 2).congr
      fun ⟨_, _⟩ _ ↦ rfl
  have i_loc := int_unit (fun x ↦ A x * ρStar x + A x ^ 2 * (ρStar x * (1 - ρStar x)) / 2)
    ((hA.mul hρStar_c).add (((hA.pow 2).mul
      (hρStar_c.mul (continuousOn_const.sub hρStar_c))).div_const 2))
  have i_cor := int_unit _ (continuousOn_inner_integral hK_c)
  have hsplit_main : quadDensityCGF ρStar (fun x ↦ (ρStar x * (1 - ρStar x))⁻¹)
      (ssepCorrKernel ρ₁ ρ₂) A =
      (∫ x in (0 : ℝ)..1, (A x * ρStar x + A x ^ 2 * (ρStar x * (1 - ρStar x)) / 2)) +
        ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, A x * A y * ssepCorrKernel ρ₁ ρ₂ x y / 2 := by
    rw [quadDensityCGF_def, ← intervalIntegral.integral_add i_loc i_cor]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    intro x hx; dsimp only
    have hp := hρStar_mem x hx; have h1 := hp.1.ne'; have h2 := (sub_pos.mpr hp.2).ne'
    field_simp [h1, h2]
  have iG : IntervalIntegrable (fun x ↦ ∫ y in (0 : ℝ)..x, G x y) volume 0 1 := int_unit _
    (intervalIntegral.continuousOn_integral_of_continuousOn
      ((hG_c.comp continuous_swap.continuousOn
        fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ ⟨hp.2, hp.1⟩).congr
        fun ⟨_, _⟩ _ ↦ rfl)
      continuousOn_const continuousOn_id (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩) fun _ hx ↦ hx)
  have iU : IntervalIntegrable (fun x ↦ ∫ y in x..1, U x y) volume 0 1 := int_unit _
    (intervalIntegral.continuousOn_integral_of_continuousOn
      ((hU_c.comp continuous_swap.continuousOn
        fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ↦ ⟨hp.2, hp.1⟩).congr
        fun ⟨_, _⟩ _ ↦ rfl)
      continuousOn_id continuousOn_const (fun _ hx ↦ hx) fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
  have hcor_eq : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
      A x * A y * ssepCorrKernel ρ₁ ρ₂ x y / 2) =
      -(ρ₁ - ρ₂) ^ 2 * ∫ x in (0 : ℝ)..1, ∫ y in x..1, A x * A y * x * (1 - y) := by
    have hcongr_out : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        A x * A y * ssepCorrKernel ρ₁ ρ₂ x y / 2) =
        ∫ x in (0 : ℝ)..1, ((-(ρ₁ - ρ₂) ^ 2 / 2) * (∫ y in (0 : ℝ)..x, G x y) +
          (-(ρ₁ - ρ₂) ^ 2 / 2) * ∫ y in x..1, U x y) := by
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      intro x hx; dsimp only
      have sl : ContinuousOn (fun y ↦ A x * A y * ssepCorrKernel ρ₁ ρ₂ x y / 2) (Icc 0 1) :=
        hK_c.comp (continuousOn_const.prodMk continuousOn_id) fun y hy ↦ ⟨hx, hy⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
          (ContinuousOn.intervalIntegrable_of_Icc hx.1 (sl.mono (Icc_subset_Icc_right hx.2)))
          (ContinuousOn.intervalIntegrable_of_Icc hx.2 (sl.mono (Icc_subset_Icc_left hx.1))),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      · refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hx.1]; intro y hy
        dsimp [G]; rw [ssepCorrKernel_def, min_eq_right hy.2, max_eq_left hy.2]; ring
      · refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hx.2]; intro y hy
        dsimp [U]; rw [ssepCorrKernel_def, min_eq_left hy.1, max_eq_right hy.1]; ring
    rw [hcongr_out, intervalIntegral.integral_add (iG.const_mul _) (iU.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_triangle_swap hG_c]
    have hGU : (∫ y in (0 : ℝ)..1, ∫ x in y..1, G x y) = ∫ x in (0 : ℝ)..1, ∫ y in x..1, U x y :=
      intervalIntegral.integral_congr fun x _ ↦
        intervalIntegral.integral_congr fun y _ ↦ by dsimp [G, U]; ring
    rw [hGU]; ring
  rw [hsplit_main, hcor_eq]; ring

/-- Variational trial functional for the exact SSEP steady-state density cumulant generating
functional `∫ x in 0..1, (log (1 - F(x) + F(x) exp(A(x))) - log (F'(x) / (ρ₂ - ρ₁)))`. -/
def ssepDensityCGFTrial (ρ₁ ρ₂ : ℝ) (A F : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (Real.log (1 - F x + F x * Real.exp (A x)) - Real.log (deriv F x / (ρ₂ - ρ₁)))

theorem ssepDensityCGFTrial_def (ρ₁ ρ₂ : ℝ) (A F : ℝ → ℝ) :
    ssepDensityCGFTrial ρ₁ ρ₂ A F = ∫ x in (0 : ℝ)..1,
      (Real.log (1 - F x + F x * Real.exp (A x)) - Real.log (deriv F x / (ρ₂ - ρ₁))) := rfl

/-- At `A = 0` and the affine steady profile `F(x) = (1 - x) ρ₁ + x ρ₂` (`ρ₁ ≠ ρ₂`),
`ssepDensityCGFTrial` vanishes. -/
theorem ssepDensityCGFTrial_zero_affine {ρ₁ ρ₂ : ℝ} (hne : ρ₁ ≠ ρ₂) :
    ssepDensityCGFTrial ρ₁ ρ₂ 0 (fun x ↦ (1 - x) * ρ₁ + x * ρ₂) = 0 := by
  rw [ssepDensityCGFTrial_def]
  have hd : ∀ x : ℝ, deriv (fun y ↦ (1 - y) * ρ₁ + y * ρ₂) x = ρ₂ - ρ₁ := fun x ↦
    (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul_const ρ₁).add
      ((hasDerivAt_id x).mul_const ρ₂)).congr_deriv (by ring)).deriv
  simp [hd, div_self (sub_ne_zero.mpr hne.symm)]

/-- First variation of `ssepDensityCGFTrial` with respect to boundary-vanishing perturbations `η`:
the directional derivative at `ε = 0` equals the Euler–Lagrange pairing, whose vanishing for all
`C^1` test functions `η` with `η(0) = η(1) = 0` is equivalent to the Derrida–Lebowitz–Speer–Spohn
ODE `F'' + F'^2 * (1 - exp A) / (1 - F + F * exp A) = 0` on `(0, 1)`. -/
theorem hasDerivAt_ssepDensityCGFTrial_and_eulerLagrange {ρ₁ ρ₂ : ℝ} {A F : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 1)) (hF : ContDiff ℝ 2 F)
    (hlog1 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < 1 - F x + F x * Real.exp (A x))
    (hlog2 : ∀ x ∈ Icc (0 : ℝ) 1, 0 < deriv F x / (ρ₂ - ρ₁)) :
    (∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
      HasDerivAt (fun ε : ℝ ↦ ssepDensityCGFTrial ρ₁ ρ₂ A (fun x ↦ F x + ε * η x))
        (∫ x in (0 : ℝ)..1, η x * ((Real.exp (A x) - 1) / (1 - F x + F x * Real.exp (A x)) -
          deriv (deriv F) x / (deriv F x) ^ 2)) 0) ∧
    ((∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
        deriv (fun ε : ℝ ↦ ssepDensityCGFTrial ρ₁ ρ₂ A (fun x ↦ F x + ε * η x)) 0 = 0) ↔
      ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv F) x +
        (deriv F x) ^ 2 * (1 - Real.exp (A x)) / (1 - F x + F x * Real.exp (A x)) = 0) := by
  have hF'_cd : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  have hF''_c : Continuous (deriv (deriv F)) := (contDiff_one_iff_deriv.mp hF'_cd).2
  have hF'_ne : ∀ x ∈ Icc (0 : ℝ) 1, deriv F x ≠ 0 := fun x hx h0 ↦ by
    have := hlog2 x hx; simp [h0] at this
  have hexpA : ContinuousOn (fun x ↦ Real.exp (A x)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn hA
  have hvar : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η 0 = 0 → η 1 = 0 →
      HasDerivAt (fun ε : ℝ ↦ ssepDensityCGFTrial ρ₁ ρ₂ A (fun x ↦ F x + ε * η x))
        (∫ x in (0 : ℝ)..1, η x * ((Real.exp (A x) - 1) / (1 - F x + F x * Real.exp (A x)) -
          deriv (deriv F) x / (deriv F x) ^ 2)) 0 := fun η hη hη0 hη1 ↦ by
    let U₁ : ℝ → ℝ → ℝ := fun x ε ↦ 1 - (F x + ε * η x) + (F x + ε * η x) * Real.exp (A x)
    have hFE : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 + p.2 * η p.1)
        (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) :=
      ((hF.continuous.comp continuous_fst).add
        (continuous_snd.mul (hη.continuous.comp continuous_fst))).continuousOn
    have hU₁_c : ContinuousOn (Function.uncurry U₁) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) :=
      ((continuousOn_const.sub hFE).add
        (hFE.mul (hexpA.comp continuousOn_fst
          fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ↦ hp.1))).congr
        fun ⟨_, _⟩ _ ↦ rfl
    obtain ⟨δ, hδ, hδ_le, hU₁_pos⟩ := exists_pos_band_of_continuousOn hU₁_c
      (fun x hx ↦ by simpa [U₁] using hlog1 x hx)
    have hsub : Icc (0 - δ) (0 + δ) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
    have hU₁_cd : ContinuousOn (Function.uncurry U₁) (Icc (0 : ℝ) 1 ×ˢ Icc (0 - δ) (0 + δ)) :=
      hU₁_c.mono (prod_mono Subset.rfl hsub)
    have hd1 := hasDerivAt_unit_integral (fun x ε ↦ Real.log (U₁ x ε))
      (fun x ε ↦ η x * (Real.exp (A x) - 1) / U₁ x ε) (0 : ℝ) hδ
      ((hU₁_cd.log fun (p : ℝ × ℝ) hp ↦ (hU₁_pos p.1 hp.1 p.2 (by simpa using hp.2)).ne').congr
        fun ⟨_, _⟩ _ ↦ rfl)
      ((((hη.continuous.comp continuous_fst).continuousOn.mul
        ((hexpA.comp continuousOn_fst
          fun _ (hp : _ ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 - δ) (0 + δ)) ↦ hp.1).sub
          continuousOn_const)).div
        hU₁_cd fun (p : ℝ × ℝ) hp ↦ (hU₁_pos p.1 hp.1 p.2 (by simpa using hp.2)).ne').congr
        fun ⟨_, _⟩ _ ↦ rfl)
      (fun x hx ε hε ↦ by
        have hl : HasDerivAt (fun s : ℝ ↦ F x + s * η x) (η x) ε := by
          simpa using ((hasDerivAt_id ε).mul_const (η x)).const_add (F x)
        exact (((((hasDerivAt_const ε (1 : ℝ)).sub hl).add
          (hl.mul_const (Real.exp (A x)))).log
          (hU₁_pos x hx ε (by simpa using hε)).ne').congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp [U₁]; ring))
    have hd2 := hasDerivAt_integral_log_deriv hF hlog2 hη hη0 hη1
    have hsplit : (fun ε : ℝ ↦ ssepDensityCGFTrial ρ₁ ρ₂ A (fun x ↦ F x + ε * η x)) =ᶠ[𝓝 0]
        fun ε : ℝ ↦ (∫ x in (0 : ℝ)..1, Real.log (U₁ x ε)) -
          ∫ x in (0 : ℝ)..1, Real.log (deriv (fun y ↦ F y + ε * η y) x / (ρ₂ - ρ₁)) := by
      have hF_d := hF.differentiable (by norm_num); have hη_d := hη.differentiable one_ne_zero
      have hη'_c := (contDiff_one_iff_deriv.mp hη).2
      let U₂ : ℝ → ℝ → ℝ := fun x ε ↦ (deriv F x + ε * deriv η x) / (ρ₂ - ρ₁)
      have hU₂_c : ContinuousOn (Function.uncurry U₂) (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) :=
        ((((hF'_cd.continuous.comp continuous_fst).add
          (continuous_snd.mul (hη'_c.comp continuous_fst))).div_const (ρ₂ - ρ₁)).continuousOn).congr
          fun ⟨_, _⟩ _ ↦ rfl
      obtain ⟨δ₂, hδ₂, _, hU₂_pos⟩ := exists_pos_band_of_continuousOn hU₂_c
        (fun x hx ↦ by simpa [U₂] using hlog2 x hx)
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (lt_min hδ hδ₂)) (lt_min hδ hδ₂)] with ε hε
      have hi1 := int_unit (fun x ↦ Real.log (U₁ x ε))
        ((hU₁_c.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, by
          constructor <;> linarith [hε.1, hε.2, min_le_left δ δ₂]⟩).log fun x hx ↦
          (hU₁_pos x hx ε ⟨by linarith [hε.1, min_le_left δ δ₂],
            by linarith [hε.2, min_le_left δ δ₂]⟩).ne')
      have hi2 : IntervalIntegrable
          (fun x ↦ Real.log (deriv (fun y ↦ F y + ε * η y) x / (ρ₂ - ρ₁))) volume 0 1 := by
        have hadd : ∀ x, deriv (fun y ↦ F y + ε * η y) x = deriv F x + ε * deriv η x := fun x ↦
          (((hF_d x).hasDerivAt.add ((hη_d x).hasDerivAt.const_mul ε)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).deriv
        simp_rw [hadd]
        exact int_unit _ ((((hF'_cd.continuous.add (continuous_const.mul hη'_c)).div_const
          (ρ₂ - ρ₁)).continuousOn).log fun x hx ↦ (hU₂_pos x hx ε
          ⟨by linarith [hε.1, min_le_right δ δ₂], by linarith [hε.2, min_le_right δ δ₂]⟩).ne')
      rw [ssepDensityCGFTrial_def]; exact intervalIntegral.integral_sub hi1 hi2
    refine ((hd1.sub hd2).congr_of_eventuallyEq hsplit).congr_deriv ?_
    have hU₁0_c : ContinuousOn (fun x ↦ U₁ x 0) (Icc 0 1) :=
      (((continuousOn_const (c := (1 : ℝ))).sub hF.continuous.continuousOn).add
        (hF.continuous.continuousOn.mul hexpA)).congr fun x _ ↦ by simp [U₁]
    have i1 := int_unit (fun x ↦ η x * (Real.exp (A x) - 1) / U₁ x 0)
      ((hη.continuous.continuousOn.mul (hexpA.sub continuousOn_const)).div
        hU₁0_c fun x hx ↦ (by simpa [U₁] using (hlog1 x hx).ne'))
    have i3 := int_unit (fun x ↦ η x * (deriv (deriv F) x / (deriv F x) ^ 2))
      (hη.continuous.continuousOn.mul (hF''_c.continuousOn.div
        (hF'_cd.continuous.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx)))
    rw [← intervalIntegral.integral_sub i1 i3]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [U₁]; ring
  refine ⟨hvar, ?_⟩
  let R : ℝ → ℝ := fun x ↦ (Real.exp (A x) - 1) / (1 - F x + F x * Real.exp (A x)) -
    deriv (deriv F) x / (deriv F x) ^ 2
  have hR_c : ContinuousOn R (Icc 0 1) :=
    (((hexpA.sub continuousOn_const).div
      ((continuousOn_const.sub hF.continuous.continuousOn).add
        (hF.continuous.continuousOn.mul hexpA)) fun x hx ↦ (hlog1 x hx).ne').sub
      (hF''_c.continuousOn.div (hF'_cd.continuous.continuousOn.pow 2)
        fun x hx ↦ pow_ne_zero 2 (hF'_ne x hx)))
  refine ⟨fun hstat x hx ↦ ?_, fun hode η hη h0 h1 ↦ ?_⟩
  · have hR0 : R x = 0 := eq_zero_on_Ioo_of_contDiff_test hR_c
      (fun η hη h0 h1 ↦ by rw [← (hvar η hη h0 h1).deriv]; exact hstat η hη h0 h1) hx
    have h1 := (hlog1 x (Ioo_subset_Icc_self hx)).ne'
    have h2 := hF'_ne x (Ioo_subset_Icc_self hx)
    have hmul : -(deriv F x) ^ 2 * R x =
        deriv (deriv F) x + (deriv F x) ^ 2 * (1 - Real.exp (A x)) /
          (1 - F x + F x * Real.exp (A x)) := by dsimp [R]; field_simp [h1, h2]; ring
    rw [← hmul, hR0, mul_zero]
  · rw [(hvar η hη h0 h1).deriv]
    refine intervalIntegral.integral_zero_ae ?_
    rw [uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hx_ne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) ∧ x ≠ 1 :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    refine hx_ne.mono fun x hx hmem ↦ ?_
    have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hmem.1.le hx.1.symm,
      lt_of_le_of_ne hmem.2 hx.2⟩
    have h1x := (hlog1 x (Ioo_subset_Icc_self hx_oo)).ne'
    have h2x := hF'_ne x (Ioo_subset_Icc_self hx_oo)
    have hRx : R x = -(deriv (deriv F) x + (deriv F x) ^ 2 * (1 - Real.exp (A x)) /
        (1 - F x + F x * Real.exp (A x))) / (deriv F x) ^ 2 := by
      dsimp [R]; field_simp [h1x, h2x]; ring
    change η x * R x = 0; rw [hRx, hode x hx_oo]; ring

end

end Papers.arxiv_2505_15618
