module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vilmos Totik, "The mean value property
   (corrected version)", arXiv:2502.17471 (v1), https://arxiv.org/abs/2502.17471. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2502.17471/README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Continuous Mean Value Property, Harmonic Functions, and Minimal Surfaces

This module formalizes Sections 7, 8, 9 (uniform approximation), and 11 of Vilmos Totik's
"The mean value property (corrected version)" (`arXiv:2502.17471v1`), using standard Lean axioms:

- **Section 7 (Continuous mean value property & harmonic functions)**: `HasCircleMeanValueOn`
  and `HasUnitCircleMeanValue`, bridges from `InnerProductSpace.HarmonicOnNhd` and real/imaginary
  parts of `AnalyticOnNhd` functions, linearity and Euclidean-symmetry invariance, the continuous
  maximum and minimum principles (Theorem 3), the unit-circle minimum principle, the area-mean
  value property, Paul Halmos's symmetric-difference proof of Liouville's theorem, and the
  Fundamental Theorem of Algebra.
- **Section 8 (The Dirichlet problem and soap films)**: uniqueness for the continuous Dirichlet
  problem on bounded open sets, the punctured-disk boundary non-extendability counterexample,
  and the harmonicity criterion for isothermal minimal surface parametrizations in `ℝ³`.
- **Section 9 (Uniform boundary approximation)**: uniform convergence on the closure from
  uniform convergence on the boundary for harmonic functions.
- **Section 11 (The Krein–Milman theorem)**: characterization of extreme points via convex hulls
  and invariance of shift-averaging compact convex function families.
-/

public section

namespace Papers.arxiv_2502_17471

open Complex Metric Set Filter MeasureTheory Topology
open scoped Laplacian

/-! ### Section 7: Continuous Circle Mean Value Property -/

/-- A function `f : ℂ → ℝ` has the continuous circle mean value property on `G : Set ℂ` if it is
continuous on `G` and equals its circle average on every circle whose closed disk lies in `G`. -/
def HasCircleMeanValueOn (f : ℂ → ℝ) (G : Set ℂ) : Prop :=
  ContinuousOn f G ∧
    ∀ P ∈ G, ∀ r : ℝ, 0 < r → Metric.closedBall P r ⊆ G → Real.circleAverage f P r = f P

/-- A function `f : ℂ → ℝ` has the unit-circle mean value property if it is continuous on `ℂ`
and equals its average over every unit circle. -/
def HasUnitCircleMeanValue (f : ℂ → ℝ) : Prop :=
  Continuous f ∧ ∀ z : ℂ, Real.circleAverage f z 1 = f z

/-- Definitional unfolding of `HasCircleMeanValueOn`. -/
theorem hasCircleMeanValueOn_def {f : ℂ → ℝ} {G : Set ℂ} :
    HasCircleMeanValueOn f G ↔ ContinuousOn f G ∧
      ∀ P ∈ G, ∀ r : ℝ, 0 < r → Metric.closedBall P r ⊆ G → Real.circleAverage f P r = f P :=
  Iff.rfl

@[simp]
theorem hasCircleMeanValueOn_iff {f : ℂ → ℝ} {G : Set ℂ} :
    HasCircleMeanValueOn f G ↔ ContinuousOn f G ∧
      ∀ P ∈ G, ∀ r : ℝ, 0 < r → Metric.closedBall P r ⊆ G → Real.circleAverage f P r = f P :=
  Iff.rfl

/-- Definitional unfolding of `HasUnitCircleMeanValue`. -/
theorem hasUnitCircleMeanValue_def {f : ℂ → ℝ} :
    HasUnitCircleMeanValue f ↔ Continuous f ∧ ∀ z : ℂ, Real.circleAverage f z 1 = f z :=
  Iff.rfl

@[simp]
theorem hasUnitCircleMeanValue_iff {f : ℂ → ℝ} :
    HasUnitCircleMeanValue f ↔ Continuous f ∧ ∀ z : ℂ, Real.circleAverage f z 1 = f z :=
  Iff.rfl

theorem HasCircleMeanValueOn.continuousOn {f : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) : ContinuousOn f G := hf.1

theorem HasCircleMeanValueOn.circleAverage_eq {f : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) {P : ℂ} (hP : P ∈ G) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall P r ⊆ G) : Real.circleAverage f P r = f P :=
  hf.2 P hP r hr hsub

theorem HasCircleMeanValueOn.mono {f : ℂ → ℝ} {G H : Set ℂ}
    (hf : HasCircleMeanValueOn f G) (hHG : H ⊆ G) : HasCircleMeanValueOn f H :=
  ⟨hf.1.mono hHG, fun P hP r hr hsub ↦ hf.2 P (hHG hP) r hr (hsub.trans hHG)⟩

theorem HasUnitCircleMeanValue.continuous {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) : Continuous f := hf.1

theorem HasUnitCircleMeanValue.circleAverage_eq {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (z : ℂ) : Real.circleAverage f z 1 = f z := hf.2 z

theorem HasCircleMeanValueOn.hasUnitCircleMeanValue {f : ℂ → ℝ}
    (hf : HasCircleMeanValueOn f Set.univ) : HasUnitCircleMeanValue f :=
  ⟨continuousOn_univ.mp hf.1,
    fun z ↦ hf.2 z (Set.mem_univ z) 1 zero_lt_one (Set.subset_univ _)⟩

/-- Every harmonic function on `G` satisfies the continuous circle mean value property on `G`. -/
theorem hasCircleMeanValueOn_of_harmonicOnNhd {f : ℂ → ℝ} {G : Set ℂ}
    (hf : InnerProductSpace.HarmonicOnNhd f G) : HasCircleMeanValueOn f G := by
  refine ⟨hf.continuousOn, fun P _ r hr hsub ↦ ?_⟩
  have hsub' : Metric.closedBall P |r| ⊆ G := by rwa [abs_of_pos hr]
  exact (hf.mono hsub').circleAverage_eq

/-- The real part of an analytic function on `G` has the continuous circle mean value property. -/
theorem hasCircleMeanValueOn_re_of_analyticOnNhd {F : ℂ → ℂ} {G : Set ℂ}
    (hF : AnalyticOnNhd ℂ F G) : HasCircleMeanValueOn (fun z ↦ (F z).re) G :=
  hasCircleMeanValueOn_of_harmonicOnNhd fun z hz ↦ (hF z hz).harmonicAt_re

/-- The imaginary part of an analytic function on `G` has the continuous circle mean value
property. -/
theorem hasCircleMeanValueOn_im_of_analyticOnNhd {F : ℂ → ℂ} {G : Set ℂ}
    (hF : AnalyticOnNhd ℂ F G) : HasCircleMeanValueOn (fun z ↦ (F z).im) G :=
  hasCircleMeanValueOn_of_harmonicOnNhd fun z hz ↦ (hF z hz).harmonicAt_im

private theorem circleIntegrable_of_continuousOn_closedBall {f : ℂ → ℝ} {G : Set ℂ}
    (hf : ContinuousOn f G) {P : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall P r ⊆ G) : CircleIntegrable f P r :=
  (hf.mono (Metric.sphere_subset_closedBall.trans hsub)).circleIntegrable hr.le

theorem hasCircleMeanValueOn_const (c : ℝ) (G : Set ℂ) :
    HasCircleMeanValueOn (fun _ ↦ c) G :=
  ⟨continuousOn_const, fun _ _ _ _ _ ↦ Real.circleAverage_const c _ _⟩

theorem HasCircleMeanValueOn.add {f g : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) (hg : HasCircleMeanValueOn g G) :
    HasCircleMeanValueOn (fun z ↦ f z + g z) G := by
  refine ⟨hf.1.add hg.1, fun P hP r hr hsub ↦ ?_⟩
  have hfi := circleIntegrable_of_continuousOn_closedBall hf.1 hr hsub
  have hgi := circleIntegrable_of_continuousOn_closedBall hg.1 hr hsub
  rw [Real.circleAverage_fun_add hfi hgi, hf.2 P hP r hr hsub, hg.2 P hP r hr hsub]

theorem HasCircleMeanValueOn.smul {f : ℂ → ℝ} {G : Set ℂ}
    (c : ℝ) (hf : HasCircleMeanValueOn f G) :
    HasCircleMeanValueOn (fun z ↦ c * f z) G := by
  refine ⟨continuousOn_const.mul hf.1, fun P hP r hr hsub ↦ ?_⟩
  have h := Real.circleAverage_fun_smul (a := c) (f := f) (c := P) (R := r)
  simpa [smul_eq_mul, hf.2 P hP r hr hsub] using h

theorem HasCircleMeanValueOn.neg {f : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) :
    HasCircleMeanValueOn (fun z ↦ -f z) G := by
  simpa using hf.smul (-1)

theorem HasCircleMeanValueOn.sub {f g : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) (hg : HasCircleMeanValueOn g G) :
    HasCircleMeanValueOn (fun z ↦ f z - g z) G := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

private theorem circleAverage_comp_add_right (f : ℂ → ℝ) (P c : ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ f (z + c)) P r = Real.circleAverage f (P + c) r := by
  simp only [Real.circleAverage_def, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  simp [circleMap]
  ring

theorem HasCircleMeanValueOn.comp_add_right {f : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) (c : ℂ) :
    HasCircleMeanValueOn (fun z ↦ f (z + c)) ((fun z ↦ z + c) ⁻¹' G) := by
  refine ⟨hf.1.comp (continuous_id.add continuous_const).continuousOn (fun _ hx ↦ hx), ?_⟩
  intro P hP r hr hsub
  rw [circleAverage_comp_add_right]
  refine hf.2 (P + c) hP r hr fun w hw ↦ ?_
  have hw' : w - c ∈ Metric.closedBall P r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    convert hw using 2
    ring
  simpa using hsub hw'

private theorem circleAverage_comp_conj (f : ℂ → ℝ) (P : ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ f (starRingEnd ℂ z)) P r =
      Real.circleAverage f (starRingEnd ℂ P) r := by
  simp only [Real.circleAverage_def, smul_eq_mul]
  congr 1
  have hmap : ∀ θ : ℝ, starRingEnd ℂ (circleMap P r θ) =
      circleMap (starRingEnd ℂ P) r (-θ) := by
    intro θ
    simp only [circleMap, map_add, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]
  have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (starRingEnd ℂ (circleMap P r θ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap (starRingEnd ℂ P) r (-θ)) :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [hmap]
  rw [h1, intervalIntegral.integral_comp_neg (fun θ ↦ f (circleMap (starRingEnd ℂ P) r θ))]
  have hper : Function.Periodic (fun θ ↦ f (circleMap (starRingEnd ℂ P) r θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg f (periodic_circleMap (starRingEnd ℂ P) r θ)
  simpa [neg_mul] using hper.intervalIntegral_add_eq (-2 * Real.pi) 0

theorem HasCircleMeanValueOn.comp_conj {f : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) :
    HasCircleMeanValueOn (fun z ↦ f (starRingEnd ℂ z)) ((starRingEnd ℂ) ⁻¹' G) := by
  refine ⟨hf.1.comp Complex.continuous_conj.continuousOn (fun _ hx ↦ hx), ?_⟩
  intro P hP r hr hsub
  rw [circleAverage_comp_conj]
  refine hf.2 (starRingEnd ℂ P) hP r hr fun w hw ↦ ?_
  have hw' : starRingEnd ℂ w ∈ Metric.closedBall P r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    have hnorm : ‖starRingEnd ℂ w - P‖ = ‖w - starRingEnd ℂ P‖ := by
      rw [← Complex.norm_conj, map_sub, starRingEnd_self_apply]
    rwa [hnorm]
  simpa using hsub hw'

private theorem circleAverage_comp_mul_left (f : ℂ → ℝ) {u : ℂ} (hu : ‖u‖ = 1)
    (P : ℂ) (r : ℝ) :
    Real.circleAverage (fun z ↦ f (u * z)) P r = Real.circleAverage f (u * P) r := by
  rw [Real.circleAverage_def, Real.circleAverage_eq_integral_add (Complex.arg u)]
  simp only [smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  have hu_exp : Complex.exp (Complex.arg u * Complex.I) = u := by
    have h := Complex.norm_mul_exp_arg_mul_I u
    rw [hu] at h
    simpa using h
  simp only [circleMap, mul_add]
  congr 1
  calc
    u * (↑r * Complex.exp (↑θ * Complex.I)) =
        ↑r * (Complex.exp (Complex.arg u * Complex.I) * Complex.exp (↑θ * Complex.I)) := by
      rw [hu_exp]; ring
    _ = ↑r * Complex.exp (↑(θ + Complex.arg u) * Complex.I) := by
      rw [← Complex.exp_add, Complex.ofReal_add]
      ring_nf

theorem HasCircleMeanValueOn.comp_mul_left {f : ℂ → ℝ} {G : Set ℂ}
    (hf : HasCircleMeanValueOn f G) {u : ℂ} (hu : ‖u‖ = 1) :
    HasCircleMeanValueOn (fun z ↦ f (u * z)) ((fun z ↦ u * z) ⁻¹' G) := by
  refine ⟨hf.1.comp (continuous_const.mul continuous_id).continuousOn (fun _ hx ↦ hx), ?_⟩
  intro P hP r hr hsub
  rw [circleAverage_comp_mul_left f hu]
  have hu0 : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  refine hf.2 (u * P) hP r hr fun w hw ↦ ?_
  have hw' : u⁻¹ * w ∈ Metric.closedBall P r := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
    calc
      ‖u⁻¹ * w - P‖ = ‖u⁻¹ * (w - u * P)‖ := by rw [mul_sub, inv_mul_cancel_left₀ hu0]
      _ = ‖u‖⁻¹ * ‖w - u * P‖ := by rw [norm_mul, norm_inv]
      _ ≤ r := by simpa [hu] using hw
  simpa [mul_inv_cancel_left₀ hu0] using hsub hw'

theorem hasUnitCircleMeanValue_const (c : ℝ) : HasUnitCircleMeanValue (fun _ ↦ c) :=
  (hasCircleMeanValueOn_const c Set.univ).hasUnitCircleMeanValue

theorem HasUnitCircleMeanValue.add {f g : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (hg : HasUnitCircleMeanValue g) :
    HasUnitCircleMeanValue (fun z ↦ f z + g z) :=
  ⟨hf.1.add hg.1, fun z ↦ by
    rw [Real.circleAverage_fun_add (hf.1.continuousOn.circleIntegrable zero_le_one)
      (hg.1.continuousOn.circleIntegrable zero_le_one), hf.2 z, hg.2 z]⟩

theorem HasUnitCircleMeanValue.smul {f : ℂ → ℝ}
    (c : ℝ) (hf : HasUnitCircleMeanValue f) :
    HasUnitCircleMeanValue (fun z ↦ c * f z) :=
  ⟨continuous_const.mul hf.1, fun z ↦ by
    simpa [smul_eq_mul, hf.2 z] using
      (Real.circleAverage_fun_smul (a := c) (f := f) (c := z) (R := 1))⟩

theorem HasUnitCircleMeanValue.neg {f : ℂ → ℝ} (hf : HasUnitCircleMeanValue f) :
    HasUnitCircleMeanValue (fun z ↦ -f z) := by
  simpa using hf.smul (-1)

theorem HasUnitCircleMeanValue.sub {f g : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (hg : HasUnitCircleMeanValue g) :
    HasUnitCircleMeanValue (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem HasUnitCircleMeanValue.comp_add_right {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) (c : ℂ) :
    HasUnitCircleMeanValue (fun z ↦ f (z + c)) :=
  ⟨hf.1.comp (continuous_id.add continuous_const), fun z ↦ by
    rw [circleAverage_comp_add_right, hf.2 (z + c)]⟩

theorem HasUnitCircleMeanValue.comp_conj {f : ℂ → ℝ} (hf : HasUnitCircleMeanValue f) :
    HasUnitCircleMeanValue (fun z ↦ f (starRingEnd ℂ z)) :=
  ⟨hf.1.comp Complex.continuous_conj, fun z ↦ by
    rw [circleAverage_comp_conj, hf.2 (starRingEnd ℂ z)]⟩

theorem HasUnitCircleMeanValue.comp_mul_left {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) {u : ℂ} (hu : ‖u‖ = 1) :
    HasUnitCircleMeanValue (fun z ↦ f (u * z)) :=
  ⟨hf.1.comp (continuous_const.mul continuous_id), fun z ↦ by
    rw [circleAverage_comp_mul_left f hu, hf.2 (u * z)]⟩

/-! ### Section 7: Theorem 3 (Maximum & Minimum Principles) and Unit-Circle Minimum Principle -/

private theorem eq_on_sphere_of_circleAverage_eq_of_le {f : ℂ → ℝ} {c : ℂ} {r M : ℝ}
    (hf : ContinuousOn f (Metric.sphere c r)) (hr : 0 < r)
    (havg : Real.circleAverage f c r = M) (hle : ∀ w ∈ Metric.sphere c r, f w ≤ M) :
    ∀ w ∈ Metric.sphere c r, f w = M := by
  let g : ℝ → ℝ := fun θ ↦ M - f (circleMap c r θ)
  have hf_cm : Continuous (fun θ ↦ f (circleMap c r θ)) :=
    hf.comp_continuous (continuous_circleMap c r) (fun θ ↦ circleMap_mem_sphere c hr.le θ)
  have hg_cont : Continuous g := continuous_const.sub hf_cm
  have hg_nonneg : ∀ θ : ℝ, 0 ≤ g θ :=
    fun θ ↦ sub_nonneg.mpr (hle _ (circleMap_mem_sphere c hr.le θ))
  have h_int_f : (∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ)) = 2 * Real.pi * M := by
    have h := havg
    rw [Real.circleAverage_def, smul_eq_mul] at h
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    calc
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ)) =
          (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap c r θ)) := by
        rw [mul_inv_cancel_left₀ h2pi]
      _ = 2 * Real.pi * M := by rw [h]
  have h_int_g : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hf_cm.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, h_int_f, sub_self]
  have h_ae : g =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))] 0 := by
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le] at h_int_g
    exact (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hg_nonneg) hg_cont.integrableOn_Ioc).mp h_int_g
  have h_eq_Icc : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), g θ = 0 := by
    intro θ hθ
    by_contra hne
    have hsupp_open : IsOpen {t : ℝ | g t ≠ 0} := isOpen_ne_fun hg_cont continuous_const
    have hcl_ioo : Set.Icc 0 (2 * Real.pi) = closure (Set.Ioo 0 (2 * Real.pi)) :=
      (closure_Ioo Real.two_pi_pos.ne).symm
    have hmem_cl : θ ∈ closure (Set.Ioo 0 (2 * Real.pi)) := hcl_ioo ▸ hθ
    obtain ⟨t, ht_ne, ht_ioo⟩ := mem_closure_iff.mp hmem_cl {t : ℝ | g t ≠ 0} hsupp_open hne
    have hpos_vol : volume ({t : ℝ | g t ≠ 0} ∩ Set.Ioo 0 (2 * Real.pi)) ≠ 0 :=
      (hsupp_open.inter isOpen_Ioo).measure_ne_zero volume ⟨t, ht_ne, ht_ioo⟩
    have hzero_vol : volume ({t : ℝ | g t ≠ 0} ∩ Set.Ioc 0 (2 * Real.pi)) = 0 := by
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioc] at h_ae
      exact h_ae
    exact hpos_vol (measure_mono_null
      (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self) hzero_vol)
  intro w hw
  have hnorm : ‖w - c‖ = r := by simpa [Metric.mem_sphere] using hw
  let α := Complex.arg (w - c)
  let θ := if 0 ≤ α then α else α + 2 * Real.pi
  have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
    dsimp only [θ, α]
    split_ifs with hα
    · exact ⟨hα, (Complex.arg_le_pi _).trans (by linarith [Real.pi_pos])⟩
    · push Not at hα
      have hgt := Complex.neg_pi_lt_arg (w - c)
      exact ⟨by linarith, by linarith⟩
  have hcircle : circleMap c r θ = w := by
    have hexp : Complex.exp (↑θ * Complex.I) = Complex.exp (↑α * Complex.I) := by
      dsimp only [θ]
      split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (↑(2 * Real.pi) * Complex.I) = 1 := by
          convert Complex.exp_two_pi_mul_I using 2
          push_cast
          ring
        rw [h2pi, mul_one]
    simp only [circleMap, hexp, ← hnorm]
    rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
  have hg0 : g θ = 0 := h_eq_Icc θ hθ_mem
  dsimp only [g] at hg0
  rw [hcircle] at hg0
  linarith

/-- **Theorem 3 (Continuous Maximum Principle)**: if `G ⊆ ℂ` is open and connected
(`IsPreconnected`), `f` has the continuous circle mean value property on `G`, and `f` attains its
maximum on `G` at some point `P₀ ∈ G`, then `f` is constant on `G`. -/
theorem continuous_harmonic_max_principle {f : ℂ → ℝ} {G : Set ℂ}
    (hG : IsOpen G) (hGc : IsPreconnected G) (hf : HasCircleMeanValueOn f G)
    {P₀ : ℂ} (hP₀ : P₀ ∈ G) (hmax : ∀ z ∈ G, f z ≤ f P₀) :
    ∀ z ∈ G, f z = f P₀ := by
  let M := f P₀
  let S : Set G := {x : G | f x = M}
  have hS_closed : IsClosed S := isClosed_singleton.preimage hf.1.domRestrict
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG x.1 x.2
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    change f y.1 = M
    by_cases hyx : y.1 = x.1
    · rw [hyx]; exact hx
    · have hr : 0 < ‖y.1 - x.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      have hdist : ‖y.1 - x.1‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
      have hsub : Metric.closedBall x.1 ‖y.1 - x.1‖ ⊆ G :=
        (Metric.closedBall_subset_ball hdist).trans hball
      have hsphere_sub : Metric.sphere x.1 ‖y.1 - x.1‖ ⊆ G :=
        Metric.sphere_subset_closedBall.trans hsub
      exact eq_on_sphere_of_circleAverage_eq_of_le (hf.1.mono hsphere_sub) hr
        ((hf.2 x.1 x.2 _ hr hsub).trans hx) (fun w hw ↦ hmax w (hsphere_sub hw))
        y.1 (by simp)
  have hpre : PreconnectedSpace G := isPreconnected_iff_preconnectedSpace.mp hGc
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨P₀, hP₀⟩, rfl⟩
  intro z hz
  have hzS : (⟨z, hz⟩ : G) ∈ S := by rw [hS_univ]; trivial
  exact hzS

/-- **Theorem 3 (Continuous Minimum Principle)**: if `G ⊆ ℂ` is open and connected
(`IsPreconnected`), `f` has the continuous circle mean value property on `G`, and `f` attains its
minimum on `G` at some point `P₀ ∈ G`, then `f` is constant on `G`. -/
theorem continuous_harmonic_min_principle {f : ℂ → ℝ} {G : Set ℂ}
    (hG : IsOpen G) (hGc : IsPreconnected G) (hf : HasCircleMeanValueOn f G)
    {P₀ : ℂ} (hP₀ : P₀ ∈ G) (hmin : ∀ z ∈ G, f P₀ ≤ f z) :
    ∀ z ∈ G, f z = f P₀ := by
  have h := continuous_harmonic_max_principle hG hGc hf.neg hP₀
    (fun z hz ↦ neg_le_neg (hmin z hz))
  exact fun z hz ↦ neg_inj.mp (h z hz)

private theorem unit_circle_min_sphere {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) {m : ℝ} (hmin : ∀ z : ℂ, m ≤ f z)
    {c : ℂ} (hc : f c = m) : ∀ w ∈ Metric.sphere c 1, f w = m := by
  have h := eq_on_sphere_of_circleAverage_eq_of_le (f := fun w ↦ -f w)
    hf.1.neg.continuousOn zero_lt_one
    (by
      have hneg : Real.circleAverage (fun w ↦ -f w) c 1 = -Real.circleAverage f c 1 := by
        simpa [smul_eq_mul] using
          (Real.circleAverage_fun_smul (a := (-1 : ℝ)) (f := f) (c := c) (R := 1))
      rw [hneg, hf.2 c, hc])
    (fun w _ ↦ neg_le_neg (hmin w))
  exact fun w hw ↦ neg_inj.mp (h w hw)

private theorem norm_cos_add_sin_mul_I (α : ℝ) :
    ‖(↑(Real.cos α) + ↑(Real.sin α) * Complex.I : ℂ)‖ = 1 := by
  have h : (↑(Real.cos α) + ↑(Real.sin α) * Complex.I : ℂ) = Complex.exp (↑α * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [h, Complex.norm_exp_ofReal_mul_I]

private theorem unit_circle_min_closedBall_two {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) {m : ℝ} (hmin : ∀ z : ℂ, m ≤ f z)
    {c : ℂ} (hc : f c = m) {z : ℂ} (hz : z ∈ Metric.closedBall c 2) :
    f z = m := by
  set d := ‖z - c‖
  have hd_le : d ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm, d] using hz
  by_cases hd0 : d = 0
  · rw [sub_eq_zero.mp (norm_eq_zero.mp hd0), hc]
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    let u : ℂ := (z - c) / (d : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
    let α : ℝ := Real.arccos (d / 2)
    have hcos : Real.cos α = d / 2 := Real.cos_arccos (by linarith) (by linarith)
    let e₁ : ℂ := ↑(Real.cos α) + ↑(Real.sin α) * Complex.I
    let e₂ : ℂ := ↑(Real.cos α) - ↑(Real.sin α) * Complex.I
    have he₁_norm : ‖e₁‖ = 1 := norm_cos_add_sin_mul_I α
    have he₂_norm : ‖e₂‖ = 1 := by
      have hneg : e₂ = ↑(Real.cos (-α)) + ↑(Real.sin (-α)) * Complex.I := by
        simp [e₂, Real.cos_neg, Real.sin_neg, sub_eq_add_neg]
      rw [hneg]
      exact norm_cos_add_sin_mul_I (-α)
    have hv_sum : u * e₁ + u * e₂ = z - c := by
      have h2cos : e₁ + e₂ = (d : ℂ) := by
        calc
          e₁ + e₂ = (2 : ℂ) * ↑(Real.cos α) := by dsimp [e₁, e₂]; ring
          _ = (d : ℂ) := by
            rw [hcos, Complex.ofReal_div]
            push_cast
            field_simp
      calc
        u * e₁ + u * e₂ = u * (e₁ + e₂) := by ring
        _ = ((z - c) / (d : ℂ)) * (d : ℂ) := by rw [h2cos]
        _ = z - c := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd_pos.ne')
    let w := c + u * e₁
    have hfw : f w = m :=
      unit_circle_min_sphere hf hmin hc w (by simp [w, hu_norm, he₁_norm])
    have hz_sphere : z ∈ Metric.sphere w 1 := by
      rw [Metric.mem_sphere, dist_eq_norm]
      have hzw : z - w = u * e₂ := by
        calc
          z - w = (z - c) - u * e₁ := by dsimp [w]; ring
          _ = (u * e₁ + u * e₂) - u * e₁ := by rw [hv_sum]
          _ = u * e₂ := add_sub_cancel_left _ _
      rw [hzw, norm_mul, hu_norm, he₂_norm, mul_one]
    exact unit_circle_min_sphere hf hmin hfw z hz_sphere

/-- **Unit-circle minimum principle**: a continuous function on `ℂ` satisfying the unit-circle
mean value property that attains a global minimum is constant. -/
theorem unit_circle_min_principle {f : ℂ → ℝ}
    (hf : HasUnitCircleMeanValue f) {z₀ : ℂ} (hmin : ∀ z : ℂ, f z₀ ≤ f z) :
    ∀ z : ℂ, f z = f z₀ := by
  have hstep : ∀ n : ℕ, ∀ z : ℂ, ‖z - z₀‖ ≤ 2 * (n : ℝ) → f z = f z₀ := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simp only [Nat.cast_zero, mul_zero] at hz
      rw [sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hz (norm_nonneg _)))]
    | succ n ih =>
      intro z hz
      by_cases hle : ‖z - z₀‖ ≤ 2 * (n : ℝ)
      · exact ih z hle
      · push Not at hle
        have hpos : 0 < ‖z - z₀‖ := lt_of_le_of_lt (by positivity) hle
        let t : ℝ := (2 * (n : ℝ)) / ‖z - z₀‖
        have ht0 : 0 ≤ t := by positivity
        have ht1 : t ≤ 1 := (div_le_one hpos).mpr hle.le
        let w : ℂ := z₀ + (t : ℂ) * (z - z₀)
        have hw_norm : ‖w - z₀‖ = 2 * (n : ℝ) := by
          have : w - z₀ = (t : ℂ) * (z - z₀) := add_sub_cancel_left _ _
          rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0,
            div_mul_cancel₀ _ hpos.ne']
        have hfw : f w = f z₀ := ih w hw_norm.le
        have hzw_norm : ‖z - w‖ ≤ 2 := by
          have hzw : z - w = ((1 - t : ℝ) : ℂ) * (z - z₀) := by
            dsimp [w]; rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
          rw [hzw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
          calc
            (1 - t) * ‖z - z₀‖ = ‖z - z₀‖ - 2 * (n : ℝ) := by
              dsimp [t]; rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
            _ ≤ 2 := by push_cast at hz; linarith
        exact unit_circle_min_closedBall_two hf hmin hfw
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hzw_norm)
  intro z
  obtain ⟨n, hn⟩ := exists_nat_ge (‖z - z₀‖ / 2)
  exact hstep n z (by linarith)

/-! ### Section 7: Area-Mean Value Property, Halmos's Liouville Theorem, and FTA -/

private theorem ball_zero_area_mean_value {g : ℂ → ℝ}
    (hg : HasCircleMeanValueOn g Set.univ) {R : ℝ} (hR : 0 < R) :
    (∫ w in Metric.ball (0 : ℂ) R, g w) = Real.pi * R ^ 2 * g 0 := by
  have hcomp :
      (∫ p in Complex.polarCoord.target,
        p.1 • (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p)) =
        ∫ w in Metric.ball (0 : ℂ) R, g w := by
    rw [← integral_indicator measurableSet_ball]
    exact Complex.integral_comp_polarCoord_symm _
  rw [← hcomp, Complex.polarCoord_target]
  have h_ind : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      p.1 • (Metric.ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
        (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ ↦ q.1 * g (circleMap 0 q.1 q.2)) p := by
    rintro ⟨r, θ⟩ ⟨hr0, hθ⟩
    rw [Complex.polarCoord_symm_apply]
    have hcm : (r : ℂ) * (↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I) = circleMap 0 r θ := by
      simp only [circleMap, zero_add, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hcm]
    by_cases hrR : r < R
    · have hmem1 : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) R := by
        simp [Metric.mem_ball, norm_circleMap_zero, abs_of_pos hr0, hrR]
      have hmem2 : (r, θ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi :=
        ⟨⟨hr0, hrR⟩, hθ⟩
      simp [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, smul_eq_mul]
    · have hmem1 : circleMap 0 r θ ∉ Metric.ball (0 : ℂ) R := by
        simp [Metric.mem_ball, norm_circleMap_zero, abs_of_pos hr0, hrR]
      have hmem2 : (r, θ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := by simp [hrR]
      simp [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) h_ind]
  have hsub_prod : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
      Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi :=
    Set.prod_mono Set.Ioo_subset_Ioi_self subset_rfl
  rw [setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr hsub_prod, Measure.volume_eq_prod, setIntegral_prod]
  · have h_inner : ∀ r ∈ Set.Ioo (0 : ℝ) R,
        (∫ θ in Set.Ioo (-Real.pi) Real.pi, r * g (circleMap 0 r θ)) =
          r * (2 * Real.pi * g 0) := by
      rintro r ⟨hr0, _⟩
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hper : Function.Periodic (fun θ ↦ g (circleMap 0 r θ)) (2 * Real.pi) :=
        fun θ ↦ congrArg g (periodic_circleMap 0 r θ)
      have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
      have h_eq_2pi : (∫ θ in (-Real.pi)..Real.pi, g (circleMap 0 r θ)) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ) := by
        convert hshift using 2 <;> ring
      rw [h_eq_2pi]
      have havg := hg.2 0 (Set.mem_univ 0) r hr0 (Set.subset_univ _)
      rw [Real.circleAverage_def, smul_eq_mul] at havg
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      calc
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ)) =
            (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
              ∫ θ in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 r θ)) := by
          rw [mul_inv_cancel_left₀ h2pi]
        _ = 2 * Real.pi * g 0 := by rw [havg]
    rw [setIntegral_congr_fun measurableSet_Ioo h_inner,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_mul_const]
    have h_int_r : (∫ r in (0 : ℝ)..R, r) = R ^ 2 / 2 := by simp
    rw [h_int_r]
    ring
  · have hcont : Continuous (fun q : ℝ × ℝ ↦ q.1 * g (circleMap 0 q.1 q.2)) :=
      continuous_fst.mul ((continuousOn_univ.mp hg.1).comp Real.circleMap.continuous)
    rw [← Measure.volume_eq_prod]
    have hsub_icc : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆
        Set.Icc (0, -Real.pi) (R, Real.pi) := by
      rintro ⟨r, θ⟩ ⟨hr, hθ⟩
      exact ⟨⟨hr.1.le, hθ.1.le⟩, ⟨hr.2.le, hθ.2.le⟩⟩
    exact hcont.integrableOn_Icc.mono_set hsub_icc

/-- **Area-mean value property** (`meanvalue_c.tex` eq. `\ref{cont2}`): a function satisfying the
circle mean value property on `ℂ` equals its area average over every open disk `B_R(P)`. -/
theorem area_mean_value_of_circle_mean_value {f : ℂ → ℝ}
    (hf : HasCircleMeanValueOn f Set.univ) (P : ℂ) {R : ℝ} (hR : 0 < R) :
    f P = (Real.pi * R ^ 2)⁻¹ * ∫ z in Metric.ball P R, f z := by
  have htrans : (∫ z in Metric.ball P R, f z) = ∫ w in Metric.ball (0 : ℂ) R, f (w + P) := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun w : ℂ ↦ (Metric.ball P R).indicator f w) P
    have hind : (fun w : ℂ ↦ (Metric.ball P R).indicator f (w + P)) =
        (Metric.ball (0 : ℂ) R).indicator (fun w ↦ f (w + P)) := by
      ext w
      by_cases hw : w ∈ Metric.ball (0 : ℂ) R
      · have hwP : w + P ∈ Metric.ball P R := by simpa [Metric.mem_ball] using hw
        simp [Set.indicator_of_mem hw, Set.indicator_of_mem hwP]
      · have hwP : w + P ∉ Metric.ball P R := by simpa [Metric.mem_ball] using hw
        simp [Set.indicator_of_notMem hw, Set.indicator_of_notMem hwP]
    rw [← integral_indicator measurableSet_ball, ← h, hind,
      integral_indicator measurableSet_ball]
  rw [htrans]
  have hg : HasCircleMeanValueOn (fun w ↦ f (w + P)) Set.univ := by
    simpa using hf.comp_add_right P
  have hball := ball_zero_area_mean_value hg hR
  simp only [zero_add] at hball
  rw [hball, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

private theorem continuous_integrableOn_ball {f : ℂ → ℝ} (hf : Continuous f)
    (c : ℂ) (R : ℝ) : IntegrableOn f (Metric.ball c R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set
    Metric.ball_subset_closedBall

private theorem volume_real_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball c r) = Real.pi * r ^ 2 := by
  simp only [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.coe_toReal]
  exact mul_comm _ _

private theorem volume_ball_diff_le {P Q : ℂ} {R : ℝ} (hR : ‖P - Q‖ < R) :
    volume.real (Metric.ball P R \ Metric.ball Q R) ≤ 2 * Real.pi * R * ‖P - Q‖ := by
  set d := ‖P - Q‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hsub : Metric.ball P R \ Metric.ball Q R ⊆ Metric.ball P R \ Metric.ball P (R - d) := by
    rintro z ⟨hzP, hzQ⟩
    refine ⟨hzP, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzP hzQ ⊢
    push Not at hzQ ⊢
    have htri : ‖z - Q‖ ≤ ‖z - P‖ + ‖P - Q‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (z - P) (P - Q)
    linarith
  have hball_sub : Metric.ball P (R - d) ⊆ Metric.ball P R :=
    Metric.ball_subset_ball (by linarith)
  have hfin : volume (Metric.ball P R) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hsub_fin : volume (Metric.ball P R \ Metric.ball P (R - d)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono Set.sdiff_subset)
  calc
    volume.real (Metric.ball P R \ Metric.ball Q R) ≤
        volume.real (Metric.ball P R \ Metric.ball P (R - d)) :=
      measureReal_mono hsub hsub_fin
    _ = volume.real (Metric.ball P R) - volume.real (Metric.ball P (R - d)) :=
      measureReal_sdiff hball_sub measurableSet_ball hfin
    _ = Real.pi * R ^ 2 - Real.pi * (R - d) ^ 2 := by
      rw [volume_real_ball P (by linarith), volume_real_ball P (by linarith)]
    _ = Real.pi * (2 * R * d - d ^ 2) := by ring
    _ ≤ 2 * Real.pi * R * d := by nlinarith [Real.pi_pos, sq_nonneg d]

private theorem abs_setIntegral_ball_sdiff_le {f : ℂ → ℝ} (hf_cont : Continuous f)
    {M : ℝ} (hM : ∀ z : ℂ, |f z| ≤ M) (P Q : ℂ) (R : ℝ) :
    |(∫ z in Metric.ball P R \ Metric.ball Q R, f z)| ≤
      M * volume.real (Metric.ball P R \ Metric.ball Q R) := by
  have hfin : volume (Metric.ball P R \ Metric.ball Q R) ≠ ⊤ := by
    have hball_fin : volume (Metric.ball P R) < ⊤ := by
      rw [Complex.volume_ball]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top
    exact (lt_of_le_of_lt (measure_mono Set.sdiff_subset) hball_fin).ne
  calc
    |(∫ z in Metric.ball P R \ Metric.ball Q R, f z)| ≤
        ∫ z in Metric.ball P R \ Metric.ball Q R, |f z| := by
      simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun z ↦ f z))
    _ ≤ ∫ _ in Metric.ball P R \ Metric.ball Q R, M := by
      refine setIntegral_mono_on
        ((continuous_integrableOn_ball hf_cont.norm P R).mono_set Set.sdiff_subset)
        (integrableOn_const (hs := hfin))
        (measurableSet_ball.diff measurableSet_ball) (fun z _ ↦ hM z)
    _ = M * volume.real (Metric.ball P R \ Metric.ball Q R) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Paul Halmos's symmetric-difference proof of Liouville's theorem**: any bounded function
on `ℂ` satisfying the continuous circle mean value property is constant, proved via the area-mean
value bound `|f P - f Q| ≤ 4 * M * ‖P - Q‖ / R` as `R → ∞`. -/
theorem halmos_liouville_theorem {f : ℂ → ℝ}
    (hf : HasCircleMeanValueOn f Set.univ) {M : ℝ} (hM : ∀ z : ℂ, |f z| ≤ M) :
    ∀ P Q : ℂ, f P = f Q := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hf_cont : Continuous f := continuousOn_univ.mp hf.1
  have hbound : ∀ P Q : ℂ, ∀ R : ℝ, ‖P - Q‖ < R →
      |f P - f Q| ≤ 4 * M * ‖P - Q‖ / R := by
    intro P Q R hR
    have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR
    rw [area_mean_value_of_circle_mean_value hf P hR0,
      area_mean_value_of_circle_mean_value hf Q hR0, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hsplit : ∀ C₁ C₂ : ℂ, (∫ z in Metric.ball C₁ R, f z) =
        (∫ z in Metric.ball C₁ R ∩ Metric.ball C₂ R, f z) +
          ∫ z in Metric.ball C₁ R \ Metric.ball C₂ R, f z := fun C₁ C₂ ↦ by
      rw [← setIntegral_union disjoint_inf_sdiff (measurableSet_ball.diff measurableSet_ball)
        ((continuous_integrableOn_ball hf_cont C₁ R).mono_set Set.inter_subset_left)
        ((continuous_integrableOn_ball hf_cont C₁ R).mono_set Set.sdiff_subset),
        Set.inter_union_sdiff]
    have hdiff : (∫ z in Metric.ball P R, f z) - (∫ z in Metric.ball Q R, f z) =
        (∫ z in Metric.ball P R \ Metric.ball Q R, f z) -
          ∫ z in Metric.ball Q R \ Metric.ball P R, f z := by
      rw [hsplit P Q, hsplit Q P, Set.inter_comm (Metric.ball Q R)]; ring
    have hvol1 := volume_ball_diff_le hR
    have hR' : ‖Q - P‖ < R := by rwa [norm_sub_rev]
    have hvol2 : volume.real (Metric.ball Q R \ Metric.ball P R) ≤ 2 * Real.pi * R * ‖P - Q‖ := by
      simpa [norm_sub_rev] using volume_ball_diff_le hR'
    have h_abs_sub : |(∫ z in Metric.ball P R, f z) - (∫ z in Metric.ball Q R, f z)| ≤
        4 * Real.pi * R * M * ‖P - Q‖ := by
      rw [hdiff]
      calc
        |(∫ z in Metric.ball P R \ Metric.ball Q R, f z) -
            ∫ z in Metric.ball Q R \ Metric.ball P R, f z| ≤
            |(∫ z in Metric.ball P R \ Metric.ball Q R, f z)| +
              |(∫ z in Metric.ball Q R \ Metric.ball P R, f z)| := abs_sub _ _
        _ ≤ M * volume.real (Metric.ball P R \ Metric.ball Q R) +
              M * volume.real (Metric.ball Q R \ Metric.ball P R) :=
          add_le_add (abs_setIntegral_ball_sdiff_le hf_cont hM P Q R)
            (abs_setIntegral_ball_sdiff_le hf_cont hM Q P R)
        _ ≤ M * (2 * Real.pi * R * ‖P - Q‖) + M * (2 * Real.pi * R * ‖P - Q‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hvol1 hM0)
            (mul_le_mul_of_nonneg_left hvol2 hM0)
        _ = 4 * Real.pi * R * M * ‖P - Q‖ := by ring
    calc
      (Real.pi * R ^ 2)⁻¹ * |(∫ z in Metric.ball P R, f z) - (∫ z in Metric.ball Q R, f z)| ≤
          (Real.pi * R ^ 2)⁻¹ * (4 * Real.pi * R * M * ‖P - Q‖) := by gcongr
      _ = 4 * M * ‖P - Q‖ / R := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hRne : R ≠ 0 := hR0.ne'
        field_simp [hpi, hRne]
  intro P Q
  apply eq_of_abs_sub_nonpos
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let R := max (‖P - Q‖ + 1) (4 * M * ‖P - Q‖ / ε + 1)
  have hR1 : ‖P - Q‖ < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR2 : 4 * M * ‖P - Q‖ / ε < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg _) hR1
  calc
    |f P - f Q| ≤ 4 * M * ‖P - Q‖ / R := hbound P Q R hR1
    _ ≤ ε := by
      rw [div_le_iff₀ hR0]
      have hmul : 4 * M * ‖P - Q‖ < R * ε := (div_lt_iff₀ hε).mp hR2
      linarith

/-- **Fundamental Theorem of Algebra** via Halmos's Liouville theorem: if a non-constant complex
polynomial `p` had no root, the real and imaginary parts of `1 / p` would be bounded harmonic
functions on `ℂ`, hence constant. -/
theorem fundamental_theorem_of_algebra_via_liouville (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z : ℂ, p.IsRoot z := by
  by_contra! hno
  let F : ℂ → ℂ := fun z ↦ (p.eval z)⁻¹
  have hF_diff : Differentiable ℂ F := fun z ↦ (p.differentiableAt).inv (hno z)
  have hF_anal : AnalyticOnNhd ℂ F Set.univ :=
    hF_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hu_harm : HasCircleMeanValueOn (fun z ↦ (F z).re) Set.univ :=
    hasCircleMeanValueOn_re_of_analyticOnNhd hF_anal
  have hv_harm : HasCircleMeanValueOn (fun z ↦ (F z).im) Set.univ :=
    hasCircleMeanValueOn_im_of_analyticOnNhd hF_anal
  have htend := p.tendsto_norm_atTop hp
    (Filter.tendsto_comap :
      Filter.Tendsto (fun z : ℂ ↦ ‖z‖) (Filter.comap norm Filter.atTop) Filter.atTop)
  have hev : ∀ᶠ z : ℂ in Filter.comap norm Filter.atTop, 1 ≤ ‖p.eval z‖ :=
    htend.eventually (Filter.eventually_ge_atTop 1)
  rw [Filter.eventually_comap, Filter.eventually_atTop] at hev
  obtain ⟨S, hS⟩ := hev
  have hS_pos : 0 < max S 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let R := max S 1
  obtain ⟨z₁, _, hz₁⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr hS_pos.le) (hF_diff.continuous.norm.continuousOn)
  let M := max 1 ‖F z₁‖
  have hF_bound : ∀ z : ℂ, ‖F z‖ ≤ M := by
    intro z
    by_cases hz : ‖z‖ ≤ R
    · exact (hz₁ (by simpa [Metric.mem_closedBall] using hz)).trans (le_max_right _ _)
    · push Not at hz
      have h1 : 1 ≤ ‖p.eval z‖ :=
        hS ‖z‖ (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hz)) z rfl
      have hFinv : ‖F z‖ ≤ 1 := by
        dsimp [F]
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ h1
      exact hFinv.trans (le_max_left _ _)
  have hu_const : ∀ z : ℂ, (F z).re = (F 0).re :=
    fun z ↦ halmos_liouville_theorem hu_harm
      (fun w ↦ (Complex.abs_re_le_norm (F w)).trans (hF_bound w)) z 0
  have hv_const : ∀ z : ℂ, (F z).im = (F 0).im :=
    fun z ↦ halmos_liouville_theorem hv_harm
      (fun w ↦ (Complex.abs_im_le_norm (F w)).trans (hF_bound w)) z 0
  have hF_const : ∀ z : ℂ, F z = F 0 := fun z ↦ Complex.ext (hu_const z) (hv_const z)
  have hp_const : ∀ z : ℂ, p.eval z = p.eval 0 := by
    intro z
    simpa [F] using congrArg Inv.inv (hF_const z)
  have hp_eq_C : p = Polynomial.C (p.eval 0) :=
    Polynomial.funext fun z ↦ by simp [hp_const z]
  have hdeg : p.degree ≤ 0 := by
    rw [hp_eq_C]
    exact Polynomial.degree_C_le
  exact not_lt_of_ge hdeg hp

/-! ### Section 8: Continuous Dirichlet Uniqueness, Punctured Disk, and Minimal Surfaces -/

private theorem le_closure_of_le_frontier {Ω : Set ℂ} {u : ℂ → ℝ} {C : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_harm : HasCircleMeanValueOn u Ω) (hfr : ∀ z ∈ frontier Ω, u z ≤ C) :
    ∀ z ∈ closure Ω, u z ≤ C := by
  intro z hz
  obtain ⟨z₀, hz₀_cl, hz₀_max⟩ := hΩb.isCompact_closure.exists_isMaxOn ⟨z, hz⟩ hu_cont
  suffices h0 : u z₀ ≤ C from (hz₀_max hz).trans h0
  by_contra! hgt
  have hz₀_not_fr : z₀ ∉ frontier Ω := fun hmem ↦ not_lt_of_ge (hfr z₀ hmem) hgt
  have hz₀_Ω : z₀ ∈ Ω := by
    have hdiff : z₀ ∈ closure Ω \ frontier Ω := ⟨hz₀_cl, hz₀_not_fr⟩
    rw [frontier, hΩ.interior_eq, sdiff_sdiff_right_self] at hdiff
    exact hdiff.2
  let U := connectedComponentIn Ω z₀
  have hU_open : IsOpen U := hΩ.connectedComponentIn
  have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
  have hU_sub : U ⊆ Ω := connectedComponentIn_subset Ω z₀
  have hz₀_U : z₀ ∈ U := mem_connectedComponentIn hz₀_Ω
  have hu_U : ∀ w ∈ U, u w = u z₀ :=
    continuous_harmonic_max_principle hU_open hU_conn (hu_harm.mono hU_sub) hz₀_U
      (fun w hw ↦ hz₀_max (subset_closure (hU_sub hw)))
  have hfr_U_nonempty : (frontier U).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl_eq : closure U = U := by
      apply Subset.antisymm _ subset_closure
      intro w hw
      by_contra hwU
      have hfr : w ∈ frontier U := by rw [frontier, hU_open.interior_eq]; exact ⟨hw, hwU⟩
      rw [hemp] at hfr
      exact hfr
    have hclopen : IsClopen U := ⟨closure_eq_iff_isClosed.mp hcl_eq, hU_open⟩
    have hU_univ : U = Set.univ := hclopen.eq_univ ⟨z₀, hz₀_U⟩
    have huniv_bdd : Bornology.IsBounded (Set.univ : Set ℂ) := hU_univ ▸ hΩb.subset hU_sub
    obtain ⟨R, hR⟩ := huniv_bdd.subset_closedBall (0 : ℂ)
    have hmem := hR (Set.mem_univ ((max R 0 + 1 : ℝ) : ℂ))
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left R 0]
  obtain ⟨ζ, hζ_fr⟩ := hfr_U_nonempty
  have hζ_cl_U : ζ ∈ closure U := hζ_fr.1
  have hζ_not_U : ζ ∉ U := by
    rw [frontier, hU_open.interior_eq] at hζ_fr
    exact hζ_fr.2
  have hζ_cl_Ω : ζ ∈ closure Ω := closure_mono hU_sub hζ_cl_U
  have hζ_not_Ω : ζ ∉ Ω := by
    intro hζ_Ω
    have hconn_U : IsConnected U := ⟨⟨z₀, hz₀_U⟩, hU_conn⟩
    have hconn_ins : IsConnected (insert ζ U) :=
      hconn_U.subset_closure (Set.subset_insert ζ U)
        (Set.insert_subset hζ_cl_U subset_closure)
    have h_ins_sub : insert ζ U ⊆ U :=
      hconn_ins.isPreconnected.subset_connectedComponentIn (Set.mem_insert_of_mem ζ hz₀_U)
        (Set.insert_subset hζ_Ω hU_sub)
    exact hζ_not_U (h_ins_sub (Set.mem_insert ζ U))
  have hζ_fr_Ω : ζ ∈ frontier Ω := by
    rw [frontier, hΩ.interior_eq]
    exact ⟨hζ_cl_Ω, hζ_not_Ω⟩
  have h_tendsto_ζ : Tendsto u (𝓝[U] ζ) (𝓝 (u ζ)) :=
    (hu_cont ζ hζ_cl_Ω).mono_left (nhdsWithin_mono ζ (hU_sub.trans subset_closure))
  have h_const_nhds : ∀ᶠ w in 𝓝[U] ζ, u w = u z₀ :=
    eventually_nhdsWithin_of_forall hu_U
  have huζ_eq : u ζ = u z₀ := by
    have hne : NeBot (𝓝[U] ζ) := mem_closure_iff_nhdsWithin_neBot.mp hζ_cl_U
    exact tendsto_nhds_unique h_tendsto_ζ
      (tendsto_const_nhds.congr' (h_const_nhds.mono fun _ h ↦ h.symm))
  linarith [hfr ζ hζ_fr_Ω]

private theorem abs_le_closure_of_abs_le_frontier {Ω : Set ℂ} {u : ℂ → ℝ} {C : ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_harm : HasCircleMeanValueOn u Ω) (hfr : ∀ z ∈ frontier Ω, |u z| ≤ C) :
    ∀ z ∈ closure Ω, |u z| ≤ C := by
  intro z hz
  rw [abs_le]
  refine ⟨?_, le_closure_of_le_frontier hΩ hΩb hu_cont hu_harm
    (fun w hw ↦ (le_abs_self _).trans (hfr w hw)) z hz⟩
  have hneg := le_closure_of_le_frontier hΩ hΩb hu_cont.neg hu_harm.neg
    (fun w hw ↦ (neg_le_abs _).trans (hfr w hw)) z hz
  dsimp at hneg
  linarith

/-- **Uniqueness for the continuous Dirichlet problem** (`meanvalue_c.tex` Section 8): two
functions continuous on `closure Ω` with the circle mean value property on a bounded open set
`Ω` that agree on `frontier Ω` must agree everywhere on `closure Ω`. -/
theorem continuous_dirichlet_unique {Ω : Set ℂ} {u₁ u₂ : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hu₁_cont : ContinuousOn u₁ (closure Ω)) (hu₂_cont : ContinuousOn u₂ (closure Ω))
    (hu₁_harm : HasCircleMeanValueOn u₁ Ω) (hu₂_harm : HasCircleMeanValueOn u₂ Ω)
    (hbdr : Set.EqOn u₁ u₂ (frontier Ω)) :
    Set.EqOn u₁ u₂ (closure Ω) := by
  intro z hz
  have habs := abs_le_closure_of_abs_le_frontier (C := 0) hΩ hΩb (hu₁_cont.sub hu₂_cont)
    (hu₁_harm.sub hu₂_harm) (fun w hw ↦ by simp [hbdr hw]) z hz
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

/-- **Punctured-disk Dirichlet counterexample** (`meanvalue_c.tex` lines 610–614): on
`Ω = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}`, there is no continuous extension to `closure Ω` having the
circle mean value property on `Ω` with boundary values `0` on `‖z‖ = 1` and `1` at `0`. -/
theorem punctured_disk_dirichlet_no_extension :
    ¬ ∃ u : ℂ → ℝ,
      ContinuousOn u (closure {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}) ∧
      HasCircleMeanValueOn u {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1} ∧
      (∀ z : ℂ, ‖z‖ = 1 → u z = 0) ∧
      u 0 = 1 := by
  rintro ⟨u, hu_cont, hu_harm, hbdr1, hbdr0⟩
  let Ω : Set ℂ := {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < 1}
  have hcl_Ω : closure Ω = Metric.closedBall (0 : ℂ) 1 := by
    apply Subset.antisymm
    · exact isClosed_closedBall.closure_subset_iff.mpr fun z hz ↦ by
        simpa [Metric.mem_closedBall] using hz.2.le
    · intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hz
      by_cases hz0 : z = 0
      · subst hz0
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn' : ε⁻¹ < (n : ℝ) + 1 := by linarith [show 1 / ε = ε⁻¹ from one_div ε]
        refine ⟨(((n : ℝ) + 1)⁻¹ : ℝ), ⟨?_, ?_⟩, ?_⟩
        · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le)]
          exact inv_pos.mpr hn1
        · rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le)]
          exact inv_lt_one_of_one_lt₀ (by linarith [div_pos zero_lt_one hε])
        · rw [dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le)]
          exact (inv_lt_comm₀ hn1 hε).mpr hn'
      · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rcases eq_or_lt_of_le hz with h1 | hlt
        · rw [Metric.mem_closure_iff]
          intro ε hε
          let t : ℝ := max (1 / 2) (1 - ε / 2)
          have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have ht1 : t < 1 := max_lt (by norm_num) (by linarith)
          refine ⟨(t : ℂ) * z, ⟨?_, ?_⟩, ?_⟩
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, h1, mul_one]; exact ht0
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, h1, mul_one]; exact ht1
          · rw [dist_eq_norm]
            have hsub : z - (t : ℂ) * z = ((1 - t : ℝ) : ℂ) * z := by
              rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le),
              h1, mul_one]
            have : 1 - ε / 2 ≤ t := le_max_right _ _
            linarith
        · exact subset_closure ⟨hnorm_pos, hlt⟩
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) (hcl_Ω ▸ hu_cont)
  let M := max 1 (u zmax)
  have hu_le_M : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, u w ≤ M :=
    fun w hw ↦ (hzmax hw).trans (le_max_right _ _)
  have hlog_harm : HasCircleMeanValueOn (fun w : ℂ ↦ Real.log ‖w‖) ({0}ᶜ : Set ℂ) :=
    hasCircleMeanValueOn_of_harmonicOnNhd fun w hw ↦
      (analyticAt_id (𝕜 := ℂ) (z := w)).harmonicAt_log_norm hw
  have hu_nonpos_Ω : ∀ z ∈ Ω, u z ≤ 0 := by
    intro z hz
    have hlog_nonpos : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg z) hz.2.le
    let C : ℝ := -Real.log ‖z‖ + 1
    have hC_pos : 0 < C := by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let ε' := ε / C
    have hε' : 0 < ε' := div_pos hε hC_pos
    let r := min (‖z‖ / 2) (Real.exp (-M / ε') / 2)
    have hr_pos : 0 < r := lt_min (half_pos hz.1) (half_pos (Real.exp_pos _))
    have hr_lt_z : r < ‖z‖ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hz.1)
    have hr_lt_exp : r < Real.exp (-M / ε') :=
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (Real.exp_pos _))
    let Ar : Set ℂ := {w : ℂ | r < ‖w‖ ∧ ‖w‖ < 1}
    have hAr_open : IsOpen Ar :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hAr_bdd : Bornology.IsBounded Ar :=
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset fun w hw ↦ by
        simpa [Metric.mem_ball] using hw.2
    have hAr_cl_sub : closure Ar ⊆ {w : ℂ | r ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)).closure_subset_iff.mpr
          fun w hw ↦ ⟨hw.1.le, hw.2.le⟩
    have hAr_sub_Ω : Ar ⊆ Ω := fun w hw ↦ ⟨hr_pos.trans hw.1, hw.2⟩
    have hAr_cl_nonzero : closure Ar ⊆ ({0}ᶜ : Set ℂ) := by
      intro w hw h0
      rw [Set.mem_singleton_iff] at h0
      have hge := (hAr_cl_sub hw).1
      rw [h0, norm_zero] at hge
      linarith
    have hAr_cl_ball : closure Ar ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro w hw
      simpa [Metric.mem_closedBall] using (hAr_cl_sub hw).2
    let v : ℂ → ℝ := fun w ↦ u w + ε' * Real.log ‖w‖
    have hv_cont : ContinuousOn v (closure Ar) := by
      refine (hu_cont.mono (hcl_Ω ▸ hAr_cl_ball)).add (continuousOn_const.mul ?_)
      exact fun w hw ↦
        (Real.continuousAt_log
          (norm_ne_zero_iff.mpr (hAr_cl_nonzero hw))).comp_continuousWithinAt
            continuous_norm.continuousWithinAt
    have hv_harm : HasCircleMeanValueOn v Ar :=
      (hu_harm.mono hAr_sub_Ω).add
        ((hlog_harm.mono (hAr_sub_Ω.trans fun w hw h0 ↦ by
          rw [Set.mem_singleton_iff] at h0
          have hpos := hw.1
          rw [h0, norm_zero] at hpos
          exact lt_irrefl 0 hpos)).smul ε')
    have hv_fr : ∀ w ∈ frontier Ar, v w ≤ 0 := by
      intro w hw
      have hw_cl : r ≤ ‖w‖ ∧ ‖w‖ ≤ 1 := hAr_cl_sub hw.1
      rw [frontier, hAr_open.interior_eq] at hw
      have hw_not : ¬ (r < ‖w‖ ∧ ‖w‖ < 1) := hw.2
      by_cases hw1 : ‖w‖ = 1
      · dsimp [v]
        rw [hbdr1 w hw1, hw1, Real.log_one, mul_zero, add_zero]
      · have hwr : ‖w‖ = r := by
          by_contra hne
          exact hw_not ⟨lt_of_le_of_ne hw_cl.1 (Ne.symm hne), lt_of_le_of_ne hw_cl.2 hw1⟩
        dsimp [v]
        have hlog_lt : Real.log r < -M / ε' := (Real.log_lt_iff_lt_exp hr_pos).mpr hr_lt_exp
        have hmul : ε' * Real.log r < -M := by
          have := mul_lt_mul_of_pos_left hlog_lt hε'
          rwa [mul_div_cancel₀ _ hε'.ne'] at this
        have huw : u w ≤ M := hu_le_M w (hAr_cl_ball hw.1)
        rw [hwr]
        linarith
    have hv_z : v z ≤ 0 :=
      le_closure_of_le_frontier hAr_open hAr_bdd hv_cont hv_harm hv_fr z
        (subset_closure ⟨hr_lt_z, hz.2⟩)
    dsimp [v] at hv_z
    have hmul_le : ε' * (-Real.log ‖z‖) ≤ ε' * C :=
      mul_le_mul_of_nonneg_left (by linarith) hε'.le
    have hεC : ε' * C = ε := div_mul_cancel₀ _ hC_pos.ne'
    linarith
  have h0_cl : (0 : ℂ) ∈ closure Ω := by
    rw [hcl_Ω, Metric.mem_closedBall, dist_self]
    exact zero_le_one
  have hu0_le : u 0 ≤ 0 := by
    have htend : Tendsto u (𝓝[Ω] 0) (𝓝 (u 0)) :=
      (hu_cont 0 h0_cl).mono_left (nhdsWithin_mono 0 subset_closure)
    have hne : NeBot (𝓝[Ω] 0) := mem_closure_iff_nhdsWithin_neBot.mp h0_cl
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall hu_nonpos_Ω)
  linarith

/-- A `C²` surface patch `X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)` on `U` is **isothermal**
(`meanvalue_c.tex` lines 651–660) if `‖X_u‖² = ‖X_v‖² > 0` and `⟨X_u, X_v⟩ = 0` on `U`. -/
def IsIsothermalOn (X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ U,
    ‖fderiv ℝ X p (1, 0)‖ ^ 2 = ‖fderiv ℝ X p (0, 1)‖ ^ 2 ∧
      0 < ‖fderiv ℝ X p (1, 0)‖ ^ 2 ∧
      inner ℝ (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1)) = 0

/-- Definitional unfolding of `IsIsothermalOn`. -/
theorem isIsothermalOn_def {X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℝ)} :
    IsIsothermalOn X U ↔ ∀ p ∈ U,
      ‖fderiv ℝ X p (1, 0)‖ ^ 2 = ‖fderiv ℝ X p (0, 1)‖ ^ 2 ∧
        0 < ‖fderiv ℝ X p (1, 0)‖ ^ 2 ∧
        inner ℝ (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1)) = 0 := Iff.rfl

@[simp]
theorem isIsothermalOn_iff {X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℝ)} :
    IsIsothermalOn X U ↔ ∀ p ∈ U,
      ‖fderiv ℝ X p (1, 0)‖ ^ 2 = ‖fderiv ℝ X p (0, 1)‖ ^ 2 ∧
        0 < ‖fderiv ℝ X p (1, 0)‖ ^ 2 ∧
        inner ℝ (fderiv ℝ X p (1, 0)) (fderiv ℝ X p (0, 1)) = 0 := Iff.rfl

/-- For a `C²` isothermal parametrization `X` on an open set `U`, the Laplacian vector
`X_{uu} + X_{vv}` is orthogonal to both tangent basis vectors `X_u` and `X_v` at every `p ∈ U`. -/
theorem isothermal_laplacian_orthogonal_tangent
    {X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (hiso : IsIsothermalOn X U)
    {p : ℝ × ℝ} (hp : p ∈ U) :
    inner ℝ (iteratedFDeriv ℝ 2 X p ![(1, 0), (1, 0)] +
        iteratedFDeriv ℝ 2 X p ![(0, 1), (0, 1)]) (fderiv ℝ X p (1, 0)) = 0 ∧
      inner ℝ (iteratedFDeriv ℝ 2 X p ![(1, 0), (1, 0)] +
        iteratedFDeriv ℝ 2 X p ![(0, 1), (0, 1)]) (fderiv ℝ X p (0, 1)) = 0 := by
  have hXp : ContDiffAt ℝ 2 X p := hX.contDiffAt (hU.mem_nhds hp)
  have hcont_nhds : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 X q :=
    (hU.eventually_mem hp).mono fun q hq ↦ hX.contDiffAt (hU.mem_nhds hq)
  have hfderiv_diff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (fderiv ℝ X) q :=
    hcont_nhds.mono fun q hq ↦ (hq.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h_dir_diff : ∀ v : ℝ × ℝ, ∀ᶠ q in 𝓝 p,
      HasFDerivAt (fun r ↦ fderiv ℝ X r v) ((fderiv ℝ (fderiv ℝ X) q).flip v) q := fun v ↦
    hfderiv_diff.mono fun q hq ↦
      (hq.hasFDerivAt.clm_apply (hasFDerivAt_const v q)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ by simp [ContinuousLinearMap.flip_apply])
  have hsymm : fderiv ℝ (fderiv ℝ X) p (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ X) p (1, 0) (0, 1) :=
    hXp.isSymmSndFDerivAt (by norm_num) (0, 1) (1, 0)
  have h1 : (fun q ↦ inner ℝ (fderiv ℝ X q (1, 0)) (fderiv ℝ X q (1, 0))) =ᶠ[𝓝 p]
      (fun q ↦ inner ℝ (fderiv ℝ X q (0, 1)) (fderiv ℝ X q (0, 1))) :=
    (hU.eventually_mem hp).mono fun q hq ↦ by
      dsimp only; rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; exact (hiso q hq).1
  have h2 : (fun q ↦ inner ℝ (fderiv ℝ X q (1, 0)) (fderiv ℝ X q (0, 1))) =ᶠ[𝓝 p] 0 :=
    (hU.eventually_mem hp).mono fun q hq ↦ (hiso q hq).2.2
  have hd_u_norm := ((h_dir_diff (1, 0)).self_of_nhds).inner ℝ ((h_dir_diff (1, 0)).self_of_nhds)
  have hd_v_norm := ((h_dir_diff (0, 1)).self_of_nhds).inner ℝ ((h_dir_diff (0, 1)).self_of_nhds)
  have hd_uv := ((h_dir_diff (1, 0)).self_of_nhds).inner ℝ ((h_dir_diff (0, 1)).self_of_nhds)
  have heq_norm_fderiv := (hd_v_norm.congr_of_eventuallyEq h1).unique hd_u_norm
  have heq_uv_fderiv := (hd_uv.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (0 : ℝ) p)
  have h_norm_dir : ∀ v : ℝ × ℝ,
      inner ℝ (fderiv ℝ (fderiv ℝ X) p v (0, 1)) (fderiv ℝ X p (0, 1)) =
        inner ℝ (fderiv ℝ (fderiv ℝ X) p v (1, 0)) (fderiv ℝ X p (1, 0)) := by
    intro v
    have h := DFunLike.congr_fun heq_norm_fderiv v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.flip_apply] at h
    rw [real_inner_comm _ ((fderiv ℝ X p) (0, 1)),
      real_inner_comm _ ((fderiv ℝ X p) (1, 0))] at h
    linarith
  have h_uv_dir : ∀ v : ℝ × ℝ,
      inner ℝ (fderiv ℝ (fderiv ℝ X) p v (1, 0)) (fderiv ℝ X p (0, 1)) +
        inner ℝ (fderiv ℝ (fderiv ℝ X) p v (0, 1)) (fderiv ℝ X p (1, 0)) = 0 := by
    intro v
    have h := DFunLike.congr_fun heq_uv_fderiv v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.flip_apply, zero_apply] at h
    rw [real_inner_comm _ ((fderiv ℝ X p) (1, 0))] at h
    linarith
  have h_u := h_norm_dir (1, 0)
  have h_v := h_uv_dir (0, 1)
  have h_v2 := h_norm_dir (0, 1)
  have h_u2 := h_uv_dir (1, 0)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · rw [inner_add_left, ← h_u, ← hsymm]; linarith
  · rw [inner_add_left, h_v2, hsymm]; linarith

private theorem fderiv_fderiv_apply_diag {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} {z : E} (hg : ContDiffAt ℝ 2 g z) (u : E) :
    fderiv ℝ (fderiv ℝ g) z u u = fderiv ℝ (fun w ↦ fderiv ℝ g w u) z u := by
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hd : HasFDerivAt (fun w ↦ fderiv ℝ g w u) ((fderiv ℝ (fderiv ℝ g) z).flip u) z :=
    (hdiff2.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.flip_apply])
  rw [hd.fderiv]
  simp [ContinuousLinearMap.flip_apply]

private theorem clm_comp_iteratedFDeriv_two {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {g : E → F} {p : E} (hg : ContDiffAt ℝ 2 g p) (u v : E) :
    iteratedFDeriv ℝ 2 (fun q ↦ L (g q)) p ![u, v] = L (iteratedFDeriv ℝ 2 g p ![u, v]) := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcont_nhds : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 g q := hg.eventually (by norm_num)
  have h1 : ∀ᶠ q in 𝓝 p, fderiv ℝ (fun r ↦ L (g r)) q = L.comp (fderiv ℝ g q) :=
    hcont_nhds.mono fun q hq ↦
      (L.hasFDerivAt.comp q (hq.differentiableAt (by norm_num)).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fderiv ℝ (fun r ↦ L (g r))) p =
      fderiv ℝ (fun q ↦ L.comp (fderiv ℝ g q)) p := Filter.EventuallyEq.fderiv_eq h1
  have hdiff_fg : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h3 : HasFDerivAt (fun q ↦ L.comp (fderiv ℝ g q))
      ((ContinuousLinearMap.compL ℝ E F G L).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
    (ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp p hdiff_fg.hasFDerivAt
  rw [h2, h3.fderiv]
  simp

private theorem cle_comp_right_iteratedFDeriv_two {E E' F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] E') {g : E' → F} {z : E} (hg : ContDiffAt ℝ 2 g (e z)) (u : E) :
    iteratedFDeriv ℝ 2 (g ∘ e) z ![u, u] = iteratedFDeriv ℝ 2 g (e z) ![e u, e u] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcont_nhds : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 g (e w) :=
    e.continuous.continuousAt.eventually (hg.eventually (by norm_num))
  have h1 : ∀ᶠ w in 𝓝 z, fderiv ℝ (g ∘ e) w u = fderiv ℝ g (e w) (e u) :=
    hcont_nhds.mono fun w hw ↦ by
      rw [((hw.differentiableAt (by norm_num)).hasFDerivAt.comp w e.hasFDerivAt).fderiv]; simp
  have hdiff_fg : DifferentiableAt ℝ (fderiv ℝ g) (e z) :=
    (hg.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h_dir : HasFDerivAt (fun q ↦ fderiv ℝ g q (e u))
      ((fderiv ℝ (fderiv ℝ g) (e z)).flip (e u)) (e z) :=
    (hdiff_fg.hasFDerivAt.clm_apply (hasFDerivAt_const (e u) (e z))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [ContinuousLinearMap.flip_apply])
  have h_comp : HasFDerivAt (fun w ↦ fderiv ℝ g (e w) (e u))
      (((fderiv ℝ (fderiv ℝ g) (e z)).flip (e u)).comp (e : E →L[ℝ] E')) z :=
    h_dir.comp z e.hasFDerivAt
  rw [fderiv_fderiv_apply_diag (hg.comp z e.contDiff.contDiffAt) u,
    Filter.EventuallyEq.fderiv_eq h1, h_comp.fderiv]
  simp [ContinuousLinearMap.flip_apply]

/-- **Isothermal minimal surface criterion** (`meanvalue_c.tex` lines 662–665, citing Osserman
Lemma 4.2): for a `C²` isothermal parametrization `X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)` on
open `U`, the Laplacian vector `X_{uu} + X_{vv}` vanishes on `U` iff each coordinate function
`X · k` (`k : Fin 3`) satisfies `(X · k)_{uu} + (X · k)_{vv} = 0` on `U`. -/
theorem isothermal_minimal_iff_harmonic
    {X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (_hiso : IsIsothermalOn X U) :
    (∀ p ∈ U,
        iteratedFDeriv ℝ 2 X p ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 X p ![(0, 1), (0, 1)] = 0) ↔
      (∀ k : Fin 3, ∀ p ∈ U,
        iteratedFDeriv ℝ 2 (fun q ↦ X q k) p ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 (fun q ↦ X q k) p ![(0, 1), (0, 1)] = 0) := by
  have hproj : ∀ (k : Fin 3) {p : ℝ × ℝ} (hp : p ∈ U) (v : ℝ × ℝ),
      iteratedFDeriv ℝ 2 (fun q ↦ X q k) p ![v, v] =
        (iteratedFDeriv ℝ 2 X p ![v, v]) k := fun k _ hp v ↦
    clm_comp_iteratedFDeriv_two (EuclideanSpace.proj k) (hX.contDiffAt (hU.mem_nhds hp)) v v
  constructor
  · intro h k p hp
    rw [hproj k hp, hproj k hp]
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w k) (h p hp)
  · intro h p hp
    ext k
    have hk := h k p hp
    rw [hproj k hp, hproj k hp] at hk
    simpa using hk

/-- **Isothermal minimal surface criterion in `InnerProductSpace.HarmonicOnNhd` form**: under
the isometric identification `z ↦ (z.re, z.im)` of `ℂ` with `ℝ²`, `X_{uu} + X_{vv} = 0` on `U`
holds iff each coordinate `z ↦ X (z.re, z.im) k` is `HarmonicOnNhd` on the preimage of `U`. -/
theorem isothermal_minimal_iff_harmonicOnNhd
    {X : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 2 X U) (_hiso : IsIsothermalOn X U) :
    (∀ p ∈ U,
        iteratedFDeriv ℝ 2 X p ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 X p ![(0, 1), (0, 1)] = 0) ↔
      (∀ k : Fin 3, InnerProductSpace.HarmonicOnNhd
        (fun z : ℂ ↦ X (z.re, z.im) k) ((fun z : ℂ ↦ (z.re, z.im)) ⁻¹' U)) := by
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  have he1 : e 1 = (1, 0) := by ext <;> simp [e]
  have heI : e Complex.I = (0, 1) := by ext <;> simp [e]
  have hpre_open : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hcomp_cont : ContDiffOn ℝ 2 (X ∘ e) (e ⁻¹' U) :=
    hX.comp e.contDiff.contDiffOn (fun _ hz ↦ hz)
  have hlap_eq : ∀ {z : ℂ} (hz : z ∈ e ⁻¹' U),
      (Δ (X ∘ e)) z =
        iteratedFDeriv ℝ 2 X (e z) ![(1, 0), (1, 0)] +
          iteratedFDeriv ℝ 2 X (e z) ![(0, 1), (0, 1)] := by
    intro z hz
    have hXz : ContDiffAt ℝ 2 X (e z) := hX.contDiffAt (hU.mem_nhds hz)
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only
    rw [cle_comp_right_iteratedFDeriv_two e hXz 1,
      cle_comp_right_iteratedFDeriv_two e hXz Complex.I, he1, heI]
  have hX_harm_iff :
      (∀ p ∈ U,
          iteratedFDeriv ℝ 2 X p ![(1, 0), (1, 0)] +
            iteratedFDeriv ℝ 2 X p ![(0, 1), (0, 1)] = 0) ↔
        InnerProductSpace.HarmonicOnNhd (X ∘ e) (e ⁻¹' U) := by
    constructor
    · intro h z hz
      refine ⟨hcomp_cont.contDiffAt (hpre_open.mem_nhds hz), ?_⟩
      filter_upwards [hpre_open.mem_nhds hz] with w hw
      rw [Pi.zero_apply, hlap_eq hw]
      exact h (e w) hw
    · intro h p hp
      have hz : e.symm p ∈ e ⁻¹' U := by simp [hp]
      have hlap0 : (Δ (X ∘ e)) (e.symm p) = 0 :=
        (h (e.symm p) hz).2.self_of_nhds
      rw [hlap_eq hz, e.apply_symm_apply] at hlap0
      exact hlap0
  rw [hX_harm_iff]
  constructor
  · intro h k
    exact h.comp_CLM (EuclideanSpace.proj k)
  · intro h
    let sk : Fin 3 → (ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun k ↦
      (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k (1 : ℝ))
    have hsum_fn : (X ∘ e) =
        (fun w : ℂ ↦ sk 0 (X (e w) 0)) +
          ((fun w : ℂ ↦ sk 1 (X (e w) 1)) + (fun w : ℂ ↦ sk 2 (X (e w) 2))) := by
      ext w j
      fin_cases j <;> simp [sk]
    rw [hsum_fn]
    exact ((h 0).comp_CLM (sk 0)).add (((h 1).comp_CLM (sk 1)).add ((h 2).comp_CLM (sk 2)))

/-! ### Section 9: Uniform Boundary Approximation -/

/-- **Uniform boundary approximation for the continuous Dirichlet problem** (`meanvalue_c.tex`
Section 9, lines 778–788): if `(fₙ)` is a sequence of continuous functions on `closure Ω` with
the circle mean value property on a bounded open set `Ω ⊆ ℂ` converging uniformly on `frontier Ω`
to `f₀`, then `(fₙ)` is uniformly Cauchy on `closure Ω` and converges uniformly on `closure Ω`
to a continuous function `f` having the circle mean value property on `Ω` and extending `f₀`. -/
theorem uniform_dirichlet_limit_of_boundary_approx {Ω : Set ℂ} {fₙ : ℕ → ℂ → ℝ} {f₀ : ℂ → ℝ}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hcont : ∀ n : ℕ, ContinuousOn (fₙ n) (closure Ω))
    (hharm : ∀ n : ℕ, HasCircleMeanValueOn (fₙ n) Ω)
    (hbdr : TendstoUniformlyOn fₙ f₀ atTop (frontier Ω)) :
    UniformCauchySeqOn fₙ atTop (closure Ω) ∧
      ∃ f : ℂ → ℝ,
        TendstoUniformlyOn fₙ f atTop (closure Ω) ∧
        ContinuousOn f (closure Ω) ∧
        HasCircleMeanValueOn f Ω ∧
        Set.EqOn f f₀ (frontier Ω) := by
  have hcauchy_fr : UniformCauchySeqOn fₙ atTop (frontier Ω) :=
    hbdr.uniformCauchySeqOn
  have hcauchy_cl : UniformCauchySeqOn fₙ atTop (closure Ω) := by
    rw [Metric.uniformCauchySeqOn_iff] at hcauchy_fr ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy_fr ε hε
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    rw [Real.dist_eq]
    have hfr_comp : IsCompact (frontier Ω) :=
      hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ > 0, ∀ w ∈ frontier Ω, |fₙ m w - fₙ n w| ≤ ε - δ := by
      by_cases hemp : (frontier Ω).Nonempty
      · obtain ⟨w₀, hw₀_fr, hw₀_max⟩ := hfr_comp.exists_isMaxOn hemp
          (((hcont m).sub (hcont n)).mono frontier_subset_closure).abs
        have hlt : |fₙ m w₀ - fₙ n w₀| < ε := by
          simpa [Real.dist_eq] using hN m hm n hn w₀ hw₀_fr
        refine ⟨(ε - |fₙ m w₀ - fₙ n w₀|) / 2, half_pos (sub_pos.mpr hlt), fun w hw ↦ ?_⟩
        have hle : |fₙ m w - fₙ n w| ≤ |fₙ m w₀ - fₙ n w₀| := hw₀_max hw
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hemp
        exact ⟨ε / 2, half_pos hε, fun w hw ↦ by simp [hemp] at hw⟩
    have habs := abs_le_closure_of_abs_le_frontier hΩ hΩb ((hcont m).sub (hcont n))
      ((hharm m).sub (hharm n)) hδ z hz
    dsimp at habs
    linarith
  let f : ℂ → ℝ := fun z ↦ limUnder atTop (fun n ↦ fₙ n z)
  have hpt : ∀ z ∈ closure Ω, Tendsto (fun n ↦ fₙ n z) atTop (𝓝 (f z)) := by
    intro z hz
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy_cl.cauchySeq hz))
  have hunif : TendstoUniformlyOn fₙ f atTop (closure Ω) :=
    hcauchy_cl.tendstoUniformlyOn_of_tendsto hpt
  have hf_cont : ContinuousOn f (closure Ω) :=
    hunif.continuousOn (Eventually.of_forall hcont).frequently
  have hf_bdr : Set.EqOn f f₀ (frontier Ω) := fun z hz ↦
    tendsto_nhds_unique (hpt z (frontier_subset_closure hz)) (hbdr.tendsto_at hz)
  have hf_harm : HasCircleMeanValueOn f Ω := by
    refine ⟨hf_cont.mono subset_closure, fun P hP r hr hsub ↦ ?_⟩
    have hsphere_cl : Metric.sphere P r ⊆ closure Ω :=
      Metric.sphere_subset_closedBall.trans (hsub.trans subset_closure)
    have hunif_sph : TendstoUniformlyOn fₙ f atTop (Metric.sphere P r) :=
      hunif.mono hsphere_cl
    have hlim_avg : Tendsto (fun n ↦ Real.circleAverage (fₙ n) P r) atTop
        (𝓝 (Real.circleAverage f P r)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_sph (ε / 2) (half_pos hε))
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [Real.dist_eq]
      have hci1 : CircleIntegrable (fₙ n) P r :=
        circleIntegrable_of_continuousOn_closedBall ((hcont n).mono subset_closure) hr hsub
      have hci2 : CircleIntegrable f P r :=
        circleIntegrable_of_continuousOn_closedBall (hf_cont.mono subset_closure) hr hsub
      calc
        |Real.circleAverage (fₙ n) P r - Real.circleAverage f P r| =
            |Real.circleAverage (fun z ↦ fₙ n z - f z) P r| := by
          rw [Real.circleAverage_fun_sub hci1 hci2]
        _ ≤ Real.circleAverage (fun z ↦ |fₙ n z - f z|) P r :=
          Real.abs_circleAverage_le_circleAverage_abs
        _ ≤ Real.circleAverage (fun _ ↦ ε / 2) P r := by
          refine Real.circleAverage_mono
            (circleIntegrable_of_continuousOn_closedBall
              ((hcont n).sub hf_cont |>.abs.mono subset_closure) hr hsub)
            ((continuousOn_const (c := ε / 2)).circleIntegrable hr.le) fun z hz ↦ ?_
          rw [abs_of_pos hr] at hz
          have := hN n hn z hz
          rw [Real.dist_eq, abs_sub_comm] at this
          exact this.le
        _ = ε / 2 := Real.circleAverage_const (ε / 2) P r
        _ < ε := half_lt_self hε
    have hlim_pt : Tendsto (fun n ↦ fₙ n P) atTop (𝓝 (f P)) := hpt P (subset_closure hP)
    have heq_seq : (fun n ↦ Real.circleAverage (fₙ n) P r) = (fun n ↦ fₙ n P) := by
      ext n; exact (hharm n).2 P hP r hr hsub
    rw [heq_seq] at hlim_avg
    exact tendsto_nhds_unique hlim_avg hlim_pt
  exact ⟨hcauchy_cl, f, hunif, hf_cont, hf_harm, hf_bdr⟩

/-! ### Section 11: The Krein–Milman Theorem -/

/-- **Extreme point characterization via convex hulls** (`meanvalue_c.tex` Section 11, lines
931–933): a point `P` in a convex set `K` is an extreme point of `K` if and only if whenever `P`
lies in the convex hull of a subset `S ⊆ K`, we have `P ∈ S`. -/
theorem mem_extremePoints_iff_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) (P : E) :
    P ∈ K.extremePoints ℝ ↔ P ∈ K ∧ ∀ S : Set E, S ⊆ K → P ∈ convexHull ℝ S → P ∈ S := by
  rw [hK.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff, Set.mem_sdiff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hnot S hSK hPS
    by_contra hPS'
    have hsub : S ⊆ K \ {P} := fun x hx ↦ ⟨hSK hx, fun hxP ↦ hPS' (hxP ▸ hx)⟩
    exact hnot (convexHull_mono hsub hPS)
  · intro hall hmem
    have := hall (K \ {P}) Set.sdiff_subset hmem
    exact this.2 rfl

private theorem linearFunctional_nonpos_of_extremePoints_zero
    {α : Type*} {K : Set (α → ℝ)} (hK_comp : IsCompact K)
    (L : (α → ℝ) →L[ℝ] ℝ) (hext0 : ∀ e ∈ K.extremePoints ℝ, L e = 0)
    {f : α → ℝ} (hf : f ∈ K) : L f ≤ 0 := by
  obtain ⟨m, hmK, hm_max⟩ := hK_comp.exists_isMaxOn ⟨f, hf⟩ L.continuous.continuousOn
  let Kmax : Set (α → ℝ) := {h ∈ K | L h = L m}
  have hKmax_comp : IsCompact Kmax :=
    hK_comp.inter_right (isClosed_singleton.preimage L.continuous)
  obtain ⟨e, he_max⟩ := hKmax_comp.extremePoints_nonempty ⟨m, hmK, rfl⟩
  have hK_ext_Kmax : IsExtreme ℝ K Kmax := by
    refine ⟨fun _ h ↦ h.1, fun x₁ hx₁ x₂ hx₂ z hz hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have h1 : L x₁ ≤ L m := hm_max hx₁
    have h2 : L x₂ ≤ L m := hm_max hx₂
    have hcomb : a * L x₁ + b * L x₂ = L m := by
      simpa [map_add, map_smul, smul_eq_mul] using hz.2
    have hLx₁ : L x₁ = L m := by
      by_contra hne
      have hlt : L x₁ < L m := lt_of_le_of_ne h1 hne
      have : a * L x₁ + b * L x₂ < a * L m + b * L m := by nlinarith
      have : a * L m + b * L m = L m := by linear_combination L m * hab
      linarith
    exact ⟨hx₁, hLx₁⟩
  have heK_ext : e ∈ K.extremePoints ℝ :=
    hK_ext_Kmax.extremePoints_subset_extremePoints he_max
  have hmL0 : L m = 0 := he_max.1.2.symm.trans (hext0 e heK_ext)
  exact (hm_max hf).trans hmL0.le

/-- **Invariance of shift-averaging compact convex families via Krein–Milman** (`meanvalue_c.tex`
Section 11, lines 934–947): if `K : Set (α → ℝ)` is compact and convex, preserved by a family of
transformations `T : ι → (α → α)`, and every non-invariant `f ∈ K` lies in the open segment
between two distinct translates `f ∘ T i` and `f ∘ T j`, then every `f ∈ K` is invariant under
all `T i`. -/
theorem const_of_shift_invariant_meanValue_compact_convex
    {α ι : Type*} {K : Set (α → ℝ)} {T : ι → (α → α)}
    (hK_comp : IsCompact K) (_hK_conv : Convex ℝ K)
    (hK_inv : ∀ f ∈ K, ∀ i : ι, (fun x ↦ f (T i x)) ∈ K)
    (hK_avg : ∀ f ∈ K, (∃ i : ι, (fun x ↦ f (T i x)) ≠ f) →
      ∃ i j : ι, (fun x ↦ f (T i x)) ≠ (fun x ↦ f (T j x)) ∧
        f ∈ openSegment ℝ (fun x ↦ f (T i x)) (fun x ↦ f (T j x))) :
    ∀ f ∈ K, ∀ i : ι, ∀ x : α, f (T i x) = f x := by
  have hext_inv : ∀ e ∈ K.extremePoints ℝ, ∀ i : ι, (fun x ↦ e (T i x)) = e := by
    intro e he
    by_contra! hnot
    obtain ⟨heK, he_ext⟩ := mem_extremePoints.mp he
    obtain ⟨i, j, hij, hseg⟩ := hK_avg e heK hnot
    have h1 := he_ext (fun x ↦ e (T i x)) (hK_inv e heK i)
      (fun x ↦ e (T j x)) (hK_inv e heK j) hseg
    exact hij (h1.1.trans h1.2.symm)
  intro f hf i x
  let L : (α → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) (T i x) -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : α ↦ ℝ) x
  have hext0 : ∀ e ∈ K.extremePoints ℝ, L e = 0 := fun e he ↦ by
    change e (T i x) - e x = 0; rw [congrFun (hext_inv e he i) x, sub_self]
  have h1 := linearFunctional_nonpos_of_extremePoints_zero hK_comp L hext0 hf
  have h2 := linearFunctional_nonpos_of_extremePoints_zero hK_comp (-L)
    (fun e he ↦ by simp [hext0 e he]) hf
  change f (T i x) - f x ≤ 0 at h1
  change -(f (T i x) - f x) ≤ 0 at h2
  linarith

end Papers.arxiv_2502_17471
