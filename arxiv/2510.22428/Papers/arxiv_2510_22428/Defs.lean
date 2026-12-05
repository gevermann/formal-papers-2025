module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent E. Coll, Jr. and Lee B. Whitt,
   "Self-Generated Measures and the Centroid Rigidity of Power Laws", arXiv:2510.22428,
   https://arxiv.org/abs/2510.22428. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22428/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Setup and Probabilistic Reformulation for Geometric Scaling

Core definitions, subgraph centroid formulas, scale-free moments, rescaled shape identities,
and self-generated probability measures from Sections 2–3 of Vincent E. Coll, Jr. and
Lee B. Whitt, *"Self-Generated Measures and the Centroid Rigidity of Power Laws"*
(`arXiv:2510.22428`).

## Main declarations
- `fnF`, `fnH`, `fnG`: primitives $F(a) = \int_0^a f$, $H(a) = \int_0^a x f(x)\,dx$,
  and $G(a) = \int_0^a f(x)^2\,dx$.
- `xBar`, `yBar`: subgraph centroid coordinates $\bar x(a)$ and $\bar y(a)$.
- `rescaledShape`, `elasticity`: rescaled shape $g_a(s) = f(as)/f(a)$ and elasticity
  $E(x) = x f'(x) / f(x)$.
- `normMomentA`, `normMomentB`, `normMomentC`, `theta`, `quadNormalizerD`: scale-free
  moments $A(a), B(a), C(a)$, dimensionless centroid abscissa $\theta(a) = B(a)/A(a)$,
  and quadratic normalizer $D(a) = \int_0^1 (s - \theta(a))^2 g_a(s)\,ds$.
- `HasGeometricScaling`, `HasScaleFreeGSP`, `powerLawLambda`: the Geometric Scaling
  Property $\bar y(a) = \lambda f(\bar x(a))$, its scale-free form, and the power-law
  scaling constant $\lambda(p)$.
- `selfGenMeasure`, `scaleFreeMeasure`: self-generated probability measures $\mu_a$ on
  $[0, a]$ and $\nu_a$ on $[0, 1]$, together with expectation formulas and equivalence with GSP.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2510_22428

/-- Primitive $F(a) = \int_0^a f(x)\,dx$ of a real function. -/
noncomputable def fnF (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, f x

/-- First-moment primitive $H(a) = \int_0^a x f(x)\,dx$ of a real function. -/
noncomputable def fnH (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, x * f x

/-- Second-power primitive $G(a) = \int_0^a f(x)^2\,dx$ of a real function. -/
noncomputable def fnG (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..a, f x ^ 2

/-- Subgraph centroid abscissa $\bar x(a) = H(a) / F(a)$ on $[0, a]$. -/
noncomputable def xBar (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  fnH f a / fnF f a

/-- Subgraph centroid height $\bar y(a) = G(a) / (2 F(a))$ on $[0, a]$. -/
noncomputable def yBar (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  fnG f a / (2 * fnF f a)

/-- Rescaled shape profile $g_a(s) = f(as) / f(a)$ at scale $a > 0$. -/
noncomputable def rescaledShape (f : ℝ → ℝ) (a s : ℝ) : ℝ :=
  f (a * s) / f a

/-- Elasticity (logarithmic derivative) $E(x) = x f'(x) / f(x)$. -/
noncomputable def elasticity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x * deriv f x / f x

/-- Zeroth normalized moment $A(a) = \int_0^1 g_a(s)\,ds$. -/
noncomputable def normMomentA (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, rescaledShape f a s

/-- First normalized moment $B(a) = \int_0^1 s\,g_a(s)\,ds$. -/
noncomputable def normMomentB (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, s * rescaledShape f a s

/-- Second normalized moment $C(a) = \int_0^1 g_a(s)^2\,ds$. -/
noncomputable def normMomentC (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, rescaledShape f a s ^ 2

/-- Scale-free centroid abscissa $\theta(a) = B(a) / A(a)$. -/
noncomputable def theta (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  normMomentB f a / normMomentA f a

/-- Quadratic weight normalizer $D(a) = \int_0^1 (s - \theta(a))^2 g_a(s)\,ds$. -/
noncomputable def quadNormalizerD (f : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, (s - theta f a) ^ 2 * rescaledShape f a s

/-- The Geometric Scaling Property $\bar y(a) = \lambda f(\bar x(a))$ for all $a > 0$. -/
def HasGeometricScaling (f : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∀ a > 0, yBar f a = lam * f (xBar f a)

/-- Scale-free Geometric Scaling Property $\frac{1}{2} \frac{C(a)}{A(a)} = \lambda g_a(\theta(a))$
for all $a > 0$. -/
def HasScaleFreeGSP (f : ℝ → ℝ) (lam : ℝ) : Prop :=
  ∀ a > 0, (1 / 2 : ℝ) * (normMomentC f a / normMomentA f a) =
    lam * rescaledShape f a (theta f a)

/-- Power-law scaling constant $\lambda(p) = \frac{p+1}{2(2p+1)} \left(\frac{p+2}{p+1}\right)^p$. -/
noncomputable def powerLawLambda (p : ℝ) : ℝ :=
  ((p + 1) / (2 * (2 * p + 1))) * ((p + 2) / (p + 1)) ^ p

/-- Self-generated probability measure $\mu_a$ on $[0, a]$ with density $f(x) / F(a)$. -/
noncomputable def selfGenMeasure (f : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 a)).withDensity (fun x ↦ ENNReal.ofReal (f x / fnF f a))

/-- Scale-free self-generated probability measure $\nu_a$ on $[0, 1]$ with density
$g_a(s) / A(a)$. -/
noncomputable def scaleFreeMeasure (f : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity
    (fun s ↦ ENNReal.ofReal (rescaledShape f a s / normMomentA f a))

theorem fnF_def (f : ℝ → ℝ) (a : ℝ) : fnF f a = ∫ x in (0 : ℝ)..a, f x := rfl
theorem fnH_def (f : ℝ → ℝ) (a : ℝ) : fnH f a = ∫ x in (0 : ℝ)..a, x * f x := rfl
theorem fnG_def (f : ℝ → ℝ) (a : ℝ) : fnG f a = ∫ x in (0 : ℝ)..a, f x ^ 2 := rfl
theorem xBar_def (f : ℝ → ℝ) (a : ℝ) : xBar f a = fnH f a / fnF f a := rfl
theorem yBar_def (f : ℝ → ℝ) (a : ℝ) : yBar f a = fnG f a / (2 * fnF f a) := rfl

theorem rescaledShape_def (f : ℝ → ℝ) (a s : ℝ) :
    rescaledShape f a s = f (a * s) / f a := rfl

theorem elasticity_def (f : ℝ → ℝ) (x : ℝ) :
    elasticity f x = x * deriv f x / f x := rfl

theorem normMomentA_def (f : ℝ → ℝ) (a : ℝ) :
    normMomentA f a = ∫ s in (0 : ℝ)..1, rescaledShape f a s := rfl

theorem normMomentB_def (f : ℝ → ℝ) (a : ℝ) :
    normMomentB f a = ∫ s in (0 : ℝ)..1, s * rescaledShape f a s := rfl

theorem normMomentC_def (f : ℝ → ℝ) (a : ℝ) :
    normMomentC f a = ∫ s in (0 : ℝ)..1, rescaledShape f a s ^ 2 := rfl

theorem theta_def (f : ℝ → ℝ) (a : ℝ) :
    theta f a = normMomentB f a / normMomentA f a := rfl

theorem quadNormalizerD_def (f : ℝ → ℝ) (a : ℝ) :
    quadNormalizerD f a = ∫ s in (0 : ℝ)..1, (s - theta f a) ^ 2 * rescaledShape f a s := rfl

theorem hasGeometricScaling_def (f : ℝ → ℝ) (lam : ℝ) :
    HasGeometricScaling f lam ↔ ∀ a > 0, yBar f a = lam * f (xBar f a) := Iff.rfl

theorem hasScaleFreeGSP_def (f : ℝ → ℝ) (lam : ℝ) :
    HasScaleFreeGSP f lam ↔
      ∀ a > 0, (1 / 2 : ℝ) * (normMomentC f a / normMomentA f a) =
        lam * rescaledShape f a (theta f a) := Iff.rfl

theorem powerLawLambda_def (p : ℝ) :
    powerLawLambda p = ((p + 1) / (2 * (2 * p + 1))) * ((p + 2) / (p + 1)) ^ p := rfl

theorem selfGenMeasure_def (f : ℝ → ℝ) (a : ℝ) :
    selfGenMeasure f a =
      (volume.restrict (Icc 0 a)).withDensity (fun x ↦ ENNReal.ofReal (f x / fnF f a)) := rfl

theorem scaleFreeMeasure_def (f : ℝ → ℝ) (a : ℝ) :
    scaleFreeMeasure f a =
      (volume.restrict (Icc 0 1)).withDensity
        (fun s ↦ ENNReal.ofReal (rescaledShape f a s / normMomentA f a)) := rfl

@[simp]
theorem fnF_zero (f : ℝ → ℝ) : fnF f 0 = 0 := by
  simp [fnF_def]

@[simp]
theorem fnH_zero (f : ℝ → ℝ) : fnH f 0 = 0 := by
  simp [fnH_def]

@[simp]
theorem fnG_zero (f : ℝ → ℝ) : fnG f 0 = 0 := by
  simp [fnG_def]

@[simp]
theorem rescaledShape_one {f : ℝ → ℝ} {a : ℝ} (hfa : f a ≠ 0) :
    rescaledShape f a 1 = 1 := by
  simp [rescaledShape_def, hfa]

private noncomputable def zeroExt (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then f x else 0

private lemma continuousOn_zeroExt {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContinuousOn (zeroExt f) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · have hz : zeroExt f 0 = 0 := by simp [zeroExt]
    rw [ContinuousWithinAt, hz]
    have h_ins : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
      ext y
      simp [le_iff_eq_or_lt, eq_comm]
    rw [h_ins, nhdsWithin_insert, tendsto_sup]
    refine ⟨(tendsto_pure_nhds (zeroExt f) 0).mono_right (le_of_eq (congrArg 𝓝 hz)), ?_⟩
    exact h0.congr'
      (eventually_nhdsWithin_of_forall fun y (hy : 0 < y) ↦ by simp [zeroExt, hy])
  · have h_eq : zeroExt f =ᶠ[nhds x] f := by
      filter_upwards [isOpen_Ioi.mem_nhds hx_pos] with y (hy : 0 < y)
      simp [zeroExt, hy]
    exact (hc.continuousAt (isOpen_Ioi.mem_nhds hx_pos)).congr_of_eventuallyEq
      h_eq |>.continuousWithinAt

private lemma primitive_props_of_continuousOn_zeroExt {h : ℝ → ℝ}
    (hc : ContinuousOn (zeroExt h) (Ici 0)) :
    (∀ a ≥ 0, IntervalIntegrable h volume 0 a) ∧
    (∀ a ≥ 0, (∫ x in (0 : ℝ)..a, h x) = ∫ x in (0 : ℝ)..a, zeroExt h x) ∧
    ContinuousOn (fun a ↦ ∫ x in (0 : ℝ)..a, h x) (Ici 0) ∧
    (∀ a > 0, HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, h t) (h a) a) := by
  have h_int_ze : ∀ a ≥ 0, IntervalIntegrable (zeroExt h) volume 0 a :=
    fun a ha ↦ (hc.mono (uIcc_of_le ha ▸ Icc_subset_Ici_self)).intervalIntegrable
  have h_uIoo : ∀ a ≥ 0, EqOn (zeroExt h) h (uIoo 0 a) := by
    intro a ha x hx
    rw [uIoo_of_le ha] at hx
    simp [zeroExt, hx.1]
  have h_ae_eq : ∀ a ≥ 0,
      (∫ x in (0 : ℝ)..a, h x) = ∫ x in (0 : ℝ)..a, zeroExt h x :=
    fun a ha ↦ (intervalIntegral.integral_congr_uIoo (h_uIoo a ha)).symm
  have h_int : ∀ a ≥ 0, IntervalIntegrable h volume 0 a :=
    fun a ha ↦ (h_int_ze a ha).congr_uIoo (h_uIoo a ha)
  have h_deriv : ∀ a > 0, HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, h t) (h a) a := by
    intro a ha
    have h_ze_deriv :
        HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..x, zeroExt h t) (zeroExt h a) a := by
      have h_int_a1 : IntervalIntegrable (zeroExt h) volume 0 (a + 1) :=
        h_int_ze (a + 1) (by linarith)
      refine intervalIntegral.integral_hasDerivAt_right
        (h_int_a1.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨ha.le, by linarith⟩))))
        ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi a ha)
        (hc.continuousAt (Ici_mem_nhds ha))
    have h_val : zeroExt h a = h a := by simp [zeroExt, ha]
    rw [h_val] at h_ze_deriv
    refine h_ze_deriv.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ge_nhds ha] with x hx
    exact h_ae_eq x hx
  have h_cont : ContinuousOn (fun a ↦ ∫ x in (0 : ℝ)..a, h x) (Ici 0) := by
    intro a ha
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have h_ze_left :
          HasDerivWithinAt (fun x ↦ ∫ t in x..(1 : ℝ), zeroExt h t)
            (-zeroExt h 0) (Ici 0) 0 := by
        refine intervalIntegral.integral_hasDerivWithinAt_left (h_int_ze 1 zero_le_one)
          ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi 0)
          ((hc 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      have h_cw_sub :
          ContinuousWithinAt (fun x ↦ (∫ t in (0 : ℝ)..1, zeroExt h t) -
            ∫ t in x..(1 : ℝ), zeroExt h t) (Ici 0) 0 :=
        continuousWithinAt_const.sub h_ze_left.continuousWithinAt
      have h_ev : (fun x ↦ (∫ t in (0 : ℝ)..1, zeroExt h t) -
          ∫ t in x..(1 : ℝ), zeroExt h t) =ᶠ[nhdsWithin 0 (Ici 0)]
          fun x ↦ ∫ t in (0 : ℝ)..x, h t := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)] with x hx0 hx1
        have h_adj := intervalIntegral.integral_add_adjacent_intervals
          (h_int_ze x hx0)
          ((h_int_ze 1 zero_le_one).mono_set
            (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨hx0, hx1.le⟩))))
        rw [h_ae_eq x hx0]
        linarith
      exact h_cw_sub.congr_of_eventuallyEq h_ev.symm (by simp)
    · exact (h_deriv a ha_pos).continuousAt.continuousWithinAt
  exact ⟨h_int, h_ae_eq, h_cont, h_deriv⟩

/-- Interval integrability of $f$ on $[0, a]$ when $f$ is continuous on $(0, \infty)$ with
$f(0^+) = 0$. -/
theorem intervalIntegrable_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable f volume 0 a :=
  (primitive_props_of_continuousOn_zeroExt (continuousOn_zeroExt hc h0)).1 a ha

/-- Interval integrability of $x f(x)$ on $[0, a]$ when $f$ is continuous on $(0, \infty)$ with
$f(0^+) = 0$. -/
theorem intervalIntegrable_id_mul_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun x ↦ x * f x) volume 0 a := by
  have h_ze : zeroExt (fun x ↦ x * f x) = fun x ↦ x * zeroExt f x := by
    ext x
    by_cases hx : 0 < x <;> simp [zeroExt, hx]
  have h_cont : ContinuousOn (zeroExt (fun x ↦ x * f x)) (Ici 0) := by
    rw [h_ze]
    exact continuousOn_id.mul (continuousOn_zeroExt hc h0)
  exact (primitive_props_of_continuousOn_zeroExt h_cont).1 a ha

/-- Interval integrability of $f(x)^2$ on $[0, a]$ when $f$ is continuous on $(0, \infty)$ with
$f(0^+) = 0$. -/
theorem intervalIntegrable_sq_of_continuousOn_Ioi {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 ≤ a) :
    IntervalIntegrable (fun x ↦ f x ^ 2) volume 0 a := by
  have h_ze : zeroExt (fun x ↦ f x ^ 2) = fun x ↦ zeroExt f x ^ 2 := by
    ext x
    by_cases hx : 0 < x <;> simp [zeroExt, hx]
  have h_cont : ContinuousOn (zeroExt (fun x ↦ f x ^ 2)) (Ici 0) := by
    rw [h_ze]
    exact (continuousOn_zeroExt hc h0).pow 2
  exact (primitive_props_of_continuousOn_zeroExt h_cont).1 a ha

/-- Continuity of $F$ on $[0, \infty)$ when $f$ is continuous on $(0, \infty)$ with $f(0^+) = 0$. -/
theorem continuousOn_fnF {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContinuousOn (fnF f) (Ici 0) :=
  (primitive_props_of_continuousOn_zeroExt (continuousOn_zeroExt hc h0)).2.2.1

/-- Continuity of $H$ on $[0, \infty)$ when $f$ is continuous on $(0, \infty)$ with $f(0^+) = 0$. -/
theorem continuousOn_fnH {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContinuousOn (fnH f) (Ici 0) := by
  have h_ze : zeroExt (fun x ↦ x * f x) = fun x ↦ x * zeroExt f x := by
    ext x
    by_cases hx : 0 < x <;> simp [zeroExt, hx]
  have h_cont : ContinuousOn (zeroExt (fun x ↦ x * f x)) (Ici 0) := by
    rw [h_ze]
    exact continuousOn_id.mul (continuousOn_zeroExt hc h0)
  exact (primitive_props_of_continuousOn_zeroExt h_cont).2.2.1

/-- Continuity of $G$ on $[0, \infty)$ when $f$ is continuous on $(0, \infty)$ with $f(0^+) = 0$. -/
theorem continuousOn_fnG {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ContinuousOn (fnG f) (Ici 0) := by
  have h_ze : zeroExt (fun x ↦ f x ^ 2) = fun x ↦ zeroExt f x ^ 2 := by
    ext x
    by_cases hx : 0 < x <;> simp [zeroExt, hx]
  have h_cont : ContinuousOn (zeroExt (fun x ↦ f x ^ 2)) (Ici 0) := by
    rw [h_ze]
    exact (continuousOn_zeroExt hc h0).pow 2
  exact (primitive_props_of_continuousOn_zeroExt h_cont).2.2.1

/-- Fundamental Theorem of Calculus for $F$: $F'(a) = f(a)$ for all $a > 0$. -/
theorem hasDerivAt_fnF {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fnF f) (f a) a :=
  (primitive_props_of_continuousOn_zeroExt (continuousOn_zeroExt hc h0)).2.2.2 a ha

/-- Fundamental Theorem of Calculus for $H$: $H'(a) = a f(a)$ for all $a > 0$. -/
theorem hasDerivAt_fnH {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fnH f) (a * f a) a := by
  have h_ze : zeroExt (fun x ↦ x * f x) = fun x ↦ x * zeroExt f x := by
    ext x
    by_cases hx : 0 < x <;> simp [zeroExt, hx]
  have h_cont : ContinuousOn (zeroExt (fun x ↦ x * f x)) (Ici 0) := by
    rw [h_ze]
    exact continuousOn_id.mul (continuousOn_zeroExt hc h0)
  exact (primitive_props_of_continuousOn_zeroExt h_cont).2.2.2 a ha

/-- Fundamental Theorem of Calculus for $G$: $G'(a) = f(a)^2$ for all $a > 0$. -/
theorem hasDerivAt_fnG {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fnG f) (f a ^ 2) a := by
  have h_ze : zeroExt (fun x ↦ f x ^ 2) = fun x ↦ zeroExt f x ^ 2 := by
    ext x
    by_cases hx : 0 < x <;> simp [zeroExt, hx]
  have h_cont : ContinuousOn (zeroExt (fun x ↦ f x ^ 2)) (Ici 0) := by
    rw [h_ze]
    exact (continuousOn_zeroExt hc h0).pow 2
  exact (primitive_props_of_continuousOn_zeroExt h_cont).2.2.2 a ha

private lemma integral_pos_of_posOn_Ioc {h : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hi : IntervalIntegrable h volume 0 a)
    (hc : ContinuousOn h (Ioc 0 a))
    (hp : ∀ x ∈ Ioc 0 a, 0 < h x) :
    0 < ∫ x in (0 : ℝ)..a, h x := by
  have h_split : (∫ x in (0 : ℝ)..a, h x) =
      (∫ x in (0 : ℝ)..(a / 2), h x) + ∫ x in (a / 2)..a, h x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))))
      (hi.mono_set
        (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))))).symm
  have h_nonneg : 0 ≤ ∫ x in (0 : ℝ)..(a / 2), h x := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict (by positivity) ?_
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, EventuallyLE,
      ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    exact (hp x ⟨hx.1, hx.2.trans (half_le_self ha.le)⟩).le
  have h_pos : 0 < ∫ x in (a / 2)..a, h x := by
    refine intervalIntegral.integral_pos (by linarith) ?_ ?_
      ⟨a, ⟨by linarith, le_rfl⟩, hp a ⟨ha, le_rfl⟩⟩
    · exact hc.mono (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    · intro x hx
      exact (hp x ⟨by linarith [hx.1], hx.2⟩).le
  linarith

/-- Strict positivity $F(a) > 0$ for all $a > 0$ when $f > 0$ on $(0, \infty)$ is continuous
with $f(0^+) = 0$. -/
theorem fnF_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < fnF f a := by
  rw [fnF_def]
  exact integral_pos_of_posOn_Ioc ha (intervalIntegrable_of_continuousOn_Ioi hc h0 ha.le)
    (hc.mono Ioc_subset_Ioi_self) (fun x hx ↦ hf_pos x hx.1)

/-- Strict positivity $H(a) > 0$ for all $a > 0$ when $f > 0$ on $(0, \infty)$ is continuous
with $f(0^+) = 0$. -/
theorem fnH_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < fnH f a := by
  rw [fnH_def]
  exact integral_pos_of_posOn_Ioc ha (intervalIntegrable_id_mul_of_continuousOn_Ioi hc h0 ha.le)
    (continuousOn_id.mul (hc.mono Ioc_subset_Ioi_self))
    (fun x hx ↦ mul_pos hx.1 (hf_pos x hx.1))

/-- Strict positivity $G(a) > 0$ for all $a > 0$ when $f > 0$ on $(0, \infty)$ is continuous
with $f(0^+) = 0$. -/
theorem fnG_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < fnG f a := by
  rw [fnG_def]
  exact integral_pos_of_posOn_Ioc ha (intervalIntegrable_sq_of_continuousOn_Ioi hc h0 ha.le)
    ((hc.mono Ioc_subset_Ioi_self).pow 2) (fun x hx ↦ sq_pos_of_pos (hf_pos x hx.1))

/-- Strict inequality $H(a) < a F(a)$ for all $a > 0$. -/
theorem fnH_lt_mul_fnF {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    fnH f a < a * fnF f a := by
  have hiF := intervalIntegrable_of_continuousOn_Ioi hc h0 ha.le
  have hiH := intervalIntegrable_id_mul_of_continuousOn_Ioi hc h0 ha.le
  have hi_sub : IntervalIntegrable (fun x ↦ (a - x) * f x) volume 0 a :=
    ((hiF.const_mul a).sub hiH).congr_ae (ae_of_all _ fun x ↦ by ring)
  have h_diff : a * fnF f a - fnH f a = ∫ x in (0 : ℝ)..a, (a - x) * f x := by
    rw [fnF_def, fnH_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hiF.const_mul a) hiH]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have h_half_pos : 0 < ∫ x in (0 : ℝ)..(a / 2), (a - x) * f x := by
    refine integral_pos_of_posOn_Ioc (half_pos ha) ?_ ?_ ?_
    · exact hi_sub.mono_set
        (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    · exact (continuousOn_const.sub continuousOn_id).mul (hc.mono (fun x hx ↦ hx.1))
    · intro x hx
      exact mul_pos (by linarith [hx.2]) (hf_pos x hx.1)
  have h_rem_nonneg : 0 ≤ ∫ x in (a / 2)..a, (a - x) * f x := by
    refine intervalIntegral.integral_nonneg (by linarith) fun x hx ↦ ?_
    exact mul_nonneg (sub_nonneg.mpr hx.2) (hf_pos x (by linarith [hx.1])).le
  have h_add : (∫ x in (0 : ℝ)..a, (a - x) * f x) =
      (∫ x in (0 : ℝ)..(a / 2), (a - x) * f x) + ∫ x in (a / 2)..a, (a - x) * f x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hi_sub.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))))
      (hi_sub.mono_set
        (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))))).symm
  linarith

/-- Strict positivity $\bar x(a) > 0$ for all $a > 0$. -/
theorem xBar_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < xBar f a :=
  div_pos (fnH_pos hc h0 hf_pos ha) (fnF_pos hc h0 hf_pos ha)

/-- Strict upper bound $\bar x(a) < a$ for all $a > 0$. -/
theorem xBar_lt {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    xBar f a < a := by
  rw [xBar_def, div_lt_iff₀ (fnF_pos hc h0 hf_pos ha)]
  linarith [fnH_lt_mul_fnF hc h0 hf_pos ha]

/-- Strict positivity $\bar y(a) > 0$ for all $a > 0$. -/
theorem yBar_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < yBar f a :=
  div_pos (fnG_pos hc h0 hf_pos ha) (mul_pos two_pos (fnF_pos hc h0 hf_pos ha))

/-- Closed-form identity $A(a) = F(a) / (a f(a))$ via change of variables $x = as$. -/
theorem normMomentA_eq_div {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) :
    normMomentA f a = fnF f a / (a * f a) := by
  rw [normMomentA_def, fnF_def]
  simp_rw [rescaledShape_def, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_mul_left f ha]
  simp only [mul_zero, mul_one, smul_eq_mul]
  ring

/-- Closed-form identity $B(a) = H(a) / (a^2 f(a))$ via change of variables $x = as$. -/
theorem normMomentB_eq_div {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) :
    normMomentB f a = fnH f a / (a ^ 2 * f a) := by
  rw [normMomentB_def, fnH_def]
  have h_eq : (∫ s in (0 : ℝ)..1, s * rescaledShape f a s) =
      (a * f a)⁻¹ * ∫ s in (0 : ℝ)..1, (a * s) * f (a * s) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [rescaledShape_def]
    by_cases hfa : f a = 0
    · simp [hfa]
    · field_simp
  rw [h_eq, intervalIntegral.integral_comp_mul_left (fun x ↦ x * f x) ha]
  simp only [mul_zero, mul_one, smul_eq_mul]
  ring

/-- Closed-form identity $C(a) = G(a) / (a f(a)^2)$ via change of variables $x = as$. -/
theorem normMomentC_eq_div {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) :
    normMomentC f a = fnG f a / (a * f a ^ 2) := by
  rw [normMomentC_def, fnG_def]
  simp_rw [rescaledShape_def, div_pow, div_eq_mul_inv, intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ f x ^ 2) ha]
  simp only [mul_zero, mul_one, smul_eq_mul]
  ring

/-- Strict positivity $A(a) > 0$ for all $a > 0$. -/
theorem normMomentA_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < normMomentA f a := by
  rw [normMomentA_eq_div ha.ne']
  exact div_pos (fnF_pos hc h0 hf_pos ha) (mul_pos ha (hf_pos a ha))

/-- Strict positivity $B(a) > 0$ for all $a > 0$. -/
theorem normMomentB_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < normMomentB f a := by
  rw [normMomentB_eq_div ha.ne']
  exact div_pos (fnH_pos hc h0 hf_pos ha) (mul_pos (sq_pos_of_pos ha) (hf_pos a ha))

/-- Strict positivity $C(a) > 0$ for all $a > 0$. -/
theorem normMomentC_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < normMomentC f a := by
  rw [normMomentC_eq_div ha.ne']
  exact div_pos (fnG_pos hc h0 hf_pos ha) (mul_pos ha (sq_pos_of_pos (hf_pos a ha)))

/-- Relation $\theta(a) = \bar x(a) / a$ between dimensionless and unnormalized centroid
abscissas. -/
theorem theta_eq_xBar_div {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (hfa : f a ≠ 0) :
    theta f a = xBar f a / a := by
  rw [theta_def, normMomentA_eq_div ha, normMomentB_eq_div ha, xBar_def]
  field_simp

/-- Relation $a \theta(a) = \bar x(a)$ for $a > 0$. -/
theorem mul_theta_eq_xBar {f : ℝ → ℝ} {a : ℝ} (ha : a ≠ 0) (hfa : f a ≠ 0) :
    a * theta f a = xBar f a := by
  rw [theta_eq_xBar_div ha hfa, mul_div_cancel₀ _ ha]

/-- Strict positivity $\theta(a) > 0$ for all $a > 0$. -/
theorem theta_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < theta f a :=
  div_pos (normMomentB_pos hc h0 hf_pos ha) (normMomentA_pos hc h0 hf_pos ha)

/-- Strict upper bound $\theta(a) < 1$ for all $a > 0$. -/
theorem theta_lt_one {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    theta f a < 1 := by
  rw [theta_eq_xBar_div ha.ne' (hf_pos a ha).ne', div_lt_one ha]
  exact xBar_lt hc h0 hf_pos ha

private lemma intervalIntegrable_rescaledShape {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    {a : ℝ} (ha : 0 < a) :
    IntervalIntegrable (rescaledShape f a) volume 0 1 := by
  have h1 := intervalIntegrable_of_continuousOn_Ioi hc h0 ha.le
  have h_comp : IntervalIntegrable (fun s ↦ f (a * s)) volume 0 1 := by
    simpa [ha.ne'] using h1.comp_mul_left (c := a)
  exact h_comp.div_const (f a)

/-- Strict positivity of the quadratic weight normalizer $D(a) > 0$ for all $a > 0$. -/
theorem quadNormalizerD_pos {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    0 < quadNormalizerD f a := by
  rw [quadNormalizerD_def]
  set t := theta f a
  have ht_pos : 0 < t := theta_pos hc h0 hf_pos ha
  have ht_lt : t < 1 := theta_lt_one hc h0 hf_pos ha
  have hi_g : IntervalIntegrable (rescaledShape f a) volume 0 1 :=
    intervalIntegrable_rescaledShape hc h0 ha
  have hi_tot : IntervalIntegrable (fun s ↦ (s - t) ^ 2 * rescaledShape f a s) volume 0 1 :=
    hi_g.continuousOn_mul ((continuous_id.sub continuous_const).pow 2).continuousOn
  have h_split : (∫ s in (0 : ℝ)..1, (s - t) ^ 2 * rescaledShape f a s) =
      (∫ s in (0 : ℝ)..(t / 2), (s - t) ^ 2 * rescaledShape f a s) +
      ∫ s in (t / 2)..1, (s - t) ^ 2 * rescaledShape f a s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hi_tot.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))))
      (hi_tot.mono_set
        (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))))).symm
  have h_half_pos : 0 < ∫ s in (0 : ℝ)..(t / 2), (s - t) ^ 2 * rescaledShape f a s := by
    refine integral_pos_of_posOn_Ioc (half_pos ht_pos) ?_ ?_ ?_
    · exact hi_tot.mono_set
        (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    · have h_mul : ContinuousOn (fun s ↦ a * s) (Ioc 0 (t / 2)) :=
        continuousOn_const.mul continuousOn_id
      refine ((continuousOn_id.sub continuousOn_const).pow 2).mul ?_
      exact (ContinuousOn.comp hc h_mul (fun s hs ↦ mul_pos ha hs.1)).div_const (f a)
    · intro s hs
      have hne : s - t ≠ 0 := by linarith [hs.2]
      exact mul_pos (sq_pos_of_ne_zero hne)
        (div_pos (hf_pos (a * s) (mul_pos ha hs.1)) (hf_pos a ha))
  have h_rem_nonneg : 0 ≤ ∫ s in (t / 2)..1, (s - t) ^ 2 * rescaledShape f a s := by
    refine intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ ?_
    exact mul_nonneg (sq_nonneg _)
      (div_pos (hf_pos (a * s) (mul_pos ha (by linarith [hs.1]))) (hf_pos a ha)).le
  linarith

/-- Scale-variable derivative $g_a'(s) = \frac{E(as)}{s} g_a(s)$ for $a > 0$ and $s > 0$. -/
theorem hasDerivAt_rescaledShape_snd {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun u ↦ rescaledShape f a u)
      ((elasticity f (a * s) / s) * rescaledShape f a s) s := by
  have has : 0 < a * s := mul_pos ha hs
  have hfs : HasDerivAt f (deriv f (a * s)) (a * s) :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds has)).hasDerivAt
  have hmul : HasDerivAt (fun u ↦ a * u) a s := by
    simpa using (hasDerivAt_id s).const_mul a
  have hcomp : HasDerivAt (fun u ↦ f (a * u) / f a) ((deriv f (a * s) * a) / f a) s :=
    (hfs.comp s hmul).div_const (f a)
  have h_eq : (deriv f (a * s) * a) / f a =
      (elasticity f (a * s) / s) * rescaledShape f a s := by
    rw [elasticity_def, rescaledShape_def]
    have hfas_ne : f (a * s) ≠ 0 := (hf_pos (a * s) has).ne'
    have hs_ne : s ≠ 0 := hs.ne'
    field_simp
  simpa only [rescaledShape_def, h_eq] using hcomp

/-- Truncation-scale derivative $\partial_a g_a(s) = \frac{g_a(s)}{a} (E(as) - E(a))$ for
$a > 0$ and $s > 0$. -/
theorem hasDerivAt_rescaledShape_fst {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioi 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun u ↦ rescaledShape f u s)
      ((rescaledShape f a s / a) * (elasticity f (a * s) - elasticity f a)) a := by
  have has : 0 < a * s := mul_pos ha hs
  have hnum : HasDerivAt (fun u ↦ f (u * s)) (deriv f (a * s) * s) a := by
    have h1 := (hd.differentiableAt (isOpen_Ioi.mem_nhds has)).hasDerivAt
    have h2 : HasDerivAt (fun u ↦ u * s) s a := by
      simpa using (hasDerivAt_id a).mul_const s
    exact h1.comp a h2
  have hden : HasDerivAt f (deriv f a) a :=
    (hd.differentiableAt (isOpen_Ioi.mem_nhds ha)).hasDerivAt
  have hdiv := hnum.fun_div hden (hf_pos a ha).ne'
  have h_eq : (deriv f (a * s) * s * f a - f (a * s) * deriv f a) / f a ^ 2 =
      (rescaledShape f a s / a) * (elasticity f (a * s) - elasticity f a) := by
    rw [rescaledShape_def, elasticity_def, elasticity_def]
    have hfa_ne : f a ≠ 0 := (hf_pos a ha).ne'
    have hfas_ne : f (a * s) ≠ 0 := (hf_pos (a * s) has).ne'
    have ha_ne : a ≠ 0 := ha.ne'
    field_simp
  simpa only [rescaledShape_def, h_eq] using hdiv

private lemma selfGenMeasure_aemeasurable {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) {a : ℝ} :
    AEMeasurable (fun x ↦ ENNReal.ofReal (f x / fnF f a)) (volume.restrict (Icc 0 a)) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hf_meas : AEMeasurable f (volume.restrict (Ioc 0 a)) :=
    (hc.mono Ioc_subset_Ioi_self).aemeasurable measurableSet_Ioc
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hf_meas.div_const _)

/-- The self-generated measure $\mu_a$ is a probability measure on $\mathbb{R}$ for every
$a > 0$. -/
theorem isProbabilityMeasure_selfGenMeasure {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (selfGenMeasure f a) := by
  refine ⟨?_⟩
  rw [selfGenMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hF_pos : 0 < fnF f a := fnF_pos hc h0 hf_pos ha
  have hi : IntegrableOn (fun x ↦ f x / fnF f a) (Ioc 0 a) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    exact (intervalIntegrable_of_continuousOn_Ioi hc h0 ha.le).div_const _
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 a)] (fun x ↦ f x / fnF f a) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    exact (div_pos (hf_pos x hx.1) hF_pos).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi h_nn]
  have h_int : (∫ x in Ioc 0 a, f x / fnF f a) = 1 := by
    rw [← intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_div, ← fnF_def,
      div_self hF_pos.ne']
  rw [h_int, ENNReal.ofReal_one]

private lemma integral_selfGenMeasure_eq {f g : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ∫ x, g x ∂(selfGenMeasure f a) = (∫ x in (0 : ℝ)..a, f x * g x) / fnF f a := by
  have hF_pos : 0 < fnF f a := fnF_pos hc h0 hf_pos ha
  rw [selfGenMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (selfGenMeasure_aemeasurable hc) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have h_ae : (fun x ↦ (ENNReal.ofReal (f x / fnF f a)).toReal • g x) =ᵐ[volume.restrict (Ioc 0 a)]
      fun x ↦ (f x * g x) / fnF f a := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with x hx
    rw [ENNReal.toReal_ofReal (div_pos (hf_pos x hx.1) hF_pos).le, smul_eq_mul]
    ring
  rw [integral_congr_ae h_ae, ← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_div]

/-- Expectation of the identity random variable under $\mu_a$ equals $\bar x(a)$. -/
theorem integral_id_selfGenMeasure {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ∫ x, x ∂(selfGenMeasure f a) = xBar f a := by
  rw [integral_selfGenMeasure_eq hc h0 hf_pos ha]
  have h_eq : (∫ x in (0 : ℝ)..a, f x * x) = fnH f a := by
    rw [fnH_def]
    exact intervalIntegral.integral_congr fun x _ ↦ mul_comm (f x) x
  rw [h_eq, xBar_def]

/-- Expectation of $f$ under $\mu_a$ equals $2 \bar y(a)$. -/
theorem integral_selfGenMeasure {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ∫ x, f x ∂(selfGenMeasure f a) = 2 * yBar f a := by
  rw [integral_selfGenMeasure_eq hc h0 hf_pos ha]
  have h_eq : (∫ x in (0 : ℝ)..a, f x * f x) = fnG f a := by
    rw [fnG_def]
    exact intervalIntegral.integral_congr fun x _ ↦ (sq (f x)).symm
  rw [h_eq, yBar_def]
  have hF_ne : fnF f a ≠ 0 := (fnF_pos hc h0 hf_pos ha).ne'
  field_simp

/-- Expectation of any random variable $X \sim \mu_a$ on a measure space equals $\bar x(a)$. -/
theorem integral_rv_id_selfGenMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (h_law : Measure.map X P = selfGenMeasure f a) :
    ∫ ω, X ω ∂P = xBar f a := by
  have h_id : AEStronglyMeasurable (fun x : ℝ ↦ x) (Measure.map X P) :=
    aestronglyMeasurable_id
  rw [← integral_map hX_meas h_id, h_law]
  exact integral_id_selfGenMeasure hc h0 hf_pos ha

/-- Expectation of $f(X)$ for any random variable $X \sim \mu_a$ equals $2 \bar y(a)$. -/
theorem integral_rv_comp_selfGenMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX_meas : AEMeasurable X P)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a)
    (h_law : Measure.map X P = selfGenMeasure f a) :
    ∫ ω, f (X ω) ∂P = 2 * yBar f a := by
  have h_meas : AEStronglyMeasurable f (selfGenMeasure f a) := by
    rw [selfGenMeasure_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ((hc.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← integral_map hX_meas (h_law ▸ h_meas), h_law]
  exact integral_selfGenMeasure hc h0 hf_pos ha

/-- Equivalence between GSP and the probabilistic expectation identity
$\frac{1}{2} \mathbb{E}_{\mu_a}[f(X)] = \lambda f(\mathbb{E}_{\mu_a}[X])$. -/
theorem hasGeometricScaling_iff_prob {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) (lam : ℝ) :
    HasGeometricScaling f lam ↔
      ∀ a > 0, (1 / 2 : ℝ) * (∫ x, f x ∂(selfGenMeasure f a)) =
        lam * f (∫ x, x ∂(selfGenMeasure f a)) := by
  rw [hasGeometricScaling_def]
  refine forall₂_congr fun a ha ↦ ?_
  rw [integral_id_selfGenMeasure hc h0 hf_pos ha, integral_selfGenMeasure hc h0 hf_pos ha]
  ring_nf

private lemma scaleFreeMeasure_aemeasurable {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    AEMeasurable (fun s ↦ ENNReal.ofReal (rescaledShape f a s / normMomentA f a))
      (volume.restrict (Icc 0 1)) := by
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have h_mul : ContinuousOn (fun s ↦ a * s) (Ioc 0 1) := continuousOn_const.mul continuousOn_id
  have hg_cont : ContinuousOn (rescaledShape f a) (Ioc 0 1) :=
    (ContinuousOn.comp hc h_mul (fun s hs ↦ mul_pos ha hs.1)).div_const (f a)
  exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
    ((hg_cont.aemeasurable measurableSet_Ioc).div_const _)

/-- The scale-free measure $\nu_a$ is a probability measure on $\mathbb{R}$ for every $a > 0$. -/
theorem isProbabilityMeasure_scaleFreeMeasure {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    IsProbabilityMeasure (scaleFreeMeasure f a) := by
  refine ⟨?_⟩
  rw [scaleFreeMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have hA_pos : 0 < normMomentA f a := normMomentA_pos hc h0 hf_pos ha
  have hi : IntegrableOn (fun s ↦ rescaledShape f a s / normMomentA f a) (Ioc 0 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegrable_rescaledShape hc h0 ha).div_const _
  have h_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 1)]
      (fun s ↦ rescaledShape f a s / normMomentA f a) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    rw [rescaledShape_def]
    exact (div_pos (div_pos (hf_pos (a * s) (mul_pos ha hs.1)) (hf_pos a ha)) hA_pos).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi h_nn]
  have h_int : (∫ s in Ioc 0 1, rescaledShape f a s / normMomentA f a) = 1 := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_div,
      ← normMomentA_def, div_self hA_pos.ne']
  rw [h_int, ENNReal.ofReal_one]

private lemma integral_scaleFreeMeasure_eq {f h : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ∫ s, h s ∂(scaleFreeMeasure f a) =
      (∫ s in (0 : ℝ)..1, rescaledShape f a s * h s) / normMomentA f a := by
  have hA_pos : 0 < normMomentA f a := normMomentA_pos hc h0 hf_pos ha
  rw [scaleFreeMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    (scaleFreeMeasure_aemeasurable hc ha) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  have h_ae : (fun s ↦ (ENNReal.ofReal (rescaledShape f a s / normMomentA f a)).toReal • h s)
      =ᵐ[volume.restrict (Ioc 0 1)] fun s ↦ (rescaledShape f a s * h s) / normMomentA f a := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with s hs
    have hg_pos : 0 < rescaledShape f a s :=
      div_pos (hf_pos (a * s) (mul_pos ha hs.1)) (hf_pos a ha)
    rw [ENNReal.toReal_ofReal (div_pos hg_pos hA_pos).le, smul_eq_mul]
    ring
  rw [integral_congr_ae h_ae, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_div]

/-- Expectation of the identity random variable under $\nu_a$ equals $\theta(a)$. -/
theorem integral_id_scaleFreeMeasure {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ∫ s, s ∂(scaleFreeMeasure f a) = theta f a := by
  rw [integral_scaleFreeMeasure_eq hc h0 hf_pos ha]
  have h_eq : (∫ s in (0 : ℝ)..1, rescaledShape f a s * s) = normMomentB f a := by
    rw [normMomentB_def]
    exact intervalIntegral.integral_congr fun s _ ↦ mul_comm (rescaledShape f a s) s
  rw [h_eq, theta_def]

/-- Expectation of $g_a$ under $\nu_a$ equals $C(a) / A(a)$. -/
theorem integral_rescaledShape_scaleFreeMeasure {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (h0 : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hf_pos : ∀ x > 0, 0 < f x) {a : ℝ} (ha : 0 < a) :
    ∫ s, rescaledShape f a s ∂(scaleFreeMeasure f a) = normMomentC f a / normMomentA f a := by
  rw [integral_scaleFreeMeasure_eq hc h0 hf_pos ha]
  have h_eq : (∫ s in (0 : ℝ)..1, rescaledShape f a s * rescaledShape f a s) = normMomentC f a := by
    rw [normMomentC_def]
    exact intervalIntegral.integral_congr fun s _ ↦ (sq (rescaledShape f a s)).symm
  rw [h_eq]

/-- Equivalence between GSP and its scale-free form
$\frac{1}{2} \frac{C(a)}{A(a)} = \lambda g_a(\theta(a))$. -/
theorem hasGeometricScaling_iff_scaleFree {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) (lam : ℝ) :
    HasGeometricScaling f lam ↔ HasScaleFreeGSP f lam := by
  rw [hasGeometricScaling_def, hasScaleFreeGSP_def]
  refine forall₂_congr fun a ha ↦ ?_
  have hfa : 0 < f a := hf_pos a ha
  rw [yBar_def, normMomentC_eq_div ha.ne', normMomentA_eq_div ha.ne',
    rescaledShape_def, mul_theta_eq_xBar ha.ne' hfa.ne']
  have hfa_ne : f a ≠ 0 := hfa.ne'
  have ha_ne : a ≠ 0 := ha.ne'
  constructor
  · intro h
    calc
      (1 / 2 : ℝ) * (fnG f a / (a * f a ^ 2) / (fnF f a / (a * f a)))
        = (fnG f a / (2 * fnF f a)) / f a := by field_simp
      _ = (lam * f (xBar f a)) / f a := by rw [h]
      _ = lam * (f (xBar f a) / f a) := by ring
  · intro h
    have h1 : (fnG f a / (2 * fnF f a)) / f a = (lam * f (xBar f a)) / f a := by
      calc
        (fnG f a / (2 * fnF f a)) / f a
          = (1 / 2 : ℝ) * (fnG f a / (a * f a ^ 2) / (fnF f a / (a * f a))) := by field_simp
        _ = lam * (f (xBar f a) / f a) := h
        _ = (lam * f (xBar f a)) / f a := by ring
    exact (div_left_inj₀ hfa_ne).mp h1

end Papers.arxiv_2510_22428
