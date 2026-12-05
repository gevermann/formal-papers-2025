module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.OperatorCalculus
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import PaperLib.Analysis.SpecialFunctions.GaussHypergeomSum

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous

/-!
# Section 2 Smooth Cutoffs, Parametric Differentiation, Barrier `z`, and 1D Torsion

Formalizes the technical preliminaries from Galise–Ishii (`arXiv:2501.08657`):
1. Smooth $C^3$ cubic-matched radial profiles `radialPosProfile` / `radialPosFun` ($v_\gamma$) and
   `radialNegProfile` / `radialNegFun` ($v_{-\gamma}$) with bounded derivatives, positivity,
   monotonicity, and convexity of both the profile and its second derivative.
2. Parametric differentiation under the fractional integral (`lem1`, `\eqref{3.4.2}`).
3. The half-space barrier $z(x) = (x_N)_+^\mu$ (`halfSpacePow`), the Bucur–Valdinoci Lemma 2.4
   integral identity for `halfSpacePowConst`, and viscosity supersolution properties
   (Proposition `0801prop1` and Remark `T49-5`).
4. The one-dimensional fractional torsion identity `\eqref{eq3}` (`torsion1D`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Smooth cubic-matched radial profiles -/

section RadialProfiles

/-- Cubic Taylor polynomial at `r₀` with jet `(φ₀, φ₁, φ₂, φ₃)`. -/
def taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ r : ℝ) : ℝ :=
  φ₀ + φ₁ * (r - r₀) + (φ₂ / 2) * (r - r₀) ^ 2 + (φ₃ / 6) * (r - r₀) ^ 3

theorem taylorCubicAt_def (φ₀ φ₁ φ₂ φ₃ r₀ r : ℝ) :
    taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀ r =
      φ₀ + φ₁ * (r - r₀) + (φ₂ / 2) * (r - r₀) ^ 2 + (φ₃ / 6) * (r - r₀) ^ 3 := rfl

@[simp]
theorem taylorCubicAt_self (φ₀ φ₁ φ₂ φ₃ r₀ : ℝ) :
    taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀ r₀ = φ₀ := by
  simp [taylorCubicAt_def]

private theorem contDiff_taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ : ℝ) :
    ContDiff ℝ 3 (taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀) := by
  unfold taylorCubicAt
  fun_prop

private theorem hasDerivAt_taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ r : ℝ) :
    HasDerivAt (taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀)
      (φ₁ + φ₂ * (r - r₀) + (φ₃ / 2) * (r - r₀) ^ 2) r := by
  have hr : HasDerivAt (fun t : ℝ ↦ t - r₀) 1 r := (hasDerivAt_id r).sub_const r₀
  have h1 : HasDerivAt (fun t : ℝ ↦ φ₀ + φ₁ * (t - r₀)) φ₁ r := by
    simpa using ((hr.const_mul φ₁).const_add φ₀)
  have h2 : HasDerivAt (fun t : ℝ ↦ (φ₂ / 2) * (t - r₀) ^ 2) (φ₂ * (r - r₀)) r := by
    have hp := (hr.pow 2).const_mul (φ₂ / 2)
    refine hp.congr_deriv ?_
    ring
  have h3 : HasDerivAt (fun t : ℝ ↦ (φ₃ / 6) * (t - r₀) ^ 3) ((φ₃ / 2) * (r - r₀) ^ 2) r := by
    have hp := (hr.pow 3).const_mul (φ₃ / 6)
    refine hp.congr_deriv ?_
    ring
  exact ((h1.add h2).add h3).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by simp [taylorCubicAt_def])

private theorem deriv_taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ : ℝ) :
    deriv (taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀) =
      fun r ↦ φ₁ + φ₂ * (r - r₀) + (φ₃ / 2) * (r - r₀) ^ 2 :=
  funext fun r ↦ (hasDerivAt_taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀ r).deriv

private theorem hasDerivAt_deriv_taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ r : ℝ) :
    HasDerivAt (deriv (taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀)) (φ₂ + φ₃ * (r - r₀)) r := by
  rw [deriv_taylorCubicAt]
  have hr : HasDerivAt (fun t : ℝ ↦ t - r₀) 1 r := (hasDerivAt_id r).sub_const r₀
  have h12 : HasDerivAt (fun t : ℝ ↦ φ₁ + φ₂ * (t - r₀)) φ₂ r := by
    simpa using (hr.const_mul φ₂).const_add φ₁
  have h3 : HasDerivAt (fun t : ℝ ↦ (φ₃ / 2) * (t - r₀) ^ 2) (φ₃ * (r - r₀)) r := by
    have hp := (hr.pow 2).const_mul (φ₃ / 2)
    refine hp.congr_deriv ?_
    ring
  exact h12.add h3

private theorem deriv_deriv_taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ : ℝ) :
    deriv (deriv (taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀)) = fun r ↦ φ₂ + φ₃ * (r - r₀) :=
  funext fun r ↦ (hasDerivAt_deriv_taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀ r).deriv

private theorem hasDerivAt_deriv_deriv_taylorCubicAt (φ₀ φ₁ φ₂ φ₃ r₀ r : ℝ) :
    HasDerivAt (deriv (deriv (taylorCubicAt φ₀ φ₁ φ₂ φ₃ r₀))) φ₃ r := by
  rw [deriv_deriv_taylorCubicAt]
  have hr : HasDerivAt (fun t : ℝ ↦ t - r₀) 1 r := (hasDerivAt_id r).sub_const r₀
  simpa using (hr.const_mul φ₃).const_add φ₂

private theorem contDiff_three_piecewise_rpow {c a r₀ : ℝ} (hr₀ : 0 < r₀) :
    let P := taylorCubicAt (c * r₀ ^ a) (c * a * r₀ ^ (a - 1))
      (c * a * (a - 1) * r₀ ^ (a - 2)) (c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3)) r₀
    let g : ℝ → ℝ := fun r ↦ c * r ^ a
    ContDiff ℝ 3 (fun r ↦ if r ≤ r₀ then P r else g r) := by
  intro P g
  have hP_cd : ContDiff ℝ 3 P := contDiff_taylorCubicAt _ _ _ _ r₀
  have hg_cd : ContDiffOn ℝ 3 g (Set.Ioi 0) := fun r (hr : 0 < r) ↦
    ((contDiffAt_id.rpow_const_of_ne hr.ne').const_smul c).contDiffWithinAt
  have hp_series : HasFTaylorSeriesUpToOn 3 P (ftaylorSeriesWithin ℝ P univ) (Set.Iic r₀) :=
    ((contDiffOn_univ.2 hP_cd).ftaylorSeriesWithin uniqueDiffOn_univ).mono (subset_univ _)
  have hq_series :
      HasFTaylorSeriesUpToOn 3 g (ftaylorSeriesWithin ℝ g (Set.Ioi 0)) (Set.Ici r₀) :=
    (hg_cd.ftaylorSeriesWithin isOpen_Ioi.uniqueDiffOn).mono (Ici_subset_Ioi.2 hr₀)
  have heq_pw : (fun r ↦ if r ≤ r₀ then P r else g r) = (Set.Iic r₀).piecewise P g := by
    ext r; simp [Set.piecewise, Set.mem_Iic]
  rw [heq_pw]
  refine hp_series.contDiff_piecewise hq_series isClosed_Iic isClosed_Ici Iic_union_Ici ?_
  intro x hx m hm
  have hxr : x = r₀ := le_antisymm hx.1 hx.2
  rw [hxr]
  have hfm : ftaylorSeriesWithin ℝ P univ r₀ m = iteratedFDeriv ℝ m P r₀ :=
    congr_fun (iteratedFDerivWithin_univ (𝕜 := ℝ) (f := P) (n := m)) r₀
  have hgm : ftaylorSeriesWithin ℝ g (Set.Ioi 0) r₀ m = iteratedFDeriv ℝ m g r₀ :=
    iteratedFDerivWithin_of_isOpen m isOpen_Ioi (mem_Ioi.2 hr₀)
  rw [hfm, hgm]
  refine ContinuousMultilinearMap.ext fun v ↦ ?_
  have hscale (A : ℝ [×m]→L[ℝ] ℝ) : A v = (∏ i : Fin m, v i) * A (fun _ ↦ 1) := by
    have hv : v = fun i ↦ v i • (1 : ℝ) := funext fun i ↦ by simp
    conv_lhs => rw [hv]
    rw [A.map_smul_univ, smul_eq_mul]
  rw [hscale (iteratedFDeriv ℝ m P r₀), hscale (iteratedFDeriv ℝ m g r₀)]
  congr 1
  rw [← iteratedDeriv_eq_iteratedFDeriv, ← iteratedDeriv_eq_iteratedFDeriv]
  have hdg1 : ∀ r ∈ Set.Ioi (0 : ℝ), deriv g r = c * a * r ^ (a - 1) := fun r (hr : 0 < r) ↦ by
    have h := (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := a)).const_mul c
    simpa [g, mul_assoc] using h.deriv
  have hdg2 : ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (deriv g) r = c * a * (a - 1) * r ^ (a - 2) := fun r (hr : 0 < r) ↦ by
    have hcongr : deriv g =ᶠ[𝓝 r] fun t ↦ c * a * t ^ (a - 1) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) hdg1
    rw [hcongr.deriv_eq]
    have h := (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := a - 1)).const_mul (c * a)
    simpa [mul_assoc, show a - 1 - 1 = a - 2 by ring] using h.deriv
  have hdg3 : ∀ r ∈ Set.Ioi (0 : ℝ),
      deriv (deriv (deriv g)) r = c * a * (a - 1) * (a - 2) * r ^ (a - 3) :=
    fun r (hr : 0 < r) ↦ by
      have hcongr : deriv (deriv g) =ᶠ[𝓝 r] fun t ↦ c * a * (a - 1) * t ^ (a - 2) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) hdg2
      rw [hcongr.deriv_eq]
      have h := (Real.hasDerivAt_rpow_const (Or.inl hr.ne') (p := a - 2)).const_mul
        (c * a * (a - 1))
      simpa [mul_assoc, show a - 2 - 1 = a - 3 by ring] using h.deriv
  have hm_lt : m < 4 := by
    have hm3 : m ≤ 3 := ENat.natCast_le_natCast.mp hm
    omega
  interval_cases m
  · simp [P, g]
  · simp only [iteratedDeriv_one]
    rw [deriv_taylorCubicAt]
    simp only [sub_self, zero_pow (OfNat.ofNat_ne_zero 2), mul_zero, add_zero]
    exact (hdg1 r₀ hr₀).symm
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [deriv_deriv_taylorCubicAt]
    simp only [sub_self, mul_zero, add_zero]
    exact (hdg2 r₀ hr₀).symm
  · simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [show deriv (deriv (deriv P)) r₀ = c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3) from
      (hasDerivAt_deriv_deriv_taylorCubicAt _ _ _ _ r₀ r₀).deriv]
    exact (hdg3 r₀ hr₀).symm

private theorem deriv_eq_ite_of_continuous {f g₁ g₂ : ℝ → ℝ} {r₀ : ℝ}
    (hf : Continuous (deriv f)) (hg₁ : ContinuousAt g₁ r₀)
    (hleft : ∀ t < r₀, deriv f t = g₁ t) (hright : ∀ t > r₀, deriv f t = g₂ t) (r : ℝ) :
    deriv f r = if r ≤ r₀ then g₁ r else g₂ r := by
  rcases lt_trichotomy r r₀ with hlt | hreq | hgt
  · rw [hleft r hlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
  · rw [hreq, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    exact tendsto_nhds_unique (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hg₁.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Iio r₀)) fun t (ht : t < r₀) ↦
          (hleft t ht).symm))
  · rw [hright r hgt, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]

private theorem deriv_piecewise_rpow {c a r₀ : ℝ} (hr₀ : 0 < r₀) :
    let P := taylorCubicAt (c * r₀ ^ a) (c * a * r₀ ^ (a - 1))
      (c * a * (a - 1) * r₀ ^ (a - 2)) (c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3)) r₀
    let f : ℝ → ℝ := fun r ↦ if r ≤ r₀ then P r else c * r ^ a
    ∀ r : ℝ, deriv f r =
      if r ≤ r₀ then deriv P r else c * a * r ^ (a - 1) := by
  intro P f
  have hf_cd : ContDiff ℝ 3 f := contDiff_three_piecewise_rpow hr₀
  refine deriv_eq_ite_of_continuous (hf_cd.continuous_deriv (by norm_num))
    ((contDiff_taylorCubicAt _ _ _ _ r₀).continuous_deriv (by norm_num)).continuousAt
    (fun t (ht : t < r₀) ↦ by
      have hcongr : f =ᶠ[𝓝 t] P :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun u (hu : u < r₀) ↦ by
          simp [f, le_of_lt hu]
      exact hcongr.deriv_eq)
    (fun t (ht : r₀ < t) ↦ by
      have hcongr : f =ᶠ[𝓝 t] fun u ↦ c * u ^ a :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u (hu : r₀ < u) ↦ by
          simp [f, not_le_of_gt hu]
      rw [hcongr.deriv_eq]
      have h := (Real.hasDerivAt_rpow_const (Or.inl (hr₀.trans ht).ne') (p := a)).const_mul c
      simpa [mul_assoc] using h.deriv)

private theorem deriv_deriv_piecewise_rpow {c a r₀ : ℝ} (hr₀ : 0 < r₀) :
    let P := taylorCubicAt (c * r₀ ^ a) (c * a * r₀ ^ (a - 1))
      (c * a * (a - 1) * r₀ ^ (a - 2)) (c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3)) r₀
    let f : ℝ → ℝ := fun r ↦ if r ≤ r₀ then P r else c * r ^ a
    ∀ r : ℝ, deriv (deriv f) r =
      if r ≤ r₀ then deriv (deriv P) r else c * a * (a - 1) * r ^ (a - 2) := by
  intro P f
  have hf_cd : ContDiff ℝ 3 f := contDiff_three_piecewise_rpow hr₀
  have hdf_cd : ContDiff ℝ 2 (deriv f) := hf_cd.deriv'
  have hdP_cd : ContDiff ℝ 2 (deriv P) :=
    (contDiff_taylorCubicAt _ _ _ _ r₀).deriv'
  have h1 : deriv f = fun t ↦ if t ≤ r₀ then deriv P t else c * a * t ^ (a - 1) :=
    funext (deriv_piecewise_rpow hr₀)
  refine deriv_eq_ite_of_continuous (hdf_cd.continuous_deriv (by norm_num))
    (hdP_cd.continuous_deriv (by norm_num)).continuousAt
    (fun t (ht : t < r₀) ↦ by
      have hcongr : deriv f =ᶠ[𝓝 t] deriv P :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun u (hu : u < r₀) ↦ by
          rw [h1]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hu) h
      exact hcongr.deriv_eq)
    (fun t (ht : r₀ < t) ↦ by
      have hcongr : deriv f =ᶠ[𝓝 t] fun u ↦ c * a * u ^ (a - 1) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u (hu : r₀ < u) ↦ by
          rw [h1]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hu)
      rw [hcongr.deriv_eq]
      have h := (Real.hasDerivAt_rpow_const (Or.inl (hr₀.trans ht).ne') (p := a - 1)).const_mul
        (c * a)
      simpa [mul_assoc, show a - 1 - 1 = a - 2 by ring] using h.deriv)

private theorem convexOn_deriv_deriv_piecewise_rpow {c a r₀ : ℝ} (hr₀ : 0 < r₀)
    (h2 : 0 < c * a * (a - 1)) (h3 : c * a * (a - 1) * (a - 2) ≤ 0) (ha3 : a ≤ 3) :
    let P := taylorCubicAt (c * r₀ ^ a) (c * a * r₀ ^ (a - 1))
      (c * a * (a - 1) * r₀ ^ (a - 2)) (c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3)) r₀
    let f : ℝ → ℝ := fun r ↦ if r ≤ r₀ then P r else c * r ^ a
    ConvexOn ℝ (Set.Ici 0) f ∧ ConvexOn ℝ (Set.Ici 0) (deriv (deriv f)) := by
  intro P f
  have hf_cd : ContDiff ℝ 3 f := contDiff_three_piecewise_rpow hr₀
  have hdf_cd : ContDiff ℝ 2 (deriv f) := hf_cd.deriv'
  have hddf_cd : ContDiff ℝ 1 (deriv (deriv f)) := hdf_cd.deriv'
  have hddf_nonneg : ∀ r : ℝ, 0 ≤ deriv (deriv f) r := fun r ↦ by
    rw [deriv_deriv_piecewise_rpow hr₀, deriv_deriv_taylorCubicAt]
    split_ifs with hr
    · have hp : 0 ≤ c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3) * (r - r₀) :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h3 (by positivity))
          (sub_nonpos.2 hr)
      have hpos : 0 < c * a * (a - 1) * r₀ ^ (a - 2) := mul_pos h2 (by positivity)
      linarith
    · exact mul_nonneg h2.le (Real.rpow_nonneg (hr₀.trans (lt_of_not_ge hr)).le _)
  have hconv1 : ConvexOn ℝ (Set.Ici 0) f :=
    convexOn_of_deriv2_nonneg (convex_Ici 0) hf_cd.continuous.continuousOn
      (hf_cd.differentiable (by norm_num)).differentiableOn
      (hdf_cd.differentiable (by norm_num)).differentiableOn fun x _ ↦ hddf_nonneg x
  have h2' : deriv (deriv f) = fun t ↦
      if t ≤ r₀ then deriv (deriv P) t else c * a * (a - 1) * t ^ (a - 2) :=
    funext (deriv_deriv_piecewise_rpow hr₀)
  have h3_formula : ∀ r : ℝ, deriv (deriv (deriv f)) r =
      if r ≤ r₀ then c * a * (a - 1) * (a - 2) * r₀ ^ (a - 3)
      else c * a * (a - 1) * (a - 2) * r ^ (a - 3) :=
    deriv_eq_ite_of_continuous (hddf_cd.continuous_deriv le_rfl) continuousAt_const
      (fun t (ht : t < r₀) ↦ by
        have hcongr : deriv (deriv f) =ᶠ[𝓝 t] deriv (deriv P) :=
          Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun u (hu : u < r₀) ↦ by
            rw [h2']; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hu) h
        rw [hcongr.deriv_eq]
        exact (hasDerivAt_deriv_deriv_taylorCubicAt _ _ _ _ r₀ t).deriv)
      (fun t (ht : r₀ < t) ↦ by
        have hcongr : deriv (deriv f) =ᶠ[𝓝 t] fun u ↦ c * a * (a - 1) * u ^ (a - 2) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun u (hu : r₀ < u) ↦ by
            rw [h2']; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hu)
        rw [hcongr.deriv_eq]
        have h := (Real.hasDerivAt_rpow_const (Or.inl (hr₀.trans ht).ne') (p := a - 2)).const_mul
          (c * a * (a - 1))
        simpa [mul_assoc, show a - 2 - 1 = a - 3 by ring] using h.deriv)
  have h3_mono : MonotoneOn (deriv (deriv (deriv f))) (Set.Ici 0) := by
    intro r₁ _ r₂ _ hle
    rw [h3_formula r₁, h3_formula r₂]
    have hp_anti : ∀ s₁ s₂ : ℝ, r₀ ≤ s₁ → s₁ ≤ s₂ → s₂ ^ (a - 3) ≤ s₁ ^ (a - 3) :=
      fun s₁ s₂ hs₁ hs₂ ↦ Real.rpow_le_rpow_of_nonpos (hr₀.trans_le hs₁) hs₂ (sub_nonpos.2 ha3)
    split_ifs with hr1 hr2 hr2
    · exact le_rfl
    · exact mul_le_mul_of_nonpos_left (hp_anti r₀ r₂ le_rfl (lt_of_not_ge hr2).le) h3
    · exact absurd (hle.trans hr2) hr1
    · exact mul_le_mul_of_nonpos_left (hp_anti r₁ r₂ (lt_of_not_ge hr1).le hle) h3
  exact ⟨hconv1, (h3_mono.mono interior_subset).convexOn_of_deriv (convex_Ici 0)
    hddf_cd.continuous.continuousOn (hddf_cd.differentiable one_ne_zero).differentiableOn⟩

private theorem exists_bound_iteratedFDeriv_of_eq_norm_rpow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} {c p R : ℝ} (hf : ContDiff ℝ 3 f) (_hR : 0 < R)
    (heq : ∀ x : E, R < ‖x‖ → f x = c * ‖x‖ ^ p) {m : ℕ} (hm : m ≤ 3) (hpm : p - m ≤ 0) :
    ∃ M : ℝ, ∀ x : E, ‖iteratedFDeriv ℝ m f x‖ ≤ M := by
  let g : E → ℝ := fun x ↦ c * ‖x‖ ^ p
  have hg_cd : ContDiffOn ℝ 3 g {0}ᶜ := fun x (hx : x ≠ 0) ↦ by
    have hsq : ContDiffAt ℝ 3 (fun y : E ↦ ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
    have hpow : ContDiffAt ℝ 3 (fun y : E ↦ (‖y‖ ^ 2) ^ (p / 2)) x :=
      hsq.rpow_const_of_ne (by positivity)
    have hcongr : (fun y : E ↦ (‖y‖ ^ 2) ^ (p / 2)) =ᶠ[𝓝 x] fun y ↦ ‖y‖ ^ p :=
      Eventually.of_forall fun y ↦ by
        dsimp only
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
        congr 1; push_cast; ring
    exact ((hpow.congr_of_eventuallyEq hcongr.symm).const_smul c).contDiffWithinAt
  have hc : ContinuousOn (iteratedFDeriv ℝ m g) {0}ᶜ :=
    (hg_cd.continuousOn_iteratedFDerivWithin (mod_cast hm)
      isOpen_compl_singleton.uniqueDiffOn).congr
      (iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton).symm
  obtain ⟨C₀, hC₀⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hc.mono fun x hx ↦ ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  set C := max C₀ 0
  have hg_hom : ∀ t : ℝ, 0 < t → ∀ x : E, g (t • x) = t ^ p • g x := fun t ht x ↦ by
    simp only [g, norm_smul, Real.norm_of_nonneg ht.le, Real.mul_rpow ht.le (norm_nonneg x),
      smul_eq_mul]
    ring
  refine (hf.of_le (mod_cast hm)).exists_norm_iteratedFDeriv_le_of_eq_of_lt_norm (R := max R 1)
    (C := C) (fun x hx ↦ heq x ((le_max_left R 1).trans_lt hx)) fun x hx ↦ ?_
  have hx1 : 1 < ‖x‖ := (le_max_right R 1).trans_lt hx
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx1
  let e : E := ‖x‖⁻¹ • x
  have he : e ∈ Metric.sphere (0 : E) 1 := by simp [e, norm_smul, hx0.ne']
  have hxe : ‖x‖ • e = x := by simp [e, smul_smul, hx0.ne']
  have hscale := TauCeti.norm_iteratedFDeriv_smul_of_homogeneous (f := g) (p := p) (j := m)
    hg_hom hx0 (x := e)
  rw [hxe] at hscale
  rw [hscale]
  have hpow : ‖x‖ ^ (p - m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le hpm
  have he_bd : ‖iteratedFDeriv ℝ m g e‖ ≤ C := (hC₀ e he).trans (le_max_left _ _)
  calc ‖x‖ ^ (p - m) * ‖iteratedFDeriv ℝ m g e‖
      ≤ 1 * C := mul_le_mul hpow he_bd (norm_nonneg _) zero_le_one
    _ = C := one_mul C

/-- Smooth $C^3$ positive radial profile matching $r^{-\gamma/2}$ on $[r_0, \infty)$ via its cubic
Taylor expansion on $(-\infty, r_0]$. -/
def radialPosProfile (r₀ γ r : ℝ) : ℝ :=
  if r ≤ r₀ then
    taylorCubicAt (r₀ ^ (-γ / 2)) (-(γ / 2) * r₀ ^ (-γ / 2 - 1))
      ((γ / 2) * (γ / 2 + 1) * r₀ ^ (-γ / 2 - 2))
      (-(γ / 2) * (γ / 2 + 1) * (γ / 2 + 2) * r₀ ^ (-γ / 2 - 3)) r₀ r
  else r ^ (-γ / 2)

theorem radialPosProfile_def (r₀ γ r : ℝ) :
    radialPosProfile r₀ γ r =
      if r ≤ r₀ then
        taylorCubicAt (r₀ ^ (-γ / 2)) (-(γ / 2) * r₀ ^ (-γ / 2 - 1))
          ((γ / 2) * (γ / 2 + 1) * r₀ ^ (-γ / 2 - 2))
          (-(γ / 2) * (γ / 2 + 1) * (γ / 2 + 2) * r₀ ^ (-γ / 2 - 3)) r₀ r
      else r ^ (-γ / 2) := rfl

theorem radialPosProfile_of_ge {r₀ γ r : ℝ} (hr : r₀ ≤ r) :
    radialPosProfile r₀ γ r = r ^ (-γ / 2) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [radialPosProfile_def]
  · simp [radialPosProfile_def, not_le_of_gt hlt]

/-- Smooth $C^3$ positive radial barrier `radialPosFun r₀ γ x = radialPosProfile r₀ γ (‖x‖ ^ 2)`
coinciding with `‖x‖ ^ (-γ)` for `r₀ ≤ ‖x‖ ^ 2`. -/
def radialPosFun {N : ℕ} (r₀ γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  radialPosProfile r₀ γ (‖x‖ ^ 2)

theorem radialPosFun_def {N : ℕ} (r₀ γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialPosFun r₀ γ x = radialPosProfile r₀ γ (‖x‖ ^ 2) := rfl

theorem radialPosFun_eq_norm_rpow {N : ℕ} {r₀ γ : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : r₀ ≤ ‖x‖ ^ 2) :
    radialPosFun r₀ γ x = ‖x‖ ^ (-γ) := by
  rw [radialPosFun_def, radialPosProfile_of_ge hx, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul (norm_nonneg x)]
  congr 1; push_cast; ring

theorem contDiff_radialPosProfile {r₀ γ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ 3 (radialPosProfile r₀ γ) := by
  have h := contDiffOn_univ.2 (contDiff_three_piecewise_rpow (c := 1) (a := -γ / 2) hr₀)
  refine contDiffOn_univ.1 (h.congr fun r _ ↦ ?_)
  simp only [radialPosProfile_def, one_mul]
  split_ifs <;> congr 2 <;> ring

theorem contDiff_radialPosFun {N : ℕ} {r₀ γ : ℝ} (hr₀ : 0 < r₀) :
    ContDiff ℝ 3 (radialPosFun (N := N) r₀ γ) :=
  (contDiff_radialPosProfile hr₀).comp (contDiff_norm_sq ℝ)

theorem radialPosProfile_pos {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) (r : ℝ) :
    0 < radialPosProfile r₀ γ r := by
  rw [radialPosProfile_def]
  split_ifs with hr
  · rw [taylorCubicAt_def]
    have h0 : 0 < r₀ ^ (-γ / 2) := Real.rpow_pos_of_pos hr₀ _
    have h1 : 0 ≤ -(γ / 2) * r₀ ^ (-γ / 2 - 1) * (r - r₀) :=
      mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (sub_nonpos.2 hr)
    have h2 : 0 ≤ (γ / 2) * (γ / 2 + 1) * r₀ ^ (-γ / 2 - 2) / 2 * (r - r₀) ^ 2 := by positivity
    have h3 : 0 ≤ -(γ / 2) * (γ / 2 + 1) * (γ / 2 + 2) * r₀ ^ (-γ / 2 - 3) / 6 *
        (r - r₀) ^ 3 := by
      refine mul_nonneg_of_nonpos_of_nonpos ?_ (Odd.pow_nonpos (by decide) (sub_nonpos.2 hr))
      have ha : 0 ≤ (γ / 2) * (γ / 2 + 1) * (γ / 2 + 2) * r₀ ^ (-γ / 2 - 3) := by positivity
      linarith
    linarith
  · exact Real.rpow_pos_of_pos (hr₀.trans (lt_of_not_ge hr)) _

theorem radialPosFun_pos {N : ℕ} {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin N)) :
    0 < radialPosFun r₀ γ x :=
  radialPosProfile_pos hr₀ hγ (‖x‖ ^ 2)

theorem deriv_radialPosProfile_neg {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) (r : ℝ) :
    deriv (radialPosProfile r₀ γ) r < 0 := by
  have heq : radialPosProfile r₀ γ = fun t ↦ if t ≤ r₀ then taylorCubicAt (1 * r₀ ^ (-γ / 2))
      (1 * (-γ / 2) * r₀ ^ (-γ / 2 - 1)) (1 * (-γ / 2) * (-γ / 2 - 1) * r₀ ^ (-γ / 2 - 2))
      (1 * (-γ / 2) * (-γ / 2 - 1) * (-γ / 2 - 2) * r₀ ^ (-γ / 2 - 3)) r₀ t
      else 1 * t ^ (-γ / 2) := by
    ext t; simp only [radialPosProfile_def, one_mul]; split_ifs <;> congr 2 <;> ring
  rw [heq, deriv_piecewise_rpow hr₀, deriv_taylorCubicAt]
  split_ifs with hr
  · have h1 : 1 * (-γ / 2) * r₀ ^ (-γ / 2 - 1) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hr₀ _)
    have h2 : 1 * (-γ / 2) * (-γ / 2 - 1) * r₀ ^ (-γ / 2 - 2) * (r - r₀) ≤ 0 := by
      have hc : 0 ≤ (-γ / 2) * (-γ / 2 - 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have ha : 0 ≤ 1 * (-γ / 2) * (-γ / 2 - 1) * r₀ ^ (-γ / 2 - 2) := by
        rw [one_mul]; exact mul_nonneg hc (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.2 hr)
    have h3 : 1 * (-γ / 2) * (-γ / 2 - 1) * (-γ / 2 - 2) * r₀ ^ (-γ / 2 - 3) / 2 *
        (r - r₀) ^ 2 ≤ 0 := by
      have hc : 0 ≤ (-γ / 2) * (-γ / 2 - 1) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hc2 : (-γ / 2) * (-γ / 2 - 1) * (-γ / 2 - 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc (by linarith)
      have ha : 1 * (-γ / 2) * (-γ / 2 - 1) * (-γ / 2 - 2) * r₀ ^ (-γ / 2 - 3) ≤ 0 := by
        rw [one_mul]; exact mul_nonpos_of_nonpos_of_nonneg hc2 (by positivity)
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ha zero_le_two)
        (sq_nonneg _)
    linarith
  · exact mul_neg_of_neg_of_pos (by linarith)
      (Real.rpow_pos_of_pos (hr₀.trans (lt_of_not_ge hr)) _)

theorem strictAnti_radialPosProfile {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    StrictAnti (radialPosProfile r₀ γ) :=
  strictAnti_of_deriv_neg (deriv_radialPosProfile_neg hr₀ hγ)

theorem strictAntiOn_radialPosProfile {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    StrictAntiOn (radialPosProfile r₀ γ) (Set.Ici 0) :=
  fun _ _ _ _ h ↦ strictAnti_radialPosProfile hr₀ hγ h

theorem convexOn_radialPosProfile_and_deriv2 {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ici 0) (radialPosProfile r₀ γ) ∧
      ConvexOn ℝ (Set.Ici 0) (deriv (deriv (radialPosProfile r₀ γ))) := by
  have heq : radialPosProfile r₀ γ = fun t ↦ if t ≤ r₀ then taylorCubicAt (1 * r₀ ^ (-γ / 2))
      (1 * (-γ / 2) * r₀ ^ (-γ / 2 - 1)) (1 * (-γ / 2) * (-γ / 2 - 1) * r₀ ^ (-γ / 2 - 2))
      (1 * (-γ / 2) * (-γ / 2 - 1) * (-γ / 2 - 2) * r₀ ^ (-γ / 2 - 3)) r₀ t
      else 1 * t ^ (-γ / 2) := by
    ext t; simp only [radialPosProfile_def, one_mul]; split_ifs <;> congr 2 <;> ring
  rw [heq]
  refine convexOn_deriv_deriv_piecewise_rpow (c := 1) (a := -γ / 2) hr₀ ?_ ?_ (by linarith)
  · rw [one_mul]; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · have h2 : 0 ≤ 1 * (-γ / 2) * (-γ / 2 - 1) := by
      rw [one_mul]; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)

theorem convexOn_radialPosProfile {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ici 0) (radialPosProfile r₀ γ) :=
  (convexOn_radialPosProfile_and_deriv2 hr₀ hγ).1

theorem convexOn_deriv_deriv_radialPosProfile {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    ConvexOn ℝ (Set.Ici 0) (deriv (deriv (radialPosProfile r₀ γ))) :=
  (convexOn_radialPosProfile_and_deriv2 hr₀ hγ).2

theorem exists_bound_iteratedFDeriv_radialPosFun {N : ℕ} {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ)
    {m : ℕ} (hm : m ≤ 3) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m (radialPosFun r₀ γ) x‖ ≤ M :=
  exists_bound_iteratedFDeriv_of_eq_norm_rpow (contDiff_radialPosFun hr₀) (Real.sqrt_pos.2 hr₀)
    (fun x hx ↦ by
      rw [one_mul]
      have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt (Real.sqrt_nonneg _) hx
      have hsq : r₀ < ‖x‖ ^ 2 := (Real.sqrt_lt' hx_pos).1 hx
      exact radialPosFun_eq_norm_rpow hsq.le)
    hm (by linarith)

theorem exists_bound_radialPosFun {N : ℕ} {r₀ γ : ℝ} (hr₀ : 0 < r₀) (hγ : 0 < γ) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), |radialPosFun r₀ γ x| ≤ M := by
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_radialPosFun (N := N) hr₀ hγ (m := 0) (by omega)
  exact ⟨M, fun x ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM x⟩

theorem memGrowthSpace_radialPosFun {N : ℕ} {s r₀ γ : ℝ} (hs₀ : 0 < s) (hr₀ : 0 < r₀)
    (hγ : 0 < γ) :
    MemGrowthSpace s (radialPosFun (N := N) r₀ γ) := by
  obtain ⟨M, hM⟩ := exists_bound_radialPosFun (N := N) hr₀ hγ
  exact MemGrowthSpaceOn.of_bounded hs₀ (halfSpacePos N)
    (contDiff_radialPosFun hr₀).continuous.measurable hM

/-- Smooth $C^3$ negative radial profile matching $-r^{\gamma/2}$ on $[1, \infty)$ via its
cubic Taylor expansion on $(-\infty, 1]$. -/
def radialNegProfile (γ r : ℝ) : ℝ :=
  if r ≤ 1 then
    taylorCubicAt (-1) (-(γ / 2)) ((γ / 2) * (1 - γ / 2))
      (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2)) 1 r
  else -(r ^ (γ / 2))

theorem radialNegProfile_def (γ r : ℝ) :
    radialNegProfile γ r =
      if r ≤ 1 then
        taylorCubicAt (-1) (-(γ / 2)) ((γ / 2) * (1 - γ / 2))
          (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2)) 1 r
      else -(r ^ (γ / 2)) := rfl

theorem radialNegProfile_of_ge {γ r : ℝ} (hr : 1 ≤ r) :
    radialNegProfile γ r = -(r ^ (γ / 2)) := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · simp [radialNegProfile_def]
  · simp [radialNegProfile_def, not_le_of_gt hlt]

/-- Smooth $C^3$ negative radial barrier `radialNegFun γ x = radialNegProfile γ (‖x‖ ^ 2)`
coinciding with `-‖x‖ ^ γ` for `1 ≤ ‖x‖`. -/
def radialNegFun {N : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  radialNegProfile γ (‖x‖ ^ 2)

theorem radialNegFun_def {N : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    radialNegFun γ x = radialNegProfile γ (‖x‖ ^ 2) := rfl

theorem radialNegFun_eq_neg_norm_rpow {N : ℕ} {γ : ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : 1 ≤ ‖x‖) :
    radialNegFun γ x = -(‖x‖ ^ γ) := by
  have hx2 : 1 ≤ ‖x‖ ^ 2 := by nlinarith
  rw [radialNegFun_def, radialNegProfile_of_ge hx2, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul (norm_nonneg x)]
  congr 2; push_cast; ring

theorem contDiff_radialNegProfile (γ : ℝ) :
    ContDiff ℝ 3 (radialNegProfile γ) := by
  have h := contDiffOn_univ.2 (contDiff_three_piecewise_rpow (c := -1) (a := γ / 2) one_pos)
  refine contDiffOn_univ.1 (h.congr fun r _ ↦ ?_)
  simp only [radialNegProfile_def, Real.one_rpow, neg_mul, one_mul]
  split_ifs <;> congr 2 <;> ring

theorem contDiff_radialNegFun {N : ℕ} (γ : ℝ) :
    ContDiff ℝ 3 (radialNegFun (N := N) γ) :=
  (contDiff_radialNegProfile γ).comp (contDiff_norm_sq ℝ)

theorem deriv_radialNegProfile_neg {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (r : ℝ) :
    deriv (radialNegProfile γ) r < 0 := by
  have heq : radialNegProfile γ = fun t ↦ if t ≤ 1 then taylorCubicAt (-1 * 1 ^ (γ / 2))
      (-1 * (γ / 2) * 1 ^ (γ / 2 - 1)) (-1 * (γ / 2) * (γ / 2 - 1) * 1 ^ (γ / 2 - 2))
      (-1 * (γ / 2) * (γ / 2 - 1) * (γ / 2 - 2) * 1 ^ (γ / 2 - 3)) 1 t
      else -1 * t ^ (γ / 2) := by
    ext t
    simp only [radialNegProfile_def, Real.one_rpow, neg_mul, one_mul]
    split_ifs <;> congr 2 <;> ring
  rw [heq, deriv_piecewise_rpow one_pos, deriv_taylorCubicAt]
  split_ifs with hr
  · have h1 : -1 * (γ / 2) * (1 : ℝ) ^ (γ / 2 - 1) < 0 := by simp; linarith
    have h2 : -1 * (γ / 2) * (γ / 2 - 1) * (1 : ℝ) ^ (γ / 2 - 2) * (r - 1) ≤ 0 := by
      simp only [Real.one_rpow, mul_one]
      have hc : 0 ≤ -1 * (γ / 2) * (γ / 2 - 1) := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.2 hr)
    have h3 : -1 * (γ / 2) * (γ / 2 - 1) * (γ / 2 - 2) * (1 : ℝ) ^ (γ / 2 - 3) / 2 *
        (r - 1) ^ 2 ≤ 0 := by
      simp only [Real.one_rpow, mul_one]
      have hp : 0 ≤ (γ / 2) * (1 - γ / 2) := by nlinarith
      have ha : -1 * (γ / 2) * (γ / 2 - 1) * (γ / 2 - 2) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ha zero_le_two)
        (sq_nonneg _)
    linarith
  · have hpos : 0 < r := zero_lt_one.trans (lt_of_not_ge hr)
    have hp : 0 < r ^ (γ / 2 - 1) := Real.rpow_pos_of_pos hpos _
    nlinarith

theorem strictAntiOn_radialNegProfile {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictAntiOn (radialNegProfile γ) (Set.Ici 0) :=
  fun _ _ _ _ h ↦ strictAnti_of_deriv_neg (deriv_radialNegProfile_neg hγ₀ hγ₁) h

theorem convexOn_radialNegProfile_and_deriv2 {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ConvexOn ℝ (Set.Ici 0) (radialNegProfile γ) ∧
      ConvexOn ℝ (Set.Ici 0) (deriv (deriv (radialNegProfile γ))) := by
  have heq : radialNegProfile γ = fun t ↦ if t ≤ 1 then taylorCubicAt (-1 * 1 ^ (γ / 2))
      (-1 * (γ / 2) * 1 ^ (γ / 2 - 1)) (-1 * (γ / 2) * (γ / 2 - 1) * 1 ^ (γ / 2 - 2))
      (-1 * (γ / 2) * (γ / 2 - 1) * (γ / 2 - 2) * 1 ^ (γ / 2 - 3)) 1 t
      else -1 * t ^ (γ / 2) := by
    ext t
    simp only [radialNegProfile_def, Real.one_rpow, neg_mul, one_mul]
    split_ifs <;> congr 2 <;> ring
  rw [heq]
  refine convexOn_deriv_deriv_piecewise_rpow (c := -1) (a := γ / 2) one_pos ?_ ?_ (by linarith)
  · nlinarith
  · have hp : 0 ≤ (γ / 2) * (1 - γ / 2) := by nlinarith
    nlinarith

theorem convexOn_radialNegProfile {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ConvexOn ℝ (Set.Ici 0) (radialNegProfile γ) :=
  (convexOn_radialNegProfile_and_deriv2 hγ₀ hγ₁).1

theorem convexOn_deriv_deriv_radialNegProfile {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    ConvexOn ℝ (Set.Ici 0) (deriv (deriv (radialNegProfile γ))) :=
  (convexOn_radialNegProfile_and_deriv2 hγ₀ hγ₁).2

theorem radialNegProfile_le {γ r : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hr : 0 ≤ r) :
    radialNegProfile γ r ≤ -(r ^ (γ / 2)) := by
  rcases le_or_gt 1 r with hge | hlt
  · rw [radialNegProfile_of_ge hge]
  · let P := taylorCubicAt (-1) (-(γ / 2)) ((γ / 2) * (1 - γ / 2))
      (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2)) 1
    let d : ℝ → ℝ := fun t ↦ -(t ^ (γ / 2)) - P t
    let d1 : ℝ → ℝ := fun t ↦ -(γ / 2) * t ^ (γ / 2 - 1) - deriv P t
    let d2 : ℝ → ℝ := fun t ↦ (γ / 2) * (1 - γ / 2) * t ^ (γ / 2 - 2) - deriv (deriv P) t
    let d3 : ℝ → ℝ := fun t ↦
      -(γ / 2) * (1 - γ / 2) * (2 - γ / 2) * t ^ (γ / 2 - 3) -
        (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2))
    have hP_cd : ContDiff ℝ 3 P := contDiff_taylorCubicAt _ _ _ _ 1
    have hd3_nonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, d3 t ≤ 0 := fun t ⟨ht0, ht1⟩ ↦ by
      have hpow : 1 ≤ t ^ (γ / 2 - 3) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith)
      have hp : 0 ≤ (γ / 2) * (1 - γ / 2) := by nlinarith
      have ha : 0 ≤ (γ / 2) * (1 - γ / 2) * (2 - γ / 2) := by nlinarith
      dsimp only [d3]
      nlinarith
    have hd2_anti : AntitoneOn d2 (Set.Ioc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d3) (convex_Ioc 0 1) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_
          ((hP_cd.deriv' : ContDiff ℝ 2 (deriv P)).continuous_deriv (by norm_num)).continuousOn
        exact (continuousOn_id.rpow_const
          fun t (ht : t ∈ Set.Ioc 0 1) ↦ Or.inl ht.1.ne').const_mul _
      · intro t ht
        rw [interior_Ioc] at ht
        have hpow := (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := γ / 2 - 2)).const_mul
          ((γ / 2) * (1 - γ / 2))
        have hdP := hasDerivAt_deriv_deriv_taylorCubicAt (-1) (-(γ / 2))
          ((γ / 2) * (1 - γ / 2)) (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2)) 1 t
        refine ((hpow.sub hdP).congr_deriv ?_).hasDerivWithinAt
        dsimp only [d3]
        rw [show γ / 2 - 2 - 1 = γ / 2 - 3 by ring]
        ring
      · intro t ht
        rw [interior_Ioc] at ht
        exact hd3_nonpos t ht
    have hd2_nonneg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ d2 t := fun t ht ↦ by
      have h1 : d2 1 = 0 := by
        dsimp only [d2, P]
        rw [deriv_deriv_taylorCubicAt]
        simp only [Real.one_rpow, mul_one, sub_self, mul_zero, add_zero]
      rw [← h1]
      exact hd2_anti ht ⟨zero_lt_one, le_rfl⟩ ht.2
    have hd1_mono : MonotoneOn d1 (Set.Ioc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d2) (convex_Ioc 0 1) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ (hP_cd.continuous_deriv (by norm_num)).continuousOn
        exact (continuousOn_id.rpow_const
          fun t (ht : t ∈ Set.Ioc 0 1) ↦ Or.inl ht.1.ne').const_mul _
      · intro t ht
        rw [interior_Ioc] at ht
        have hpow := (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := γ / 2 - 1)).const_mul
          (-(γ / 2))
        have hdP := hasDerivAt_deriv_taylorCubicAt (-1) (-(γ / 2))
          ((γ / 2) * (1 - γ / 2)) (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2)) 1 t
        refine ((hpow.sub hdP).congr_deriv ?_).hasDerivWithinAt
        dsimp only [d2, P]
        rw [deriv_deriv_taylorCubicAt, show γ / 2 - 1 - 1 = γ / 2 - 2 by ring]
        ring
      · intro t ht
        rw [interior_Ioc] at ht
        exact hd2_nonneg t ⟨ht.1, ht.2.le⟩
    have hd1_nonpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, d1 t ≤ 0 := fun t ht ↦ by
      have h1 : d1 1 = 0 := by
        dsimp only [d1, P]
        rw [deriv_taylorCubicAt]
        simp only [Real.one_rpow, mul_one, sub_self, mul_zero, add_zero]
        ring
      rw [← h1]
      exact hd1_mono ht ⟨zero_lt_one, le_rfl⟩ ht.2
    have hd_anti : AntitoneOn d (Set.Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := d1) (convex_Icc 0 1) ?_ ?_ ?_
      · refine ContinuousOn.sub ?_ hP_cd.continuous.continuousOn
        exact (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).neg.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        have hpow := (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne') (p := γ / 2)).neg
        have hdP := hasDerivAt_taylorCubicAt (-1) (-(γ / 2))
          ((γ / 2) * (1 - γ / 2)) (-(γ / 2) * (1 - γ / 2) * (2 - γ / 2)) 1 t
        refine ((hpow.sub hdP).congr_deriv ?_).hasDerivWithinAt
        dsimp only [d1, P]
        rw [deriv_taylorCubicAt]
        ring
      · intro t ht
        rw [interior_Icc] at ht
        exact hd1_nonpos t ⟨ht.1, ht.2.le⟩
    have hd_nonneg : 0 ≤ d r := by
      have h1 : d 1 = 0 := by simp [d, P]
      rw [← h1]
      exact hd_anti ⟨hr, hlt.le⟩ ⟨zero_le_one, le_rfl⟩ hlt.le
    rw [radialNegProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
    dsimp only [d, P] at hd_nonneg
    linarith

theorem exists_bound_iteratedFDeriv_radialNegFun {N : ℕ} {γ : ℝ} (_hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₃ : m ≤ 3) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m (radialNegFun γ) x‖ ≤ M :=
  exists_bound_iteratedFDeriv_of_eq_norm_rpow (contDiff_radialNegFun γ) one_pos
    (fun x hx ↦ by
      rw [neg_one_mul]
      exact radialNegFun_eq_neg_norm_rpow hx.le)
    hm₃ (by
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
      linarith)

theorem memGrowthSpace_radialNegFun {N : ℕ} {s γ : ℝ} (hs : 1 / 2 < s) (hγ₀ : 0 < γ)
    (hγ₁ : γ < 1) :
    MemGrowthSpace s (radialNegFun (N := N) γ) := by
  refine ⟨fun x _ ξ _ ↦ ?_, γ, ⟨hγ₀.le, by linarith⟩, ?_⟩
  · exact ((contDiff_radialNegFun γ).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).measurable
  · obtain ⟨M₀, hM₀⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 1).exists_bound_of_continuousOn
        (contDiff_radialNegFun γ).continuous.continuousOn
    refine ⟨max M₀ 1, by positivity, fun x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ 1
    · have hx1 : 1 ≤ (1 + ‖x‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg x]) hγ₀.le
      have hbx : |radialNegFun γ x| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ x (mem_closedBall_zero_iff.2 hx)
      calc |radialNegFun γ x| ≤ max M₀ 1 * 1 := by linarith [le_max_left M₀ 1]
        _ ≤ max M₀ 1 * (1 + ‖x‖) ^ γ := mul_le_mul_of_nonneg_left hx1 (by positivity)
    · rw [not_le] at hx
      rw [radialNegFun_eq_neg_norm_rpow hx.le, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
      have hpow : ‖x‖ ^ γ ≤ (1 + ‖x‖) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg x) (by linarith) hγ₀.le
      have hle : 1 ≤ max M₀ 1 := le_max_right M₀ 1
      calc ‖x‖ ^ γ ≤ 1 * (1 + ‖x‖) ^ γ := by linarith
        _ ≤ max M₀ 1 * (1 + ‖x‖) ^ γ := mul_le_mul_of_nonneg_right hle (by positivity)

end RadialProfiles

/-! ### Differentiation under the fractional integral (`lem1`) -/

section ParametricDiff

private theorem norm_secondDiff_le_of_iteratedFDeriv_two_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {u : E → G} (hu : ContDiff ℝ 2 u) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ y : E, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) (x h : E) :
    ‖u (x + h) + u (x - h) - (2 : ℝ) • u x‖ ≤ 2 * M * ‖h‖ ^ 2 := by
  have hu_diff : ∀ y : E, DifferentiableAt ℝ u y := fun y ↦ hu.differentiable (by norm_num) y
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : ∀ y : E, DifferentiableAt ℝ (fderiv ℝ u) y :=
    fun y ↦ hfd_c1.differentiable one_ne_zero y
  have hM_bd : ∀ y : E, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M := fun y ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (fderiv ℝ u) (x := y),
      norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (n := 1) (x := y)]
    exact hbd y
  let g : ℝ → G := fun t ↦ u (x + t • h) + u (x - t • h) - (2 : ℝ) • u x
  let g' : ℝ → G := fun t ↦ (fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)) h
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have h2 : HasDerivAt (fun s : ℝ ↦ x - s • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub x
    have hu1 : HasDerivAt (fun s : ℝ ↦ u (x + s • h)) (fderiv ℝ u (x + t • h) h) t :=
      (hu_diff _).hasFDerivAt.comp_hasDerivAt t h1
    have hu2 : HasDerivAt (fun s : ℝ ↦ u (x - s • h)) (-(fderiv ℝ u (x - t • h) h)) t := by
      simpa [Function.comp_def] using (hu_diff _).hasFDerivAt.comp_hasDerivAt t h2
    simpa [g, g', sub_eq_add_neg] using (hu1.add hu2).sub_const ((2 : ℝ) • u x)
  have hbd_g' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * M * ‖h‖ ^ 2 := fun t ht ↦ by
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hfd_diff y) (fun y _ ↦ hM_bd y) (mem_univ (x - t • h)) (mem_univ (x + t • h))
    have hdist : ‖(x + t • h) - (x - t • h)‖ ≤ 2 * ‖h‖ := by
      have heq : (x + t • h) - (x - t • h) = (2 * t) • h := by
        calc (x + t • h) - (x - t • h) = t • h + t • h := by abel
          _ = (2 * t) • h := by rw [← add_smul]; ring_nf
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
      nlinarith [ht.2, norm_nonneg h]
    calc ‖g' t‖ ≤ ‖fderiv ℝ u (x + t • h) - fderiv ℝ u (x - t • h)‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ h
      _ ≤ (M * ‖(x + t • h) - (x - t • h)‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right hmv (norm_nonneg h)
      _ ≤ (M * (2 * ‖h‖)) * ‖h‖ := by gcongr
      _ = 2 * M * ‖h‖ ^ 2 := by ring
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hdiff t ht).hasDerivWithinAt) hbd_g'
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g, two_smul]
  have hg1 : g 1 = u (x + h) + u (x - h) - (2 : ℝ) • u x := by simp [g]
  rw [hg1, hg0, sub_zero] at hmvt
  simpa using hmvt

private theorem fderiv_secondDiff_bound_integrableOn {s M₁ M₃ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    IntegrableOn
      (fun τ : ℝ ↦ if τ < 1 then 2 * M₃ * τ ^ (1 - 2 * s) else 4 * M₁ * τ ^ (-1 - 2 * s))
      (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun τ : ℝ ↦ 2 * M₃ * τ ^ (1 - 2 * s)) (Set.Ioo 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by linarith)).1.mono_set
      Ioo_subset_Ioc_self).const_mul _
  have h2 : IntegrableOn (fun τ : ℝ ↦ 4 * M₁ * τ ^ (-1 - 2 * s)) (Set.Ici 1) :=
    ((integrableOn_Ioi_rpow_of_lt (a := -1 - 2 * s) (by linarith) one_pos).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul _
  have hIoi : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext τ; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun h ↦ by
        rcases lt_or_ge τ 1 with h1 | h1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr h1],
      fun h ↦ h.elim And.left (lt_of_lt_of_le one_pos)⟩
  rw [hIoi]
  exact IntegrableOn.union (h1.congr_fun (fun τ hτ ↦ by simp [hτ.2]) measurableSet_Ioo)
    (h2.congr_fun (fun τ hτ ↦ by simp [not_lt_of_ge hτ]) measurableSet_Ici)

private theorem aestronglyMeasurable_fderiv_secondDiff {N : ℕ} {s : ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hfd_cd2 : ContDiff ℝ 2 (fderiv ℝ v)) (y : EuclideanSpace ℝ (Fin N)) :
    AEStronglyMeasurable (fun τ : ℝ ↦ (τ ^ (1 + 2 * s))⁻¹ •
      (fderiv ℝ v (y + τ • ξ) + fderiv ℝ v (y - τ • ξ) - (2 : ℝ) • fderiv ℝ v y))
      (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  have hpow : ContinuousAt (fun t : ℝ ↦ (t ^ (1 + 2 * s))⁻¹) τ :=
    (Real.continuousAt_rpow_const τ (1 + 2 * s) (Or.inl hτ.ne')).inv₀
      (Real.rpow_pos_of_pos hτ _).ne'
  have hfd_cont : Continuous (fderiv ℝ v) := hfd_cd2.continuous
  have htop : Continuous (fun t : ℝ ↦ fderiv ℝ v (y + t • ξ) + fderiv ℝ v (y - t • ξ) -
      (2 : ℝ) • fderiv ℝ v y) :=
    ((hfd_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (hfd_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))).sub
      continuous_const
  exact (hpow.smul htop.continuousAt).continuousWithinAt

private theorem norm_fderiv_secondDiff_le {N : ℕ} {s M₁ M₃ : ℝ} (hM₃_nn : 0 ≤ M₃)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hfd_cd2 : ContDiff ℝ 2 (fderiv ℝ v))
    (hM₁ : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁) (hM₃ : ∀ x, ‖iteratedFDeriv ℝ 3 v x‖ ≤ M₃)
    (z : EuclideanSpace ℝ (Fin N)) {τ : ℝ} (hτ : 0 < τ) :
    ‖(τ ^ (1 + 2 * s))⁻¹ •
      (fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) - (2 : ℝ) • fderiv ℝ v z)‖ ≤
      if τ < 1 then 2 * M₃ * τ ^ (1 - 2 * s) else 4 * M₁ * τ ^ (-1 - 2 * s) := by
  have hpow_pos : 0 < τ ^ (1 + 2 * s) := Real.rpow_pos_of_pos hτ _
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpow_pos]
  split_ifs with hτ1
  · have hbd3 : ∀ w : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ 2 (fderiv ℝ v) w‖ ≤ M₃ :=
      fun w ↦ by
        rw [norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := v) (n := 2) (x := w)]
        exact hM₃ w
    have h2 := norm_secondDiff_le_of_iteratedFDeriv_two_le hfd_cd2 hM₃_nn hbd3 z (τ • ξ)
    rw [norm_smul, Real.norm_of_nonneg hτ.le, hξ, mul_one] at h2
    calc (τ ^ (1 + 2 * s))⁻¹ * ‖fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) -
          (2 : ℝ) • fderiv ℝ v z‖
        ≤ (τ ^ (1 + 2 * s))⁻¹ * (2 * M₃ * τ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hpow_pos.le)
      _ = 2 * M₃ * τ ^ (1 - 2 * s) := by
          rw [← Real.rpow_natCast τ 2, ← Real.rpow_neg hτ.le, mul_left_comm, ← Real.rpow_add hτ]
          congr 2; ring
  · have hnum : ‖fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) - (2 : ℝ) • fderiv ℝ v z‖ ≤
        4 * M₁ := by
      calc ‖fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) - (2 : ℝ) • fderiv ℝ v z‖
          ≤ ‖fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ)‖ + ‖(2 : ℝ) • fderiv ℝ v z‖ :=
            norm_sub_le _ _
        _ ≤ ‖fderiv ℝ v (z + τ • ξ)‖ + ‖fderiv ℝ v (z - τ • ξ)‖ +
            ‖(2 : ℝ) • fderiv ℝ v z‖ := by gcongr; exact norm_add_le _ _
        _ ≤ M₁ + M₁ + 2 * M₁ := by
            rw [norm_smul, Real.norm_of_nonneg zero_le_two]
            linarith [hM₁ (z + τ • ξ), hM₁ (z - τ • ξ), hM₁ z]
        _ = 4 * M₁ := by ring
    calc (τ ^ (1 + 2 * s))⁻¹ * ‖fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) -
          (2 : ℝ) • fderiv ℝ v z‖
        ≤ (τ ^ (1 + 2 * s))⁻¹ * (4 * M₁) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.2 hpow_pos.le)
      _ = 4 * M₁ * τ ^ (-1 - 2 * s) := by
          rw [← Real.rpow_neg hτ.le, mul_comm]
          congr 2; ring

private theorem memGrowthSpaceOn_univ_of_bounded_deriv {N : ℕ} {s M₁ : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cont : Continuous v) (hv_diff : Differentiable ℝ v)
    (hM₁_nn : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁)
    (hcase : (∃ M₀ : ℝ, ∀ x, |v x| ≤ M₀) ∨ 1 / 2 < s) (hs₀ : 0 < s) :
    MemGrowthSpaceOn s Set.univ v := by
  rcases hcase with ⟨M₀, hM₀⟩ | hs_half
  · exact MemGrowthSpaceOn.of_bounded hs₀ Set.univ hv_cont.measurable hM₀
  · refine ⟨fun x _ η _ ↦ (hv_cont.comp (continuous_const.add
        (continuous_id.smul continuous_const))).measurable, 1, ⟨zero_le_one, by linarith⟩,
      |v 0| + M₁ + 1, by positivity, fun x ↦ ?_⟩
    have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hv_diff z)
      (fun z _ ↦ hM₁ z) (mem_univ 0) (mem_univ x)
    rw [sub_zero, Real.norm_eq_abs] at hmv
    have h1 : |v x| ≤ |v 0| + M₁ * ‖x‖ := by
      calc |v x| = |(v x - v 0) + v 0| := by ring_nf
        _ ≤ |v x - v 0| + |v 0| := abs_add_le _ _
        _ ≤ M₁ * ‖x‖ + |v 0| := by linarith
        _ = |v 0| + M₁ * ‖x‖ := by ring
    rw [Real.rpow_one]
    have hnx : 0 ≤ ‖x‖ := norm_nonneg x
    calc |v x| ≤ |v 0| + M₁ * ‖x‖ := h1
      _ ≤ (|v 0| + M₁ + 1) * (1 + ‖x‖) := by
          have h0 : 0 ≤ |v 0| := abs_nonneg (v 0)
          nlinarith

private theorem aestronglyMeasurable_secondDiffIntegrand {N : ℕ} {s : ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_cont : Continuous v)
    (z : EuclideanSpace ℝ (Fin N)) :
    AEStronglyMeasurable (secondDiffIntegrand s ξ v z) (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun τ (hτ : 0 < τ) ↦ ?_) measurableSet_Ioi
  have hpow : ContinuousAt (fun t : ℝ ↦ t ^ (1 + 2 * s)) τ :=
    Real.continuousAt_rpow_const τ (1 + 2 * s) (Or.inl hτ.ne')
  have htop : Continuous (fun t : ℝ ↦ v (z + t • ξ) + v (z - t • ξ) - 2 * v z) :=
    ((hv_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).add
      (hv_cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))).sub
      continuous_const
  exact (htop.continuousAt.div hpow (Real.rpow_pos_of_pos hτ _).ne').continuousWithinAt

private theorem hasFDerivAt_secondDiffIntegrand_pt {N : ℕ} {s : ℝ}
    {ξ : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_diff : ∀ w, DifferentiableAt ℝ v w) {τ : ℝ} (hτ : 0 < τ)
    (z : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun w ↦ secondDiffIntegrand s ξ v w τ)
      ((τ ^ (1 + 2 * s))⁻¹ • (fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) -
        (2 : ℝ) • fderiv ℝ v z)) z := by
  have _ := hτ
  have h1 : HasFDerivAt (fun w ↦ v (w + τ • ξ)) (fderiv ℝ v (z + τ • ξ)) z :=
    ((hv_diff (z + τ • ξ)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).add_const (τ • ξ))).congr_fderiv (ContinuousLinearMap.comp_id _)
  have h2 : HasFDerivAt (fun w ↦ v (w - τ • ξ)) (fderiv ℝ v (z - τ • ξ)) z :=
    ((hv_diff (z - τ • ξ)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const (τ • ξ))).congr_fderiv (ContinuousLinearMap.comp_id _)
  have h3 : HasFDerivAt (fun w ↦ 2 * v w) ((2 : ℝ) • fderiv ℝ v z) z :=
    (hv_diff z).hasFDerivAt.const_mul 2
  have hsub := ((h1.add h2).sub h3).const_smul (τ ^ (1 + 2 * s))⁻¹
  refine hsub.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  simp only [secondDiffIntegrand_def, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    div_eq_inv_mul]

/-- Parametric differentiation under the directional fractional operator (`lem1`). -/
theorem hasFDerivAt_dirFracOp {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiff ℝ 3 v)
    (hbd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m v x‖ ≤ M)
    (hcase : (∃ M₀ : ℝ, ∀ x, |v x| ≤ M₀) ∨ 1 / 2 < s)
    (y : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun z ↦ dirFracOp s ξ v z)
      (fracConst s • ∫ τ in Set.Ioi (0 : ℝ),
        (τ ^ (1 + 2 * s))⁻¹ • (fderiv ℝ v (y + τ • ξ) + fderiv ℝ v (y - τ • ξ) -
          (2 : ℝ) • fderiv ℝ v y)) y := by
  obtain ⟨M₁, hM₁⟩ := hbd 1 le_rfl (by omega)
  obtain ⟨M₂, hM₂⟩ := hbd 2 (by omega) (by omega)
  obtain ⟨M₃, hM₃⟩ := hbd 3 (by omega) le_rfl
  set M₁' := max M₁ 0
  set M₂' := max M₂ 0
  set M₃' := max M₃ 0
  have hM₁' : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁' := fun x ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) v (x := x)]
    exact (hM₁ x).trans (le_max_left _ _)
  have hM₂' : ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ M₂' := fun x ↦ (hM₂ x).trans (le_max_left _ _)
  have hM₃' : ∀ x, ‖iteratedFDeriv ℝ 3 v x‖ ≤ M₃' := fun x ↦ (hM₃ x).trans (le_max_left _ _)
  have hv_cd2 : ContDiff ℝ 2 v := hv.of_le (by norm_num)
  have hfd_cd2 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (m := 2) (by norm_num)
  have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hv_mem : MemGrowthSpaceOn s Set.univ v :=
    memGrowthSpaceOn_univ_of_bounded_deriv hv.continuous hv_diff
      (le_max_right M₁ 0) hM₁' hcase hs₀
  have hquad : HasQuadDiffAt v y 1 (2 * M₂') := by
    refine ⟨one_pos, by positivity, fun h _ ↦ ?_⟩
    simpa [Real.norm_eq_abs, two_smul, smul_eq_mul] using
      norm_secondDiff_le_of_iteratedFDeriv_two_le hv_cd2 (le_max_right M₂ 0) hM₂' y h
  have hv_int : Integrable (secondDiffIntegrand s ξ v y) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_secondDiffIntegrand hs₀ hs₁ hv_mem (mem_univ y) hquad hξ
  let F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun z τ ↦ secondDiffIntegrand s ξ v z τ
  let F' : EuclideanSpace ℝ (Fin N) → ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :=
    fun z τ ↦ (τ ^ (1 + 2 * s))⁻¹ •
      (fderiv ℝ v (z + τ • ξ) + fderiv ℝ v (z - τ • ξ) - (2 : ℝ) • fderiv ℝ v z)
  let bnd : ℝ → ℝ := fun τ ↦
    if τ < 1 then 2 * M₃' * τ ^ (1 - 2 * s) else 4 * M₁' * τ ^ (-1 - 2 * s)
  have hF_meas : ∀ᶠ z in 𝓝 y, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
    Eventually.of_forall (aestronglyMeasurable_secondDiffIntegrand hv.continuous)
  have hF'_meas : AEStronglyMeasurable (F' y) (volume.restrict (Set.Ioi 0)) :=
    aestronglyMeasurable_fderiv_secondDiff hfd_cd2 y
  have h_bound : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0), ∀ z ∈ Set.univ, ‖F' z τ‖ ≤ bnd τ :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ z _ ↦
      norm_fderiv_secondDiff_le (le_max_right M₃ 0) hξ hfd_cd2 hM₁' hM₃' z hτ
  have hbnd_int : Integrable bnd (volume.restrict (Set.Ioi 0)) :=
    fderiv_secondDiff_bound_integrableOn hs₀ hs₁
  have h_diff : ∀ᵐ τ ∂volume.restrict (Set.Ioi 0),
      ∀ z ∈ Set.univ, HasFDerivAt (fun w ↦ F w τ) (F' z τ) z :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ z _ ↦
      hasFDerivAt_secondDiffIntegrand_pt (fun w ↦ hv_diff w) hτ z
  have hmain : HasFDerivAt (fun x ↦ ∫ τ in Set.Ioi (0 : ℝ), F x τ)
      (∫ τ in Set.Ioi (0 : ℝ), F' y τ) y :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le univ_mem hF_meas hv_int hF'_meas
      h_bound hbnd_int h_diff
  exact (hmain.const_smul (fracConst s)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem differentiable_dirFracOp {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiff ℝ 3 v)
    (hbd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m v x‖ ≤ M)
    (hcase : (∃ M₀ : ℝ, ∀ x, |v x| ≤ M₀) ∨ 1 / 2 < s) :
    Differentiable ℝ (fun z ↦ dirFracOp s ξ v z) :=
  fun y ↦ (hasFDerivAt_dirFracOp hs₀ hs₁ hξ hv hbd hcase y).differentiableAt

theorem fderiv_dirFracOp_apply {N : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {ξ : EuclideanSpace ℝ (Fin N)} (hξ : ‖ξ‖ = 1)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv : ContDiff ℝ 3 v)
    (hbd : ∀ m : ℕ, 1 ≤ m → m ≤ 3 →
      ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), ‖iteratedFDeriv ℝ m v x‖ ≤ M)
    (hcase : (∃ M₀ : ℝ, ∀ x, |v x| ≤ M₀) ∨ 1 / 2 < s)
    (y w : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun z ↦ dirFracOp s ξ v z) y w = dirFracOp s ξ (fun z ↦ fderiv ℝ v z w) y := by
  have hf := hasFDerivAt_dirFracOp hs₀ hs₁ hξ hv hbd hcase y
  rw [hf.fderiv]
  obtain ⟨M₁, hM₁⟩ := hbd 1 le_rfl (by omega)
  obtain ⟨M₃, hM₃⟩ := hbd 3 (by omega) le_rfl
  set M₁' := max M₁ 0
  set M₃' := max M₃ 0
  have hM₁' : ∀ x, ‖fderiv ℝ v x‖ ≤ M₁' := fun x ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) v (x := x)]
    exact (hM₁ x).trans (le_max_left _ _)
  have hM₃' : ∀ x, ‖iteratedFDeriv ℝ 3 v x‖ ≤ M₃' := fun x ↦ (hM₃ x).trans (le_max_left _ _)
  have hfd_cd2 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (m := 2) (by norm_num)
  let F' : ℝ → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun τ ↦ (τ ^ (1 + 2 * s))⁻¹ •
    (fderiv ℝ v (y + τ • ξ) + fderiv ℝ v (y - τ • ξ) - (2 : ℝ) • fderiv ℝ v y)
  have hF'_int : IntegrableOn F' (Set.Ioi 0) :=
    (fderiv_secondDiff_bound_integrableOn hs₀ hs₁).mono'
      (aestronglyMeasurable_fderiv_secondDiff hfd_cd2 y)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun τ hτ ↦
        norm_fderiv_secondDiff_le (le_max_right M₃ 0) hξ hfd_cd2 hM₁' hM₃' y hτ)
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, dirFracOp_def]
  rw [ContinuousLinearMap.integral_apply hF'_int w]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  simp only [F', secondDiffIntegrand_def, FunLike.coe_smul, FunLike.coe_sub,
    FunLike.coe_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    div_eq_inv_mul]

end ParametricDiff

end Papers.arxiv_2501_08657
