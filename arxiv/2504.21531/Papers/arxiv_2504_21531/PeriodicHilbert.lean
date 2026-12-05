module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrabet Becher, Maher Boudabra, Fathi
   Haggui, "A Numerical scheme to approximate the solution of the planar Skorokhod embedding
   problem", arXiv:2504.21531, https://arxiv.org/abs/2504.21531. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Hilbert Transform and Boundary Parametrization of Gross Domains

This module formalizes the periodic Hilbert transform and closed-form boundary parametrization
for step quantile functions from Section 2 of Becher, Boudabra, and Haggui (`arXiv:2504.21531`):

* **Definition 19** (`periodicHilbertTransform` and `HasPeriodicHilbertTransform`): the Cauchy
  principal-value periodic Hilbert transform
  `H{f}(x) = lim_{η → 0⁺} (2π)⁻¹ ∫_{η ≤ |t| ≤ π} f(x - t) cot(t / 2) dt`.
* Linearity of `periodicHilbertTransform` (`periodicHilbertTransform_zero`,
  `hasPeriodicHilbertTransform_add`, `hasPeriodicHilbertTransform_smul`,
  `periodicHilbertTransform_sum`).
* **Equation `\label{hilbert}`** (`periodicHilbertTransform_periodicIndicatorAbsIoo`): for
  `0 ≤ a < b ≤ π` and `u ∈ (-π, π) \ {±a, ±b}`, the Hilbert transform of the `2π`-periodic
  extension of `1_{a < |x| < b}` is
  `π⁻¹ log |sin((u - a) / 2) sin((u + b) / 2) / (sin((u - b) / 2) sin((u + a) / 2))|`.
* **Step-quantile Hilbert transform** (`periodicHilbertTransform_stepQuantile`): closed-form
  evaluation of `H{q_n(|·| / π)}(u)` as a finite logarithmic sum, giving the explicit boundary
  parametrization `t ↦ (q(|t|), H{q(|·| / π)}(π t))` for `t ∈ (-1, 1)` (`grossBoundaryParam`).

## Main declarations

* `Papers.«arxiv-2504.21531».periodicHilbertTransform`
* `Papers.«arxiv-2504.21531».HasPeriodicHilbertTransform`
* `Papers.«arxiv-2504.21531».periodicIndicatorAbsIoo`
* `Papers.«arxiv-2504.21531».periodicHilbertTransform_periodicIndicatorAbsIoo`
* `Papers.«arxiv-2504.21531».periodicHilbertTransform_stepQuantile`
* `Papers.«arxiv-2504.21531».grossBoundaryParam`
* `Papers.«arxiv-2504.21531».erratum_hilbert_ratio_neg`

## Source correspondence

Corresponds to `NumericalApproach.tex` (`arXiv:2504.21531`,
Section 2, lines 695–730):
* Boundary parametrization `t ∈ (-1, 1) ↦ (q(|t|), H{q(|·|)}(t))` (`grossBoundaryParam`)
* Definition 19 (`periodicHilbertTransform`, `HasPeriodicHilbertTransform`)
* Equation `\label{hilbert}` (`periodicHilbertTransform_periodicIndicatorAbsIoo`)
* Step-function formula (`periodicHilbertTransform_stepQuantile`)

## Formalization notes

In `NumericalApproach.tex`, eq. `\label{hilbert}` (line 716) omits the absolute value inside
`\ln(...)` (when `u ∈ (a, b)`, `sin((u - b) / 2) < 0` while the remaining three sine factors are
positive, so the ratio is strictly negative, verified in `erratum_hilbert_ratio_neg`), and line
727 omits the `π` rescaling in `sin((u ± π F(x_k)) / 2)` when composing `q_n` on `(0, 1)` with
`u ↦ |u| / π` on `(-π, π)`. Both are stated with exact absolute values and `π`-scaled endpoints
here.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2504_21531

/-! ### Definition 16: Cauchy principal-value periodic Hilbert transform -/

/-- The Cauchy principal-value periodic Hilbert transform of `f : ℝ → ℝ` at `x : ℝ`
(Definition 16 of `arXiv:2504.21531`):
`H{f}(x) = lim_{η → 0⁺} (2π)⁻¹ ∫_{η ≤ |t| ≤ π} f(x - t) cot(t / 2) dt`. -/
def periodicHilbertTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun η ↦
    (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
      f (x - t) * Real.cot (t / 2)

/-- Unfolding lemma for `periodicHilbertTransform`. -/
lemma periodicHilbertTransform_def (f : ℝ → ℝ) (x : ℝ) :
    periodicHilbertTransform f x =
      limUnder (𝓝[>] (0 : ℝ)) fun η ↦
        (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
          f (x - t) * Real.cot (t / 2) :=
  rfl

/-- Predicate asserting that the symmetric truncated integrals of `f(x - t) cot(t / 2)` are
eventually integrable for small `η > 0` and converge as `η → 0⁺` to
`periodicHilbertTransform f x`. -/
def HasPeriodicHilbertTransform (f : ℝ → ℝ) (x : ℝ) : Prop :=
  (∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ f (x - t) * Real.cot (t / 2))
    {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi}) ∧
  Tendsto (fun η ↦ (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
    f (x - t) * Real.cot (t / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (periodicHilbertTransform f x))

/-- If the symmetric truncated integrals converge to `L` as `η → 0⁺`, then
`periodicHilbertTransform f x = L` and `HasPeriodicHilbertTransform f x` holds. -/
theorem hasPeriodicHilbertTransform_of_tendsto {f : ℝ → ℝ} {x L : ℝ}
    (hint : ∀ᶠ η in 𝓝[>] (0 : ℝ), IntegrableOn (fun t ↦ f (x - t) * Real.cot (t / 2))
      {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi})
    (hlim : Tendsto (fun η ↦ (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
      f (x - t) * Real.cot (t / 2)) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    periodicHilbertTransform f x = L ∧ HasPeriodicHilbertTransform f x := by
  have heq : periodicHilbertTransform f x = L := hlim.limUnder_eq
  exact ⟨heq, hint, heq ▸ hlim⟩

/-- The periodic Hilbert transform of the zero function is `0`. -/
@[simp]
theorem periodicHilbertTransform_zero (x : ℝ) :
    periodicHilbertTransform (fun _ ↦ 0) x = 0 := by
  rw [periodicHilbertTransform_def]
  simp only [zero_mul, integral_zero, mul_zero]
  exact tendsto_const_nhds.limUnder_eq

/-- `HasPeriodicHilbertTransform` holds for the zero function. -/
theorem hasPeriodicHilbertTransform_zero (x : ℝ) :
    HasPeriodicHilbertTransform (fun _ ↦ 0) x := by
  refine ⟨Eventually.of_forall fun _ ↦ ?_, ?_⟩
  · simp
  · simp [periodicHilbertTransform_zero]

/-- Scalar multiplication for `periodicHilbertTransform` and `HasPeriodicHilbertTransform`. -/
theorem hasPeriodicHilbertTransform_smul {f : ℝ → ℝ} {x : ℝ}
    (hf : HasPeriodicHilbertTransform f x) (c : ℝ) :
    periodicHilbertTransform (fun y ↦ c * f y) x = c * periodicHilbertTransform f x ∧
      HasPeriodicHilbertTransform (fun y ↦ c * f y) x := by
  refine hasPeriodicHilbertTransform_of_tendsto ?_ ?_
  · filter_upwards [hf.1] with η hη
    have heq : (fun t ↦ (c * f (x - t)) * Real.cot (t / 2)) =
        fun t ↦ c * (f (x - t) * Real.cot (t / 2)) := by ext t; ring
    rw [heq]
    exact hη.const_mul c
  · have heq :
        (fun η ↦ (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
          (c * f (x - t)) * Real.cot (t / 2)) =
        fun η ↦ c * ((2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
          f (x - t) * Real.cot (t / 2)) := by
      ext η
      have h1 : (fun t ↦ (c * f (x - t)) * Real.cot (t / 2)) =
          fun t ↦ c * (f (x - t) * Real.cot (t / 2)) := by ext t; ring
      rw [h1, integral_const_mul]
      ring
    rw [heq]
    exact hf.2.const_mul c

/-- Additivity for `periodicHilbertTransform` and `HasPeriodicHilbertTransform`. -/
theorem hasPeriodicHilbertTransform_add {f g : ℝ → ℝ} {x : ℝ}
    (hf : HasPeriodicHilbertTransform f x) (hg : HasPeriodicHilbertTransform g x) :
    periodicHilbertTransform (fun y ↦ f y + g y) x =
        periodicHilbertTransform f x + periodicHilbertTransform g x ∧
      HasPeriodicHilbertTransform (fun y ↦ f y + g y) x := by
  refine hasPeriodicHilbertTransform_of_tendsto ?_ ?_
  · filter_upwards [hf.1, hg.1] with η hηf hηg
    have heq : (fun t ↦ (f (x - t) + g (x - t)) * Real.cot (t / 2)) =
        fun t ↦ f (x - t) * Real.cot (t / 2) + g (x - t) * Real.cot (t / 2) := by ext t; ring
    rw [heq]
    exact hηf.add hηg
  · have hlim :
        Tendsto (fun η ↦ (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
          (f (x - t) + g (x - t)) * Real.cot (t / 2))
          (𝓝[>] (0 : ℝ)) (𝓝 (periodicHilbertTransform f x + periodicHilbertTransform g x)) := by
      refine (hf.2.add hg.2).congr' ?_
      filter_upwards [hf.1, hg.1] with η hηf hηg
      have heq : (fun t ↦ (f (x - t) + g (x - t)) * Real.cot (t / 2)) =
          fun t ↦ f (x - t) * Real.cot (t / 2) + g (x - t) * Real.cot (t / 2) := by ext t; ring
      rw [heq, integral_add hηf hηg]
      ring
    exact hlim

private lemma hasPeriodicHilbertTransform_sum_aux {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) {x : ℝ} (hf : ∀ i ∈ s, HasPeriodicHilbertTransform (f i) x) :
    HasPeriodicHilbertTransform (fun y ↦ ∑ i ∈ s, c i * f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPeriodicHilbertTransform_zero x
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    have hfa := hasPeriodicHilbertTransform_smul (hf a (Finset.mem_insert_self a t)) (c a)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (hasPeriodicHilbertTransform_add hfa.2 hft).2

/-- Finite linear combination rule for `periodicHilbertTransform`. -/
theorem periodicHilbertTransform_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → ℝ → ℝ) {x : ℝ} (hf : ∀ i ∈ s, HasPeriodicHilbertTransform (f i) x) :
    periodicHilbertTransform (fun y ↦ ∑ i ∈ s, c i * f i y) x =
      ∑ i ∈ s, c i * periodicHilbertTransform (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [periodicHilbertTransform_zero]
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, HasPeriodicHilbertTransform (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsmul := hasPeriodicHilbertTransform_smul hfa (c a)
    have hsum_has := hasPeriodicHilbertTransform_sum_aux s c f hfs
    have hadd := hasPeriodicHilbertTransform_add hsmul.2 hsum_has
    simp only [Finset.sum_insert ha]
    rw [hadd.1, hsmul.1, ih hfs]

/-! ### Antiderivative and principal-value cotangent integrals -/

private lemma hasDerivAt_log_abs {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log |y|) x⁻¹ x := by
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have h1 : HasDerivAt (fun y : ℝ ↦ Real.log (-y)) ((-x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log (neg_ne_zero.mpr hx)).comp x (hasDerivAt_neg x)
    have h2 : (-x)⁻¹ * (-1) = x⁻¹ := by field_simp [hx]
    rw [h2] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hxneg] with y hy
    rw [abs_of_neg hy]
  · refine (Real.hasDerivAt_log hx).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hxpos] with y hy
    rw [abs_of_pos hy]

private lemma hasDerivAt_neg_two_log_abs_sin (u s : ℝ)
    (hsin : Real.sin ((u - s) / 2) ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -2 * Real.log |Real.sin ((u - t) / 2)|)
      (Real.cot ((u - s) / 2)) s := by
  have h0 : HasDerivAt (fun t : ℝ ↦ (u - t) / 2) ((0 - 1) / 2) s :=
    ((hasDerivAt_const s u).sub (hasDerivAt_id s)).div_const 2
  have h1 : HasDerivAt (fun t : ℝ ↦ (u - t) / 2) (-(1 / 2)) s := by
    convert h0 using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((u - t) / 2))
      (Real.cos ((u - s) / 2) * (-(1 / 2))) s :=
    (Real.hasDerivAt_sin _).comp s h1
  have hl : HasDerivAt (fun y : ℝ ↦ Real.log |y|)
      (Real.sin ((u - s) / 2))⁻¹ (Real.sin ((u - s) / 2)) :=
    hasDerivAt_log_abs hsin
  have h3 := hl.comp s h2
  have h4 : HasDerivAt (fun t : ℝ ↦ -2 * Real.log |Real.sin ((u - t) / 2)|)
      (-2 * ((Real.sin ((u - s) / 2))⁻¹ * (Real.cos ((u - s) / 2) * (-(1 / 2))))) s :=
    h3.const_mul (-2)
  convert h4 using 1
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hsin]

private lemma sin_half_sub_ne_zero {u s : ℝ}
    (hlo : -2 * Real.pi < u - s) (hhi : u - s < 2 * Real.pi) (hne : u ≠ s) :
    Real.sin ((u - s) / 2) ≠ 0 := by
  have h1 : -Real.pi < (u - s) / 2 := by linarith
  have h2 : (u - s) / 2 < Real.pi := by linarith
  have hne0 : (u - s) / 2 ≠ 0 := by
    intro h0
    exact hne (sub_eq_zero.mp (by linarith))
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · have hpos' : 0 < -((u - s) / 2) := neg_pos.mpr hneg
    have hlt' : -((u - s) / 2) < Real.pi := by linarith
    have hs := (Real.sin_pos_of_pos_of_lt_pi hpos' hlt').ne'
    rw [Real.sin_neg] at hs
    exact neg_ne_zero.mp hs
  · exact (Real.sin_pos_of_pos_of_lt_pi hpos h2).ne'

private lemma continuousOn_cot_half_sub {u c d : ℝ}
    (hlo : -2 * Real.pi < u - d) (hhi : u - c < 2 * Real.pi) (hnot : u ∉ Icc c d) :
    ContinuousOn (fun s : ℝ ↦ Real.cot ((u - s) / 2)) (Icc c d) := by
  intro s hs
  have hsin : Real.sin ((u - s) / 2) ≠ 0 :=
    sin_half_sub_ne_zero (by linarith [hs.2]) (by linarith [hs.1]) fun h ↦ hnot (h ▸ hs)
  have h1 : ContinuousAt (fun t : ℝ ↦ (u - t) / 2) s :=
    ((continuous_const.sub continuous_id).div_const 2).continuousAt
  have h2 : ContinuousAt (fun t : ℝ ↦ Real.sin ((u - t) / 2)) s :=
    Real.continuous_sin.continuousAt.comp h1
  have h3 : ContinuousAt (fun t : ℝ ↦ Real.cos ((u - t) / 2)) s :=
    Real.continuous_cos.continuousAt.comp h1
  have hcot : (fun t : ℝ ↦ Real.cot ((u - t) / 2)) =
      fun t ↦ Real.cos ((u - t) / 2) / Real.sin ((u - t) / 2) := by
    ext t; exact Real.cot_eq_cos_div_sin _
  rw [hcot]
  exact (h3.div h2 hsin).continuousWithinAt

private lemma intervalIntegral_cot_half_sub_of_notMem {u c d : ℝ} (hcd : c ≤ d)
    (hlo : -2 * Real.pi < u - d) (hhi : u - c < 2 * Real.pi) (hnot : u ∉ Icc c d) :
    ∫ s in c..d, Real.cot ((u - s) / 2) =
      2 * Real.log (|Real.sin ((u - c) / 2)| / |Real.sin ((u - d) / 2)|) := by
  have hderiv : ∀ s ∈ uIcc c d,
      HasDerivAt (fun t : ℝ ↦ -2 * Real.log |Real.sin ((u - t) / 2)|)
        (Real.cot ((u - s) / 2)) s := by
    intro s hs
    rw [uIcc_of_le hcd] at hs
    exact hasDerivAt_neg_two_log_abs_sin u s
      (sin_half_sub_ne_zero (by linarith [hs.2]) (by linarith [hs.1]) fun h ↦ hnot (h ▸ hs))
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.cot ((u - s) / 2)) volume c d := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
    exact (continuousOn_cot_half_sub hlo hhi hnot).integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsc : |Real.sin ((u - c) / 2)| ≠ 0 :=
    abs_ne_zero.mpr (sin_half_sub_ne_zero (by linarith) hhi fun h ↦ hnot ⟨h.ge, h.le.trans hcd⟩)
  have hsd : |Real.sin ((u - d) / 2)| ≠ 0 :=
    abs_ne_zero.mpr (sin_half_sub_ne_zero hlo (by linarith) fun h ↦ hnot ⟨hcd.trans h.ge, h.le⟩)
  rw [Real.log_div hsc hsd]
  ring

private lemma pv_cot_half_sub_Ioo {u c d : ℝ} (hcd : c ≤ d)
    (hlo : -2 * Real.pi < u - d) (hhi : u - c < 2 * Real.pi)
    (huc : u ≠ c) (hud : u ≠ d) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ),
      (∫ s in Icc c d \ Ioo (u - η) (u + η), Real.cot ((u - s) / 2)) =
        2 * Real.log (|Real.sin ((u - c) / 2)| / |Real.sin ((u - d) / 2)|) := by
  by_cases hu : u ∈ Ioo c d
  · have hmin : 0 < min (u - c) (d - u) := lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
    filter_upwards [Ioo_mem_nhdsGT hmin] with η hη
    have hηc : c < u - η := by linarith [(lt_min_iff.mp hη.2).1]
    have hηd : u + η < d := by linarith [(lt_min_iff.mp hη.2).2]
    have hset : Icc c d \ Ioo (u - η) (u + η) = Icc c (u - η) ∪ Icc (u + η) d := by
      ext s
      simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, mem_union]
      constructor
      · rintro ⟨⟨hsc, hsd⟩, hnot⟩
        by_cases h1 : s ≤ u - η
        · exact Or.inl ⟨hsc, h1⟩
        · push Not at h1
          exact Or.inr ⟨le_of_not_gt fun h2 ↦ hnot ⟨h1, h2⟩, hsd⟩
      · rintro (⟨hsc, h1⟩ | ⟨h2, hsd⟩)
        · exact ⟨⟨hsc, by linarith [hη.1]⟩, fun h ↦ h.1.not_ge h1⟩
        · exact ⟨⟨by linarith [hη.1], hsd⟩, fun h ↦ h.2.not_ge h2⟩
    have hdisj : Disjoint (Icc c (u - η)) (Icc (u + η) d) := by
      rw [Set.disjoint_left]
      intro s h1 h2
      linarith [h1.2, h2.1, hη.1]
    have hlo1 : -2 * Real.pi < u - (u - η) := by linarith [hη.1, Real.pi_pos]
    have hhi2 : u - (u + η) < 2 * Real.pi := by linarith [hη.1, Real.pi_pos]
    have hint1 : IntegrableOn (fun s ↦ Real.cot ((u - s) / 2)) (Icc c (u - η)) :=
      (continuousOn_cot_half_sub hlo1 hhi fun h ↦ by linarith [h.2, hη.1]).integrableOn_Icc
    have hint2 : IntegrableOn (fun s ↦ Real.cot ((u - s) / 2)) (Icc (u + η) d) :=
      (continuousOn_cot_half_sub hlo hhi2 fun h ↦ by linarith [h.1, hη.1]).integrableOn_Icc
    rw [hset, setIntegral_union hdisj measurableSet_Icc hint1 hint2,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hηc.le,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hηd.le,
      intervalIntegral_cot_half_sub_of_notMem hηc.le hlo1 hhi
        (fun h ↦ by linarith [h.2, hη.1]),
      intervalIntegral_cot_half_sub_of_notMem hηd.le hlo hhi2
        (fun h ↦ by linarith [h.1, hη.1])]
    have hsub1 : u - (u - η) = η := by ring
    have hsub2 : u - (u + η) = -η := by ring
    rw [hsub1, hsub2, neg_div, Real.sin_neg, abs_neg]
    have hsc : |Real.sin ((u - c) / 2)| ≠ 0 :=
      abs_ne_zero.mpr (sin_half_sub_ne_zero (by linarith) hhi huc)
    have hsd : |Real.sin ((u - d) / 2)| ≠ 0 :=
      abs_ne_zero.mpr (sin_half_sub_ne_zero hlo (by linarith) hud)
    have hsη : |Real.sin (η / 2)| ≠ 0 :=
      abs_ne_zero.mpr (by
        have hpos : 0 < η / 2 := half_pos hη.1
        have hlt : η / 2 < Real.pi := by linarith [(lt_min_iff.mp hη.2).1, hu.1]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne')
    calc
      2 * Real.log (|Real.sin ((u - c) / 2)| / |Real.sin (η / 2)|) +
          2 * Real.log (|Real.sin (η / 2)| / |Real.sin ((u - d) / 2)|)
          = 2 * (Real.log |Real.sin ((u - c) / 2)| - Real.log |Real.sin (η / 2)| +
              (Real.log |Real.sin (η / 2)| - Real.log |Real.sin ((u - d) / 2)|)) := by
            rw [Real.log_div hsc hsη, Real.log_div hsη hsd]
            ring
      _ = 2 * Real.log (|Real.sin ((u - c) / 2)| / |Real.sin ((u - d) / 2)|) := by
            rw [Real.log_div hsc hsd]
            ring
  · have hnot : u ∉ Icc c d := by
      rintro ⟨h1, h2⟩
      exact hu ⟨lt_of_le_of_ne h1 huc.symm, lt_of_le_of_ne h2 hud⟩
    have hdist : ∃ δ > 0, ∀ s ∈ Icc c d, s ∉ Ioo (u - δ) (u + δ) := by
      rcases not_and_or.mp hnot with hlt | hgt
      · have huc' : u < c := not_le.mp hlt
        exact ⟨c - u, sub_pos.mpr huc', fun s hs hioo ↦ by linarith [hs.1, hioo.2]⟩
      · have hdu' : d < u := not_le.mp hgt
        exact ⟨u - d, sub_pos.mpr hdu', fun s hs hioo ↦ by linarith [hs.2, hioo.1]⟩
    obtain ⟨δ, hδ0, hδ⟩ := hdist
    filter_upwards [Ioo_mem_nhdsGT hδ0] with η hη
    have hdiff : Icc c d \ Ioo (u - η) (u + η) = Icc c d := by
      ext s
      simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, and_iff_left_iff_imp]
      intro hs hioo
      exact hδ s hs ⟨by linarith [hη.2, hioo.1], by linarith [hη.2, hioo.2]⟩
    rw [hdiff, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd,
      intervalIntegral_cot_half_sub_of_notMem hcd hlo hhi hnot]

/-! ### Equation `\label{hilbert}` and step-quantile Hilbert transform -/

/-- The `2π`-periodic extension of the indicator `1_{a < |x| < b}` for `0 ≤ a < b ≤ π`. -/
def periodicIndicatorAbsIoo (a b : ℝ) : ℝ → ℝ :=
  Set.indicator
    {y : ℝ | ∃ k : ℤ, a < |y - 2 * Real.pi * (k : ℝ)| ∧ |y - 2 * Real.pi * (k : ℝ)| < b}
    (fun _ ↦ (1 : ℝ))

/-- Unfolding lemma for `periodicIndicatorAbsIoo`. -/
lemma periodicIndicatorAbsIoo_def (a b : ℝ) :
    periodicIndicatorAbsIoo a b =
      Set.indicator
        {y : ℝ | ∃ k : ℤ, a < |y - 2 * Real.pi * (k : ℝ)| ∧ |y - 2 * Real.pi * (k : ℝ)| < b}
        (fun _ ↦ (1 : ℝ)) :=
  rfl

lemma periodicIndicatorAbsIoo_periodic (a b y : ℝ) :
    periodicIndicatorAbsIoo a b (y + 2 * Real.pi) = periodicIndicatorAbsIoo a b y := by
  classical
  simp only [periodicIndicatorAbsIoo_def, indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : ∃ k : ℤ, a < |y + 2 * Real.pi - 2 * Real.pi * (k : ℝ)| ∧
      |y + 2 * Real.pi - 2 * Real.pi * (k : ℝ)| < b
  · have h2 : ∃ k : ℤ, a < |y - 2 * Real.pi * (k : ℝ)| ∧ |y - 2 * Real.pi * (k : ℝ)| < b := by
      rcases h1 with ⟨k, hk1, hk2⟩
      have heq : y - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) =
          y + 2 * Real.pi - 2 * Real.pi * (k : ℝ) := by push_cast; ring
      exact ⟨k - 1, heq ▸ hk1, heq ▸ hk2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ ∃ k : ℤ, a < |y - 2 * Real.pi * (k : ℝ)| ∧ |y - 2 * Real.pi * (k : ℝ)| < b := by
      intro h2
      apply h1
      rcases h2 with ⟨k, hk1, hk2⟩
      have heq : y + 2 * Real.pi - 2 * Real.pi * ((k + 1 : ℤ) : ℝ) =
          y - 2 * Real.pi * (k : ℝ) := by push_cast; ring
      exact ⟨k + 1, heq ▸ hk1, heq ▸ hk2⟩
    rw [ite_eq_right h1, ite_eq_right h2]

lemma periodicIndicatorAbsIoo_eq_on_Ioo {a b y : ℝ} (ha : 0 ≤ a) (hb : b ≤ Real.pi)
    (hy : y ∈ Ioo (-Real.pi) Real.pi) :
    periodicIndicatorAbsIoo a b y =
      if a < |y| ∧ |y| < b then 1 else 0 := by
  classical
  simp only [periodicIndicatorAbsIoo_def, indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : ∃ k : ℤ, a < |y - 2 * Real.pi * (k : ℝ)| ∧ |y - 2 * Real.pi * (k : ℝ)| < b
  · have h2 : a < |y| ∧ |y| < b := by
      rcases h1 with ⟨k, hk1, hk2⟩
      have hyabs : |y| < Real.pi := abs_lt.mpr hy
      have hk0 : k = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hk1' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          have hgt : Real.pi < |y - 2 * Real.pi * (k : ℝ)| := by
            rw [abs_of_pos (by nlinarith [hy.1, Real.pi_pos])]
            nlinarith [hy.1, Real.pi_pos]
          linarith
        · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
          have hgt : Real.pi < |y - 2 * Real.pi * (k : ℝ)| := by
            rw [abs_of_neg (by nlinarith [hy.2, Real.pi_pos])]
            nlinarith [hy.2, Real.pi_pos]
          linarith
      subst hk0
      exact ⟨by simpa using hk1, by simpa using hk2⟩
    rw [ite_eq_left h1, ite_eq_left h2]
  · have h2 : ¬ (a < |y| ∧ |y| < b) := by
      intro h2
      apply h1
      exact ⟨0, by simpa using h2.1, by simpa using h2.2⟩
    rw [ite_eq_right h1, ite_eq_right h2]

private lemma cot_half_sub_periodic (u s : ℝ) :
    Real.cot ((u - (s + 2 * Real.pi)) / 2) = Real.cot ((u - s) / 2) := by
  have heq : (u - (s + 2 * Real.pi)) / 2 = (u - s) / 2 - Real.pi := by ring
  rw [heq, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq]

/-- **Equation `\label{hilbert}`** (`arXiv:2504.21531`, Section 2, line 716): for `0 ≤ a < b ≤ π`
and `u ∈ (-π, π) \ {±a, ±b}`, the periodic Hilbert transform of `1_{a < |x| < b}` exists and equals
`π⁻¹ log |sin((u - a) / 2) sin((u + b) / 2) / (sin((u - b) / 2) sin((u + a) / 2))|`. -/
theorem periodicHilbertTransform_periodicIndicatorAbsIoo_and_has {a b u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hua : u ≠ a) (hub : u ≠ b) (huna : u ≠ -a) (hunb : u ≠ -b) :
    periodicHilbertTransform (periodicIndicatorAbsIoo a b) u =
        Real.pi⁻¹ * Real.log
          (|Real.sin ((u - a) / 2) * Real.sin ((u + b) / 2)| /
            |Real.sin ((u - b) / 2) * Real.sin ((u + a) / 2)|) ∧
      HasPeriodicHilbertTransform (periodicIndicatorAbsIoo a b) u := by
  classical
  let g : ℝ → ℝ := fun s ↦ periodicIndicatorAbsIoo a b s * Real.cot ((u - s) / 2)
  have hg_per : ∀ s : ℝ, g (s + 2 * Real.pi) = g s := by
    intro s
    simp only [g, periodicIndicatorAbsIoo_periodic, cot_half_sub_periodic]
  have hL :
      ∀ᶠ η in 𝓝[>] (0 : ℝ),
        IntegrableOn (fun t ↦ periodicIndicatorAbsIoo a b (u - t) * Real.cot (t / 2))
          {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi} ∧
        (2 * Real.pi)⁻¹ * ∫ t in {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi},
          periodicIndicatorAbsIoo a b (u - t) * Real.cot (t / 2) =
          Real.pi⁻¹ * Real.log
            (|Real.sin ((u - a) / 2) * Real.sin ((u + b) / 2)| /
              |Real.sin ((u - b) / 2) * Real.sin ((u + a) / 2)|) := by
    have hη_max : 0 < Real.pi - |u| := sub_pos.mpr (abs_lt.mpr hu)
    filter_upwards [Ioo_mem_nhdsGT hη_max,
      pv_cot_half_sub_Ioo hab.le (by linarith [hu.1]) (by linarith [hu.2]) hua hub,
      pv_cot_half_sub_Ioo (neg_le_neg hab.le) (by linarith [hu.1]) (by linarith [hu.2])
        hunb huna] with η hη hpos_pv hneg_pv
    have hηpi : η < Real.pi := by linarith [hη.2, abs_nonneg u]
    have habs_u : |u| < Real.pi - η := by linarith [hη.2]
    have hu_lo : -Real.pi < u - η := by
      have := (abs_lt.mp habs_u).1
      linarith
    have hu_hi : u + η < Real.pi := by
      have := (abs_lt.mp habs_u).2
      linarith
    have hg_int_Icc : ∀ c d : ℝ, c ≤ d → -Real.pi ≤ c → d ≤ Real.pi →
        u ∉ Icc c d → IntegrableOn g (Icc c d) := by
      intro c d hcd hc hd hnot
      have hcot_int : IntegrableOn (fun s ↦ Real.cot ((u - s) / 2)) (Icc c d) :=
        (continuousOn_cot_half_sub (by linarith [hu.1]) (by linarith [hu.2]) hnot).integrableOn_Icc
      have hset_meas : MeasurableSet
          {y : ℝ | ∃ k : ℤ, a < |y - 2 * Real.pi * (k : ℝ)| ∧
            |y - 2 * Real.pi * (k : ℝ)| < b} := by
        rw [Set.ofPred_exists]
        refine MeasurableSet.iUnion fun k : ℤ ↦ ?_
        have hm : Measurable (fun y : ℝ ↦ |y - 2 * Real.pi * (k : ℝ)|) :=
          continuous_abs.measurable.comp (measurable_id.sub measurable_const)
        exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
      have hmeas_ind : Measurable (periodicIndicatorAbsIoo a b) :=
        measurable_const.indicator hset_meas
      refine hcot_int.bdd_mul (c := 1) hmeas_ind.aestronglyMeasurable
        (Eventually.of_forall fun s ↦ ?_)
      simp only [periodicIndicatorAbsIoo_def, indicator_apply, Real.norm_eq_abs]
      split_ifs <;> norm_num
    have hint_left : IntegrableOn g (Icc (-Real.pi) (u - η)) :=
      hg_int_Icc (-Real.pi) (u - η) hu_lo.le le_rfl (by linarith [hη.1])
        fun h ↦ by linarith [h.2, hη.1]
    have hint_right : IntegrableOn g (Icc (u + η) Real.pi) :=
      hg_int_Icc (u + η) Real.pi hu_hi.le (by linarith [hη.1]) le_rfl
        fun h ↦ by linarith [h.1, hη.1]
    have hint_per_left : IntegrableOn g (Icc (u - Real.pi) (u - η)) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · exact hint_left.mono_set (Icc_subset_Icc_left (by linarith))
      · have hsplit : Icc (u - Real.pi) (u - η) =
            Icc (u - Real.pi) (-Real.pi) ∪ Icc (-Real.pi) (u - η) :=
          (Icc_union_Icc_eq_Icc (by linarith) hu_lo.le).symm
        rw [hsplit]
        refine IntegrableOn.union ?_ hint_left
        have hshift :
            IntegrableOn (fun s ↦ g (s + 2 * Real.pi)) (Icc (u - Real.pi) (-Real.pi)) := by
          have hi_sub : IntegrableOn g (Icc (u + Real.pi) Real.pi) :=
            hint_right.mono_set (Icc_subset_Icc_left (by linarith))
          have hi : IntervalIntegrable g volume (u + Real.pi) Real.pi :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hi_sub
          have hi' : IntervalIntegrable (fun s ↦ g (s + 2 * Real.pi)) volume
              (u - Real.pi) (-Real.pi) := by
            convert hi.comp_add_right (2 * Real.pi) using 1 <;> ring
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hi'
        exact hshift.congr_fun (fun s _ ↦ hg_per s) measurableSet_Icc
    have hint_per_right : IntegrableOn g (Icc (u + η) (u + Real.pi)) := by
      rcases le_or_gt 0 u with hu0 | hu0
      · have hsplit : Icc (u + η) (u + Real.pi) =
            Icc (u + η) Real.pi ∪ Icc Real.pi (u + Real.pi) :=
          (Icc_union_Icc_eq_Icc hu_hi.le (by linarith)).symm
        rw [hsplit]
        refine IntegrableOn.union hint_right ?_
        have hshift : IntegrableOn (fun s ↦ g (s - 2 * Real.pi)) (Icc Real.pi (u + Real.pi)) := by
          have hi_sub : IntegrableOn g (Icc (-Real.pi) (u - Real.pi)) :=
            hint_left.mono_set (Icc_subset_Icc_right (by linarith))
          have hi : IntervalIntegrable g volume (-Real.pi) (u - Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hi_sub
          have hi' : IntervalIntegrable (fun s ↦ g (s - 2 * Real.pi)) volume
              Real.pi (u + Real.pi) := by
            convert hi.comp_sub_right (2 * Real.pi) using 1 <;> ring
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hi'
        have hper' : ∀ s : ℝ, g (s - 2 * Real.pi) = g s := by
          intro s
          simpa [sub_add_cancel] using (hg_per (s - 2 * Real.pi)).symm
        exact hshift.congr_fun (fun s _ ↦ hper' s) measurableSet_Icc
      · exact hint_right.mono_set (Icc_subset_Icc_right (by linarith))
    have hset_t : {t : ℝ | η ≤ |t| ∧ |t| ≤ Real.pi} =
        Icc (-Real.pi) (-η) ∪ Icc η Real.pi := by
      ext t
      simp only [Set.mem_ofPred_eq, mem_union, mem_Icc, le_abs, abs_le]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl ⟨h2, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨Or.inr (by linarith), h1, by linarith [hη.1]⟩
        · exact ⟨Or.inl h1, by linarith [hη.1], h2⟩
    have hdisj_t : Disjoint (Icc (-Real.pi) (-η)) (Icc η Real.pi) := by
      rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1, hη.1]
    have hch1 : IntegrableOn (fun t ↦ g (u - t)) (Icc (-Real.pi) (-η)) := by
      have hi : IntervalIntegrable g volume (u + η) (u + Real.pi) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_per_right
      have hi' : IntervalIntegrable (fun t ↦ g (u - t)) volume (-Real.pi) (-η) := by
        convert (hi.comp_sub_left u).symm using 1 <;> ring
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hη.1])).mp hi'
    have hch2 : IntegrableOn (fun t ↦ g (u - t)) (Icc η Real.pi) := by
      have hi : IntervalIntegrable g volume (u - Real.pi) (u - η) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_per_left
      have hi' : IntervalIntegrable (fun t ↦ g (u - t)) volume η Real.pi := by
        convert (hi.comp_sub_left u).symm using 1 <;> ring
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hη.1])).mp hi'
    refine ⟨?_, ?_⟩
    · rw [hset_t]
      refine (hch1.union hch2).congr_fun (fun t _ ↦ ?_) (measurableSet_Icc.union measurableSet_Icc)
      simp [g]
    · have hsub_int1 :
          ∫ t in (-Real.pi)..(-η), g (u - t) = ∫ s in (u + η)..(u + Real.pi), g s := by
        have h1 := intervalIntegral.integral_comp_sub_left g u (a := -Real.pi) (b := -η)
        simp only [sub_neg_eq_add] at h1
        exact h1
      have hsub_int2 :
          ∫ t in η..Real.pi, g (u - t) = ∫ s in (u - Real.pi)..(u - η), g s :=
        intervalIntegral.integral_comp_sub_left g u (a := η) (b := Real.pi)
      have hper_eq :
          (∫ s in (u - Real.pi)..(u - η), g s) + (∫ s in (u + η)..(u + Real.pi), g s) =
            (∫ s in (-Real.pi)..(u - η), g s) + (∫ s in (u + η)..Real.pi, g s) := by
        rcases le_or_gt 0 u with hu0 | hu0
        · have hi1 : IntervalIntegrable g volume (-Real.pi) (u - Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hint_left.mono_set (Icc_subset_Icc_right (by linarith)))
          have hi2 : IntervalIntegrable g volume (u - Real.pi) (u - η) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_per_left
          have hi3 : IntervalIntegrable g volume (u + η) Real.pi :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hu_hi.le).mpr hint_right
          have hi4 : IntervalIntegrable g volume Real.pi (u + Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hint_per_right.mono_set (Icc_subset_Icc_left hu_hi.le))
          have hshift :
              ∫ s in Real.pi..(u + Real.pi), g s = ∫ s in (-Real.pi)..(u - Real.pi), g s := by
            have h1 := intervalIntegral.integral_comp_add_right g (2 * Real.pi)
              (a := -Real.pi) (b := u - Real.pi)
            have h2 : ∫ s in (-Real.pi)..(u - Real.pi), g (s + 2 * Real.pi) =
                ∫ s in (-Real.pi)..(u - Real.pi), g s :=
              intervalIntegral.integral_congr fun s _ ↦ hg_per s
            rw [h2, show -Real.pi + 2 * Real.pi = Real.pi by ring,
              show u - Real.pi + 2 * Real.pi = u + Real.pi by ring] at h1
            exact h1.symm
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            ← intervalIntegral.integral_add_adjacent_intervals hi3 hi4, hshift]
          ring
        · have hi1 : IntervalIntegrable g volume (u - Real.pi) (-Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hint_per_left.mono_set (Icc_subset_Icc_right hu_lo.le))
          have hi2 : IntervalIntegrable g volume (-Real.pi) (u - η) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hu_lo.le).mpr hint_left
          have hi3 : IntervalIntegrable g volume (u + η) (u + Real.pi) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint_per_right
          have hi4 : IntervalIntegrable g volume (u + Real.pi) Real.pi :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
              (hint_right.mono_set (Icc_subset_Icc_left (by linarith)))
          have hshift :
              ∫ s in (u - Real.pi)..(-Real.pi), g s = ∫ s in (u + Real.pi)..Real.pi, g s := by
            have h1 := intervalIntegral.integral_comp_add_right g (2 * Real.pi)
              (a := u - Real.pi) (b := -Real.pi)
            have h2 : ∫ s in (u - Real.pi)..(-Real.pi), g (s + 2 * Real.pi) =
                ∫ s in (u - Real.pi)..(-Real.pi), g s :=
              intervalIntegral.integral_congr fun s _ ↦ hg_per s
            rw [h2, show u - Real.pi + 2 * Real.pi = u + Real.pi by ring,
              show -Real.pi + 2 * Real.pi = Real.pi by ring] at h1
            exact h1
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            ← intervalIntegral.integral_add_adjacent_intervals hi3 hi4, hshift]
          ring
      have hsym_eq :
          (∫ s in (-Real.pi)..(u - η), g s) + (∫ s in (u + η)..Real.pi, g s) =
            (∫ s in Icc a b \ Ioo (u - η) (u + η), Real.cot ((u - s) / 2)) +
            (∫ s in Icc (-b) (-a) \ Ioo (u - η) (u + η), Real.cot ((u - s) / 2)) := by
        have hdom_split : Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η) =
            Icc (-Real.pi) (u - η) ∪ Icc (u + η) Real.pi := by
          ext s
          simp only [Set.mem_sdiff, mem_Icc, mem_Ioo, mem_union]
          constructor
          · rintro ⟨⟨hs1, hs2⟩, hnot⟩
            by_cases h1 : s ≤ u - η
            · exact Or.inl ⟨hs1, h1⟩
            · push Not at h1
              exact Or.inr ⟨le_of_not_gt fun h2 ↦ hnot ⟨h1, h2⟩, hs2⟩
          · rintro (⟨hs1, h1⟩ | ⟨h2, hs2⟩)
            · exact ⟨⟨hs1, by linarith [hη.1, hu_hi]⟩, fun h ↦ h.1.not_ge h1⟩
            · exact ⟨⟨by linarith [hη.1, hu_lo], hs2⟩, fun h ↦ h.2.not_ge h2⟩
        have hdisj_lr : Disjoint (Icc (-Real.pi) (u - η)) (Icc (u + η) Real.pi) := by
          rw [Set.disjoint_left]; intro s h1 h2; linarith [h1.2, h2.1, hη.1]
        have hlhs :
            (∫ s in (-Real.pi)..(u - η), g s) + (∫ s in (u + η)..Real.pi, g s) =
              ∫ s in Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η), g s := by
          rw [hdom_split, setIntegral_union hdisj_lr measurableSet_Icc hint_left hint_right,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu_lo.le,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu_hi.le]
        rw [hlhs]
        let Spos : Set ℝ := Icc a b \ Ioo (u - η) (u + η)
        let Sneg : Set ℝ := (Icc (-b) (-a) \ Ioo (u - η) (u + η)) \ {0}
        have hsub_pos : Spos ⊆ Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η) :=
          Set.sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) hb)
        have hsub_neg : Sneg ⊆ Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η) :=
          Set.sdiff_subset.trans
            (Set.sdiff_subset_sdiff_left (Icc_subset_Icc (by linarith) (by linarith)))
        have hdisj_pn : Disjoint Spos Sneg := by
          rw [Set.disjoint_left]
          intro s hs1 hs2
          have hs0 : s ≠ 0 := hs2.2
          have h1 : a ≤ s := hs1.1.1
          have h2 : s ≤ -a := hs2.1.1.2
          have hs_eq : s = 0 := by linarith
          exact hs0 hs_eq
        have hae_ind :
            ∀ᵐ s ∂volume, s ∈ Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η) →
              g s = (Spos ∪ Sneg).indicator (fun t ↦ Real.cot ((u - t) / 2)) s := by
          have hnull_pts : ({-Real.pi, Real.pi, a, b, -a, -b, 0} : Set ℝ)ᶜ ∈ ae volume :=
            (by simp : ({-Real.pi, Real.pi, a, b, -a, -b, 0} : Set ℝ).Countable).ae_notMem volume
          filter_upwards [hnull_pts] with s hs_pts hs_dom
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs_pts
          have hs_ioo : s ∈ Ioo (-Real.pi) Real.pi :=
            ⟨lt_of_le_of_ne hs_dom.1.1 (Ne.symm hs_pts.1),
             lt_of_le_of_ne hs_dom.1.2 hs_pts.2.1⟩
          simp only [g, Spos, Sneg, periodicIndicatorAbsIoo_eq_on_Ioo ha hb hs_ioo, indicator_apply,
            mem_union, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
          split_ifs with h1 h2 h3
          · ring
          · exfalso
            apply h2
            rcases lt_or_ge s 0 with hs0 | hs0
            · rw [abs_of_neg hs0] at h1
              exact Or.inr ⟨⟨⟨by linarith, by linarith⟩, hs_dom.2⟩, hs_pts.2.2.2.2.2.2⟩
            · rw [abs_of_nonneg hs0] at h1
              exact Or.inl ⟨⟨h1.1.le, h1.2.le⟩, hs_dom.2⟩
          · exfalso
            apply h1
            rcases h3 with ⟨⟨hsab1, hsab2⟩, _⟩ | ⟨⟨⟨hsba1, hsba2⟩, _⟩, _⟩
            · have hsa : a < s := lt_of_le_of_ne hsab1 (Ne.symm hs_pts.2.2.1)
              have hsb : s < b := lt_of_le_of_ne hsab2 hs_pts.2.2.2.1
              rw [abs_of_pos (ha.trans_lt hsa)]
              exact ⟨hsa, hsb⟩
            · have hsnb : -b < s := lt_of_le_of_ne hsba1 (Ne.symm hs_pts.2.2.2.2.2.1)
              have hsna : s < -a := lt_of_le_of_ne hsba2 hs_pts.2.2.2.2.1
              rw [abs_of_neg (by linarith)]
              exact ⟨by linarith, by linarith⟩
          · ring
        have hcont_sdiff : ContinuousOn (fun s ↦ Real.cot ((u - s) / 2))
            (Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η)) := by
          intro s hs
          have hsin : Real.sin ((u - s) / 2) ≠ 0 :=
            sin_half_sub_ne_zero (by linarith [hu.1, hs.1.2]) (by linarith [hu.2, hs.1.1])
              fun h ↦ hs.2 ⟨by linarith [hη.1], by linarith [hη.1]⟩
          have h1 : ContinuousAt (fun t : ℝ ↦ (u - t) / 2) s :=
            ((continuous_const.sub continuous_id).div_const 2).continuousAt
          have h2 : ContinuousAt (fun t : ℝ ↦ Real.sin ((u - t) / 2)) s :=
            Real.continuous_sin.continuousAt.comp h1
          have h3 : ContinuousAt (fun t : ℝ ↦ Real.cos ((u - t) / 2)) s :=
            Real.continuous_cos.continuousAt.comp h1
          have hcot : (fun t : ℝ ↦ Real.cot ((u - t) / 2)) =
              fun t ↦ Real.cos ((u - t) / 2) / Real.sin ((u - t) / 2) := by
            ext t; exact Real.cot_eq_cos_div_sin _
          rw [hcot]
          exact (h3.div h2 hsin).continuousWithinAt
        have hint_cot_dom : IntegrableOn (fun s ↦ Real.cot ((u - s) / 2))
            (Icc (-Real.pi) Real.pi \ Ioo (u - η) (u + η)) :=
          hcont_sdiff.integrableOn_compact (isCompact_Icc.diff isOpen_Ioo)
        have hint_cot_pos : IntegrableOn (fun s ↦ Real.cot ((u - s) / 2)) Spos :=
          hint_cot_dom.mono_set hsub_pos
        have hint_cot_neg : IntegrableOn (fun s ↦ Real.cot ((u - s) / 2)) Sneg :=
          hint_cot_dom.mono_set hsub_neg
        have hSneg_eq :
            ∫ s in Sneg, Real.cot ((u - s) / 2) =
              ∫ s in Icc (-b) (-a) \ Ioo (u - η) (u + η), Real.cot ((u - s) / 2) := by
          refine setIntegral_congr_set ?_
          rw [ae_eq_set]
          exact ⟨measure_mono_null (fun x hx ↦ False.elim (hx.2 hx.1.1)) measure_empty,
            measure_mono_null (fun x hx ↦ by
              simp only [Sneg, Set.mem_sdiff, mem_singleton_iff, not_and, Classical.not_not] at hx
              exact hx.2 hx.1) (measure_singleton 0)⟩
        rw [setIntegral_congr_ae (measurableSet_Icc.diff measurableSet_Ioo) hae_ind,
          integral_indicator ((measurableSet_Icc.diff measurableSet_Ioo).union
            ((measurableSet_Icc.diff measurableSet_Ioo).diff (measurableSet_singleton 0))),
          Measure.restrict_restrict ((measurableSet_Icc.diff measurableSet_Ioo).union
            ((measurableSet_Icc.diff measurableSet_Ioo).diff (measurableSet_singleton 0))),
          inter_eq_left.mpr (union_subset hsub_pos hsub_neg),
          setIntegral_union hdisj_pn
            ((measurableSet_Icc.diff measurableSet_Ioo).diff (measurableSet_singleton 0))
            hint_cot_pos hint_cot_neg,
          hSneg_eq]
      simp only [g, sub_sub_cancel] at hch1 hch2 hsub_int1 hsub_int2 hper_eq hsym_eq ⊢
      simp only [sub_neg_eq_add] at hneg_pv
      rw [hset_t, setIntegral_union hdisj_t measurableSet_Icc hch1 hch2,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hη.1]),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [hη.1]),
        hsub_int1, hsub_int2, add_comm (∫ s in (u + η)..(u + Real.pi), _),
        hper_eq, hsym_eq, hpos_pv, hneg_pv]
      have hsc1 : |Real.sin ((u - a) / 2)| ≠ 0 :=
        abs_ne_zero.mpr (sin_half_sub_ne_zero (by linarith [hu.1]) (by linarith [hu.2]) hua)
      have hsd1 : |Real.sin ((u - b) / 2)| ≠ 0 :=
        abs_ne_zero.mpr (sin_half_sub_ne_zero (by linarith [hu.1]) (by linarith [hu.2]) hub)
      have hsc2 : |Real.sin ((u + b) / 2)| ≠ 0 := by
        have h1 := sin_half_sub_ne_zero (u := u) (s := -b)
          (by linarith [hu.1]) (by linarith [hu.2]) hunb
        simpa [sub_neg_eq_add] using abs_ne_zero.mpr h1
      have hsd2 : |Real.sin ((u + a) / 2)| ≠ 0 := by
        have h1 := sin_half_sub_ne_zero (u := u) (s := -a)
          (by linarith [hu.1]) (by linarith [hu.2]) huna
        simpa [sub_neg_eq_add] using abs_ne_zero.mpr h1
      have hnum : |Real.sin ((u - a) / 2) * Real.sin ((u + b) / 2)| ≠ 0 := by
        rw [abs_mul]; exact mul_ne_zero hsc1 hsc2
      have hden : |Real.sin ((u - b) / 2) * Real.sin ((u + a) / 2)| ≠ 0 := by
        rw [abs_mul]; exact mul_ne_zero hsd1 hsd2
      calc
        (2 * Real.pi)⁻¹ *
            (2 * Real.log (|Real.sin ((u - a) / 2)| / |Real.sin ((u - b) / 2)|) +
              2 * Real.log (|Real.sin ((u + b) / 2)| / |Real.sin ((u + a) / 2)|))
            = Real.pi⁻¹ *
                ((Real.log |Real.sin ((u - a) / 2)| - Real.log |Real.sin ((u - b) / 2)|) +
                  (Real.log |Real.sin ((u + b) / 2)| - Real.log |Real.sin ((u + a) / 2)|)) := by
              rw [Real.log_div hsc1 hsd1, Real.log_div hsc2 hsd2]
              ring
        _ = Real.pi⁻¹ *
              ((Real.log |Real.sin ((u - a) / 2)| + Real.log |Real.sin ((u + b) / 2)|) -
                (Real.log |Real.sin ((u - b) / 2)| + Real.log |Real.sin ((u + a) / 2)|)) := by
              ring
        _ = Real.pi⁻¹ * Real.log
              (|Real.sin ((u - a) / 2) * Real.sin ((u + b) / 2)| /
                |Real.sin ((u - b) / 2) * Real.sin ((u + a) / 2)|) := by
              rw [Real.log_div hnum hden, abs_mul, abs_mul,
                Real.log_mul hsc1 hsc2, Real.log_mul hsd1 hsd2]
  exact hasPeriodicHilbertTransform_of_tendsto
    (hL.mono fun _ h ↦ h.1)
    (tendsto_const_nhds.congr' (hL.mono fun _ h ↦ h.2.symm))

/-- Closed-form periodic Hilbert transform of `periodicIndicatorAbsIoo a b`
(eq. `\label{hilbert}`). -/
theorem periodicHilbertTransform_periodicIndicatorAbsIoo {a b u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hua : u ≠ a) (hub : u ≠ b) (huna : u ≠ -a) (hunb : u ≠ -b) :
    periodicHilbertTransform (periodicIndicatorAbsIoo a b) u =
      Real.pi⁻¹ * Real.log
        (|Real.sin ((u - a) / 2) * Real.sin ((u + b) / 2)| /
          |Real.sin ((u - b) / 2) * Real.sin ((u + a) / 2)|) :=
  (periodicHilbertTransform_periodicIndicatorAbsIoo_and_has ha hab hb hu hua hub huna hunb).1

/-- `HasPeriodicHilbertTransform` holds for `periodicIndicatorAbsIoo a b` away from `{±a, ±b}`. -/
theorem hasPeriodicHilbertTransform_periodicIndicatorAbsIoo {a b u : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ Real.pi)
    (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hua : u ≠ a) (hub : u ≠ b) (huna : u ≠ -a) (hunb : u ≠ -b) :
    HasPeriodicHilbertTransform (periodicIndicatorAbsIoo a b) u :=
  (periodicHilbertTransform_periodicIndicatorAbsIoo_and_has ha hab hb hu hua hub huna hunb).2

/-- **Step-quantile periodic Hilbert transform formula** (`arXiv:2504.21531`, Section 2,
lines 725–729): for any finite family of disjoint open probability intervals `(p_i, q_i) ⊆ (0, 1)`
with values `c_i`, the periodic Hilbert transform of `θ ↦ ∑_i c_i 1_{π p_i < |θ| < π q_i}` is
`π⁻¹ ∑_i c_i log |sin((u - π p_i)/2) sin((u + π q_i)/2) / (sin((u - π q_i)/2) sin((u + π p_i)/2))|`.
-/
theorem periodicHilbertTransform_stepQuantile {ι : Type*} (s : Finset ι)
    (c p q : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hpq : ∀ i ∈ s, p i < q i) (hq : ∀ i ∈ s, q i ≤ 1)
    {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hup : ∀ i ∈ s, u ≠ Real.pi * p i) (huq : ∀ i ∈ s, u ≠ Real.pi * q i)
    (hunp : ∀ i ∈ s, u ≠ -(Real.pi * p i)) (hunq : ∀ i ∈ s, u ≠ -(Real.pi * q i)) :
    periodicHilbertTransform
        (fun θ ↦ ∑ i ∈ s, c i * periodicIndicatorAbsIoo (Real.pi * p i) (Real.pi * q i) θ) u =
      Real.pi⁻¹ * ∑ i ∈ s, c i * Real.log
        (|Real.sin ((u - Real.pi * p i) / 2) * Real.sin ((u + Real.pi * q i) / 2)| /
          |Real.sin ((u - Real.pi * q i) / 2) * Real.sin ((u + Real.pi * p i) / 2)|) := by
  rw [periodicHilbertTransform_sum s c _ fun i hi ↦
    hasPeriodicHilbertTransform_periodicIndicatorAbsIoo
      (mul_nonneg Real.pi_pos.le (hp i hi))
      (mul_lt_mul_of_pos_left (hpq i hi) Real.pi_pos)
      (mul_le_of_le_one_right Real.pi_pos.le (hq i hi))
      hu (hup i hi) (huq i hi) (hunp i hi) (hunq i hi),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [periodicHilbertTransform_periodicIndicatorAbsIoo
    (mul_nonneg Real.pi_pos.le (hp i hi))
    (mul_lt_mul_of_pos_left (hpq i hi) Real.pi_pos)
    (mul_le_of_le_one_right Real.pi_pos.le (hq i hi))
    hu (hup i hi) (huq i hi) (hunp i hi) (hunq i hi)]
  ring

/-- Gross's boundary parametrization `t ∈ (-1, 1) ↦ (q(|t|), H{q(|·| / π)}(π t))` of the
`μ`-domain (Section 2, line 696 of `arXiv:2504.21531`). -/
def grossBoundaryParam (q : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (q |t|, periodicHilbertTransform (fun θ ↦ q (|θ| / Real.pi)) (Real.pi * t))

/-- Unfolding lemma for `grossBoundaryParam`. -/
lemma grossBoundaryParam_def (q : ℝ → ℝ) (t : ℝ) :
    grossBoundaryParam q t =
      (q |t|, periodicHilbertTransform (fun θ ↦ q (|θ| / Real.pi)) (Real.pi * t)) :=
  rfl

/-- Counterexample for the omitted absolute value in eq. `\label{hilbert}` (`arXiv:2504.21531`,
line 716): for every `0 ≤ a < u < b ≤ π` (for instance `a = 0`, `b = π / 2`, `u = π / 4`), the
un-abs'd sine ratio inside `\ln(...)` is strictly negative, so taking its real logarithm requires
the absolute value present in `periodicHilbertTransform_periodicIndicatorAbsIoo`. -/
theorem erratum_hilbert_ratio_neg {a b u : ℝ} (ha : 0 ≤ a) (hau : a < u) (hub : u < b)
    (hb : b ≤ Real.pi) :
    (Real.sin ((u - a) / 2) * Real.sin ((u + b) / 2)) /
      (Real.sin ((u - b) / 2) * Real.sin ((u + a) / 2)) < 0 := by
  have h1 : 0 < Real.sin ((u - a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < Real.sin ((u + b) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : Real.sin ((u - b) / 2) < 0 := by
    have hpos : 0 < Real.sin ((b - u) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : (u - b) / 2 = -((b - u) / 2) := by ring
    rw [hneg, Real.sin_neg]
    linarith
  have h4 : 0 < Real.sin ((u + a) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact div_neg_of_pos_of_neg (mul_pos h1 h2) (mul_neg_of_neg_of_pos h3 h4)

end Papers.arxiv_2504_21531
