module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu. Sachkov, "Families of Lorentzian problems on the Heisenberg group", arXiv:2511.19140
(2025-11-24), https://arxiv.org/abs/2511.19140. Original paper copyright (c) 2025 the author(s),
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2511_19140/README.md. -/

public import Papers.arxiv_2511_19140.FirstAnalyticExp
public import Papers.arxiv_2511_19140.FirstAttainable
public import Papers.arxiv_2511_19140.FirstExpDiffeo

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Singularity-Free Cartesian Exponential Mapping on `interior D`

Formalization of the interior/frontier characterizations of the attainable set `D = 𝒜` and the
globally real-analytic Cartesian exponential parametrization
`(h₂₀, h₃, t) ↦ firstCartExp ε h₂₀ h₃ t` across `{h₃ = 0}` and `θ = 0` for Yu. Sachkov,
*Families of Lorentzian problems on the Heisenberg group* (`arXiv:2511.19140`, Sections 2.3–2.9):

- **Interior and frontier characterizations**:
  `interior_firstInvariantDomain_eq`, `frontier_firstInvariantDomain_eq`,
  `interior_firstAttainableSet_eq`, and `frontier_firstAttainableSet_eq`.
- **Singularity-free Cartesian normal exponential**:
  `firstCartExp ε h₂₀ h₃ t` parametrizing `{H = -1/2, h₁ < 0}` by `(h₂₀, h₃) ∈ ℝ²`,
  global real-analyticity `contDiff_firstCartExp`, reflection symmetry `firstCartExp_neg`,
  admissibility `exists_admissible_firstCartExp`, global bijectivity `firstCartExp_bijOn` onto
  `interior (firstInvariantDomain ε)`, and nonvanishing `3 × 3` Jacobian determinant
  `firstCartExp_jacobian_ne_zero` everywhere on `ℝ² × (0, ∞)`.

## Source correspondence

- `lor_heis2.tex` (`arXiv:2511.19140`, Sections 2.3–2.9):
  interior and frontier of `D = 𝒜` and global Cartesian parametrization of `interior D` across
  `{h₃ = 0}` and `θ = 0`.

## Formalization Notes

- None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

noncomputable section

namespace Papers.arxiv_2511_19140

/-! ### 1. Interior and Frontier Characterizations of `D` and `𝒜` -/

/-- For `0 < ε`, the topological interior of `firstInvariantDomain ε` is
`{(x, y, z) ∈ ℝ³ | |y| < x ∧ |z| < φ_ε(x, y)}`. -/
theorem interior_firstInvariantDomain_eq {ε : ℝ} (_hε : 0 < ε) :
    interior (firstInvariantDomain ε) =
      {q : HeisVec | |q.2.1| < q.1 ∧ |q.2.2| < firstBoundaryProfile ε q.1 q.2.1} := by
  let U : Set HeisVec :=
    {q : HeisVec | |q.2.1| < q.1 ∧ |q.2.2| < firstBoundaryProfile ε q.1 q.2.1}
  have hV_open : IsOpen {q : HeisVec | |q.2.1| < q.1} :=
    isOpen_lt continuous_snd.fst.abs continuous_fst
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (fun q : HeisVec ↦ |q.2.2| - firstBoundaryProfile ε q.1 q.2.1)
        {q : HeisVec | |q.2.1| < q.1} :=
      continuous_snd.snd.abs.continuousOn.sub
        ((continuousOn_firstBoundaryProfile_heisVec ε).mono fun q hq ↦
          by rw [mem_ofPred_eq] at hq ⊢; exact hq.le)
    have heq : U = {q : HeisVec | |q.2.1| < q.1} ∩
        (fun q : HeisVec ↦ |q.2.2| - firstBoundaryProfile ε q.1 q.2.1) ⁻¹' Iio (0 : ℝ) := by
      ext q; simp [U]
    rw [heq]
    exact hcont.isOpen_inter_preimage hV_open isOpen_Iio
  refine Subset.antisymm (fun q hq ↦ ?_)
    (interior_maximal (fun q hq ↦ mem_firstInvariantDomain_iff.mpr ⟨hq.1.le, hq.2.le⟩) hU_open)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior q hq
  have hq_dom := mem_firstInvariantDomain_iff.mp (interior_subset hq)
  have hr2 : r / 2 < r := half_lt_self hr_pos
  have hxy : |q.2.1| < q.1 := by
    rcases hq_dom.1.eq_or_lt with hedge | hlt
    · have hmem : (q.1 - r / 2, q.2.1, q.2.2) ∈ Metric.ball q r := by
        rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
        simp only [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_div, abs_of_pos hr_pos,
          abs_of_pos (show (0 : ℝ) < 2 by norm_num), sub_self, abs_zero]
        exact max_lt hr2 (max_lt hr_pos hr_pos)
      linarith [(mem_firstInvariantDomain_iff.mp (interior_subset (hr_sub hmem))).1]
    · exact hlt
  refine ⟨hxy, ?_⟩
  rcases hq_dom.2.eq_or_lt with hz_eq | hz_lt
  · have hball_z : ∀ d : ℝ, |d| < r → (q.1, q.2.1, q.2.2 + d) ∈ Metric.ball q r := fun d hd ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
      simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left]
      exact max_lt hr_pos (max_lt hr_pos hd)
    have hrad : |r / 2| < r := by
      rwa [abs_of_pos (half_pos hr_pos)]
    have hrad_neg : |-(r / 2)| < r := by rwa [abs_neg]
    rcases le_total 0 q.2.2 with hz_nonneg | hz_neg
    · have hbad := (mem_firstInvariantDomain_iff.mp
        (interior_subset (hr_sub (hball_z (r / 2) hrad)))).2
      linarith [le_abs_self (q.2.2 + r / 2), abs_of_nonneg hz_nonneg]
    · have hbad := (mem_firstInvariantDomain_iff.mp
        (interior_subset (hr_sub (hball_z (-(r / 2)) hrad_neg)))).2
      linarith [neg_le_abs (q.2.2 + -(r / 2)), abs_of_nonpos hz_neg]
  · exact hz_lt

/-- For `0 < ε`, the topological frontier of `firstInvariantDomain ε` is
`firstBoundarySurface ε`. -/
theorem frontier_firstInvariantDomain_eq {ε : ℝ} (hε : 0 < ε) :
    frontier (firstInvariantDomain ε) = firstBoundarySurface ε := by
  rw [(isClosed_firstInvariantDomain ε).frontier_eq, interior_firstInvariantDomain_eq hε]
  ext q
  rw [Set.mem_sdiff, mem_firstInvariantDomain_iff, mem_firstBoundarySurface_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hxy, hz⟩, hnot⟩
    refine ⟨hxy, ?_⟩
    rcases hxy.eq_or_lt with hedge | hlt
    · have h0 := (firstBoundaryProfile_eq_zero_iff hε hxy).mpr hedge.symm
      rw [h0] at hz ⊢
      exact le_antisymm hz (abs_nonneg q.2.2)
    · exact le_antisymm hz (not_lt.mp fun hltz ↦ hnot ⟨hlt, hltz⟩)
  · rintro ⟨hxy, hz⟩
    exact ⟨⟨hxy, hz.le⟩, fun ⟨_, hltz⟩ ↦ lt_irrefl _ (hz ▸ hltz)⟩

/-- For `0 < ε`, the topological interior of `firstAttainableSet ε` is
`{(x, y, z) ∈ ℝ³ | |y| < x ∧ |z| < φ_ε(x, y)}`. -/
theorem interior_firstAttainableSet_eq {ε : ℝ} (hε : 0 < ε) :
    interior (firstAttainableSet ε) =
      {q : HeisVec | |q.2.1| < q.1 ∧ |q.2.2| < firstBoundaryProfile ε q.1 q.2.1} := by
  rw [firstAttainableSet_eq_domain hε]
  exact interior_firstInvariantDomain_eq hε

/-- For `0 < ε`, the topological frontier of `firstAttainableSet ε` is `firstBoundarySurface ε`. -/
theorem frontier_firstAttainableSet_eq {ε : ℝ} (hε : 0 < ε) :
    frontier (firstAttainableSet ε) = firstBoundarySurface ε := by
  rw [firstAttainableSet_eq_domain hε]
  exact frontier_firstInvariantDomain_eq hε

/-! ### 2. Entire Auxiliary Functions and Singularity-Free Cartesian Exponential -/

private lemma continuousAt_of_tendsto_nhdsNE {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} {a : α}
    (h : Tendsto f (𝓝[≠] a) (𝓝 (f a))) : ContinuousAt f a := by
  rw [ContinuousAt, ← nhdsWithin_univ, ← Set.compl_union_self {a}, nhdsWithin_union,
    nhdsWithin_singleton]
  exact h.sup (tendsto_pure_nhds f a)

private lemma differentiable_div_id_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : g 0 = 0) :
    Differentiable ℂ (fun z ↦ if z = 0 then deriv g 0 else g z / z) := by
  let q : ℂ → ℂ := fun z ↦ if z = 0 then deriv g 0 else g z / z
  have hne_diff : ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ q z := fun z hz ↦ by
    have heq : q =ᶠ[𝓝 z] fun w ↦ g w / w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw; simp [q, hw]
    exact ((hg z).div (differentiable_id z) hz).congr_of_eventuallyEq heq
  have h0 : AnalyticAt ℂ q 0 := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ hne_diff z hz)
      (continuousAt_of_tendsto_nhdsNE ?_)
    have hq0 : q 0 = deriv g 0 := by simp [q]
    rw [hq0]
    have hlim := (hg 0).hasDerivAt.tendsto_slope_zero
    simp only [hg0, sub_zero, smul_eq_mul, inv_mul_eq_div] at hlim
    refine hlim.congr' (eventually_of_mem self_mem_nhdsWithin fun z hz ↦ ?_)
    have hz0 : z ≠ 0 := hz
    simp [q, hz0]
  intro z
  by_cases hz : z = 0
  · subst hz; exact h0.differentiableAt
  · exact hne_diff z hz

private def sinhcℂ (z : ℂ) : ℂ :=
  if z = 0 then deriv Complex.sinh 0 else Complex.sinh z / z

private def coshc1ℂ (z : ℂ) : ℂ :=
  if z = 0 then deriv (fun w ↦ Complex.cosh w - 1) 0 else (Complex.cosh z - 1) / z

private lemma differentiable_sinhcℂ : Differentiable ℂ sinhcℂ :=
  differentiable_div_id_zero Complex.differentiable_sinh Complex.sinh_zero

private lemma differentiable_coshc1ℂ : Differentiable ℂ coshc1ℂ :=
  differentiable_div_id_zero (Complex.differentiable_cosh.sub_const 1) (by simp)

private def sinhc2ℂ (z : ℂ) : ℂ :=
  if z = 0 then deriv (fun w ↦ sinhcℂ w - 1) 0 else (sinhcℂ z - 1) / z

private lemma differentiable_sinhc2ℂ : Differentiable ℂ sinhc2ℂ :=
  differentiable_div_id_zero (differentiable_sinhcℂ.sub_const 1) (by simp [sinhcℂ])

private lemma deriv_sinhcℂ_zero : deriv sinhcℂ 0 = 0 := by
  have heven : ∀ z : ℂ, sinhcℂ (-z) = sinhcℂ z := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · simp only [sinhcℂ, hz, neg_ne_zero.mpr hz, ↓reduceIte, Complex.sinh_neg]; ring
  have hd : HasDerivAt (fun z ↦ sinhcℂ (-z)) (-deriv sinhcℂ 0) 0 := by
    have hcomp := (differentiable_sinhcℂ (-0)).hasDerivAt.comp (0 : ℂ) (hasDerivAt_neg (0 : ℂ))
    exact hcomp.congr_deriv (by simp)
  have hd' : HasDerivAt sinhcℂ (-deriv sinhcℂ 0) 0 := by simpa only [heven] using hd
  have huniq := hd'.unique (differentiable_sinhcℂ 0).hasDerivAt
  linear_combination -huniq / 2

private def sinhc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x / x
private def coshc1 (x : ℝ) : ℝ := if x = 0 then 0 else (Real.cosh x - 1) / x
private def sinhc2 (x : ℝ) : ℝ := if x = 0 then 0 else (Real.sinh x - x) / x ^ 2

private lemma sinhc_ofReal (x : ℝ) : (sinhc x : ℂ) = sinhcℂ x := by
  by_cases hx : x = 0
  · simp [sinhc, sinhcℂ, hx]
  · simp [sinhc, sinhcℂ, hx, Complex.ofReal_sinh]

private lemma coshc1_ofReal (x : ℝ) : (coshc1 x : ℂ) = coshc1ℂ x := by
  by_cases hx : x = 0
  · have hd : deriv (fun w : ℂ ↦ Complex.cosh w - 1) 0 = 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ Complex.cosh w - 1) (Complex.sinh 0) 0 :=
        (Complex.hasDerivAt_cosh 0).sub_const 1
      simp [h1.deriv]
    simp [coshc1, coshc1ℂ, hx, hd]
  · simp [coshc1, coshc1ℂ, hx, Complex.ofReal_cosh]

private lemma sinhc2_ofReal (x : ℝ) : (sinhc2 x : ℂ) = sinhc2ℂ x := by
  by_cases hx : x = 0
  · have hd : deriv (fun w : ℂ ↦ sinhcℂ w - 1) 0 = 0 := by
      have h1 : HasDerivAt (fun w : ℂ ↦ sinhcℂ w - 1) (deriv sinhcℂ 0) 0 :=
        (differentiable_sinhcℂ 0).hasDerivAt.sub_const 1
      rw [deriv_sinhcℂ_zero] at h1
      exact h1.deriv
    simp [sinhc2, sinhc2ℂ, hx, hd]
  · simp only [sinhc2, sinhc2ℂ, hx, Complex.ofReal_eq_zero, ↓reduceIte, sinhcℂ]
    push_cast [Complex.ofReal_sinh]
    field_simp [Complex.ofReal_ne_zero.mpr hx]

private lemma contDiff_ofReal_re {f : ℝ → ℝ} {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hfg : ∀ x : ℝ, (f x : ℂ) = g x) : ContDiff ℝ ω f := by
  have hℂ : ContDiff ℂ ω g := AnalyticOnNhd.contDiff (𝕜 := ℂ) fun z _ ↦ hg.analyticAt z
  have hℝ : ContDiff ℝ ω (fun x : ℝ ↦ g x) :=
    (hℂ.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hre : (fun x : ℝ ↦ Complex.reCLM (g x)) = f := funext fun x ↦ by rw [← hfg]; rfl
  rw [← hre]
  exact Complex.reCLM.contDiff.comp hℝ

private lemma contDiff_sinhc : ContDiff ℝ ω sinhc :=
  contDiff_ofReal_re differentiable_sinhcℂ sinhc_ofReal

private lemma contDiff_coshc1 : ContDiff ℝ ω coshc1 :=
  contDiff_ofReal_re differentiable_coshc1ℂ coshc1_ofReal

private lemma contDiff_sinhc2 : ContDiff ℝ ω sinhc2 :=
  contDiff_ofReal_re differentiable_sinhc2ℂ sinhc2_ofReal

private lemma sinhc_zero : sinhc 0 = 1 := by simp [sinhc]
private lemma coshc1_zero : coshc1 0 = 0 := by simp [coshc1]
private lemma sinhc2_zero : sinhc2 0 = 0 := by simp [sinhc2]

private lemma sinhc_neg (x : ℝ) : sinhc (-x) = sinhc x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [sinhc, hx, neg_ne_zero.mpr hx, ↓reduceIte, Real.sinh_neg]; ring

private lemma coshc1_neg (x : ℝ) : coshc1 (-x) = -coshc1 x := by
  by_cases hx : x = 0
  · simp [hx, coshc1_zero]
  · simp [coshc1, hx, neg_ne_zero.mpr hx, Real.cosh_neg, div_neg]

private lemma sinhc2_neg (x : ℝ) : sinhc2 (-x) = -sinhc2 x := by
  by_cases hx : x = 0
  · simp [hx, sinhc2_zero]
  · simp only [sinhc2, hx, neg_ne_zero.mpr hx, ↓reduceIte, Real.sinh_neg, even_two, Even.neg_pow]
    ring

private lemma deriv_sinhc_zero : deriv sinhc 0 = 0 := by
  have hd : HasDerivAt (fun x ↦ sinhc (-x)) (-deriv sinhc 0) 0 := by
    have h := (contDiff_sinhc.differentiable (by simp) (-0)).hasDerivAt.comp
      (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    exact h.congr_deriv (by simp)
  have hd' : HasDerivAt sinhc (-deriv sinhc 0) 0 := by simpa only [sinhc_neg] using hd
  have huniq := hd'.unique (contDiff_sinhc.differentiable (by simp) 0).hasDerivAt
  linear_combination -huniq / 2

private lemma deriv_sinhc2_zero_nonneg : 0 ≤ deriv sinhc2 0 := by
  have hd0 : HasDerivAt sinhc2 (deriv sinhc2 0) 0 :=
    (contDiff_sinhc2.differentiable (by simp) 0).hasDerivAt
  have hlim : Tendsto (fun x : ℝ ↦ x⁻¹ • (sinhc2 (0 + x) - sinhc2 0)) (𝓝[>] 0)
      (𝓝 (deriv sinhc2 0)) :=
    hd0.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ hx.ne')
  refine ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
  simp only [zero_add, sub_zero, smul_eq_mul, sinhc2, hx.ne', ↓reduceIte]
  have hsinh_ge : x ≤ Real.sinh x := by
    have hm : MonotoneOn (fun y : ℝ ↦ Real.sinh y - y) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy ↦ by
        rw [interior_Ici] at hy
        have hd : HasDerivAt (fun z : ℝ ↦ Real.sinh z - z) (Real.cosh y - 1) y :=
          (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
        rw [hd.deriv]; exact sub_nonneg.mpr (Real.one_le_cosh y)
    have h0 : Real.sinh 0 - 0 = 0 := by simp
    linarith [hm (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx.le]
  exact mul_nonneg (inv_nonneg.mpr hx.le) (div_nonneg (sub_nonneg.mpr hsinh_ge) (sq_nonneg x))

/-- Singularity-free Cartesian normal exponential mapping `(h₂₀, h₃, t) ↦ firstCartExp ε h₂₀ h₃ t`
parametrizing the upper hyperboloid sheet `{H = -1/2, h₁ < 0}` by `(h₂₀, h₃) ∈ ℝ²` with
`h₁₀ = -√(1 + h₂₀² + ε² h₃²)` and `τ = h₃ t`. -/
def firstCartExp (ε h₂₀ h₃ t : ℝ) : HeisVec :=
  if h₃ = 0 then
    firstFlatExtremal (-√(1 + h₂₀ ^ 2)) h₂₀ t
  else
    firstCurvedExtremal ε (-√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)) h₂₀ h₃ t

/-- Definitional unfolding of `firstCartExp`. -/
lemma firstCartExp_def (ε h₂₀ h₃ t : ℝ) :
    firstCartExp ε h₂₀ h₃ t =
      if h₃ = 0 then
        firstFlatExtremal (-√(1 + h₂₀ ^ 2)) h₂₀ t
      else
        firstCurvedExtremal ε (-√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)) h₂₀ h₃ t := by
  unfold firstCartExp; rfl

/-- Evaluation of `firstCartExp` at `t = 0`. -/
@[simp] lemma firstCartExp_zero (ε h₂₀ h₃ : ℝ) :
    firstCartExp ε h₂₀ h₃ 0 = heisOne := by
  rw [firstCartExp_def]
  split_ifs <;> simp

/-- Evaluation of `firstCartExp` on the flat slice `h₃ = 0`. -/
lemma firstCartExp_h3_zero (ε h₂₀ t : ℝ) :
    firstCartExp ε h₂₀ 0 t = (t * √(1 + h₂₀ ^ 2), t * h₂₀, 0) := by
  simp only [firstCartExp_def, ↓reduceIte, firstFlatExtremal_def]
  ext <;> dsimp only <;> ring

/-- Evaluation of `firstCartExp` in the curved regime `h₃ ≠ 0`. -/
lemma firstCartExp_of_h3_ne_zero {ε h₂₀ h₃ t : ℝ} (hh₃ : h₃ ≠ 0) :
    firstCartExp ε h₂₀ h₃ t =
      firstCurvedExtremal ε (-√(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)) h₂₀ h₃ t := by
  simp only [firstCartExp_def, hh₃, ↓reduceIte]

private lemma firstCartExp_eq_entire (ε h₂₀ h₃ t : ℝ) :
    firstCartExp ε h₂₀ h₃ t =
      let r := √(1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2)
      let τ := h₃ * t
      (t * r * sinhc τ + t * h₂₀ * coshc1 τ,
       t * h₂₀ * sinhc τ + t * r * coshc1 τ,
       (t ^ 2 / 2) * sinhc2 τ + (ε ^ 2 / 2) * (Real.sinh τ + τ)) := by
  dsimp only
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    rw [firstCartExp_h3_zero]
    simp [sinhc_zero, coshc1_zero, sinhc2_zero]
  · rw [firstCartExp_of_h3_ne_zero hh₃, firstCurvedExtremal_def]
    by_cases ht : t = 0
    · subst ht; simp [sinhc_zero, coshc1_zero, sinhc2_zero]
    · have hτ : h₃ * t ≠ 0 := mul_ne_zero hh₃ ht
      simp only [sinhc, coshc1, sinhc2, hτ, ↓reduceIte, neg_neg]
      ext <;> dsimp only <;> field_simp [hh₃, ht]; ring

private lemma contDiff_cartRad (ε : ℝ) :
    ContDiff ℝ ω (fun p : HeisVec ↦ √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2)) :=
  ((contDiff_const.add (contDiff_fst.pow 2)).add
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2))).sqrt fun p ↦ by positivity

private lemma contDiff_cartTau :
    ContDiff ℝ ω (fun p : HeisVec ↦ p.2.1 * p.2.2) :=
  (contDiff_fst.comp contDiff_snd).mul (contDiff_snd.comp contDiff_snd)

/-- For every `ε : ℝ`, `(h₂₀, h₃, t) ↦ firstCartExp ε h₂₀ h₃ t` is real-analytic (`ContDiff ℝ ω`)
on all of `ℝ³`, uniting curved (`h₃ ≠ 0`), flat (`h₃ = 0`), and vertical (`(h₂₀, h₃) = (0, 0)`)
extremals. -/
theorem contDiff_firstCartExp (ε : ℝ) :
    ContDiff ℝ ω (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2) := by
  have heq : (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2) =
      fun p : HeisVec ↦
        let r := √(1 + p.1 ^ 2 + ε ^ 2 * p.2.1 ^ 2)
        let τ := p.2.1 * p.2.2
        (p.2.2 * r * sinhc τ + p.2.2 * p.1 * coshc1 τ,
         p.2.2 * p.1 * sinhc τ + p.2.2 * r * coshc1 τ,
         (p.2.2 ^ 2 / 2) * sinhc2 τ + (ε ^ 2 / 2) * (Real.sinh τ + τ)) :=
    funext fun p ↦ firstCartExp_eq_entire ε p.1 p.2.1 p.2.2
  rw [heq]
  have hp1 : ContDiff ℝ ω (fun p : HeisVec ↦ p.1) := contDiff_fst
  have hp3 : ContDiff ℝ ω (fun p : HeisVec ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hr := contDiff_cartRad ε
  have hτ := contDiff_cartTau
  exact (((hp3.mul hr).mul (contDiff_sinhc.comp hτ)).add
    ((hp3.mul hp1).mul (contDiff_coshc1.comp hτ))).prodMk
    ((((hp3.mul hp1).mul (contDiff_sinhc.comp hτ)).add
      ((hp3.mul hr).mul (contDiff_coshc1.comp hτ))).prodMk
      ((((hp3.pow 2).div_const 2).mul (contDiff_sinhc2.comp hτ)).add
        (contDiff_const.mul ((Real.contDiff_sinh.comp hτ).add hτ))))

/-- Reflection symmetry `(h₂₀, h₃) ↦ (-h₂₀, -h₃)` of `firstCartExp`: negating both `h₂₀` and
`h₃` reflects `(y, z) ↦ (-y, -z)` while preserving `x`. -/
theorem firstCartExp_neg (ε h₂₀ h₃ t : ℝ) :
    firstCartExp ε (-h₂₀) (-h₃) t =
      ((firstCartExp ε h₂₀ h₃ t).1, -(firstCartExp ε h₂₀ h₃ t).2.1,
        -(firstCartExp ε h₂₀ h₃ t).2.2) := by
  rw [firstCartExp_eq_entire, firstCartExp_eq_entire]
  dsimp only
  have hrad : 1 + (-h₂₀) ^ 2 + ε ^ 2 * (-h₃) ^ 2 = 1 + h₂₀ ^ 2 + ε ^ 2 * h₃ ^ 2 := by ring
  have hτ : -h₃ * t = -(h₃ * t) := by ring
  rw [hrad, hτ, sinhc_neg, coshc1_neg, sinhc2_neg, Real.sinh_neg]
  ext <;> dsimp only <;> ring

private lemma firstCartExp_comp_polar {ε : ℝ} (hε : 0 < ε) (θ φ t : ℝ) :
    firstCartExp ε (Real.sinh θ * Real.cos φ) (Real.sinh θ * Real.sin φ / ε) t =
      firstExp ε θ φ t := by
  have hrad : √(1 + (Real.sinh θ * Real.cos φ) ^ 2 +
      ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2) = Real.cosh θ := by
    have hid : 1 + (Real.sinh θ * Real.cos φ) ^ 2 +
        ε ^ 2 * (Real.sinh θ * Real.sin φ / ε) ^ 2 = Real.cosh θ ^ 2 := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]
      linear_combination -Real.cosh_sq_sub_sinh_sq θ +
        Real.sinh θ ^ 2 * Real.sin_sq_add_cos_sq φ
    rw [hid, Real.sqrt_sq (Real.cosh_pos θ).le]
  by_cases hb : Real.sinh θ * Real.sin φ ≠ 0
  · rw [firstCartExp_of_h3_ne_zero (div_ne_zero hb hε.ne'), firstExp_of_mul_ne_zero hb, hrad]
  · have hb0 : Real.sinh θ * Real.sin φ = 0 := not_ne_iff.mp hb
    have hh₃ : Real.sinh θ * Real.sin φ / ε = 0 := by simp [hb0]
    rw [firstCartExp_eq_entire, hrad, hh₃, firstExp_of_mul_eq_zero hb0, firstFlatExtremal_def]
    dsimp only
    simp only [zero_mul, sinhc_zero, coshc1_zero, sinhc2_zero, Real.sinh_zero]
    ext <;> dsimp only <;> ring

private lemma exists_polar_of_cart {ε : ℝ} (hε : 0 < ε) (h₂₀ h₃ : ℝ) :
    ∃ θ φ : ℝ, 0 ≤ θ ∧ (0 < h₃ → 0 < θ ∧ φ ∈ Ioo 0 Real.pi) ∧
      Real.sinh θ * Real.cos φ = h₂₀ ∧ Real.sinh θ * Real.sin φ / ε = h₃ := by
  let r := √(h₂₀ ^ 2 + (ε * h₃) ^ 2)
  let θ := Real.arsinh r
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hθ_nonneg : 0 ≤ θ := Real.arsinh_nonneg_iff.mpr hr_nonneg
  have hsinh_θ : Real.sinh θ = r := Real.sinh_arsinh r
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · have hsum0 : h₂₀ ^ 2 + (ε * h₃) ^ 2 = 0 := by
      have hsq : r ^ 2 = 0 := by rw [← hr0]; norm_num
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hh20 : h₂₀ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (ε * h₃)])
    have hh3 : h₃ = 0 :=
      (mul_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg h₂₀]))).resolve_left hε.ne'
    refine ⟨0, 0, le_rfl, fun hpos ↦ by linarith, by simp [hh20], by simp [hh3]⟩
  · let z : ℂ := (h₂₀ : ℂ) + ((ε * h₃ : ℝ) : ℂ) * Complex.I
    have hnorm_z : ‖z‖ = r := by simpa [z, r] using Complex.norm_add_mul_I h₂₀ (ε * h₃)
    refine ⟨θ, Complex.arg z, hθ_nonneg, fun hh3_pos ↦ ?_, ?_, ?_⟩
    · have him_pos : 0 < z.im := by simp [z, mul_pos hε hh3_pos]
      have harg_ne0 : z.arg ≠ 0 := fun h ↦ by
        have := (Complex.arg_eq_zero_iff.mp h).2; linarith
      exact ⟨Real.arsinh_pos_iff.mpr hr_pos,
        lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him_pos.le) harg_ne0.symm,
        Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')⟩
    · rw [hsinh_θ, ← hnorm_z]
      simp [z]
    · rw [hsinh_θ, ← hnorm_z]
      have hsin := Complex.norm_mul_sin_arg z
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add, add_zero] at hsin
      rw [hsin]
      exact mul_div_cancel_left₀ h₃ hε.ne'

/-- For `0 < ε`, `(h₂₀, h₃) ∈ ℝ²`, and `0 ≤ T`, every Cartesian normal extremal
`t ↦ firstCartExp ε h₂₀ h₃ t` is an admissible trajectory of `firstControlSet` starting at
`heisOne` with Lorentzian length `T`. -/
theorem exists_admissible_firstCartExp {ε : ℝ} (hε : 0 < ε) (h₂₀ h₃ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u, IsAdmissibleTrajectory ε firstControlSet T (fun t ↦ firstCartExp ε h₂₀ h₃ t) u ∧
      firstCartExp ε h₂₀ h₃ 0 = heisOne ∧ firstLength T u = T := by
  obtain ⟨θ, φ, _, _, h2, h3⟩ := exists_polar_of_cart hε h₂₀ h₃
  have hcurve : (fun t ↦ firstCartExp ε h₂₀ h₃ t) = fun t ↦ firstExp ε θ φ t := by
    funext t; rw [← h2, ← h3, firstCartExp_comp_polar hε]
  obtain ⟨u, hadm, _, hlen⟩ := exists_admissible_firstExp hε θ φ hT
  rw [← hcurve] at hadm
  exact ⟨u, hadm, firstCartExp_zero ε h₂₀ h₃, hlen⟩

private lemma firstCartExp_pos_h3_mem_posDomain {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε)
    (hh₃ : 0 < h₃) (ht : 0 < t) :
    firstCartExp ε h₂₀ h₃ t ∈ firstPositiveDomain ε := by
  obtain ⟨θ, φ, _, hpolar, h2, h3⟩ := exists_polar_of_cart hε h₂₀ h₃
  obtain ⟨hθ, hφ⟩ := hpolar hh₃
  have hτ_pos : 0 < h₃ * t := mul_pos hh₃ ht
  have ht_eq : ε * (h₃ * t) / (Real.sinh θ * Real.sin φ) = t := by
    rw [← div_mul_eq_mul_div, ← inv_div, inv_mul_eq_div, h3]
    exact mul_div_cancel_left₀ t hh₃.ne'
  have hq_eq : firstCartExp ε h₂₀ h₃ t = firstExpTau ε θ φ (h₃ * t) := by
    rw [firstExpTau_def, ht_eq, ← h2, ← h3, firstCartExp_comp_polar hε]
  rw [hq_eq]
  have hmem := firstExpTau_mapsTo_posTarget hε
    ((mem_firstExpDomain_iff (p := (θ, φ, h₃ * t))).mpr ⟨hθ, hφ, hτ_pos⟩)
  rw [mem_firstExpPosTarget_iff, ← firstBoundaryProfile_def] at hmem
  exact mem_firstPositiveDomain_iff.mpr hmem

/-- Global bijectivity of `(h₂₀, h₃, t) ↦ firstCartExp ε h₂₀ h₃ t` from `ℝ² × (0, ∞)` onto
`interior (firstInvariantDomain ε)` for `0 < ε`. -/
theorem firstCartExp_bijOn {ε : ℝ} (hε : 0 < ε) :
    BijOn (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2)
      (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi 0) (interior (firstInvariantDomain ε)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h₂₀, h₃, t⟩ ⟨_, _, ht⟩
    dsimp only [mem_Ioi] at ht
    rw [interior_firstInvariantDomain_eq hε, mem_ofPred_eq]
    dsimp only
    rcases lt_trichotomy h₃ 0 with hh₃_neg | rfl | hh₃_pos
    · have hp := mem_firstPositiveDomain_iff.mp
        (firstCartExp_pos_h3_mem_posDomain (h₂₀ := -h₂₀) hε (neg_pos.mpr hh₃_neg) ht)
      rw [firstCartExp_neg] at hp
      dsimp only at hp
      rw [firstBoundaryProfile_neg_right] at hp
      refine ⟨by simpa [abs_neg] using hp.1, ?_⟩
      rw [abs_of_neg (by linarith [hp.2.1])]
      exact hp.2.2
    · rw [firstCartExp_h3_zero]
      have habs_lt : |h₂₀| < √(1 + h₂₀ ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg h₂₀) (by linarith)
      have hxy : |t * h₂₀| < t * √(1 + h₂₀ ^ 2) := by
        rw [abs_mul, abs_of_pos ht]; exact mul_lt_mul_of_pos_left habs_lt ht
      exact ⟨hxy, by rw [abs_zero]; exact (firstBoundaryProfile_pos_iff hε hxy.le).mpr hxy⟩
    · have hp := mem_firstPositiveDomain_iff.mp
        (firstCartExp_pos_h3_mem_posDomain (h₂₀ := h₂₀) hε hh₃_pos ht)
      exact ⟨hp.1, by rw [abs_of_pos hp.2.1]; exact hp.2.2⟩
  · rintro ⟨h₂₀, h₃, t⟩ ⟨_, _, ht⟩ ⟨h₂₀', h₃', t'⟩ ⟨_, _, ht'⟩ heq
    have ht_pos : 0 < t := ht
    have ht'_pos : 0 < t' := ht'
    dsimp only at heq
    have hsign_z : ∀ a b s : ℝ, 0 < s →
        (0 < b → 0 < (firstCartExp ε a b s).2.2) ∧
        (b = 0 → (firstCartExp ε a b s).2.2 = 0) ∧
        (b < 0 → (firstCartExp ε a b s).2.2 < 0) := fun a b s hs ↦
      ⟨fun hb ↦ (mem_firstPositiveDomain_iff.mp
          (firstCartExp_pos_h3_mem_posDomain (h₂₀ := a) hε hb hs)).2.1,
        fun hb ↦ by rw [hb, firstCartExp_h3_zero],
        fun hb ↦ by
          have hp := mem_firstPositiveDomain_iff.mp
            (firstCartExp_pos_h3_mem_posDomain (h₂₀ := -a) hε (neg_pos.mpr hb) hs)
          rw [firstCartExp_neg] at hp; linarith [hp.2.1]⟩
    have hinj_pos : ∀ a₁ b₁ s₁ a₂ b₂ s₂ : ℝ, 0 < b₁ → 0 < s₁ → 0 < b₂ → 0 < s₂ →
        firstCartExp ε a₁ b₁ s₁ = firstCartExp ε a₂ b₂ s₂ → (a₁, b₁, s₁) = (a₂, b₂, s₂) := by
      intro a₁ b₁ s₁ a₂ b₂ s₂ hb₁ hs₁ hb₂ hs₂ heq12
      obtain ⟨θ₁, φ₁, _, hpol₁, ha₁, hb₁_eq⟩ := exists_polar_of_cart hε a₁ b₁
      obtain ⟨θ₂, φ₂, _, hpol₂, ha₂, hb₂_eq⟩ := exists_polar_of_cart hε a₂ b₂
      obtain ⟨hθ₁, hφ₁⟩ := hpol₁ hb₁
      obtain ⟨hθ₂, hφ₂⟩ := hpol₂ hb₂
      have hs₁_eq : ε * (b₁ * s₁) / (Real.sinh θ₁ * Real.sin φ₁) = s₁ := by
        rw [← div_mul_eq_mul_div, ← inv_div, inv_mul_eq_div, hb₁_eq]
        exact mul_div_cancel_left₀ s₁ hb₁.ne'
      have hs₂_eq : ε * (b₂ * s₂) / (Real.sinh θ₂ * Real.sin φ₂) = s₂ := by
        rw [← div_mul_eq_mul_div, ← inv_div, inv_mul_eq_div, hb₂_eq]
        exact mul_div_cancel_left₀ s₂ hb₂.ne'
      have htau_eq : firstExpTau ε θ₁ φ₁ (b₁ * s₁) = firstExpTau ε θ₂ φ₂ (b₂ * s₂) := by
        rw [firstExpTau_def, firstExpTau_def, hs₁_eq, hs₂_eq,
          ← firstCartExp_comp_polar hε, ← firstCartExp_comp_polar hε,
          ha₁, hb₁_eq, ha₂, hb₂_eq, heq12]
      have hν_eq := (firstExpTau_bijective_posTarget hε).injOn
        ((mem_firstExpDomain_iff (p := (θ₁, φ₁, b₁ * s₁))).mpr ⟨hθ₁, hφ₁, mul_pos hb₁ hs₁⟩)
        ((mem_firstExpDomain_iff (p := (θ₂, φ₂, b₂ * s₂))).mpr ⟨hθ₂, hφ₂, mul_pos hb₂ hs₂⟩) htau_eq
      have hθ_eq : θ₁ = θ₂ := congrArg Prod.fst hν_eq
      have hφ_eq : φ₁ = φ₂ := congrArg (fun p : HeisVec ↦ p.2.1) hν_eq
      have hτ_eq : b₁ * s₁ = b₂ * s₂ := congrArg (fun p : HeisVec ↦ p.2.2) hν_eq
      have hb_eq : b₁ = b₂ := by rw [← hb₁_eq, ← hb₂_eq, hθ_eq, hφ_eq]
      have hs_eq : s₁ = s₂ := mul_left_cancel₀ hb₂.ne' (by rwa [hb_eq] at hτ_eq)
      have ha_eq : a₁ = a₂ := by rw [← ha₁, ← ha₂, hθ_eq, hφ_eq]
      exact Prod.ext ha_eq (Prod.ext hb_eq hs_eq)
    rcases lt_trichotomy h₃ 0 with hh₃_neg | rfl | hh₃_pos
    · have hz_neg : (firstCartExp ε h₂₀' h₃' t').2.2 < 0 := by
        rw [← heq]; exact (hsign_z h₂₀ h₃ t ht_pos).2.2 hh₃_neg
      have hh₃'_neg : h₃' < 0 := by
        rcases lt_trichotomy h₃' 0 with h1 | h2 | h3
        · exact h1
        · linarith [(hsign_z h₂₀' h₃' t' ht'_pos).2.1 h2]
        · linarith [(hsign_z h₂₀' h₃' t' ht'_pos).1 h3]
      have heq_neg : firstCartExp ε (-h₂₀) (-h₃) t = firstCartExp ε (-h₂₀') (-h₃') t' := by
        rw [firstCartExp_neg, firstCartExp_neg, heq]
      have hres := hinj_pos (-h₂₀) (-h₃) t (-h₂₀') (-h₃') t'
        (neg_pos.mpr hh₃_neg) ht_pos (neg_pos.mpr hh₃'_neg) ht'_pos heq_neg
      have h1 := congrArg Prod.fst hres
      have h2 := congrArg (fun p : HeisVec ↦ p.2.1) hres
      have h3 := congrArg (fun p : HeisVec ↦ p.2.2) hres
      dsimp only at h1 h2 h3
      ext <;> linarith
    · have hz0 : (firstCartExp ε h₂₀' h₃' t').2.2 = 0 := by
        rw [← heq]; exact (hsign_z h₂₀ 0 t ht_pos).2.1 rfl
      have hh₃'0 : h₃' = 0 := by
        rcases lt_trichotomy h₃' 0 with h1 | h2 | h3
        · linarith [(hsign_z h₂₀' h₃' t' ht'_pos).2.2 h1]
        · exact h2
        · linarith [(hsign_z h₂₀' h₃' t' ht'_pos).1 h3]
      subst hh₃'0
      rw [firstCartExp_h3_zero, firstCartExp_h3_zero] at heq
      have hx_eq : t * √(1 + h₂₀ ^ 2) = t' * √(1 + h₂₀' ^ 2) := congrArg Prod.fst heq
      have hy_eq : t * h₂₀ = t' * h₂₀' := congrArg (fun p : HeisVec ↦ p.2.1) heq
      have ht_sq : t ^ 2 = t' ^ 2 := by
        have h1 : (t * √(1 + h₂₀ ^ 2)) ^ 2 - (t * h₂₀) ^ 2 =
            (t' * √(1 + h₂₀' ^ 2)) ^ 2 - (t' * h₂₀') ^ 2 := by rw [hx_eq, hy_eq]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
          Real.sq_sqrt (by positivity)] at h1
        linarith
      have ht_eq : t = t' := by nlinarith
      have hh20_eq : h₂₀ = h₂₀' :=
        mul_left_cancel₀ ht_pos.ne' (by rw [← ht_eq] at hy_eq; exact hy_eq)
      ext
      · exact hh20_eq
      · rfl
      · exact ht_eq
    · have hz_pos : 0 < (firstCartExp ε h₂₀' h₃' t').2.2 := by
        rw [← heq]; exact (hsign_z h₂₀ h₃ t ht_pos).1 hh₃_pos
      have hh₃'_pos : 0 < h₃' := by
        rcases lt_trichotomy h₃' 0 with h1 | h2 | h3
        · linarith [(hsign_z h₂₀' h₃' t' ht'_pos).2.2 h1]
        · linarith [(hsign_z h₂₀' h₃' t' ht'_pos).2.1 h2]
        · exact h3
      exact hinj_pos h₂₀ h₃ t h₂₀' h₃' t' hh₃_pos ht_pos hh₃'_pos ht'_pos heq
  · intro q hq
    rw [interior_firstInvariantDomain_eq hε, mem_ofPred_eq] at hq
    have hsurj_pos : ∀ q₁ : HeisVec, q₁ ∈ firstPositiveDomain ε →
        ∃ p ∈ (Set.univ ×ˢ Set.univ ×ˢ Set.Ioi (0 : ℝ)), firstCartExp ε p.1 p.2.1 p.2.2 = q₁ := by
      intro q₁ hq₁
      have hq₁_tgt : q₁ ∈ firstExpPosTarget ε := by
        rw [mem_firstExpPosTarget_iff, ← firstBoundaryProfile_def]
        exact mem_firstPositiveDomain_iff.mp hq₁
      obtain ⟨ν, hν, hν_eq⟩ := (firstExpTau_bijective_posTarget hε).surjOn hq₁_tgt
      rw [mem_firstExpDomain_iff] at hν
      set t := ε * ν.2.2 / (Real.sinh ν.1 * Real.sin ν.2.1)
      have ht_pos : 0 < t := div_pos (mul_pos hε hν.2.2)
        (mul_pos (Real.sinh_pos_iff.mpr hν.1) (Real.sin_pos_of_pos_of_lt_pi hν.2.1.1 hν.2.1.2))
      refine ⟨(Real.sinh ν.1 * Real.cos ν.2.1, Real.sinh ν.1 * Real.sin ν.2.1 / ε, t),
        ⟨trivial, trivial, ht_pos⟩, ?_⟩
      dsimp only
      rw [firstCartExp_comp_polar hε, ← firstExpTau_def]
      exact hν_eq
    rcases lt_trichotomy q.2.2 0 with hz_neg | hz0 | hz_pos
    · have hq_neg : (q.1, -q.2.1, -q.2.2) ∈ firstPositiveDomain ε := by
        rw [mem_firstPositiveDomain_iff]
        refine ⟨by simpa [abs_neg] using hq.1, neg_pos.mpr hz_neg, ?_⟩
        dsimp only; rw [firstBoundaryProfile_neg_right]; linarith [(abs_lt.mp hq.2).1]
      obtain ⟨p, hp, hp_eq⟩ := hsurj_pos (q.1, -q.2.1, -q.2.2) hq_neg
      refine ⟨(-p.1, -p.2.1, p.2.2), ⟨trivial, trivial, hp.2.2⟩, ?_⟩
      dsimp only; rw [firstCartExp_neg, hp_eq]; ext <;> simp
    · have hdiff_pos : 0 < q.1 ^ 2 - q.2.1 ^ 2 := by
        rw [← sq_abs q.2.1]; nlinarith [abs_nonneg q.2.1, hq.1]
      set t := √(q.1 ^ 2 - q.2.1 ^ 2)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hdiff_pos
      have ht_sq : t ^ 2 = q.1 ^ 2 - q.2.1 ^ 2 := Real.sq_sqrt hdiff_pos.le
      have hx_pos : 0 < q.1 := (abs_nonneg q.2.1).trans_lt hq.1
      refine ⟨(q.2.1 / t, 0, t), ⟨trivial, trivial, ht_pos⟩, ?_⟩
      dsimp only; rw [firstCartExp_h3_zero]
      have hrad : √(1 + (q.2.1 / t) ^ 2) = q.1 / t := by
        have h1 : 1 + (q.2.1 / t) ^ 2 = (q.1 / t) ^ 2 := by field_simp [ht_pos.ne']; linarith
        rw [h1, Real.sqrt_sq (div_nonneg hx_pos.le ht_pos.le)]
      rw [hrad]
      ext
      · exact mul_div_cancel₀ q.1 ht_pos.ne'
      · exact mul_div_cancel₀ q.2.1 ht_pos.ne'
      · exact hz0.symm
    · exact hsurj_pos q (mem_firstPositiveDomain_iff.mpr ⟨hq.1, hz_pos, abs_of_pos hz_pos ▸ hq.2⟩)

private def proj1CLM : HeisVec →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def proj2CLM : HeisVec →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def proj3CLM : HeisVec →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private lemma clm_comp_basis (A B : HeisVec →L[ℝ] HeisVec) (e : HeisVec) :
    (A.comp B) e =
      (B e).1 • A (1, 0, 0) + (B e).2.1 • A (0, 1, 0) + (B e).2.2 • A (0, 0, 1) := by
  have hv : B e = (B e).1 • (1, 0, 0) + (B e).2.1 • (0, 1, 0) + (B e).2.2 • (0, 0, 1) := by
    ext <;> simp
  change A (B e) = _
  conv_lhs => rw [hv]
  simp only [A.map_add, A.map_smul]

private lemma jacMatrix3_comp (A B : HeisVec →L[ℝ] HeisVec) :
    jacMatrix3 (A.comp B) = jacMatrix3 A * jacMatrix3 B := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, jacMatrix3_eq, jacMatrix3_eq, jacMatrix3_eq]
  simp only [clm_comp_basis]
  fin_cases i <;> fin_cases j <;> simp [Fin.isValue] <;> ring

private lemma firstCartExp_jacobian_at_zero {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (jacMatrix3 (fderiv ℝ (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2) (0, 0, t))).det ≠
      0 := by
  let f : HeisVec → HeisVec := fun p ↦ firstCartExp ε p.1 p.2.1 p.2.2
  have hf_diff : DifferentiableAt ℝ f (0, 0, t) :=
    (contDiff_firstCartExp ε).differentiable (by simp) (0, 0, t)
  let L := fderiv ℝ f (0, 0, t)
  have hcol_helper : ∀ {γ : ℝ → HeisVec} {v w : HeisVec},
      HasDerivAt γ v 0 → γ 0 = (0, 0, t) → HasDerivAt (fun s ↦ f (γ s)) w 0 → L v = w := by
    intro γ v w hγ hγ0 hfg
    have hf0 : HasFDerivAt f L (γ 0) := hγ0.symm ▸ hf_diff.hasFDerivAt
    exact (hf0.comp_hasDerivAt (0 : ℝ) hγ).unique hfg
  have hcol1 : L (1, 0, 0) = (0, t, 0) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ (s, (0 : ℝ), t)) (1, 0, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_const 0 t))
    refine hcol_helper hγ rfl ?_
    have hcurve : (fun s : ℝ ↦ f (s, (0 : ℝ), t)) =
        fun s ↦ (t * √(1 + s ^ 2), t * s, (0 : ℝ)) :=
      funext fun s ↦ firstCartExp_h3_zero ε s t
    rw [hcurve]
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id 0
    have hrad : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * (0 : ℝ)) 0 := by
      simpa using (hid.pow 2).const_add 1
    have h1 : HasDerivAt (fun s : ℝ ↦ t * √(1 + s ^ 2)) 0 0 :=
      ((hrad.sqrt (by norm_num)).const_mul t).congr_deriv (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ t * s) t 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul t
    exact h1.prodMk (h2.prodMk (hasDerivAt_const 0 (0 : ℝ)))
  have hcol2_1 : (L (0, 1, 0)).1 = 0 := by
    have hγ : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s, t)) (0, 1, 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
    have hf0 : HasFDerivAt f L ((0 : ℝ), (0 : ℝ), t) := hf_diff.hasFDerivAt
    have hcomp := proj1CLM.hasFDerivAt.comp_hasDerivAt 0 (hf0.comp_hasDerivAt 0 hγ)
    have hcurve : (fun s : ℝ ↦ proj1CLM (f (0, s, t))) =
        fun s ↦ t * √(1 + ε ^ 2 * s ^ 2) * sinhc (s * t) :=
      funext fun s ↦ by
        simp only [proj1CLM, ContinuousLinearMap.coe_fst', f, firstCartExp_eq_entire,
          zero_pow two_ne_zero, add_zero, mul_zero, zero_mul]
    change HasDerivAt (fun s : ℝ ↦ proj1CLM (f (0, s, t))) (L (0, 1, 0)).1 0 at hcomp
    rw [hcurve] at hcomp
    have hid : HasDerivAt (fun s : ℝ ↦ s) 1 0 := hasDerivAt_id 0
    have hrad : HasDerivAt (fun s : ℝ ↦ 1 + ε ^ 2 * s ^ 2) (ε ^ 2 * (2 * (0 : ℝ))) 0 := by
      simpa using ((hid.pow 2).const_mul (ε ^ 2)).const_add 1
    have h1 : HasDerivAt (fun s : ℝ ↦ t * √(1 + ε ^ 2 * s ^ 2)) 0 0 :=
      ((hrad.sqrt (by norm_num)).const_mul t).congr_deriv (by simp)
    have hτ : HasDerivAt (fun s : ℝ ↦ s * t) t 0 := by simpa using (hasDerivAt_id 0).mul_const t
    have hsc0 : HasDerivAt sinhc (deriv sinhc ((0 : ℝ) * t)) ((0 : ℝ) * t) :=
      (contDiff_sinhc.differentiable (by simp) _).hasDerivAt
    have hsc1 := hsc0.comp 0 hτ
    have hsc : HasDerivAt (fun s : ℝ ↦ sinhc (s * t)) 0 0 :=
      hsc1.congr_deriv (by simp [deriv_sinhc_zero])
    have hprod : HasDerivAt (fun s : ℝ ↦ t * √(1 + ε ^ 2 * s ^ 2) * sinhc (s * t)) 0 0 :=
      (h1.mul hsc).congr_deriv (by simp)
    exact hcomp.unique hprod
  have hcol2_3 : (L (0, 1, 0)).2.2 = (t ^ 3 / 2) * deriv sinhc2 0 + ε ^ 2 * t := by
    have hγ : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s, t)) (0, 1, 0) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t))
    have hf0 : HasFDerivAt f L ((0 : ℝ), (0 : ℝ), t) := hf_diff.hasFDerivAt
    have hcomp := proj3CLM.hasFDerivAt.comp_hasDerivAt 0 (hf0.comp_hasDerivAt 0 hγ)
    have hcurve : (fun s : ℝ ↦ proj3CLM (f (0, s, t))) =
        fun s ↦ (t ^ 2 / 2) * sinhc2 (s * t) + (ε ^ 2 / 2) * (Real.sinh (s * t) + s * t) :=
      funext fun s ↦ by
        simp only [proj3CLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', f,
          firstCartExp_eq_entire]
    change HasDerivAt (fun s : ℝ ↦ proj3CLM (f (0, s, t))) (L (0, 1, 0)).2.2 0 at hcomp
    rw [hcurve] at hcomp
    have hτ : HasDerivAt (fun s : ℝ ↦ s * t) t 0 := by simpa using (hasDerivAt_id 0).mul_const t
    have hsc20 : HasDerivAt sinhc2 (deriv sinhc2 ((0 : ℝ) * t)) ((0 : ℝ) * t) :=
      (contDiff_sinhc2.differentiable (by simp) _).hasDerivAt
    have hsc21 := hsc20.comp 0 hτ
    have hsc2 : HasDerivAt (fun s : ℝ ↦ sinhc2 (s * t)) (deriv sinhc2 0 * t) 0 :=
      hsc21.congr_deriv (by simp)
    have hsh0 : HasDerivAt Real.sinh (Real.cosh ((0 : ℝ) * t)) ((0 : ℝ) * t) :=
      Real.hasDerivAt_sinh _
    have hsh1 := hsh0.comp 0 hτ
    have hsh : HasDerivAt (fun s : ℝ ↦ Real.sinh (s * t)) t 0 :=
      hsh1.congr_deriv (by simp)
    have h3 : HasDerivAt (fun s : ℝ ↦ (t ^ 2 / 2) * sinhc2 (s * t) +
        (ε ^ 2 / 2) * (Real.sinh (s * t) + s * t))
        ((t ^ 3 / 2) * deriv sinhc2 0 + ε ^ 2 * t) 0 :=
      ((hsc2.const_mul (t ^ 2 / 2)).add ((hsh.add hτ).const_mul (ε ^ 2 / 2))).congr_deriv (by ring)
    exact hcomp.unique h3
  have hcol3 : L (0, 0, 1) = (1, 0, 0) := by
    have hγ : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), (0 : ℝ), t + s)) (0, 0, 1) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk
        ((hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_id 0).const_add t))
    refine hcol_helper hγ (by simp) ?_
    have hcurve : (fun s : ℝ ↦ f ((0 : ℝ), (0 : ℝ), t + s)) = fun s ↦ (t + s, (0 : ℝ), (0 : ℝ)) :=
      funext fun s ↦ by simp [f, firstCartExp_h3_zero]
    rw [hcurve]
    exact ((hasDerivAt_id 0).const_add t).prodMk
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : ℝ)))
  rw [jacMatrix3_det_eq, hcol1, hcol3, hcol2_1, hcol2_3]
  dsimp only
  simp only [zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add]
  have hd_nonneg := deriv_sinhc2_zero_nonneg
  positivity

private lemma firstCartExp_jacobian_of_polar_ne_zero {ε θ φ t : ℝ} (hε : 0 < ε)
    (hdet_exp : (jacMatrix3 (fderiv ℝ (fun p : HeisVec ↦ firstExp ε p.1 p.2.1 p.2.2)
      (θ, φ, t))).det ≠ 0) :
    (jacMatrix3 (fderiv ℝ (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2)
      (Real.sinh θ * Real.cos φ, Real.sinh θ * Real.sin φ / ε, t))).det ≠ 0 := by
  let F : HeisVec → HeisVec := fun p ↦ firstCartExp ε p.1 p.2.1 p.2.2
  let E : HeisVec → HeisVec := fun p ↦ firstExp ε p.1 p.2.1 p.2.2
  let Ψ : HeisVec → HeisVec := fun p ↦
    (Real.sinh p.1 * Real.cos p.2.1, Real.sinh p.1 * Real.sin p.2.1 / ε, p.2.2)
  have hcomp : E = F ∘ Ψ := funext fun p ↦ (firstCartExp_comp_polar hε p.1 p.2.1 p.2.2).symm
  have hF_diff : DifferentiableAt ℝ F (Ψ (θ, φ, t)) :=
    (contDiff_firstCartExp ε).differentiable (by simp) (Ψ (θ, φ, t))
  have hΨ_diff : DifferentiableAt ℝ Ψ (θ, φ, t) := by dsimp [Ψ]; fun_prop
  have hfd : fderiv ℝ E (θ, φ, t) = (fderiv ℝ F (Ψ (θ, φ, t))).comp (fderiv ℝ Ψ (θ, φ, t)) := by
    rw [hcomp]; exact fderiv_comp (θ, φ, t) hF_diff hΨ_diff
  rw [hfd, jacMatrix3_comp, Matrix.det_mul] at hdet_exp
  exact left_ne_zero_of_mul hdet_exp

/-- Nonvanishing of the `3 × 3` Jacobian determinant of `(h₂₀, h₃, t) ↦ firstCartExp ε h₂₀ h₃ t`
everywhere on `ℝ² × (0, ∞)` for `0 < ε`. -/
theorem firstCartExp_jacobian_ne_zero {ε h₂₀ h₃ t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (jacMatrix3 (fderiv ℝ (fun p : HeisVec ↦ firstCartExp ε p.1 p.2.1 p.2.2) (h₂₀, h₃, t))).det ≠
      0 := by
  by_cases hh₃ : h₃ = 0
  · subst hh₃
    rcases lt_trichotomy h₂₀ 0 with hh₂₀_neg | rfl | hh₂₀_pos
    · let F : HeisVec → HeisVec := fun p ↦ firstCartExp ε p.1 p.2.1 p.2.2
      let R : HeisVec → HeisVec := fun p ↦ (-p.1, -p.2.1, p.2.2)
      let S : HeisVec → HeisVec := fun q ↦ (q.1, -q.2.1, -q.2.2)
      have hcomm : F ∘ R = S ∘ F := funext fun p ↦ firstCartExp_neg ε p.1 p.2.1 p.2.2
      have hF1 : DifferentiableAt ℝ F (R (-h₂₀, 0, t)) :=
        (contDiff_firstCartExp ε).differentiable (by simp) _
      have hF2 : DifferentiableAt ℝ F (-h₂₀, 0, t) :=
        (contDiff_firstCartExp ε).differentiable (by simp) _
      have hR : DifferentiableAt ℝ R (-h₂₀, 0, t) := by dsimp [R]; fun_prop
      have hS : DifferentiableAt ℝ S (F (-h₂₀, 0, t)) := by dsimp [S]; fun_prop
      have hfd := congrArg (fun g : HeisVec → HeisVec ↦ fderiv ℝ g (-h₂₀, 0, t)) hcomm
      rw [fderiv_comp _ hF1 hR, fderiv_comp _ hS hF2] at hfd
      have hR_pt : R (-h₂₀, 0, t) = (h₂₀, 0, t) := by simp [R]
      rw [hR_pt] at hfd
      have hdet := congrArg (fun L : HeisVec →L[ℝ] HeisVec ↦ (jacMatrix3 L).det) hfd
      rw [jacMatrix3_comp, jacMatrix3_comp, Matrix.det_mul, Matrix.det_mul] at hdet
      have hR_fd : HasFDerivAt R ((-proj1CLM).prod ((-proj2CLM).prod proj3CLM)) (-h₂₀, 0, t) :=
        proj1CLM.hasFDerivAt.neg.prodMk (proj2CLM.hasFDerivAt.neg.prodMk proj3CLM.hasFDerivAt)
      have hdet_R : (jacMatrix3 (fderiv ℝ R (-h₂₀, 0, t))).det = 1 := by
        rw [hR_fd.fderiv, jacMatrix3_det_eq]
        simp [proj1CLM, proj2CLM, proj3CLM]
      have hS_fd :
          HasFDerivAt S (proj1CLM.prod ((-proj2CLM).prod (-proj3CLM))) (F (-h₂₀, 0, t)) :=
        proj1CLM.hasFDerivAt.prodMk (proj2CLM.hasFDerivAt.neg.prodMk proj3CLM.hasFDerivAt.neg)
      have hdet_S : (jacMatrix3 (fderiv ℝ S (F (-h₂₀, 0, t)))).det = 1 := by
        rw [hS_fd.fderiv, jacMatrix3_det_eq]
        simp [proj1CLM, proj2CLM, proj3CLM]
      rw [hdet_R, hdet_S, mul_one, one_mul] at hdet
      rw [hdet]
      set θ := Real.arsinh (-h₂₀)
      have hres := firstCartExp_jacobian_of_polar_ne_zero (θ := θ) (φ := 0) (t := t) hε
        (firstExp_jacobian_at_zero_phi hε (Real.arsinh_pos_iff.mpr (neg_pos.mpr hh₂₀_neg)) ht)
      simpa [θ] using hres
    · exact firstCartExp_jacobian_at_zero hε ht
    · set θ := Real.arsinh h₂₀
      have hres := firstCartExp_jacobian_of_polar_ne_zero (θ := θ) (φ := 0) (t := t) hε
        (firstExp_jacobian_at_zero_phi hε (Real.arsinh_pos_iff.mpr hh₂₀_pos) ht)
      simpa [θ] using hres
  · obtain ⟨θ, φ, _, _, h2, h3⟩ := exists_polar_of_cart hε h₂₀ h₃
    have hb : Real.sinh θ * Real.sin φ ≠ 0 := by
      intro hb0; apply hh₃; rw [← h3, hb0, zero_div]
    obtain ⟨_, L, hstrict, hdet_L⟩ := hasStrictFDerivAt_firstExp_and_det hε hb
    let E : HeisVec → HeisVec := fun p ↦ firstExp ε p.1 p.2.1 p.2.2
    let G : HeisVec → HeisVec := fun p ↦ firstExp ε p.2.1 p.2.2 p.1
    let sw : HeisVec → HeisVec := fun p ↦ (p.2.2, p.1, p.2.1)
    have hG_eq : E = G ∘ sw := by funext p; rfl
    have hsw_fderiv : HasFDerivAt sw
        (proj3CLM.prod (proj1CLM.prod proj2CLM)) (θ, φ, t) :=
      (hasFDerivAt_snd.comp _ hasFDerivAt_snd).prodMk
        (hasFDerivAt_fst.prodMk (hasFDerivAt_fst.comp _ hasFDerivAt_snd))
    have hfd_E : fderiv ℝ E (θ, φ, t) = L.comp (fderiv ℝ sw (θ, φ, t)) := by
      have hcomp := hstrict.hasFDerivAt.comp (θ, φ, t) hsw_fderiv
      rw [← hG_eq] at hcomp
      rw [hcomp.fderiv, hsw_fderiv.fderiv]
    have hdet_sw : (jacMatrix3 (fderiv ℝ sw (θ, φ, t))).det = 1 := by
      rw [hsw_fderiv.fderiv, jacMatrix3_det_eq]; simp [proj1CLM, proj2CLM, proj3CLM]
    have hdet_E : (jacMatrix3 (fderiv ℝ E (θ, φ, t))).det ≠ 0 := by
      rw [hfd_E, jacMatrix3_comp, Matrix.det_mul, hdet_L, hdet_sw, mul_one]
      exact firstExpJacobian_ne_zero hε hb ht
    have hres := firstCartExp_jacobian_of_polar_ne_zero hε hdet_E
    rwa [h2, h3] at hres

end Papers.arxiv_2511_19140
