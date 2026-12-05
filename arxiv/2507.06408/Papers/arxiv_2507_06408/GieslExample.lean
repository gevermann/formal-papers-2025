module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Stiefenhofer, "A Spectral
   Contraction Framework for Periodic Solutions in Nonsmooth Dynamical Systems",
   arXiv:2507.06408v1, https://arxiv.org/abs/2507.06408v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2507_06408.Defs

import PaperLib.Analysis.ODE.FilippovSignum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3 Application and Refutation of Giesl's 2D Example (`arXiv:2507.06408`)

Formalization of Section 3 (`\label{sec:application}`, `\label{ex:giesl_2d_modified}`) of
Pascal Stiefenhofer (`arXiv:2507.06408`) under standard Lean axioms.

## Main declarations
- `giesl2DH`, `giesl2DPlus`, `giesl2DMinus`, `giesl2DField`, `giesl2DRectangle`,
  `giesl2DTransition`, `giesl2DWeight`, `giesl2DSlide`: system definitions and APIs.
- `giesl2D_isFilippovSetup`, `giesl2D_isPeriodicField`, `giesl2D_forwardInvariant`,
  `giesl2DTransition_contDiff_deriv_bounds`, `giesl2D_smooth_contraction_of_small_delta`,
  `giesl2D_sliding_vec`, `giesl2D_tangential_sliding_contraction`: sound Section 3 verification
  claims.
- `giesl2D_weight_continuous_at_sigma_erratum`, `giesl2D_paper_params_fail_A2`,
  `giesl2D_ambient_sliding_eig_zero`, `refute_giesl2D_unique_periodic_orbit`,
  `not_unique_giesl2D_periodic_orbit`, `exists_noncontracting_giesl2D_pair`,
  `refute_giesl2D_exponential_contraction`: refutations in `\label{ex:giesl_2d_modified}`.

## Source correspondence

- `special_case_final_archive.tex:661-732` (`\label{ex:giesl_2d_modified}`,
  `\label{eq:giesl_system_def}`): `giesl2D_*` definitions, setup/invariance/smoothing/sliding
  theorems, and refutations.
- `special_case_final_archive.tex:736-853`, `991-1000`, `1013-1034`: Section 3 parameter checks
  and weight/eigenvalue discrepancies.

## Formalization notes

See `README.md#formalization-notes` for full details on the refutations of
`\label{ex:giesl_2d_modified}` and the Section 3 verification discrepancies.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Pointwise Topology

namespace Papers.arxiv_2507_06408

/-! ### 1. Planar Giesl System Definitions and API Lemmas -/

section GieslDefs

/-- Switching function $h(x) = x_0$ defining $\Sigma = \{x \in \mathbb{R}^2 : x_0 = 0\}$. -/
def giesl2DH (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0
/-- Definitional unfolding of `giesl2DH`. -/
theorem giesl2DH_def : giesl2DH = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := by
  funext x; rw [giesl2DH]
/-- Pointwise evaluation of `giesl2DH`. -/
@[simp, grind =]
theorem giesl2DH_apply (x : EuclideanSpace ℝ (Fin 2)) : giesl2DH x = x 0 := by rw [giesl2DH]

/-- Positive-half-plane branch $f^+(t, x) = (-\mu x_0 + \sin t, -\alpha x_1)$. -/
noncomputable def giesl2DPlus (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-μ * x 0 + Real.sin t, -α * x 1]
/-- Definitional unfolding of `giesl2DPlus`. -/
theorem giesl2DPlus_def (μ α t : ℝ) :
    giesl2DPlus μ α t = fun x ↦ WithLp.toLp 2 ![-μ * x 0 + Real.sin t, -α * x 1] := by
  funext x; rw [giesl2DPlus]
/-- Pointwise evaluation of `giesl2DPlus`. -/
@[simp, grind =]
theorem giesl2DPlus_apply (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    giesl2DPlus μ α t x = WithLp.toLp 2 ![-μ * x 0 + Real.sin t, -α * x 1] := by rw [giesl2DPlus]

/-- Negative-half-plane branch $f^-(t, x) = (-\mu x_0 - \sin t, -\alpha x_1)$. -/
noncomputable def giesl2DMinus (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-μ * x 0 - Real.sin t, -α * x 1]
/-- Definitional unfolding of `giesl2DMinus`. -/
theorem giesl2DMinus_def (μ α t : ℝ) :
    giesl2DMinus μ α t = fun x ↦ WithLp.toLp 2 ![-μ * x 0 - Real.sin t, -α * x 1] := by
  funext x; rw [giesl2DMinus]
/-- Pointwise evaluation of `giesl2DMinus`. -/
@[simp, grind =]
theorem giesl2DMinus_apply (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    giesl2DMinus μ α t x = WithLp.toLp 2 ![-μ * x 0 - Real.sin t, -α * x 1] := by rw [giesl2DMinus]

/-- Piecewise-smooth planar Filippov vector field switching across $\{x_0 = 0\}$ between
`giesl2DPlus` and `giesl2DMinus`. -/
noncomputable def giesl2DField (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < giesl2DH x then giesl2DPlus μ α t x else giesl2DMinus μ α t x
/-- Definitional unfolding of `giesl2DField`. -/
theorem giesl2DField_def (μ α t : ℝ) : giesl2DField μ α t = fun x ↦
    if 0 < giesl2DH x then giesl2DPlus μ α t x else giesl2DMinus μ α t x := by
  funext x; rw [giesl2DField]
/-- Pointwise evaluation of `giesl2DField`. -/
@[simp, grind =]
theorem giesl2DField_apply (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : giesl2DField μ α t x =
    if 0 < giesl2DH x then giesl2DPlus μ α t x else giesl2DMinus μ α t x := by rw [giesl2DField]

/-- Compact rectangle $K = [-R_1, R_1] \times [-R_2, R_2]$ in $\mathbb{R}^2$. -/
def giesl2DRectangle (R₁ R₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ R₁ ∧ |x 1| ≤ R₂}
/-- Definitional unfolding of `giesl2DRectangle`. -/
theorem giesl2DRectangle_def (R₁ R₂ : ℝ) :
    giesl2DRectangle R₁ R₂ = {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ R₁ ∧ |x 1| ≤ R₂} := by
  rw [giesl2DRectangle]
/-- Membership characterization for `giesl2DRectangle`. -/
@[simp, grind =]
theorem mem_giesl2DRectangle_iff {R₁ R₂ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ giesl2DRectangle R₁ R₂ ↔ |x 0| ≤ R₁ ∧ |x 1| ≤ R₂ := by rw [giesl2DRectangle]; rfl

/-- Explicit $C^1$ transition function $\sigma_\varepsilon$ on $[-\varepsilon, \varepsilon]$. -/
noncomputable def giesl2DTransition (ε s : ℝ) : ℝ :=
  if s ≤ -ε then 0 else if ε ≤ s then 1 else
    (1 / 2) * (1 + s / ε + (1 / Real.pi) * Real.sin (Real.pi * s / ε))
/-- Definitional unfolding of `giesl2DTransition`. -/
theorem giesl2DTransition_def (ε : ℝ) :
    giesl2DTransition ε = fun s ↦ if s ≤ -ε then 0 else if ε ≤ s then 1 else
      (1 / 2) * (1 + s / ε + (1 / Real.pi) * Real.sin (Real.pi * s / ε)) := by
  funext s; rw [giesl2DTransition]
/-- Pointwise evaluation of `giesl2DTransition`. -/
@[simp, grind =]
theorem giesl2DTransition_apply (ε s : ℝ) :
    giesl2DTransition ε s = if s ≤ -ε then 0 else if ε ≤ s then 1 else
      (1 / 2) * (1 + s / ε + (1 / Real.pi) * Real.sin (Real.pi * s / ε)) := by
  rw [giesl2DTransition]

/-- Smooth contraction weight $W(t, x) = -\delta\,\sigma_\varepsilon(x_0)$. -/
noncomputable def giesl2DWeight (δ ε : ℝ) (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -δ * giesl2DTransition ε (x 0)
/-- Definitional unfolding of `giesl2DWeight`. -/
theorem giesl2DWeight_def (δ ε : ℝ) :
    giesl2DWeight δ ε = fun _ x ↦ -δ * giesl2DTransition ε (x 0) := by
  funext _ x; rw [giesl2DWeight]
/-- Pointwise evaluation of `giesl2DWeight`. -/
@[simp, grind =]
theorem giesl2DWeight_apply (δ ε t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    giesl2DWeight δ ε t x = -δ * giesl2DTransition ε (x 0) := by rw [giesl2DWeight]

/-- Sliding vector field $f_{\mathrm{slide}}(t, x) = (0, -\alpha x_1)$ along $\Sigma$. -/
def giesl2DSlide (α : ℝ) (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![0, -α * x 1]
/-- Definitional unfolding of `giesl2DSlide`. -/
theorem giesl2DSlide_def (α : ℝ) :
    giesl2DSlide α = fun _ x ↦ WithLp.toLp 2 ![0, -α * x 1] := by funext _ x; rw [giesl2DSlide]
/-- Pointwise evaluation of `giesl2DSlide`. -/
@[simp, grind =]
theorem giesl2DSlide_apply (α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    giesl2DSlide α t x = WithLp.toLp 2 ![0, -α * x 1] := by rw [giesl2DSlide]

end GieslDefs

/-! ### 2. Sound Verification Properties from Section 3 -/

section SoundVerification

private noncomputable def giesl2DLin (μ α : ℝ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (VariationalAnalysis.euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![-μ, -α])

private lemma giesl2DLin_apply (μ α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    giesl2DLin μ α x = WithLp.toLp 2 ![-μ * x 0, -α * x 1] := by
  apply WithLp.ofLp_injective 2
  rw [giesl2DLin, VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply]
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]

private lemma giesl2D_affine_contDiff_fderiv (μ α t : ℝ) :
    (ContDiff ℝ 1 (giesl2DPlus μ α t) ∧ ∀ x, fderiv ℝ (giesl2DPlus μ α t) x = giesl2DLin μ α) ∧
    (ContDiff ℝ 1 (giesl2DMinus μ α t) ∧
      ∀ x, fderiv ℝ (giesl2DMinus μ α t) x = giesl2DLin μ α) := by
  have haff : ∀ c : ℝ,
      ContDiff ℝ 1 (fun x ↦ giesl2DLin μ α x + c • EuclideanSpace.single 0 (1 : ℝ)) ∧
      ∀ x, fderiv ℝ (fun y ↦ giesl2DLin μ α y + c • EuclideanSpace.single 0 (1 : ℝ)) x =
        giesl2DLin μ α := fun _ ↦ ⟨(giesl2DLin μ α).contDiff.add contDiff_const,
    fun _ ↦ ((giesl2DLin μ α).hasFDerivAt.add_const _).fderiv⟩
  have hp : giesl2DPlus μ α t = fun x ↦ giesl2DLin μ α x + Real.sin t •
      EuclideanSpace.single 0 (1 : ℝ) := funext fun x ↦ by
    ext i; fin_cases i <;> simp [giesl2DLin_apply, EuclideanSpace.single]
  have hm : giesl2DMinus μ α t = fun x ↦ giesl2DLin μ α x + (-Real.sin t) •
      EuclideanSpace.single 0 (1 : ℝ) := funext fun x ↦ by
    ext i; fin_cases i <;> simp [giesl2DLin_apply, EuclideanSpace.single, sub_eq_add_neg]
  exact ⟨hp ▸ haff _, hm ▸ haff _⟩

private lemma giesl2DSlide_eq_lin (α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    giesl2DSlide α t x = giesl2DLin 0 α x := by
  ext i; rw [giesl2DSlide_apply, giesl2DLin_apply]; fin_cases i <;> simp

private lemma toDual_single0_eq_proj :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 (1 : ℝ)) =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 := by
  ext v; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.single]

private lemma gradient_giesl2DH (x : EuclideanSpace ℝ (Fin 2)) :
    gradient giesl2DH x = EuclideanSpace.single 0 (1 : ℝ) := HasGradientAt.gradient <| by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_single0_eq_proj, giesl2DH_def]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt

private lemma inner_single0 (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪EuclideanSpace.single 0 (1 : ℝ), v⟫_ℝ = v 0 := by
  simp [PiLp.inner_apply, EuclideanSpace.single]

private lemma norm_single0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma contDiffAt_and_fderiv_giesl2DField (μ α t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ switchingSurface giesl2DH) :
    ContDiffAt ℝ 1 (giesl2DField μ α t) x ∧ fderiv ℝ (giesl2DField μ α t) x = giesl2DLin μ α := by
  rw [mem_switchingSurface_iff, giesl2DH_apply] at hx
  have hpm := giesl2D_affine_contDiff_fderiv μ α t
  have hp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hev : giesl2DField μ α t =ᶠ[𝓝 x] giesl2DMinus μ α t :=
      eventually_of_mem ((isOpen_lt hp continuous_const).mem_nhds hlt) fun y hy ↦ by
        rw [giesl2DField_apply, giesl2DH_apply]; exact ite_eq_right (not_lt.mpr hy.le)
    exact ⟨hpm.2.1.contDiffAt.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq, hpm.2.2]⟩
  · have hev : giesl2DField μ α t =ᶠ[𝓝 x] giesl2DPlus μ α t :=
      eventually_of_mem ((isOpen_lt continuous_const hp).mem_nhds hgt) fun y hy ↦ by
        rw [giesl2DField_apply, giesl2DH_apply]; exact ite_eq_left hy
    exact ⟨hpm.1.1.contDiffAt.congr_of_eventuallyEq hev, by rw [hev.fderiv_eq, hpm.1.2]⟩

private lemma lpLogNorm_diagonal_fin2 (a b : ℝ) :
    Matrix.lpLogNorm 2 (Matrix.diagonal ![a, b]) = max a b := by
  rw [Matrix.lpLogNorm_diagonal]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp)
    (max_le (Finset.le_sup' (fun i : Fin 2 ↦ ![a, b] i) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i : Fin 2 ↦ ![a, b] i) (Finset.mem_univ 1)))

private lemma clarkeMaxSymmEig_giesl2DField (μ α t : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ switchingSurface giesl2DH) :
    clarkeMaxSymmEig (giesl2DField μ α t) x = -min μ α := by
  obtain ⟨hcont, hfderiv⟩ := contDiffAt_and_fderiv_giesl2DField μ α t hx
  rw [clarkeMaxSymmEig_of_contDiffAt hcont, hfderiv, giesl2DLin,
    LinearEquiv.apply_symm_apply, lpLogNorm_diagonal_fin2]
  rcases le_total μ α with h | h <;> simp [h]

/-- The planar Giesl system satisfies `IsFilippovSetup` for all parameters `μ, α`. -/
theorem giesl2D_isFilippovSetup (μ α : ℝ) :
    IsFilippovSetup giesl2DH (giesl2DField μ α) (giesl2DPlus μ α) (giesl2DMinus μ α) := by
  rw [isFilippovSetup_iff]
  have hpm := fun t ↦ giesl2D_affine_contDiff_fderiv μ α t
  refine ⟨?_, fun _ _ ↦ ?_, fun t ↦ ⟨(hpm t).1.1.continuous, (hpm t).2.1.continuous⟩,
    fun t x hx ↦ (contDiffAt_and_fderiv_giesl2DField μ α t hx).1.contDiffWithinAt,
    fun t x hx ↦ ?_, fun t x hx ↦ ?_⟩
  · rw [giesl2DH_def]; exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  · rw [gradient_giesl2DH]; exact norm_ne_zero_iff.mp (by rw [norm_single0]; exact one_ne_zero)
  · rw [giesl2DField_apply]; exact ite_eq_left hx
  · rw [giesl2DField_apply]; exact ite_eq_right (not_lt.mpr hx.le)

/-- The planar Giesl vector field `giesl2DField μ α` is $2\pi$-periodic in time
(`IsPeriodicField`) for all parameters `μ, α : ℝ`. -/
theorem giesl2D_isPeriodicField (μ α : ℝ) :
    IsPeriodicField (2 * Real.pi) (giesl2DField μ α) := by
  rw [isPeriodicField_iff]; refine ⟨Real.two_pi_pos, fun t x ↦ ?_⟩
  simp only [giesl2DField_apply, giesl2DPlus_apply, giesl2DMinus_apply, Real.sin_add_two_pi]

private lemma giesl2D_filippovMap_coord_bounds {μ α s : ℝ} {x v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ filippovDirectionalMap giesl2DH (giesl2DField μ α) s x) :
    (-μ * x 0 - 1 ≤ v 0 ∧ v 0 ≤ -μ * x 0 + 1) ∧ v 1 = -α * x 1 := by
  have hcases := filippovDirectionalMap_eq_cases (giesl2D_isFilippovSetup μ α) s x
  have hsin_b := abs_le.mp (Real.abs_sin_le_one s)
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · rw [hcases.2.1 hlt, mem_singleton_iff] at hv; subst hv
    rw [giesl2DField_apply, giesl2DH_apply, ite_eq_right (not_lt.mpr hlt.le), giesl2DMinus_apply]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp⟩
  · rw [hcases.2.2 (mem_switchingSurface_iff.mpr heq), segment_eq_image'] at hv
    rcases hv with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hp := abs_le.mp (show |(2 * θ - 1) * Real.sin s| ≤ 1 by
      rw [abs_mul]; simpa using mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (Real.abs_sin_le_one s) (abs_nonneg _) zero_le_one)
    have hv0 : (giesl2DMinus μ α s x + θ • (giesl2DPlus μ α s x - giesl2DMinus μ α s x)) 0 =
        -μ * x 0 + (2 * θ - 1) * Real.sin s := by simp; ring
    exact ⟨⟨by linarith, by linarith⟩, by simp⟩
  · rw [hcases.1 hgt, mem_singleton_iff] at hv; subst hv
    rw [giesl2DField_apply, giesl2DH_apply, ite_eq_left hgt, giesl2DPlus_apply]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simp⟩

private lemma coord_shifted_le_of_ae
    {F : ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))}
    {γ v : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (ht : 0 ≤ t)
    (hv : IntervalIntegrable v volume 0 t)
    (hrep : ∀ r ∈ Set.Icc 0 t, γ r = γ 0 + ∫ s in (0 : ℝ)..r, v s)
    (hae : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
      HasDerivAt γ (deriv γ s) s ∧ deriv γ s ∈ F s (γ s))
    (i : Fin 2) (a c ρ M : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (h0 : a * (γ 0) i - c ≤ M)
    (hstep : ∀ s, deriv γ s ∈ F s (γ s) → a * (deriv γ s) i ≤ -ρ * (a * (γ s) i - c)) :
    a * (γ t) i - c ≤ M := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i
  let f : ℝ → ℝ := fun r ↦ a * (γ r) i - c
  have hac : ODE.IsAbsolutelyContinuousOn f 0 t :=
    ⟨fun s ↦ a * (v s) i,
     IntervalIntegrable.const_mul ⟨p.integrable_comp hv.1, p.integrable_comp hv.2⟩ a,
     fun r hr ↦ by
       have hpr := congrArg p (hrep r hr)
       rw [map_add, ← p.intervalIntegral_comp_comm (hv.mono_set (by
         rw [Set.uIcc_of_le hr.1, Set.uIcc_of_le ht]; exact Set.Icc_subset_Icc_right hr.2))] at hpr
       rw [intervalIntegral.integral_const_mul]
       change (γ r) i = (γ 0) i + ∫ s in (0 : ℝ)..r, (v s) i at hpr
       dsimp only [f]; rw [hpr]; ring⟩
  have hder : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), deriv f s ≤ -ρ * f s := by
    filter_upwards [hae] with s ⟨hsd, hsmem⟩
    rw [(show HasDerivAt f (a * (deriv γ s) i) s from
      ((p.hasFDerivAt.comp_hasDerivAt s hsd).const_mul a).sub_const c).deriv]
    exact hstep s hsmem
  have hbound := ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le ht hac hder
  have hexp : Real.exp (-ρ * (t - 0)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rcases le_total (f 0) 0 with hle | _
  · exact hbound.trans ((mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_nonneg _)).trans hM)
  · exact hbound.trans (by simpa only [mul_one] using mul_le_mul h0 hexp (Real.exp_nonneg _) hM)

/-- For `0 < μ, α`, `1 / μ < R₁`, and `0 < R₂`, `giesl2DRectangle R₁ R₂` is compact, convex, has
nonempty interior, and is forward-invariant under all Filippov solutions. -/
theorem giesl2D_forwardInvariant {μ α R₁ R₂ : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    (hR₁ : 1 / μ < R₁) (hR₂ : 0 < R₂) :
    IsCompact (giesl2DRectangle R₁ R₂) ∧ Convex ℝ (giesl2DRectangle R₁ R₂) ∧
      (interior (giesl2DRectangle R₁ R₂)).Nonempty ∧
      IsForwardInvariant giesl2DH (giesl2DField μ α) (giesl2DRectangle R₁ R₂) := by
  have hR₁_pos : 0 < R₁ := lt_trans (one_div_pos.mpr hμ) hR₁
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (isCompact_closedBall 0 (R₁ + R₂)).of_isClosed_subset
      (giesl2DRectangle_def R₁ R₂ ▸ (isClosed_le (continuous_abs.comp hp0) continuous_const).inter
        (isClosed_le (continuous_abs.comp hp1) continuous_const)) fun x hx ↦ ?_
    rw [mem_giesl2DRectangle_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (R₁ + R₂) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  · rw [show giesl2DRectangle R₁ R₂ =
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).toLinearMap ⁻¹' Set.Icc (-R₁) R₁) ∩
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).toLinearMap ⁻¹' Set.Icc (-R₂) R₂) by
      ext x; simp [abs_le]]
    exact ((convex_Icc (-R₁) R₁).linear_preimage _).inter ((convex_Icc (-R₂) R₂).linear_preimage _)
  · refine ⟨0, mem_interior.mpr ⟨{x | |x 0| < R₁ ∧ |x 1| < R₂}, fun _ hx ↦
        mem_giesl2DRectangle_iff.mpr ⟨hx.1.le, hx.2.le⟩,
      (isOpen_lt (continuous_abs.comp hp0) continuous_const).inter
        (isOpen_lt (continuous_abs.comp hp1) continuous_const), by simp [hR₁_pos, hR₂]⟩⟩
  · rw [isForwardInvariant_iff]; intro γ hγ hγ0 t ht
    rcases ht.eq_or_lt with rfl | ht_pos; · exact hγ0
    rw [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff] at hγ
    have hae := (hγ.2 t ht_pos).ae_hasDerivAt_mem ht_pos.le
    obtain ⟨v, hv, hrep, _⟩ := hγ.2 t ht_pos
    rw [mem_giesl2DRectangle_iff] at hγ0 ⊢
    have h0_abs := abs_le.mp hγ0.1; have h1_abs := abs_le.mp hγ0.2
    have hR₁_diff : 0 ≤ R₁ - 1 / μ := (sub_pos.mpr hR₁).le; have hμ1 := mul_one_div_cancel hμ.ne'
    have hcoord := fun i a c ρ M ↦ coord_shifted_le_of_ae ht_pos.le hv hrep hae i a c ρ M
    have hp0 := hcoord 0 1 (1 / μ) μ (R₁ - 1 / μ) hμ.le hR₁_diff (by linarith) fun s hs ↦ by
      have hb := (giesl2D_filippovMap_coord_bounds hs).1.2
      rw [show -μ * (1 * (γ s) 0 - 1 / μ) = -μ * (γ s) 0 + μ * (1 / μ) by ring, hμ1]; linarith
    have hn0 := hcoord 0 (-1) (1 / μ) μ (R₁ - 1 / μ) hμ.le hR₁_diff (by linarith) fun s hs ↦ by
      have hb := (giesl2D_filippovMap_coord_bounds hs).1.1
      rw [show -μ * (-1 * (γ s) 0 - 1 / μ) = μ * (γ s) 0 + μ * (1 / μ) by ring, hμ1]; linarith
    have hp1 := hcoord 1 1 0 α R₂ hα.le hR₂.le (by linarith) fun s hs ↦ by
      rw [(giesl2D_filippovMap_coord_bounds hs).2]; ring_nf; rfl
    have hn1 := hcoord 1 (-1) 0 α R₂ hα.le hR₂.le (by linarith) fun s hs ↦ by
      rw [(giesl2D_filippovMap_coord_bounds hs).2]; ring_nf; rfl
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private noncomputable def σMid (ε s : ℝ) : ℝ :=
  (1 / 2) * (1 + s / ε + (1 / Real.pi) * Real.sin (Real.pi * s / ε))
private noncomputable def σMidDeriv (ε s : ℝ) : ℝ :=
  (1 / (2 * ε)) * (1 + Real.cos (Real.pi * s / ε))
private noncomputable def σDeriv (ε s : ℝ) : ℝ :=
  if s ≤ -ε then 0 else if ε ≤ s then 0 else σMidDeriv ε s

private lemma σMid_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (σMid ε) (σMidDeriv ε s) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r / ε) (1 / ε) s := by
    simpa using ((hasDerivAt_id s).div_const ε).const_add 1
  have h2 : HasDerivAt (fun r : ℝ ↦ Real.pi * r / ε) (Real.pi / ε) s := by
    simpa using ((hasDerivAt_id s).const_mul Real.pi).div_const ε
  refine ((h1.add (((Real.hasDerivAt_sin _).comp s h2).const_mul (1 / Real.pi))).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  dsimp only [σMidDeriv]; have hpi := Real.pi_ne_zero; field_simp [hpi, hε.ne']

private lemma σMidDeriv_eps {ε : ℝ} (hε : 0 < ε) :
    σMidDeriv ε (-ε) = 0 ∧ σMidDeriv ε ε = 0 := by
  have h1 : Real.pi * (-ε) / ε = -Real.pi := by field_simp [hε.ne']
  have h2 : Real.pi * ε / ε = Real.pi := by field_simp [hε.ne']
  constructor <;> dsimp only [σMidDeriv] <;> [rw [h1]; rw [h2]] <;> simp

private lemma giesl2DTransition_eq_σMid_on_Icc {ε s : ℝ} (hε : 0 < ε)
    (hs : s ∈ Set.Icc (-ε) ε) : giesl2DTransition ε s = σMid ε s := by
  rcases eq_or_lt_of_le hs.1 with hs1 | h1
  · rw [← hs1, giesl2DTransition_apply, ite_eq_left le_rfl]
    dsimp only [σMid]; rw [neg_div, div_self hε.ne',
      show Real.pi * (-ε) / ε = -Real.pi by field_simp [hε.ne']]; simp
  · rcases eq_or_lt_of_le hs.2 with hs2 | h2
    · rw [hs2, giesl2DTransition_apply, ite_eq_right (not_le.mpr (hs2 ▸ h1)), ite_eq_left le_rfl]
      dsimp only [σMid]; rw [div_self hε.ne',
        show Real.pi * ε / ε = Real.pi by field_simp [hε.ne']]; simp; norm_num
    · rw [giesl2DTransition_apply, ite_eq_right (not_le.mpr h1),
        ite_eq_right (not_le.mpr h2), σMid]

private lemma giesl2DTransition_hasDerivAt {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (giesl2DTransition ε) (σDeriv ε s) s := by
  rcases lt_trichotomy s (-ε) with hlt1 | heq1 | hgt1
  · rw [σDeriv, ite_eq_left hlt1.le]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq <| eventually_of_mem
      (Iio_mem_nhds hlt1) fun y hy ↦ by rw [giesl2DTransition_apply, ite_eq_left hy.le]
  · rw [heq1, σDeriv, ite_eq_left le_rfl]
    have hL : HasDerivWithinAt (giesl2DTransition ε) 0 (Set.Iic (-ε)) (-ε) :=
      (hasDerivWithinAt_const (-ε) _ (0 : ℝ)).congr
        (fun y (hy : y ≤ -ε) ↦ by rw [giesl2DTransition_apply, ite_eq_left hy])
        (by rw [giesl2DTransition_apply, ite_eq_left le_rfl])
    have hR : HasDerivWithinAt (giesl2DTransition ε) 0 (Set.Ici (-ε)) (-ε) :=
      ((σMidDeriv_eps hε).1 ▸ (σMid_hasDerivAt hε (-ε)).hasDerivWithinAt).congr_of_eventuallyEq
        (eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith)))
          fun y hy ↦ giesl2DTransition_eq_σMid_on_Icc hε ⟨hy.1, le_of_lt hy.2⟩)
        (giesl2DTransition_eq_σMid_on_Icc hε ⟨le_rfl, by linarith⟩)
    have hu := hL.union hR; rw [Set.Iic_union_Ici] at hu; exact hasDerivWithinAt_univ.mp hu
  · have hg1 : ∀ y, ε ≤ y → giesl2DTransition ε y = 1 := fun y hy ↦ by
      rw [giesl2DTransition_apply, ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hy]
    rcases lt_trichotomy s ε with hlt2 | heq2 | hgt2
    · rw [σDeriv, ite_eq_right (not_le.mpr hgt1), ite_eq_right (not_le.mpr hlt2)]
      exact (σMid_hasDerivAt hε s).congr_of_eventuallyEq <| eventually_of_mem
        (Ioo_mem_nhds hgt1 hlt2) fun y hy ↦ giesl2DTransition_eq_σMid_on_Icc hε ⟨hy.1.le, hy.2.le⟩
    · rw [heq2, σDeriv, ite_eq_right (not_le.mpr (by linarith)), ite_eq_left le_rfl]
      have hL : HasDerivWithinAt (giesl2DTransition ε) 0 (Set.Iic ε) ε :=
        ((σMidDeriv_eps hε).2 ▸ (σMid_hasDerivAt hε ε).hasDerivWithinAt).congr_of_eventuallyEq
          (eventually_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith)))
            fun y hy ↦ giesl2DTransition_eq_σMid_on_Icc hε ⟨le_of_lt hy.2, hy.1⟩)
          (giesl2DTransition_eq_σMid_on_Icc hε ⟨by linarith, le_rfl⟩)
      have hR : HasDerivWithinAt (giesl2DTransition ε) 0 (Set.Ici ε) ε :=
        (hasDerivWithinAt_const ε _ (1 : ℝ)).congr (fun y hy ↦ hg1 y hy) (hg1 ε le_rfl)
      have hu := hL.union hR; rw [Set.Iic_union_Ici] at hu; exact hasDerivWithinAt_univ.mp hu
    · rw [σDeriv, ite_eq_right (not_le.mpr hgt1), ite_eq_left hgt2.le]
      exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq <| eventually_of_mem
        (Ioi_mem_nhds hgt2) fun y (hy : ε < y) ↦ hg1 y hy.le

private lemma continuous_σDeriv {ε : ℝ} (hε : 0 < ε) : Continuous (σDeriv ε) := by
  have hm : Continuous (σMidDeriv ε) := by
    change Continuous fun s ↦ (1 / (2 * ε)) * (1 + Real.cos (Real.pi * s / ε)); fun_prop
  have h1 : ContinuousOn (σDeriv ε) (Set.Iic (-ε)) :=
    continuousOn_const.congr fun s hs ↦ by rw [σDeriv, ite_eq_left (Set.mem_Iic.mp hs)]
  have h2 : ContinuousOn (σDeriv ε) (Set.Icc (-ε) ε) := hm.continuousOn.congr fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hlt1
    · rw [σDeriv, ite_eq_left le_rfl, (σMidDeriv_eps hε).1]
    · rcases eq_or_lt_of_le hs.2 with rfl | hlt2
      · rw [σDeriv, ite_eq_right (not_le.mpr hlt1), ite_eq_left le_rfl, (σMidDeriv_eps hε).2]
      · rw [σDeriv, ite_eq_right (not_le.mpr hlt1), ite_eq_right (not_le.mpr hlt2)]
  have h3 : ContinuousOn (σDeriv ε) (Set.Ici ε) := continuousOn_const.congr
    fun s (hs : ε ≤ s) ↦ by rw [σDeriv, ite_eq_right (not_le.mpr (by linarith)), ite_eq_left hs]
  exact continuousOn_univ.mp <| (Set.Iic_union_Ici (a := -ε)) ▸ h1.union_of_isClosed
    ((Set.Icc_union_Ici_eq_Ici (show -ε ≤ ε by linarith)) ▸
      h2.union_of_isClosed h3 isClosed_Icc isClosed_Ici) isClosed_Iic isClosed_Ici

/-- For `0 < ε`, the transition function `giesl2DTransition ε` is $C^1$ with derivative supported
on $[-\varepsilon, \varepsilon]$ satisfying $0 \le \sigma_\varepsilon'(s) \le 1/\varepsilon$ and
$\sigma_\varepsilon'(s) = \frac{1}{2\varepsilon}(1 + \cos(\pi s/\varepsilon))$ on
$(-\varepsilon, \varepsilon)$. -/
theorem giesl2DTransition_contDiff_deriv_bounds {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (giesl2DTransition ε) ∧
      (∀ s, 0 ≤ deriv (giesl2DTransition ε) s ∧ deriv (giesl2DTransition ε) s ≤ 1 / ε) ∧
      (∀ s, ε ≤ |s| → deriv (giesl2DTransition ε) s = 0) ∧
      (∀ s, |s| < ε →
        deriv (giesl2DTransition ε) s = (1 / (2 * ε)) * (1 + Real.cos (Real.pi * s / ε))) := by
  have hder : deriv (giesl2DTransition ε) = σDeriv ε :=
    funext fun s ↦ (giesl2DTransition_hasDerivAt hε s).deriv
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun s ↦
    (giesl2DTransition_hasDerivAt hε s).differentiableAt, hder ▸ continuous_σDeriv hε⟩,
    fun s ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [hder, σDeriv]; split_ifs <;> try exact ⟨le_rfl, one_div_nonneg.mpr hε.le⟩
    have := Real.neg_one_le_cos (Real.pi * s / ε); have := Real.cos_le_one (Real.pi * s / ε)
    refine ⟨mul_nonneg (by positivity) (by linarith),
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        _ ≤ (1 / (2 * ε)) * 2).trans_eq (by field_simp [hε.ne'])⟩
  · rw [hder, σDeriv]; rcases le_abs'.mp hs with hle | hge
    · rw [ite_eq_left hle]
    · by_cases h1 : s ≤ -ε <;> [rw [ite_eq_left h1]; rw [ite_eq_right h1, ite_eq_left hge]]
  · obtain ⟨h1, h2⟩ := abs_lt.mp hs
    rw [hder, σDeriv, ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), σMidDeriv]

private lemma orbitalDeriv_giesl2DWeight {δ ε : ℝ} (hε : 0 < ε)
    (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    orbitalDeriv (giesl2DWeight δ ε) f t x =
      -δ * deriv (giesl2DTransition ε) (x 0) * (f t x 0) := by
  have htr : HasDerivAt (giesl2DTransition ε) (deriv (giesl2DTransition ε) (x 0)) (x 0) :=
    ((giesl2DTransition_contDiff_deriv_bounds hε).1.differentiable one_ne_zero (x 0)).hasDerivAt
  have hgrad : gradient (giesl2DWeight δ ε t) x =
      (-δ * deriv (giesl2DTransition ε) (x 0)) • EuclideanSpace.single 0 (1 : ℝ) :=
    HasGradientAt.gradient <| by
      rw [hasGradientAt_iff_hasFDerivAt, map_smul, toDual_single0_eq_proj,
        show giesl2DWeight δ ε t = (fun s ↦ -δ * giesl2DTransition ε s) ∘
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 from funext fun y ↦ giesl2DWeight_apply ..]
      exact (by simpa using htr.const_mul (-δ) : HasDerivAt (fun s ↦ -δ * giesl2DTransition ε s)
        (-δ * deriv (giesl2DTransition ε) (x 0)) (x 0)).comp_hasFDerivAt x
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  rw [orbitalDeriv_def, show (fun s ↦ giesl2DWeight δ ε s x) =
      fun _ ↦ -δ * giesl2DTransition ε (x 0) from funext fun s ↦ giesl2DWeight_apply ..,
    deriv_const, zero_add, hgrad, inner_smul_left, conj_trivial, inner_single0, mul_assoc]

/-- For positive parameters `μ, α, ε, δ` satisfying `δ * (1 / ε) * (μ * ε + 1) ≤ (1 / 2) * min μ α`,
the smooth-region contraction condition `IsSmoothContractionCond` holds on any set `K` with
period `2 * π` and rate `ν = (1 / 2) * min μ α`. -/
theorem giesl2D_smooth_contraction_of_small_delta {μ α δ ε : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hε : 0 < ε) (hδ : 0 < δ)
    (hsmall : δ * (1 / ε) * (μ * ε + 1) ≤ (1 / 2) * min μ α)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSmoothContractionCond giesl2DH (giesl2DField μ α) K (giesl2DWeight δ ε)
      (2 * Real.pi) ((1 / 2) * min μ α) := by
  obtain ⟨hcd, hbounds, hsupp, _⟩ := giesl2DTransition_contDiff_deriv_bounds hε
  have hW_cd : ContDiff ℝ 1 (Function.uncurry (giesl2DWeight δ ε)) := by
    rw [show Function.uncurry (giesl2DWeight δ ε) = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        -δ * giesl2DTransition ε (p.2 0) from funext fun p ↦ giesl2DWeight_apply ..]
    exact contDiff_const.mul (hcd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).contDiff)
  rw [isSmoothContractionCond_iff]
  refine ⟨by positivity, hW_cd.continuous, fun _ _ ↦ rfl, hW_cd.contDiffOn, fun t x hx ↦ ?_⟩
  rw [orbitalDeriv_giesl2DWeight hε, clarkeMaxSymmEig_giesl2DField μ α t hx.2]
  have horb : -δ * deriv (giesl2DTransition ε) (x 0) * (giesl2DField μ α t x 0) ≤
      δ * (1 / ε) * (μ * ε + 1) := by
    rcases le_or_gt ε |x 0| with hge | hlt
    · rw [hsupp (x 0) hge, mul_zero, zero_mul]; positivity
    · have hf0 : |giesl2DField μ α t x 0| ≤ μ * ε + 1 := by
        have hmx : |-μ * x 0| ≤ μ * ε := by
          rw [abs_mul, abs_neg, abs_of_pos hμ]; exact mul_le_mul_of_nonneg_left hlt.le hμ.le
        rw [giesl2DField_apply]; split_ifs <;>
          simp only [giesl2DPlus_apply, giesl2DMinus_apply, Matrix.cons_val_zero]
        · exact (abs_add_le _ _).trans (add_le_add hmx (Real.abs_sin_le_one t))
        · exact (abs_sub _ _).trans (add_le_add hmx (Real.abs_sin_le_one t))
      exact (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hδ, abs_of_nonneg (hbounds (x 0)).1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hbounds (x 0)).2 hδ.le) hf0
          (abs_nonneg _) (by positivity)
  linarith

/-- On the switching manifold $\Sigma = \{x_0 = 0\}$ whenever $\sin t \neq 0$, Filippov sliding
holds and the Filippov sliding vector coincides with `giesl2DSlide α t x`. -/
theorem giesl2D_sliding_vec {μ α t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ switchingSurface giesl2DH) (ht : Real.sin t ≠ 0) :
    ODE.IsFilippovSliding
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient giesl2DH x)).toLinearMap
        (giesl2DPlus μ α t x) (giesl2DMinus μ α t x) ∧
      ODE.filippovSlidingVec
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (gradient giesl2DH x)).toLinearMap
          (giesl2DPlus μ α t x) (giesl2DMinus μ α t x) =
        giesl2DSlide α t x := by
  rw [mem_switchingSurface_iff, giesl2DH_apply] at hx
  let ν := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
    (gradient giesl2DH x)).toLinearMap
  have hν : ∀ v : EuclideanSpace ℝ (Fin 2), ν v = v 0 := fun v ↦ by
    dsimp only [ν]; rw [gradient_giesl2DH, toDual_single0_eq_proj]; rfl
  have hp : ν (giesl2DPlus μ α t x) = Real.sin t := by rw [hν, giesl2DPlus_apply, hx]; simp
  have hm : ν (giesl2DMinus μ α t x) = -Real.sin t := by rw [hν, giesl2DMinus_apply, hx]; simp
  refine ⟨by rw [ODE.isFilippovSliding_iff, hp, hm]; nlinarith [mul_self_pos.mpr ht], ?_⟩
  have hw : ODE.filippovWeight ν (giesl2DPlus μ α t x) (giesl2DMinus μ α t x) = 1 / 2 := by
    rw [ODE.filippovWeight_def, hp, hm, show -Real.sin t - Real.sin t = -2 * Real.sin t by ring]
    field_simp [ht]
  rw [ODE.filippovSlidingVec_def, hw]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, giesl2DPlus_apply,
    giesl2DMinus_apply, giesl2DSlide_apply, hx]; fin_cases i <;> simp <;> ring

/-- On the switching manifold, the tangential Clarke maximal symmetric eigenvalue of
`giesl2DSlide α t` equals `-α`, and for any `0 < ε`, `ν ≤ α`, `δ : ℝ`, and `K`,
`IsSlidingContractionCond` holds with `giesl2DWeight δ ε` and rate `ν`. -/
theorem giesl2D_tangential_sliding_contraction {μ α δ ε ν : ℝ} (hε : 0 < ε) (hνα : ν ≤ α)
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      clarkeTangentialMaxSymmEig giesl2DH (giesl2DSlide α t) x = -α) ∧
    IsSlidingContractionCond giesl2DH (giesl2DPlus μ α) (giesl2DMinus μ α)
      (giesl2DSlide α) K (giesl2DWeight δ ε) ν := by
  have htan : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      clarkeTangentialMaxSymmEig giesl2DH (giesl2DSlide α t) x = -α := fun t x ↦ by
    rw [show giesl2DSlide α t = giesl2DLin 0 α from funext (giesl2DSlide_eq_lin α t),
      clarkeTangentialMaxSymmEig_of_contDiffAt (giesl2DLin 0 α).contDiff.contDiffAt,
      tangentialSymmRayleigh_def, ContinuousLinearMap.fderiv]
    have hset : ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, giesl2DLin 0 α v⟫_ℝ) ''
        {v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
          ⟪gradient giesl2DH x, v⟫_ℝ = 0}) = {-α} := by
      ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Metric.mem_sphere, dist_zero_right,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, ⟨hv_norm, hv_tan⟩, rfl⟩
        have hv0 : v 0 = 0 := by rwa [gradient_giesl2DH, inner_single0] at hv_tan
        have hv1_sq : v 1 ^ 2 = 1 := by
          have hsq : ‖v‖ ^ 2 = 1 := by rw [hv_norm]; norm_num
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv0] at hsq
          simpa using hsq
        rw [PiLp.inner_apply, Fin.sum_univ_two, giesl2DLin_apply]
        simp only [hv0, mul_zero, RCLike.inner_apply, conj_trivial,
          Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
        calc -α * v 1 * v 1 = -α * (v 1 ^ 2) := by ring
          _ = -α := by rw [hv1_sq, mul_one]
      · rintro rfl
        refine ⟨EuclideanSpace.single 1 (1 : ℝ), ⟨?_, ?_⟩, ?_⟩
        · simp [EuclideanSpace.single, PiLp.norm_single]
        · rw [gradient_giesl2DH, inner_single0]; simp [EuclideanSpace.single]
        · rw [PiLp.inner_apply, Fin.sum_univ_two, giesl2DLin_apply]
          simp [EuclideanSpace.single]
    rw [hset, csSup_singleton]
  refine ⟨htan, ?_⟩
  rw [isSlidingContractionCond_iff]
  refine ⟨fun t ↦ (show giesl2DSlide α t = giesl2DLin 0 α from
      funext (giesl2DSlide_eq_lin α t)) ▸ (giesl2DLin 0 α).contDiff, fun t x hx _ ↦ ?_⟩
  have hx0 : x 0 = 0 := by simpa [mem_switchingSurface_iff] using hx.2
  refine ⟨?_, ?_, ?_⟩
  · rw [segment_eq_image]; refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    ext i; fin_cases i <;> simp [giesl2DMinus_apply, giesl2DPlus_apply, giesl2DSlide_apply, hx0] <;>
      ring
  · rw [gradient_giesl2DH, inner_single0, giesl2DSlide_apply]; simp
  · have hW0 : orbitalDeriv (giesl2DWeight δ ε) (giesl2DSlide α) t x = 0 := by
      rw [orbitalDeriv_giesl2DWeight hε, giesl2DSlide_apply]; simp
    rw [hW0, zero_add, htan t x]; linarith

end SoundVerification

/-! ### 3. Refuted Claims and Discrepancies in Section 3 -/

section RefutedClaims

/-- Because `giesl2DWeight δ ε t` is continuous, both one-sided directional limits along
$\Sigma$ equal $-\delta / 2$ (not $-\delta$ and $0$), so the weighted norms on the two sides of
$\Sigma$ are identical and cannot satisfy a strict jump contraction factor $e^{-\delta}$. -/
theorem giesl2D_weight_continuous_at_sigma_erratum {μ α δ ε t : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ switchingSurface giesl2DH) :
    Tendsto (fun r : ℝ ↦ giesl2DWeight δ ε t (x + r • unitNormal giesl2DH x))
        (𝓝[>] 0) (𝓝 (-δ / 2)) ∧
      Tendsto (fun r : ℝ ↦ giesl2DWeight δ ε t (x - r • unitNormal giesl2DH x))
        (𝓝[>] 0) (𝓝 (-δ / 2)) ∧
      giesl2DWeight δ ε t x = -δ / 2 ∧
      Real.exp (giesl2DWeight δ ε t x) * ‖giesl2DPlus μ α t x‖ =
        Real.exp (giesl2DWeight δ ε t x) * ‖giesl2DMinus μ α t x‖ ∧
      (0 < Real.sin t ^ 2 + α ^ 2 * x 1 ^ 2 →
        ¬ (Real.exp (giesl2DWeight δ ε t x) * ‖giesl2DPlus μ α t x‖ ≤
          Real.exp (-δ) * (Real.exp (giesl2DWeight δ ε t x) * ‖giesl2DMinus μ α t x‖))) := by
  rw [mem_switchingSurface_iff, giesl2DH_apply] at hx
  have hWx : giesl2DWeight δ ε t x = -δ / 2 := by
    rw [giesl2DWeight_apply, hx, giesl2DTransition_apply, ite_eq_right (not_le.mpr (by linarith)),
      ite_eq_right (not_le.mpr hε)]; simp; ring
  have hcont_W : Continuous (giesl2DWeight δ ε t) := giesl2DWeight_def δ ε ▸
    continuous_const.mul ((giesl2DTransition_contDiff_deriv_bounds hε).1.continuous.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous)
  have ht_pm : ∀ f : ℝ → EuclideanSpace ℝ (Fin 2), Continuous f → f 0 = x →
      Tendsto (fun r ↦ giesl2DWeight δ ε t (f r)) (𝓝[>] 0) (𝓝 (-δ / 2)) := fun f hf hf0 ↦ by
    have ht0 := ((hcont_W.comp hf).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    dsimp only [Function.comp_def] at ht0; rwa [hf0, hWx] at ht0
  have hnorm_eq : ‖giesl2DPlus μ α t x‖ = ‖giesl2DMinus μ α t x‖ := (sq_eq_sq₀ (norm_nonneg _)
    (norm_nonneg _)).mp <| by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, giesl2DPlus_apply, giesl2DMinus_apply, hx]
  refine ⟨ht_pm _ (continuous_const.add (continuous_id.smul continuous_const)) (by simp),
    ht_pm _ (continuous_const.sub (continuous_id.smul continuous_const)) (by simp),
    hWx, congrArg (Real.exp (giesl2DWeight δ ε t x) * ·) hnorm_eq, fun hpos hle ↦ ?_⟩
  have hnorm_pos : 0 < ‖giesl2DMinus μ α t x‖ := lt_of_le_of_ne (norm_nonneg _) <| Ne.symm <|
    sq_pos_iff.mp <| by simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      giesl2DMinus_apply, hx, mul_pow] using hpos
  rw [hnorm_eq] at hle
  have h1 : 1 ≤ Real.exp (-δ) :=
    le_of_mul_le_mul_right (by simpa using hle) (mul_pos (Real.exp_pos _) hnorm_pos)
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)]

private lemma giesl2D_weight_A2_fail_of_lt {μ α δ ε R₁ R₂ : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε)
    (hR₁ : ε / 4 ≤ R₁) (hR₂ : 0 ≤ R₂) (hfail : min μ α < δ / (2 * ε) * (1 - μ * ε / 4)) :
    let x := WithLp.toLp 2 ![-ε / 4, (0 : ℝ)]
    x ∈ giesl2DRectangle R₁ R₂ \ switchingSurface giesl2DH ∧
      0 < orbitalDeriv (giesl2DWeight δ ε) (giesl2DField μ α) (Real.pi / 2) x +
        clarkeMaxSymmEig (giesl2DField μ α (Real.pi / 2)) x ∧
      ∀ T ν : ℝ, ¬ IsSmoothContractionCond giesl2DH (giesl2DField μ α)
        (giesl2DRectangle R₁ R₂) (giesl2DWeight δ ε) T ν := by
  intro x; have hx0 : x 0 = -ε / 4 := rfl
  have hx_not : x ∉ switchingSurface giesl2DH := by
    rw [mem_switchingSurface_iff, giesl2DH_apply, hx0]; linarith
  have hx_mem : x ∈ giesl2DRectangle R₁ R₂ \ switchingSurface giesl2DH :=
    ⟨mem_giesl2DRectangle_iff.mpr ⟨by rw [hx0, abs_of_neg (by linarith)]; linarith,
      by simpa [x] using hR₂⟩, hx_not⟩
  have hder := (giesl2DTransition_contDiff_deriv_bounds hε).2.2.2 (x 0)
    (by rw [hx0, abs_of_neg (by linarith)]; linarith)
  have hcos_nn : 0 ≤ Real.cos (Real.pi * x 0 / ε) := by
    rw [show Real.pi * x 0 / ε = -(Real.pi / 4) by rw [hx0]; field_simp [hε.ne'], Real.cos_neg]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hf_val : giesl2DField μ α (Real.pi / 2) x 0 = -(1 - μ * ε / 4) := by
    rw [giesl2DField_apply, giesl2DH_apply, ite_eq_right (not_lt.mpr (by rw [hx0]; linarith)),
      giesl2DMinus_apply]; simp only [Matrix.cons_val_zero, hx0, Real.sin_pi_div_two]; ring
  have h1 : 0 < 1 - μ * ε / 4 := by
    nlinarith [le_min hμ.le hα.le, div_pos hδ (by positivity : (0 : ℝ) < 2 * ε)]
  have horb_ge : δ / (2 * ε) * (1 - μ * ε / 4) ≤
      orbitalDeriv (giesl2DWeight δ ε) (giesl2DField μ α) (Real.pi / 2) x := by
    rw [orbitalDeriv_giesl2DWeight hε, hder, hf_val,
      show -δ * (1 / (2 * ε) * (1 + Real.cos (Real.pi * x 0 / ε))) * -(1 - μ * ε / 4) =
        δ / (2 * ε) * (1 - μ * ε / 4) * (1 + Real.cos (Real.pi * x 0 / ε)) by ring]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ 1 + Real.cos (Real.pi * x 0 / ε) by linarith) (by positivity)
  have hsum_pos : 0 < orbitalDeriv (giesl2DWeight δ ε) (giesl2DField μ α) (Real.pi / 2) x +
      clarkeMaxSymmEig (giesl2DField μ α (Real.pi / 2)) x := by
    rw [clarkeMaxSymmEig_giesl2DField μ α (Real.pi / 2) hx_not]; linarith
  refine ⟨hx_mem, hsum_pos, fun T ν hcond ↦ ?_⟩
  rw [isSmoothContractionCond_iff] at hcond
  linarith [hcond.1, hcond.2.2.2.2 (Real.pi / 2) x hx_mem]

/-- At numeric parameters `μ = 9/5`, `α = 1/10`, `R₁ = 6/5`, `R₂ = 3/2` and both weight choices
`(δ = 1/20, ε = 1/100)` and `(δ = 3/20, ε = 1/5)`, the smooth-region contraction expression
`orbitalDeriv W f + clarkeMaxSymmEig` is strictly positive at `t = π / 2`, `x = (-ε / 4, 0)` in
`K \ Σ`, refuting `IsSmoothContractionCond`. -/
theorem giesl2D_paper_params_fail_A2 :
    (let x := WithLp.toLp 2 ![-(1 / 100 : ℝ) / 4, (0 : ℝ)]
     x ∈ giesl2DRectangle (6 / 5) (3 / 2) \ switchingSurface giesl2DH ∧
       0 < orbitalDeriv (giesl2DWeight (1 / 20) (1 / 100)) (giesl2DField (9 / 5) (1 / 10))
           (Real.pi / 2) x +
         clarkeMaxSymmEig (giesl2DField (9 / 5) (1 / 10) (Real.pi / 2)) x ∧
       ∀ T ν : ℝ, ¬ IsSmoothContractionCond giesl2DH (giesl2DField (9 / 5) (1 / 10))
         (giesl2DRectangle (6 / 5) (3 / 2)) (giesl2DWeight (1 / 20) (1 / 100)) T ν) ∧
    (let x := WithLp.toLp 2 ![-(1 / 5 : ℝ) / 4, (0 : ℝ)]
     x ∈ giesl2DRectangle (6 / 5) (3 / 2) \ switchingSurface giesl2DH ∧
       0 < orbitalDeriv (giesl2DWeight (3 / 20) (1 / 5)) (giesl2DField (9 / 5) (1 / 10))
           (Real.pi / 2) x +
         clarkeMaxSymmEig (giesl2DField (9 / 5) (1 / 10) (Real.pi / 2)) x ∧
       ∀ T ν : ℝ, ¬ IsSmoothContractionCond giesl2DH (giesl2DField (9 / 5) (1 / 10))
         (giesl2DRectangle (6 / 5) (3 / 2)) (giesl2DWeight (3 / 20) (1 / 5)) T ν) := by
  refine ⟨?_, ?_⟩ <;> exact giesl2D_weight_A2_fail_of_lt (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For `0 < α`, the ambient Clarke maximal symmetric eigenvalue of `giesl2DSlide α t` is `0`,
not `-α`. -/
theorem giesl2D_ambient_sliding_eig_zero {α : ℝ} (hα : 0 < α) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    clarkeMaxSymmEig (giesl2DSlide α t) x = 0 ∧ clarkeMaxSymmEig (giesl2DSlide α t) x ≠ -α := by
  have hval : clarkeMaxSymmEig (giesl2DSlide α t) x = 0 := by
    rw [show giesl2DSlide α t = giesl2DLin 0 α from funext (giesl2DSlide_eq_lin α t),
      clarkeMaxSymmEig_of_contDiffAt (giesl2DLin 0 α).contDiff.contDiffAt,
      ContinuousLinearMap.fderiv, giesl2DLin, LinearEquiv.apply_symm_apply, neg_zero,
      lpLogNorm_diagonal_fin2, max_eq_left (neg_nonpos.mpr hα.le)]
  exact ⟨hval, by linarith⟩

private lemma giesl2D_filippovDirectionalMap_neg (μ α t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    filippovDirectionalMap giesl2DH (giesl2DField μ α) t (-x) =
      -filippovDirectionalMap giesl2DH (giesl2DField μ α) t x := by
  have hcx := filippovDirectionalMap_eq_cases (giesl2D_isFilippovSetup μ α) t x
  have hcnx := filippovDirectionalMap_eq_cases (giesl2D_isFilippovSetup μ α) t (-x)
  have hpn : giesl2DPlus μ α t (-x) = -giesl2DMinus μ α t x ∧
      giesl2DMinus μ α t (-x) = -giesl2DPlus μ α t x := by
    constructor <;> (ext i; fin_cases i <;> [(simp [sub_eq_add_neg]; ring); simp])
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · rw [hcnx.1 (by simp [giesl2DH_apply, hlt]), hcx.2.1 (by simp [giesl2DH_apply, hlt]),
      giesl2DField_apply, ite_eq_left (by simp [giesl2DH_apply, hlt]), giesl2DField_apply,
      ite_eq_right (not_lt.mpr (by simp [giesl2DH_apply, hlt.le])), hpn.1, Set.neg_singleton]
  · rw [hcnx.2.2 (by simp [mem_switchingSurface_iff, heq]),
      hcx.2.2 (by simp [mem_switchingSurface_iff, heq]), hpn.2, hpn.1]
    ext v; simp only [Set.mem_neg, segment_eq_image']; constructor
    · rintro ⟨θ, hθ, rfl⟩; exact ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, by module⟩
    · rintro ⟨θ, hθ, hv⟩; refine ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [← neg_neg v, ← hv]; module
  · rw [hcnx.2.1 (by simp [giesl2DH_apply, hgt]), hcx.1 (by simp [giesl2DH_apply, hgt]),
      giesl2DField_apply, ite_eq_right (not_lt.mpr (by simp [giesl2DH_apply, hgt.le])),
      giesl2DField_apply, ite_eq_left (by simp [giesl2DH_apply, hgt]), hpn.2, Set.neg_singleton]

private lemma isFilippovSolution_neg {μ α : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFilippovSolution giesl2DH (giesl2DField μ α) γ) :
    IsFilippovSolution giesl2DH (giesl2DField μ α) (-γ) := by
  rw [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff] at hγ ⊢
  refine ⟨hγ.1.neg, fun T hT ↦ ?_⟩; obtain ⟨v, hv, hrep, hae⟩ := hγ.2 T hT
  refine ⟨-v, hv.neg, fun t ht ↦ by simp only [Pi.neg_apply, intervalIntegral.integral_neg,
    ← neg_add, hrep t ht], ?_⟩
  filter_upwards [hae] with t ht
  rwa [Pi.neg_apply, Pi.neg_apply, giesl2D_filippovDirectionalMap_neg, Set.mem_neg, neg_neg]

private lemma isNonautDiffInclusionSolFrom_zero (μ α t₀ : ℝ) :
    ODE.IsNonautDiffInclusionSolFrom (filippovDirectionalMap giesl2DH (giesl2DField μ α)) t₀
      (fun _ ↦ 0) :=
  ⟨continuousOn_const, fun _ _ ↦ ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp,
    Eventually.of_forall fun t ↦ by
      rw [(filippovDirectionalMap_eq_cases (giesl2D_isFilippovSetup μ α) t 0).2.2
        (by simp [mem_switchingSurface_iff]), segment_eq_image']
      exact ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩,
        by ext i; fin_cases i <;> [(simp; ring); simp]⟩⟩⟩

private lemma isNonautDiffInclusionSolOn_of_hasDerivAt_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : ℝ → E → Set E} {a b : ℝ} {γ v : ℝ → E} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Set.Icc a b)) (hv : ContinuousOn v (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt γ (v t) t)
    (hmem : ∀ t ∈ Set.Ioo a b, v t ∈ F t (γ t)) : ODE.IsNonautDiffInclusionSolOn F a b γ := by
  have hv_int : IntervalIntegrable v volume a b := (Set.uIcc_of_le hab ▸ hv).intervalIntegrable
  refine ⟨v, hv_int, fun t ht ↦ ?_, ?_⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hγ.mono (Set.Icc_subset_Icc_right ht.2)) (fun s hs ↦ hderiv s ⟨hs.1, hs.2.trans_le ht.2⟩)
      (hv_int.mono_set (by rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]
                           exact Set.Icc_subset_Icc_right ht.2)), add_sub_cancel]
  · rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff],
      show ∀ᵐ t : ℝ, t ≠ b by simp [ae_iff]] with t hta htb hm
    exact hmem t ⟨hm.1.lt_of_ne' hta, hm.2.lt_of_ne htb⟩

private lemma periodic_add_nat_mul {α : Type*} {g : ℝ → α} {T : ℝ}
    (hg : Function.Periodic g T) (n : ℕ) (t : ℝ) : g (t + (n : ℝ) * T) = g t := by
  induction n with
  | zero => simp
  | succ k ih => push_cast; rw [add_mul, one_mul, ← add_assoc, hg, ih]

private lemma isNonautDiffInclusionSolFrom_of_periodic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → Set E} {T : ℝ} (hT : 0 < T) (hF_per : ∀ t x, F (t + T) x = F t x)
    {γ : ℝ → E} (hγ_per : Function.Periodic γ T) (hγ_cont : ContinuousOn γ (Set.Icc 0 T))
    (hγ_sol : ODE.IsNonautDiffInclusionSolOn F 0 T γ) :
    ODE.IsNonautDiffInclusionSolFrom F 0 γ := by
  have hstep : ∀ n : ℕ, ContinuousOn γ (Set.Icc ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T)) ∧
      ODE.IsNonautDiffInclusionSolOn F ((n : ℝ) * T) (((n + 1 : ℕ) : ℝ) * T) γ := fun n ↦ by
    let sh := -((n : ℝ) * T)
    have hsh : ∀ t, t + sh + (n : ℝ) * T = t := fun t ↦ by dsimp only [sh]; ring
    have hγ_sh : (fun t ↦ γ (t + sh)) = γ := funext fun t ↦ by
      rw [← periodic_add_nat_mul hγ_per n (t + sh), hsh]
    refine ⟨(hγ_cont.comp (by fun_prop : Continuous fun t : ℝ ↦ t + sh).continuousOn
        fun t ht ↦ by push_cast at ht; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr
      fun t _ ↦ (congrFun hγ_sh t).symm, ?_⟩
    have hs' := (show ODE.IsNonautDiffInclusionSolOn F ((n : ℝ) * T + sh)
        (((n + 1 : ℕ) : ℝ) * T + sh) γ by
      rw [show (n : ℝ) * T + sh = 0 by dsimp only [sh]; ring,
        show ((n + 1 : ℕ) : ℝ) * T + sh = T by dsimp only [sh]; push_cast; ring]
      exact hγ_sol).shift
    rwa [show (fun t x ↦ F (t + sh) x) = F from funext fun t ↦ funext fun x ↦ by
      rw [← periodic_add_nat_mul (g := fun s ↦ F s x) (hF_per · x) n (t + sh), hsh],
      hγ_sh] at hs'
  have hind : ∀ n : ℕ, ContinuousOn γ (Set.Icc 0 (((n + 1 : ℕ) : ℝ) * T)) ∧
      ODE.IsNonautDiffInclusionSolOn F 0 (((n + 1 : ℕ) : ℝ) * T) γ := fun n ↦ by
    induction n with
    | zero => simpa using hstep 0
    | succ k ih =>
      obtain ⟨hc_k, hs_k⟩ := ih; obtain ⟨hc_next, hs_next⟩ := hstep (k + 1)
      have h0k : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * T := by positivity
      have hk1 : (((k + 1 : ℕ) : ℝ) * T) ≤ (((k + 2 : ℕ) : ℝ) * T) := by push_cast; linarith
      exact ⟨(Set.Icc_union_Icc_eq_Icc h0k hk1) ▸
          hc_k.union_of_isClosed hc_next isClosed_Icc isClosed_Icc,
        by simpa only [ite_self] using hs_k.concat h0k hk1 hs_next rfl⟩
  rw [ODE.isNonautDiffInclusionSolFrom_iff]; refine ⟨fun t ht ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (t / T)
    have htn : t < ((n + 1 : ℕ) : ℝ) * T :=
      ((div_lt_iff₀ hT).mp hn).trans_le (by push_cast; linarith)
    exact ((hind n).1.continuousWithinAt ⟨ht, htn.le⟩).mono_of_mem_nhdsWithin
      (by rw [← Set.Ici_inter_Iic]; exact inter_mem_nhdsWithin _ (Iic_mem_nhds htn))
  · obtain ⟨n, hn⟩ := exists_nat_gt (B / T)
    exact (hind n).2.mono le_rfl hB.le
      (((div_lt_iff₀ hT).mp hn).trans_le (by push_cast; linarith)).le

private noncomputable def giesl2DU (μ η t : ℝ) : ℝ :=
  η * Real.exp (-μ * t) + (μ * Real.sin t - Real.cos t + Real.exp (-μ * t)) / (μ ^ 2 + 1)
private lemma giesl2DU_zero (μ η : ℝ) : giesl2DU μ η 0 = η := by simp [giesl2DU]

private lemma giesl2DU_hasDerivAt (μ η t : ℝ) :
    HasDerivAt (giesl2DU μ η) (-μ * giesl2DU μ η t + Real.sin t) t := by
  have he := ((hasDerivAt_id t).const_mul (-μ)).exp; simp only [id_eq] at he
  have h1 := (he.const_mul η).congr_deriv (by ring : η * (Real.exp (-μ * t) * (-μ * 1)) =
    -μ * η * Real.exp (-μ * t))
  have h2 := ((((Real.hasDerivAt_sin t).const_mul μ).sub (Real.hasDerivAt_cos t)).add he).div_const
    (μ ^ 2 + 1)
  refine (h1.add h2).congr_deriv ?_
  dsimp only [giesl2DU]; have hne : μ ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

private lemma giesl2DU_exp_hasDerivAt (μ η t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (μ * s) * giesl2DU μ η s) (Real.exp (μ * t) * Real.sin t) t := by
  have he := ((hasDerivAt_id t).const_mul μ).exp; simp only [id_eq] at he
  exact (he.mul (giesl2DU_hasDerivAt μ η t)).congr_deriv (by ring)

private lemma giesl2DU_pos_on_Ioc_pi (μ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ∀ t ∈ Set.Ioc 0 Real.pi, 0 < giesl2DU μ η t := fun t ht ↦ by
  have hg_mono : StrictMonoOn (fun s ↦ Real.exp (μ * s) * giesl2DU μ η s) (Set.Icc 0 Real.pi) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (fun s _ ↦ (giesl2DU_exp_hasDerivAt μ η s).continuousAt.continuousWithinAt) fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(giesl2DU_exp_hasDerivAt μ η s).deriv]
        exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (lt_of_le_of_lt
    (by simp [giesl2DU_zero, hη]) (hg_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨ht.1.le, ht.2⟩ ht.1))

private lemma giesl2DU_pi (μ η : ℝ) : giesl2DU μ η Real.pi =
    η * Real.exp (-μ * Real.pi) + (1 + Real.exp (-μ * Real.pi)) / (μ ^ 2 + 1) := by
  simp only [giesl2DU, Real.sin_pi, Real.cos_pi, mul_zero, sub_neg_eq_add]; ring

private lemma giesl2DU_exists_root_and_pos {μ η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hη_lt : η < (1 - Real.exp (-μ * (2 * Real.pi))) / (μ ^ 2 + 1)) :
    ∃ t_star ∈ Set.Ioo Real.pi (2 * Real.pi),
      giesl2DU μ η t_star = 0 ∧ ∀ t ∈ Set.Ioo 0 t_star, 0 < giesl2DU μ η t := by
  have hpi_pos := giesl2DU_pos_on_Ioc_pi μ hη Real.pi ⟨Real.pi_pos, le_rfl⟩
  have h2pi_neg : giesl2DU μ η (2 * Real.pi) < 0 := by
    have h1 := mul_le_of_le_one_right hη
      (Real.exp_lt_one_iff.mpr (by nlinarith [Real.two_pi_pos] : -μ * (2 * Real.pi) < 0)).le
    rw [show giesl2DU μ η (2 * Real.pi) = η * Real.exp (-μ * (2 * Real.pi)) -
      (1 - Real.exp (-μ * (2 * Real.pi))) / (μ ^ 2 + 1) by simp [giesl2DU]; ring]; linarith
  obtain ⟨t_star, ht_mem, ht_zero⟩ := intermediate_value_Icc' (by linarith [Real.pi_pos])
    (fun t _ ↦ (giesl2DU_hasDerivAt μ η t).continuousAt.continuousWithinAt)
    ⟨h2pi_neg.le, hpi_pos.le⟩
  have ht_Ioo : t_star ∈ Set.Ioo Real.pi (2 * Real.pi) :=
    ⟨lt_of_le_of_ne ht_mem.1 (fun h ↦ by rw [h, ht_zero] at hpi_pos; linarith),
     lt_of_le_of_ne ht_mem.2 (fun h ↦ by rw [← h, ht_zero] at h2pi_neg; linarith)⟩
  have hg_anti : StrictAntiOn (fun s ↦ Real.exp (μ * s) * giesl2DU μ η s)
      (Set.Icc Real.pi (2 * Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc Real.pi (2 * Real.pi))
      (fun t _ ↦ (giesl2DU_exp_hasDerivAt μ η t).continuousAt.continuousWithinAt) fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(giesl2DU_exp_hasDerivAt μ η t).deriv]
        rw [show t = t - Real.pi + Real.pi by ring, Real.sin_add_pi]
        exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_lt_zero.mpr <|
          Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨t_star, ht_Ioo, ht_zero, fun t ht ↦ (le_or_gt t Real.pi).elim
    (fun hle ↦ giesl2DU_pos_on_Ioc_pi μ hη t ⟨ht.1, hle⟩) fun hgt ↦ ?_⟩
  have hgt_star := hg_anti ⟨hgt.le, ht.2.le.trans ht_mem.2⟩ ht_mem ht.2
  exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp (by simpa [ht_zero] using hgt_star)

private lemma giesl2DU_lt_inv_mu {μ η : ℝ} (hμ : 0 < μ) (hη_lt : η < 1 / μ) :
    ∀ t ≥ 0, giesl2DU μ η t < 1 / μ := by
  let q : ℝ → ℝ := fun t ↦ Real.exp (μ * t) * (giesl2DU μ η t - 1 / μ)
  have hq_der : ∀ t : ℝ, HasDerivAt q (Real.exp (μ * t) * (Real.sin t - 1)) t := fun t ↦ by
    have he := ((hasDerivAt_id t).const_mul μ).exp; simp only [id_eq] at he
    refine (he.mul ((giesl2DU_hasDerivAt μ η t).sub_const (1 / μ))).congr_deriv ?_
    field_simp [hμ.ne']; ring
  have hq_anti : Antitone q := antitone_of_deriv_nonpos
    (fun t ↦ (hq_der t).differentiableAt) fun t ↦ by
      rw [(hq_der t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (Real.sin_le_one t))
  have hq0 : q 0 < 0 := by
    dsimp only [q]; rw [giesl2DU_zero, mul_zero, Real.exp_zero, one_mul]; linarith
  refine fun t ht ↦ by_contra fun hle ↦ ?_; push Not at hle
  linarith [hq_anti ht, mul_nonneg (Real.exp_nonneg (μ * t)) (sub_nonneg.mpr hle)]

private lemma giesl2DTrunc_sol {μ α η : ℝ} (hμ : 0 < μ) (hη : 0 ≤ η)
    (hη_lt : η < (1 - Real.exp (-μ * (2 * Real.pi))) / (μ ^ 2 + 1)) (hη_mu : η < 1 / μ) :
    ∃ t_star ∈ Set.Ioo Real.pi (2 * Real.pi),
      giesl2DU μ η t_star = 0 ∧ (∀ t ∈ Set.Ioo 0 t_star, 0 < giesl2DU μ η t) ∧
      let γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
        fun t ↦ if t ≤ t_star then giesl2DU μ η t • EuclideanSpace.single 0 1 else 0
      ODE.IsNonautDiffInclusionSolOn (filippovDirectionalMap giesl2DH (giesl2DField μ α))
        0 (2 * Real.pi) γ ∧ ContinuousOn γ (Set.Icc 0 (2 * Real.pi)) ∧
      IsFilippovSolution giesl2DH (giesl2DField μ α) γ ∧
      ∀ t ≥ 0, 0 ≤ γ t 0 ∧ γ t 0 < 1 / μ ∧ γ t 1 = 0 := by
  obtain ⟨t_star, ht_Ioo, ht_zero, hpos⟩ := giesl2DU_exists_root_and_pos hμ hη hη_lt
  have ht_pos : 0 < t_star := Real.pi_pos.trans ht_Ioo.1
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ if t ≤ t_star then giesl2DU μ η t • e0 else 0
  have hu_cont : Continuous (giesl2DU μ η) :=
    continuous_iff_continuousAt.mpr fun t ↦ (giesl2DU_hasDerivAt μ η t).continuousAt
  have he : e0 0 = 1 ∧ e0 1 = 0 := by simp [e0, EuclideanSpace.single]
  have h1 : ODE.IsNonautDiffInclusionSolOn (filippovDirectionalMap giesl2DH (giesl2DField μ α))
      0 t_star (fun t ↦ giesl2DU μ η t • e0) :=
    isNonautDiffInclusionSolOn_of_hasDerivAt_Ioo ht_pos.le
      (hu_cont.smul continuous_const).continuousOn
      (((continuous_const.mul hu_cont).add Real.continuous_sin).smul continuous_const).continuousOn
      (fun t _ ↦ (giesl2DU_hasDerivAt μ η t).smul_const _) fun t ht ↦ by
        have hgt : 0 < giesl2DH (giesl2DU μ η t • e0) := by simp [he.1, hpos t ht]
        rw [(filippovDirectionalMap_eq_cases (giesl2D_isFilippovSetup μ α) t _).1 hgt,
          mem_singleton_iff, giesl2DField_apply, ite_eq_left hgt]
        ext i; fin_cases i <;> simp [e0, EuclideanSpace.single]
  have hcont_Ici : ContinuousOn γ (Set.Ici 0) := (Set.Icc_union_Ici_eq_Ici ht_pos.le) ▸
    ((hu_cont.smul continuous_const).continuousOn.congr fun t ht ↦
      by dsimp only [γ, Pi.smul_apply]; exact ite_eq_left ht.2).union_of_isClosed
      ((continuousOn_const (c := 0)).congr fun t ht ↦ (eq_or_lt_of_le ht).elim
        (fun h ↦ by simp [γ, ← h, ht_zero]) (fun hgt ↦ by simp [γ, hgt.not_ge]))
      isClosed_Icc isClosed_Ici
  have hsol_from : IsFilippovSolution giesl2DH (giesl2DField μ α) γ := by
    rw [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff]
    refine ⟨hcont_Ici, fun T hT ↦ ?_⟩
    rcases le_or_gt T t_star with hle | hgt
    · obtain ⟨v, hv, hrep, hae⟩ := h1.mono le_rfl hT.le hle
      refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
      · dsimp only [γ]; rw [ite_eq_left (ht.2.trans hle), ite_eq_left ht_pos.le]; exact hrep t ht
      · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht hm
        dsimp only [γ] at ⊢; rwa [ite_eq_left (hm.2.trans hle)]
    · exact h1.concat ht_pos.le hgt.le ((isNonautDiffInclusionSolFrom_zero μ α t_star).2 T hgt)
        (by simp [ht_zero])
  have hbounds : ∀ t ≥ 0, 0 ≤ γ t 0 ∧ γ t 0 < 1 / μ ∧ γ t 1 = 0 := fun t ht ↦ by
    dsimp only [γ]; split_ifs with hle
    · simp only [PiLp.smul_apply, smul_eq_mul, he.1, he.2, mul_one, mul_zero]
      exact ⟨(eq_or_lt_of_le ht).elim (fun h ↦ by simp [← h, giesl2DU_zero, hη]) fun h0 ↦
        (eq_or_lt_of_le hle).elim (fun h ↦ by simp [h, ht_zero]) fun hlt ↦ (hpos t ⟨h0, hlt⟩).le,
        giesl2DU_lt_inv_mu hμ hη_mu t ht, trivial⟩
    · exact ⟨le_rfl, one_div_pos.mpr hμ, rfl⟩
  exact ⟨t_star, ht_Ioo, ht_zero, hpos, (isFilippovSolution_iff.mp hsol_from).2 _ Real.two_pi_pos,
    hcont_Ici.mono fun _ ht ↦ ht.1, hsol_from, hbounds⟩

private lemma giesl2DRectangle_mem_and_neg {μ R₁ R₂ : ℝ} (hR₁ : 1 / μ < R₁) (hR₂ : 0 ≤ R₂)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hb : ∀ t ≥ 0, 0 ≤ γ t 0 ∧ γ t 0 < 1 / μ ∧ γ t 1 = 0) :
    (∀ t ≥ 0, γ t ∈ giesl2DRectangle R₁ R₂) ∧ (∀ t ≥ 0, (-γ) t ∈ giesl2DRectangle R₁ R₂) := by
  have hp : ∀ t ≥ 0, γ t ∈ giesl2DRectangle R₁ R₂ := fun t ht ↦ by
    obtain ⟨h0, hlt, h1⟩ := hb t ht
    exact mem_giesl2DRectangle_iff.mpr ⟨by rw [abs_of_nonneg h0]; exact hlt.le.trans hR₁.le,
      by simp [h1, hR₂]⟩
  exact ⟨hp, fun t ht ↦ by have h := mem_giesl2DRectangle_iff.mp (hp t ht); simp [h.1, h.2]⟩

/-- For any `μ > 0`, `α : ℝ` (in particular any `α > 0`), `R₁ > 1/μ`, and `R₂ > 0`, the planar
Giesl system admits at least three pairwise distinct $2\pi$-periodic Filippov solutions remaining
in `giesl2DRectangle R₁ R₂` and having pairwise distinct ranges. -/
theorem refute_giesl2D_unique_periodic_orbit {μ α R₁ R₂ : ℝ}
    (hμ : 0 < μ) (hR₁ : 1 / μ < R₁) (hR₂ : 0 < R₂) :
    ∃ γ₁ γ₂ γ₃ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPeriodicFilippovSol giesl2DH (giesl2DField μ α) (giesl2DRectangle R₁ R₂)
        (2 * Real.pi) γ₁ ∧
      IsPeriodicFilippovSol giesl2DH (giesl2DField μ α) (giesl2DRectangle R₁ R₂)
        (2 * Real.pi) γ₂ ∧
      IsPeriodicFilippovSol giesl2DH (giesl2DField μ α) (giesl2DRectangle R₁ R₂)
        (2 * Real.pi) γ₃ ∧
      γ₁ ≠ γ₂ ∧ γ₁ ≠ γ₃ ∧ γ₂ ≠ γ₃ ∧
      Set.range γ₁ ≠ Set.range γ₂ ∧ Set.range γ₁ ≠ Set.range γ₃ ∧
        Set.range γ₂ ≠ Set.range γ₃ := by
  have hη_lt : (0 : ℝ) < (1 - Real.exp (-μ * (2 * Real.pi))) / (μ ^ 2 + 1) := by
    have := Real.exp_lt_one_iff.mpr (by nlinarith [Real.two_pi_pos] : -μ * (2 * Real.pi) < 0)
    positivity
  obtain ⟨t_star, ht_Ioo, _, _, hbase_sol, hbase_cont, _, hbase_bounds⟩ :=
    giesl2DTrunc_sol (α := α) hμ le_rfl hη_lt (one_div_pos.mpr hμ)
  let T := 2 * Real.pi
  let basePos : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if t ≤ t_star then giesl2DU μ 0 t • EuclideanSpace.single 0 1 else 0
  let γZero : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let γPos : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ basePos (Int.fract (t / T) * T)
  let γNeg : ℝ → EuclideanSpace ℝ (Fin 2) := -γPos
  have hbase_on : ∀ t ∈ Set.Icc 0 T, γPos t = basePos t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · dsimp only [γPos, basePos, T]
      rw [div_self Real.two_pi_pos.ne', Int.fract_one, zero_mul,
        ite_eq_left (Real.pi_pos.trans ht_Ioo.1).le, giesl2DU_zero, zero_smul,
        ite_eq_right (not_le.mpr ht_Ioo.2)]
    · dsimp only [γPos]; rw [Int.fract_eq_self.mpr ⟨div_nonneg ht.1 Real.two_pi_pos.le,
        (div_lt_one Real.two_pi_pos).mpr hlt⟩, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  have hγPos_per : Function.Periodic γPos T := fun t ↦ by
    dsimp only [γPos]; rw [add_div, div_self Real.two_pi_pos.ne', Int.fract_add_one]
  have hγPos_sol_T : ODE.IsNonautDiffInclusionSolOn
      (filippovDirectionalMap giesl2DH (giesl2DField μ α)) 0 T γPos := by
    obtain ⟨v, hv, hrep, hae⟩ := hbase_sol
    refine ⟨v, hv, fun t ht ↦ ?_, ?_⟩
    · rw [hbase_on t ht, hbase_on 0 ⟨le_rfl, Real.two_pi_pos.le⟩]; exact hrep t ht
    · filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with t ht hm; rwa [hbase_on t hm]
  have hγPos_sol := isFilippovSolution_iff.mpr (isNonautDiffInclusionSolFrom_of_periodic
    Real.two_pi_pos (fun t x ↦ by
      simp only [filippovDirectionalMap_def]; congr 1; ext v; simp)
    hγPos_per (hbase_cont.congr fun t ht ↦ hbase_on t ht) hγPos_sol_T)
  have hγPos_bounds : ∀ t : ℝ, 0 ≤ γPos t 0 ∧ γPos t 0 < 1 / μ ∧ γPos t 1 = 0 := fun t ↦
    hbase_bounds _ (mul_nonneg (Int.fract_nonneg _) Real.two_pi_pos.le)
  obtain ⟨hγPos_in_K, hγNeg_in_K⟩ :=
    giesl2DRectangle_mem_and_neg hR₁ hR₂.le fun t _ ↦ hγPos_bounds t
  have hγPos_pi0 : 0 < γPos Real.pi 0 := by
    rw [hbase_on Real.pi ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩]
    simpa [basePos, ite_eq_left ht_Ioo.1.le, EuclideanSpace.single] using
      giesl2DU_pos_on_Ioc_pi μ le_rfl Real.pi ⟨Real.pi_pos, le_rfl⟩
  have hnot_zero : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ Real.pi 0 ≠ 0 → Set.range γZero ≠ Set.range γ := fun γ hne h ↦ by
    obtain ⟨t, ht⟩ := h.symm ▸ Set.mem_range_self Real.pi
    have h0 := congrArg (· 0) ht; simp only [γZero, PiLp.zero_apply] at h0; exact hne h0.symm
  have hR_01 := hnot_zero γPos hγPos_pi0.ne'
  have hR_02 := hnot_zero γNeg (by simp only [γNeg, Pi.neg_apply, PiLp.neg_apply]; linarith)
  have hR_12 : Set.range γPos ≠ Set.range γNeg := fun h ↦ by
    obtain ⟨t, ht⟩ := h ▸ Set.mem_range_self Real.pi
    linarith [(hγPos_bounds t).1, show γPos Real.pi 0 = -γPos t 0 from (congrArg (· 0) ht).symm]
  refine ⟨γZero, γPos, γNeg,
    isPeriodicFilippovSol_iff.mpr ⟨fun _ ↦ rfl, isFilippovSolution_iff.mpr
      (isNonautDiffInclusionSolFrom_zero μ α 0), fun _ _ ↦ by
      simp [(lt_trans (one_div_pos.mpr hμ) hR₁).le, hR₂.le, γZero]⟩,
    isPeriodicFilippovSol_iff.mpr ⟨hγPos_per, hγPos_sol, hγPos_in_K⟩,
    isPeriodicFilippovSol_iff.mpr ⟨fun t ↦ by dsimp only [γNeg, T]; rw [Pi.neg_apply,
      Pi.neg_apply, hγPos_per t], isFilippovSolution_neg hγPos_sol, hγNeg_in_K⟩,
    fun h ↦ hR_01 (congrArg Set.range h), fun h ↦ hR_02 (congrArg Set.range h),
    fun h ↦ hR_12 (congrArg Set.range h), hR_01, hR_02, hR_12⟩

/-- Direct refutation of uniqueness of $2\pi$-periodic Filippov solutions in
`giesl2DRectangle R₁ R₂` (both as functions and as orbit sets `Set.range γ`) for all
`μ > 0`, `α : ℝ` (in particular any `α > 0`), `R₁ > 1/μ`, and `R₂ > 0`. -/
theorem not_unique_giesl2D_periodic_orbit {μ α R₁ R₂ : ℝ}
    (hμ : 0 < μ) (hR₁ : 1 / μ < R₁) (hR₂ : 0 < R₂) :
    (¬ ∃! γ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPeriodicFilippovSol giesl2DH (giesl2DField μ α) (giesl2DRectangle R₁ R₂)
        (2 * Real.pi) γ) ∧
    (¬ ∃ Ω : Set (EuclideanSpace ℝ (Fin 2)),
      ∀ γ, IsPeriodicFilippovSol giesl2DH (giesl2DField μ α) (giesl2DRectangle R₁ R₂)
        (2 * Real.pi) γ → Set.range γ = Ω) := by
  obtain ⟨γ₁, γ₂, _, h₁, h₂, _, h12, _, _, hR12, _, _⟩ :=
    refute_giesl2D_unique_periodic_orbit hμ hR₁ hR₂
  exact ⟨fun ⟨_, _, huniq⟩ ↦ h12 ((huniq γ₁ h₁).trans (huniq γ₂ h₂).symm),
    fun ⟨Ω, hΩ⟩ ↦ hR12 ((hΩ γ₁ h₁).trans (hΩ γ₂ h₂).symm)⟩

/-- For any `μ > 0`, `α : ℝ`, `R₁ > 1/μ`, `R₂ > 0`, and any `C > 0` and `ν' : ℝ`, there exist
Filippov solutions `γx, γy` remaining in `giesl2DRectangle R₁ R₂` whose separation at `t = π`
exceeds `C * exp (-ν' * π) * ‖γx 0 - γy 0‖`. -/
theorem exists_noncontracting_giesl2D_pair {μ α R₁ R₂ : ℝ}
    (hμ : 0 < μ) (hR₁ : 1 / μ < R₁) (hR₂ : 0 < R₂) {C ν' : ℝ} (hC : 0 < C) :
    ∃ γx γy : ℝ → EuclideanSpace ℝ (Fin 2),
      IsFilippovSolution giesl2DH (giesl2DField μ α) γx ∧
      IsFilippovSolution giesl2DH (giesl2DField μ α) γy ∧
      (∀ t ≥ 0, γx t ∈ giesl2DRectangle R₁ R₂) ∧
      (∀ t ≥ 0, γy t ∈ giesl2DRectangle R₁ R₂) ∧
      C * Real.exp (-ν' * Real.pi) * ‖γx 0 - γy 0‖ < ‖γx Real.pi - γy Real.pi‖ := by
  have hexp_2pi : Real.exp (-μ * (2 * Real.pi)) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.two_pi_pos])
  let L := (1 + Real.exp (-μ * Real.pi)) / (μ ^ 2 + 1)
  let U2 := (1 - Real.exp (-μ * (2 * Real.pi))) / (μ ^ 2 + 1)
  let D := C * Real.exp (-ν' * Real.pi)
  have ⟨hL, hU2, hD⟩ : 0 < L ∧ 0 < U2 ∧ 0 < D := ⟨by positivity, by positivity, by positivity⟩
  let η : ℝ := (1 / 2) * min (1 / μ) (min U2 (L / D))
  have hη_pos : 0 < η := by positivity
  have hhalf : ∀ a b : ℝ, 0 < b → a ≤ b → (1 / 2) * a < b := fun a b hb h ↦ by linarith
  have hη_mu : η < 1 / μ := hhalf _ _ (one_div_pos.mpr hμ) (min_le_left _ _)
  have hη_U2 : η < U2 := hhalf _ _ hU2 ((min_le_right _ _).trans (min_le_left _ _))
  have hη_LD : η < L / D := hhalf _ _ (div_pos hL hD) ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t_star, ht_Ioo, _, _, _, _, hγx_sol, hγx_bounds⟩ :=
    giesl2DTrunc_sol (α := α) hμ hη_pos.le hη_U2 hη_mu
  let γx : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ if t ≤ t_star then giesl2DU μ η t • EuclideanSpace.single 0 1 else 0
  let γy : ℝ → EuclideanSpace ℝ (Fin 2) := -γx
  obtain ⟨hγx_in_K, hγy_in_K⟩ := giesl2DRectangle_mem_and_neg hR₁ hR₂.le hγx_bounds
  have hnorm_diff : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v - -v‖ = 2 * ‖v‖ := fun v ↦ by
    rw [sub_neg_eq_add, ← two_smul ℝ v, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h0_eq : ‖γx 0 - γy 0‖ = 2 * η := by
    rw [show γy 0 = -γx 0 from rfl, hnorm_diff, show γx 0 = η • EuclideanSpace.single 0 (1 : ℝ) by
        dsimp only [γx]; rw [ite_eq_left (Real.pi_pos.trans ht_Ioo.1).le, giesl2DU_zero],
      norm_smul, norm_single0, Real.norm_of_nonneg hη_pos.le, mul_one]
  have hpi_val : L ≤ giesl2DU μ η Real.pi := by
    rw [giesl2DU_pi]; linarith [mul_nonneg hη_pos.le (Real.exp_nonneg (-μ * Real.pi))]
  have hpi_ge : 2 * L ≤ ‖γx Real.pi - γy Real.pi‖ := by
    rw [show γy Real.pi = -γx Real.pi from rfl, hnorm_diff,
      show γx Real.pi = giesl2DU μ η Real.pi • EuclideanSpace.single 0 (1 : ℝ) by
        dsimp only [γx]; rw [ite_eq_left ht_Ioo.1.le],
      norm_smul, norm_single0, mul_one, Real.norm_of_nonneg (hL.le.trans hpi_val)]; linarith
  have hDL : D * (2 * η) < 2 * L := by have h := (lt_div_iff₀' hD).mp hη_LD; linarith
  exact ⟨γx, γy, hγx_sol, isFilippovSolution_neg hγx_sol, hγx_in_K, hγy_in_K,
    by rw [h0_eq]; exact hDL.trans_le hpi_ge⟩

/-- Global exponential contraction in `giesl2DRectangle R₁ R₂` fails for all `μ > 0`, `α : ℝ`
(in particular any `α > 0`), `R₁ > 1/μ`, and `R₂ > 0`. -/
theorem refute_giesl2D_exponential_contraction {μ α R₁ R₂ : ℝ}
    (hμ : 0 < μ) (hR₁ : 1 / μ < R₁) (hR₂ : 0 < R₂) :
    ¬ ∃ C > 0, ∃ ν' > 0,
      ∀ γx γy : ℝ → EuclideanSpace ℝ (Fin 2),
        IsFilippovSolution giesl2DH (giesl2DField μ α) γx →
        IsFilippovSolution giesl2DH (giesl2DField μ α) γy →
        γx 0 ∈ giesl2DRectangle R₁ R₂ →
        γy 0 ∈ giesl2DRectangle R₁ R₂ →
        ∀ t ≥ 0, ‖γx t - γy t‖ ≤ C * Real.exp (-ν' * t) * ‖γx 0 - γy 0‖ := by
  rintro ⟨C, hC, ν', -, hcon⟩
  obtain ⟨γx, γy, hx_sol, hy_sol, hxK, hyK, hbad⟩ :=
    exists_noncontracting_giesl2D_pair hμ hR₁ hR₂ hC
  linarith [hcon γx γy hx_sol hy_sol (hxK 0 le_rfl) (hyK 0 le_rfl) Real.pi Real.pi_pos.le]

end RefutedClaims

end Papers.arxiv_2507_06408
