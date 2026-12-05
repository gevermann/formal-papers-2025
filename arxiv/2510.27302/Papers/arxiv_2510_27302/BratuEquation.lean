module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirill A. Chertoganov, Valery I. Shipalov,
   "High-precision newton-kantorovich method for nonlinear integral equations",
   arXiv:2510.27302, https://arxiv.org/abs/2510.27302v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bratu Initial-Value Problem and Volterra Integral Equivalence

Formalizes the Bratu second-order nonlinear ordinary differential equation
$u''(x) + \lambda e^{u(x)} = 0$ on $[0, T]$, its equivalence with a second-kind Volterra
integral equation, kernel shifting for arbitrary initial slope, and the closed-form non-constant
exact witness $u(x) = -2\log(\cosh x)$ for $\lambda = 2$ from Section 5 of
Chertoganov–Shipalov (`arXiv:2510.27302`).

## Main declarations

* **Bratu ODE and Volterra solution predicates**:
  `Papers.arxiv_2510_27302.IsBratuODESolutionOn`,
  `Papers.arxiv_2510_27302.isBratuODESolutionOn_def`,
  `Papers.arxiv_2510_27302.isBratuODESolutionOn_iff`,
  `Papers.arxiv_2510_27302.isBratuODESolutionOn_iff_contDiffOn`,
  `Papers.arxiv_2510_27302.IsBratuVolterraSolutionOn`,
  `Papers.arxiv_2510_27302.isBratuVolterraSolutionOn_def`,
  `Papers.arxiv_2510_27302.isBratuVolterraSolutionOn_iff`.
* **ODE–Volterra equivalence and Volterra kernels**:
  `Papers.arxiv_2510_27302.isBratuODESolutionOn_iff_isBratuVolterraSolutionOn`,
  `Papers.arxiv_2510_27302.bratuKernel`,
  `Papers.arxiv_2510_27302.bratuKernel_def`,
  `Papers.arxiv_2510_27302.shiftedBratuKernel`,
  `Papers.arxiv_2510_27302.shiftedBratuKernel_def`,
  `Papers.arxiv_2510_27302.shiftedBratuKernel_zero`,
  `Papers.arxiv_2510_27302.isBratuVolterraSolutionOn_zero_slope_iff`,
  `Papers.arxiv_2510_27302.isBratuVolterraSolutionOn_shifted_iff`.
* **Exact closed-form solution witness ($\lambda = 2$)**:
  `Papers.arxiv_2510_27302.bratuExactWitness`,
  `Papers.arxiv_2510_27302.bratuExactWitness_def`,
  `Papers.arxiv_2510_27302.bratuExactWitness_zero`,
  `Papers.arxiv_2510_27302.bratuExactWitness_nonconstant`,
  `Papers.arxiv_2510_27302.bratuExactWitness_hasDerivAt`,
  `Papers.arxiv_2510_27302.bratuExactWitness_ode`,
  `Papers.arxiv_2510_27302.bratuExactWitness_volterra`.

## Source correspondence

* Section 5 (`template.tex`, lines 324–352, Application: The Bratu Equation):
  `IsBratuODESolutionOn`, `IsBratuVolterraSolutionOn`,
  `isBratuODESolutionOn_iff_isBratuVolterraSolutionOn`, `bratuKernel`, `shiftedBratuKernel`,
  `isBratuVolterraSolutionOn_zero_slope_iff`, `isBratuVolterraSolutionOn_shifted_iff`,
  `bratuExactWitness`, `bratuExactWitness_ode`, `bratuExactWitness_volterra`.
-/

public section

namespace Papers.arxiv_2510_27302

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Bratu Equation and Volterra Integral Equivalence -/

section BratuEquation

private lemma eq_const_of_hasDerivWithinAt_zero_Icc {F : ℝ → ℝ} {T : ℝ}
    (hF : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt F 0 (Set.Icc 0 T) x)
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    F x = F 0 := by
  have hF_cont : ContinuousOn F (Set.Icc 0 T) := fun y hy ↦ (hF y hy).continuousWithinAt
  have hcont : ContinuousOn F (Set.Icc 0 x) := hF_cont.mono (Set.Icc_subset_Icc_right hx.2)
  have hderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt F 0 y := by
    intro y hy
    have hy0T : y ∈ Set.Ioo 0 T := ⟨hy.1, hy.2.trans_le hx.2⟩
    exact (hF y (Set.Ioo_subset_Icc_self hy0T)).hasDerivAt (Icc_mem_nhds hy0T.1 hy0T.2)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont hderiv
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  linarith

/-- Classical solution predicate for the Bratu second-order initial-value ODE on `[0, T]`:
`u''(x) + lam * exp(u(x)) = 0` for `x ∈ [0, T]`, with `u(0) = u₀` and `u'(0) = v₀`. -/
@[expose] def IsBratuODESolutionOn (T lam u₀ v₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  u 0 = u₀ ∧
    HasDerivWithinAt u v₀ (Set.Icc 0 T) 0 ∧
    ∃ u' : ℝ → ℝ, ∀ x ∈ Set.Icc 0 T,
      HasDerivWithinAt u (u' x) (Set.Icc 0 T) x ∧
      HasDerivWithinAt u' (-lam * Real.exp (u x)) (Set.Icc 0 T) x

/-- Definitional expansion of `IsBratuODESolutionOn`. -/
theorem isBratuODESolutionOn_def (T lam u₀ v₀ : ℝ) (u : ℝ → ℝ) :
    IsBratuODESolutionOn T lam u₀ v₀ u =
      (u 0 = u₀ ∧
        HasDerivWithinAt u v₀ (Set.Icc 0 T) 0 ∧
        ∃ u' : ℝ → ℝ, ∀ x ∈ Set.Icc 0 T,
          HasDerivWithinAt u (u' x) (Set.Icc 0 T) x ∧
          HasDerivWithinAt u' (-lam * Real.exp (u x)) (Set.Icc 0 T) x) := rfl

/-- Characterization of `IsBratuODESolutionOn`. -/
@[simp, grind =]
theorem isBratuODESolutionOn_iff {T lam u₀ v₀ : ℝ} {u : ℝ → ℝ} :
    IsBratuODESolutionOn T lam u₀ v₀ u ↔
      u 0 = u₀ ∧
        HasDerivWithinAt u v₀ (Set.Icc 0 T) 0 ∧
        ∃ u' : ℝ → ℝ, ∀ x ∈ Set.Icc 0 T,
          HasDerivWithinAt u (u' x) (Set.Icc 0 T) x ∧
          HasDerivWithinAt u' (-lam * Real.exp (u x)) (Set.Icc 0 T) x := Iff.rfl

/-- Equivalence between `IsBratuODESolutionOn` and the `ContDiffOn ℝ 2` formulation using
`derivWithin` and `iteratedDerivWithin 2` on `[0, T]` when `0 < T`. -/
theorem isBratuODESolutionOn_iff_contDiffOn {T lam u₀ v₀ : ℝ} (hT : 0 < T) {u : ℝ → ℝ} :
    IsBratuODESolutionOn T lam u₀ v₀ u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 T) ∧
        u 0 = u₀ ∧
        derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
        ∀ x ∈ Set.Icc 0 T,
          iteratedDerivWithin 2 u (Set.Icc 0 T) x + lam * Real.exp (u x) = 0 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  constructor
  · rintro ⟨hu0, hv0, u', hu'⟩
    have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun x hx ↦ (hu' x hx).1.continuousWithinAt
    have hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T) :=
      fun x hx ↦ (hu' x hx).1.differentiableWithinAt
    have hd_eq : Set.EqOn (derivWithin u (Set.Icc 0 T)) u' (Set.Icc 0 T) := by
      intro x hx
      exact (hu' x hx).1.derivWithin (hu x hx)
    have hd0 : derivWithin u (Set.Icc 0 T) 0 = v₀ := hv0.derivWithin (hu 0 h0_mem)
    have hd_deriv : ∀ x ∈ Set.Icc 0 T,
        HasDerivWithinAt (derivWithin u (Set.Icc 0 T)) (-lam * Real.exp (u x))
          (Set.Icc 0 T) x := by
      intro x hx
      exact (hu' x hx).2.congr_of_eventuallyEq (hd_eq.eventuallyEq_of_mem self_mem_nhdsWithin)
        (hd_eq hx)
    have hd_diff : DifferentiableOn ℝ (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) :=
      fun x hx ↦ (hd_deriv x hx).differentiableWithinAt
    have hd2_cont : ContinuousOn (derivWithin (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
        (Set.Icc 0 T) := by
      have hcongr : Set.EqOn (derivWithin (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T))
          (fun x ↦ -lam * Real.exp (u x)) (Set.Icc 0 T) :=
        fun x hx ↦ (hd_deriv x hx).derivWithin (hu x hx)
      exact (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hu_cont)).congr hcongr
    have hc1_d : ContDiffOn ℝ 1 (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) :=
      (contDiffOn_one_iff_derivWithin hu).2 ⟨hd_diff, hd2_cont⟩
    have hc2 : ContDiffOn ℝ 2 u (Set.Icc 0 T) := by
      have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
      rw [h2, contDiffOn_succ_iff_derivWithin hu]
      exact ⟨hu_diff, fun h ↦ by simp at h, hc1_d⟩
    refine ⟨hc2, hu0, hd0, fun x hx ↦ ?_⟩
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, (hd_deriv x hx).derivWithin (hu x hx)]
    ring
  · rintro ⟨hc2, hu0, hd0, hode⟩
    have hc1 : ContDiffOn ℝ 1 u (Set.Icc 0 T) := hc2.of_le (by norm_num)
    have hu_diff : DifferentiableOn ℝ u (Set.Icc 0 T) :=
      ((contDiffOn_one_iff_derivWithin hu).1 hc1).1
    have hc1_d : ContDiffOn ℝ 1 (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) := by
      have h2 : (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 := by norm_num
      rw [h2, contDiffOn_succ_iff_derivWithin hu] at hc2
      exact hc2.2.2
    have hd_diff : DifferentiableOn ℝ (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) :=
      ((contDiffOn_one_iff_derivWithin hu).1 hc1_d).1
    refine ⟨hu0, ?_, derivWithin u (Set.Icc 0 T), fun x hx ↦ ⟨(hu_diff x hx).hasDerivWithinAt, ?_⟩⟩
    · rw [← hd0]
      exact (hu_diff 0 h0_mem).hasDerivWithinAt
    · have h2eq : derivWithin (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) x =
          -lam * Real.exp (u x) := by
        have h := hode x hx
        rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at h
        linarith
      rw [← h2eq]
      exact (hd_diff x hx).hasDerivWithinAt

/-- Volterra second-kind integral formulation of the Bratu problem on `[0, T]`:
`u` is continuous on `[0, T]` and `u(x) = u₀ + v₀ * x - lam * ∫_0^x (x - s) * exp(u(s)) ds`
for all `x ∈ [0, T]`. -/
@[expose] def IsBratuVolterraSolutionOn (T lam u₀ v₀ : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
    ∀ x ∈ Set.Icc 0 T,
      u x = u₀ + v₀ * x - lam * ∫ s in (0 : ℝ)..x, (x - s) * Real.exp (u s)

/-- Definitional expansion of `IsBratuVolterraSolutionOn`. -/
theorem isBratuVolterraSolutionOn_def (T lam u₀ v₀ : ℝ) (u : ℝ → ℝ) :
    IsBratuVolterraSolutionOn T lam u₀ v₀ u =
      (ContinuousOn u (Set.Icc 0 T) ∧
        ∀ x ∈ Set.Icc 0 T,
          u x = u₀ + v₀ * x - lam * ∫ s in (0 : ℝ)..x, (x - s) * Real.exp (u s)) := rfl

/-- Characterization of `IsBratuVolterraSolutionOn`. -/
@[simp, grind =]
theorem isBratuVolterraSolutionOn_iff {T lam u₀ v₀ : ℝ} {u : ℝ → ℝ} :
    IsBratuVolterraSolutionOn T lam u₀ v₀ u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ∀ x ∈ Set.Icc 0 T,
          u x = u₀ + v₀ * x - lam * ∫ s in (0 : ℝ)..x, (x - s) * Real.exp (u s) := Iff.rfl

private lemma bratu_integral_split {T : ℝ} {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 T))
    {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    ∫ s in (0 : ℝ)..x, (x - s) * Real.exp (u s) =
      x * (∫ s in (0 : ℝ)..x, Real.exp (u s)) - ∫ s in (0 : ℝ)..x, s * Real.exp (u s) := by
  have hsub_int : Set.Icc 0 x ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hx.2
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (u s)) (Set.Icc 0 x) :=
    (Real.continuous_exp.comp_continuousOn (hu.mono hsub_int))
  have hmul_cont : ContinuousOn (fun s ↦ s * Real.exp (u s)) (Set.Icc 0 x) :=
    continuousOn_id.mul hexp_cont
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (u s)) volume 0 x :=
    hexp_cont.intervalIntegrable_of_Icc hx.1
  have hmul_int : IntervalIntegrable (fun s ↦ s * Real.exp (u s)) volume 0 x :=
    hmul_cont.intervalIntegrable_of_Icc hx.1
  have hcongr : ∀ s, (x - s) * Real.exp (u s) = x * Real.exp (u s) - s * Real.exp (u s) :=
    fun s ↦ by ring
  simp_rw [hcongr]
  rw [intervalIntegral.integral_sub (hexp_int.const_mul x) hmul_int,
    intervalIntegral.integral_const_mul]

private lemma bratu_primitive_hasDerivWithinAt {T : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    HasDerivWithinAt
      (fun t ↦ t * (∫ s in (0 : ℝ)..t, Real.exp (u s)) -
        ∫ s in (0 : ℝ)..t, s * Real.exp (u s))
      (∫ s in (0 : ℝ)..x, Real.exp (u s)) (Set.Icc 0 T) x := by
  have := Fact.mk hx
  have hsub_int : Set.Icc 0 x ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hx.2
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (u s)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hu
  have hmul_cont : ContinuousOn (fun s ↦ s * Real.exp (u s)) (Set.Icc 0 T) :=
    continuousOn_id.mul hexp_cont
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (u s)) volume 0 x :=
    (hexp_cont.mono hsub_int).intervalIntegrable_of_Icc hx.1
  have hmul_int : IntervalIntegrable (fun s ↦ s * Real.exp (u s)) volume 0 x :=
    (hmul_cont.mono hsub_int).intervalIntegrable_of_Icc hx.1
  have hI1 : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (u s))
      (Real.exp (u x)) (Set.Icc 0 T) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hexp_int
      (hexp_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hexp_cont x hx)
  have hI2 : HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, s * Real.exp (u s))
      (x * Real.exp (u x)) (Set.Icc 0 T) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hmul_int
      (hmul_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hmul_cont x hx)
  have hprod : HasDerivWithinAt (fun t ↦ t * ∫ s in (0 : ℝ)..t, Real.exp (u s))
      (1 * (∫ s in (0 : ℝ)..x, Real.exp (u s)) + x * Real.exp (u x)) (Set.Icc 0 T) x :=
    (hasDerivWithinAt_id x (Set.Icc 0 T)).mul hI1
  convert hprod.sub hI2 using 1
  ring

private lemma exp_integral_hasDerivWithinAt {T : ℝ} {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 T)) {x : ℝ} (hx : x ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (u s))
      (Real.exp (u x)) (Set.Icc 0 T) x := by
  have := Fact.mk hx
  have hsub_int : Set.Icc 0 x ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hx.2
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (u s)) (Set.Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn hu
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (u s)) volume 0 x :=
    (hexp_cont.mono hsub_int).intervalIntegrable_of_Icc hx.1
  exact intervalIntegral.integral_hasDerivWithinAt_right hexp_int
    (hexp_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hexp_cont x hx)

/-- **Equivalence of the Bratu ODE and its second-kind Volterra integral form**:
for `0 < T`, a function `u : ℝ → ℝ` solves the Bratu initial-value problem
`u'' + lam * exp(u) = 0`, `u(0) = u₀`, `u'(0) = v₀` on `[0, T]` if and only if `u` is
continuous on `[0, T]` and solves
`u(x) = u₀ + v₀ * x - lam * ∫_0^x (x - s) * exp(u(s)) ds` on `[0, T]`. -/
theorem isBratuODESolutionOn_iff_isBratuVolterraSolutionOn {T lam u₀ v₀ : ℝ} (hT : 0 < T)
    {u : ℝ → ℝ} :
    IsBratuODESolutionOn T lam u₀ v₀ u ↔ IsBratuVolterraSolutionOn T lam u₀ v₀ u := by
  let G : ℝ → ℝ := fun t ↦
    t * (∫ s in (0 : ℝ)..t, Real.exp (u s)) - ∫ s in (0 : ℝ)..t, s * Real.exp (u s)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  constructor
  · rintro ⟨hu0, hv0, u', hu'⟩
    have hu_cont : ContinuousOn u (Set.Icc 0 T) := fun x hx ↦ (hu' x hx).1.continuousWithinAt
    have hu'_0 : u' 0 = v₀ :=
      ((hu' 0 h0_mem).1.derivWithin ((uniqueDiffOn_Icc hT) 0 h0_mem)).symm.trans
        (hv0.derivWithin ((uniqueDiffOn_Icc hT) 0 h0_mem))
    let H : ℝ → ℝ := fun x ↦ u x - (u₀ + v₀ * x - lam * G x)
    let H' : ℝ → ℝ := fun x ↦ u' x - (v₀ - lam * ∫ s in (0 : ℝ)..x, Real.exp (u s))
    have hH'_deriv : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt H' 0 (Set.Icc 0 T) x := by
      intro x hx
      have hI := exp_integral_hasDerivWithinAt hu_cont hx
      have hlin : HasDerivWithinAt (fun t ↦ v₀ - lam * ∫ s in (0 : ℝ)..t, Real.exp (u s))
          (-lam * Real.exp (u x)) (Set.Icc 0 T) x := by
        have h1 := ((hI.const_mul lam).const_sub v₀)
        rwa [show -(lam * Real.exp (u x)) = -lam * Real.exp (u x) by ring] at h1
      have hsub := (hu' x hx).2.sub hlin
      change HasDerivWithinAt H' (-lam * Real.exp (u x) - -lam * Real.exp (u x)) (Set.Icc 0 T) x
        at hsub
      rwa [sub_self] at hsub
    have hH'_eq : ∀ x ∈ Set.Icc 0 T, H' x = 0 := by
      intro x hx
      have hconst := eq_const_of_hasDerivWithinAt_zero_Icc hH'_deriv hx
      have h0 : H' 0 = 0 := by
        simp [H', hu'_0]
      exact hconst.trans h0
    have hH_deriv : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt H 0 (Set.Icc 0 T) x := by
      intro x hx
      have hG := bratu_primitive_hasDerivWithinAt hu_cont hx
      have hrhs : HasDerivWithinAt (fun t ↦ u₀ + v₀ * t - lam * G t)
          (v₀ - lam * ∫ s in (0 : ℝ)..x, Real.exp (u s)) (Set.Icc 0 T) x := by
        have hlin : HasDerivWithinAt (fun t ↦ u₀ + v₀ * t) v₀ (Set.Icc 0 T) x := by
          have h1 := ((hasDerivWithinAt_id x (Set.Icc 0 T)).const_mul v₀).const_add u₀
          rwa [mul_one] at h1
        exact hlin.sub (hG.const_mul lam)
      have hsub : HasDerivWithinAt H (H' x) (Set.Icc 0 T) x := (hu' x hx).1.sub hrhs
      rwa [hH'_eq x hx] at hsub
    refine ⟨hu_cont, fun x hx ↦ ?_⟩
    have hHx := eq_const_of_hasDerivWithinAt_zero_Icc hH_deriv hx
    have hH0 : H 0 = 0 := by
      simp [H, G, hu0]
    have hx_eq : H x = 0 := hHx.trans hH0
    have hu_eq : u x = u₀ + v₀ * x - lam * G x := sub_eq_zero.mp hx_eq
    rwa [bratu_integral_split hu_cont hx]
  · rintro ⟨hu_cont, hvol⟩
    have hG_eq : Set.EqOn u (fun t ↦ u₀ + v₀ * t - lam * G t) (Set.Icc 0 T) := by
      intro x hx
      rw [hvol x hx, bratu_integral_split hu_cont hx]
    have hu0 : u 0 = u₀ := by
      have h := hG_eq h0_mem
      simp only [G, mul_zero, intervalIntegral.integral_same, sub_zero, add_zero] at h
      exact h
    let u' : ℝ → ℝ := fun t ↦ v₀ - lam * ∫ s in (0 : ℝ)..t, Real.exp (u s)
    have hu'_0 : u' 0 = v₀ := by simp [u']
    have hR_deriv : ∀ x ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun t ↦ u₀ + v₀ * t - lam * G t) (u' x) (Set.Icc 0 T) x := by
      intro x hx
      have hG := bratu_primitive_hasDerivWithinAt hu_cont hx
      have hlin : HasDerivWithinAt (fun t ↦ u₀ + v₀ * t) v₀ (Set.Icc 0 T) x := by
        have h1 := ((hasDerivWithinAt_id x (Set.Icc 0 T)).const_mul v₀).const_add u₀
        rwa [mul_one] at h1
      exact hlin.sub (hG.const_mul lam)
    have hu_deriv : ∀ x ∈ Set.Icc 0 T, HasDerivWithinAt u (u' x) (Set.Icc 0 T) x := by
      intro x hx
      exact (hR_deriv x hx).congr (fun y hy ↦ hG_eq hy) (hG_eq hx)
    have hu'_deriv : ∀ x ∈ Set.Icc 0 T,
        HasDerivWithinAt u' (-lam * Real.exp (u x)) (Set.Icc 0 T) x := by
      intro x hx
      have hI := exp_integral_hasDerivWithinAt hu_cont hx
      have h1 := ((hI.const_mul lam).const_sub v₀)
      rwa [show -(lam * Real.exp (u x)) = -lam * Real.exp (u x) by ring] at h1
    refine ⟨hu0, hu'_0 ▸ hu_deriv 0 h0_mem, u', fun x hx ↦ ⟨hu_deriv x hx, hu'_deriv x hx⟩⟩

/-- Canonical Volterra kernel of the Bratu equation with zero initial slope:
`bratuKernel lam x s w = -lam * (x - s) * Real.exp w`. -/
noncomputable def bratuKernel (lam x s w : ℝ) : ℝ :=
  -lam * (x - s) * Real.exp w

/-- Definitional expansion of `bratuKernel`. -/
theorem bratuKernel_def (lam x s w : ℝ) :
    bratuKernel lam x s w = -lam * (x - s) * Real.exp w := by rfl

/-- Shifted Volterra kernel absorbing a general initial slope `v₀` via `ũ(x) = u(x) - v₀ * x`:
`shiftedBratuKernel lam v₀ x s w = -lam * (x - s) * Real.exp (v₀ * s + w)`. -/
noncomputable def shiftedBratuKernel (lam v₀ x s w : ℝ) : ℝ :=
  -lam * (x - s) * Real.exp (v₀ * s + w)

/-- Definitional expansion of `shiftedBratuKernel`. -/
theorem shiftedBratuKernel_def (lam v₀ x s w : ℝ) :
    shiftedBratuKernel lam v₀ x s w = -lam * (x - s) * Real.exp (v₀ * s + w) := by rfl

@[simp]
theorem shiftedBratuKernel_zero (lam x s w : ℝ) :
    shiftedBratuKernel lam 0 x s w = bratuKernel lam x s w := by
  simp [shiftedBratuKernel_def, bratuKernel_def]

/-- When `u'(0) = 0`, the Bratu Volterra equation has the exact autonomous-initial-value form
`u(x) = u₀ + ∫_0^x bratuKernel lam x s (u(s)) ds`. -/
theorem isBratuVolterraSolutionOn_zero_slope_iff {T lam u₀ : ℝ} {u : ℝ → ℝ} :
    IsBratuVolterraSolutionOn T lam u₀ 0 u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ∀ x ∈ Set.Icc 0 T, u x = u₀ + ∫ s in (0 : ℝ)..x, bratuKernel lam x s (u s) := by
  rw [isBratuVolterraSolutionOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  have hker : (fun s ↦ bratuKernel lam x s (u s)) =
      fun s ↦ (-lam) * ((x - s) * Real.exp (u s)) := by
    ext s
    dsimp only [bratuKernel]
    ring
  rw [hker, intervalIntegral.integral_const_mul]
  simp only [zero_mul, add_zero, neg_mul]
  rw [sub_eq_add_neg]

/-- For arbitrary initial slope `v₀`, `u` satisfies `IsBratuVolterraSolutionOn T lam u₀ v₀ u` if
and only if the shifted function `ũ(x) = u(x) - v₀ * x` satisfies the autonomous-initial-value
Volterra equation `ũ(x) = u₀ + ∫_0^x shiftedBratuKernel lam v₀ x s (ũ(s)) ds`. -/
theorem isBratuVolterraSolutionOn_shifted_iff {T lam u₀ v₀ : ℝ} {u : ℝ → ℝ} :
    IsBratuVolterraSolutionOn T lam u₀ v₀ u ↔
      let uTilde : ℝ → ℝ := fun x ↦ u x - v₀ * x
      ContinuousOn uTilde (Set.Icc 0 T) ∧
        ∀ x ∈ Set.Icc 0 T,
          uTilde x = u₀ + ∫ s in (0 : ℝ)..x, shiftedBratuKernel lam v₀ x s (uTilde s) := by
  dsimp only
  have hcont_iff : ContinuousOn u (Set.Icc 0 T) ↔
      ContinuousOn (fun x ↦ u x - v₀ * x) (Set.Icc 0 T) := by
    constructor
    · intro hu
      exact hu.sub (continuousOn_const.mul continuousOn_id)
    · intro huT
      have heq : Set.EqOn u (fun x ↦ (u x - v₀ * x) + v₀ * x) (Set.Icc 0 T) :=
        fun x _ ↦ by ring
      exact (huT.add (continuousOn_const.mul continuousOn_id)).congr heq
  rw [isBratuVolterraSolutionOn_iff]
  refine ⟨fun ⟨hu_cont, hvol⟩ ↦ ⟨hcont_iff.1 hu_cont, fun x hx ↦ ?_⟩,
    fun ⟨huT_cont, hvolT⟩ ↦ ⟨hcont_iff.2 huT_cont, fun x hx ↦ ?_⟩⟩
  · have hker : (fun s ↦ shiftedBratuKernel lam v₀ x s (u s - v₀ * s)) =
        fun s ↦ (-lam) * ((x - s) * Real.exp (u s)) := by
      ext s
      dsimp only [shiftedBratuKernel]
      rw [show v₀ * s + (u s - v₀ * s) = u s by ring]
      ring
    rw [hker, intervalIntegral.integral_const_mul, hvol x hx]
    ring
  · have hker : (fun s ↦ shiftedBratuKernel lam v₀ x s (u s - v₀ * s)) =
        fun s ↦ (-lam) * ((x - s) * Real.exp (u s)) := by
      ext s
      dsimp only [shiftedBratuKernel]
      rw [show v₀ * s + (u s - v₀ * s) = u s by ring]
      ring
    have hx_eq := hvolT x hx
    rw [hker, intervalIntegral.integral_const_mul] at hx_eq
    linarith

/-- Closed-form Bratu solution witness for `lam = 2`: `u(x) = -2 * Real.log (Real.cosh x)`,
well defined globally since `Real.cosh x ≥ 1 > 0` for all `x : ℝ`. -/
noncomputable def bratuExactWitness (x : ℝ) : ℝ :=
  -2 * Real.log (Real.cosh x)

/-- Definitional expansion of `bratuExactWitness`. -/
theorem bratuExactWitness_def (x : ℝ) :
    bratuExactWitness x = -2 * Real.log (Real.cosh x) := by rfl

/-- Initial value `bratuExactWitness 0 = 0`. -/
theorem bratuExactWitness_zero : bratuExactWitness 0 = 0 := by
  simp [bratuExactWitness_def]

/-- `bratuExactWitness` takes distinct values at `0` and `1`, hence is non-constant on `[0, 1]`. -/
theorem bratuExactWitness_nonconstant : bratuExactWitness 1 ≠ bratuExactWitness 0 := by
  rw [bratuExactWitness_zero, bratuExactWitness_def]
  have h1 : 1 < Real.cosh 1 := by
    have h := Real.cosh_sq_sub_sinh_sq (1 : ℝ)
    have hsinh : Real.sinh 1 ≠ 0 := (Real.sinh_pos_iff.mpr one_pos).ne'
    have hpos : 0 < Real.cosh 1 := Real.cosh_pos 1
    nlinarith [sq_pos_of_ne_zero hsinh]
  have hlog : 0 < Real.log (Real.cosh 1) := Real.log_pos h1
  linarith

/-- Exact global derivative identities for `bratuExactWitness`:
`u'(x) = -2 * (Real.sinh x / Real.cosh x)` and `u''(x) = -2 * Real.exp (u(x))`. -/
theorem bratuExactWitness_hasDerivAt (x : ℝ) :
    HasDerivAt bratuExactWitness (-2 * (Real.sinh x / Real.cosh x)) x ∧
      HasDerivAt (fun t ↦ -2 * (Real.sinh t / Real.cosh t))
        (-2 * Real.exp (bratuExactWitness x)) x := by
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hcosh_ne : Real.cosh x ≠ 0 := hcosh_pos.ne'
  have h1 : HasDerivAt (fun t ↦ Real.log (Real.cosh t)) (Real.sinh x / Real.cosh x) x :=
    (Real.hasDerivAt_cosh x).log hcosh_ne
  have hu : HasDerivAt bratuExactWitness (-2 * (Real.sinh x / Real.cosh x)) x := by
    change HasDerivAt (fun t ↦ -2 * Real.log (Real.cosh t))
      (-2 * (Real.sinh x / Real.cosh x)) x
    exact h1.const_mul (-2 : ℝ)
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    simpa [sq] using Real.cosh_sq_sub_sinh_sq x
  have hexp : Real.exp (bratuExactWitness x) = (Real.cosh x ^ 2)⁻¹ := by
    rw [bratuExactWitness_def, show -2 * Real.log (Real.cosh x) =
      -(2 * Real.log (Real.cosh x)) by ring, Real.exp_neg,
      show (2 : ℝ) * Real.log (Real.cosh x) = ((2 : ℕ) : ℝ) * Real.log (Real.cosh x) by norm_num,
      Real.exp_nat_mul, Real.exp_log hcosh_pos]
  refine ⟨hu, ?_⟩
  have h2 := hdiv.const_mul (-2 : ℝ)
  rw [hid, show (1 : ℝ) / Real.cosh x ^ 2 = (Real.cosh x ^ 2)⁻¹ from one_div _, ← hexp] at h2
  exact h2

/-- On every `[0, T]` with `0 < T`, `bratuExactWitness` is a classical solution of the Bratu ODE
with positive parameter `lam = 2` and initial data `u(0) = 0, u'(0) = 0`. -/
theorem bratuExactWitness_ode {T : ℝ} :
    IsBratuODESolutionOn T 2 0 0 bratuExactWitness := by
  refine ⟨bratuExactWitness_zero, ?_, fun t ↦ -2 * (Real.sinh t / Real.cosh t), fun x _ ↦ ?_⟩
  · have h0 := (bratuExactWitness_hasDerivAt 0).1
    simp only [Real.sinh_zero, zero_div, mul_zero] at h0
    exact h0.hasDerivWithinAt
  · exact ⟨(bratuExactWitness_hasDerivAt x).1.hasDerivWithinAt,
      (bratuExactWitness_hasDerivAt x).2.hasDerivWithinAt⟩

/-- On every `[0, T]` with `0 < T`, `bratuExactWitness` solves the Bratu Volterra second-kind
integral equation with `lam = 2` and `u₀ = 0, v₀ = 0`, providing a non-constant positive-`lam`
intended-domain witness. -/
theorem bratuExactWitness_volterra {T : ℝ} (hT : 0 < T) :
    IsBratuVolterraSolutionOn T 2 0 0 bratuExactWitness :=
  (isBratuODESolutionOn_iff_isBratuVolterraSolutionOn hT).1 bratuExactWitness_ode

end BratuEquation

end Papers.arxiv_2510_27302
