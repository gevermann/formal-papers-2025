module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Sidorov, Alexander Sinitsyn, David
   Leguizamon, Liguo Wang, "Boundary value problem of magnetically insulated diode: existence of
   solutions and complex bifurcation", arXiv:2505.02155, https://arxiv.org/abs/2505.02155.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_02155.DiodeSystem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Effective Potential IVP: Quadrature Reduction, Cases 1–2, and Uniqueness

Formalizes the effective potential initial value problem `\eqref{DU}` (`IsEffectivePotentialIVP`
and `IsEffectivePotentialBoundedIVP`), the quadrature time-map reduction, global existence and
uniqueness for Cases 1 (`γ < 2`, `D(x) → ∞`) and 2 (`γ = 2`, `D(x) → 1`) of Theorem 3.1 from
Section 3 ("Main Results") of Sidorov, Sinitsyn, Leguizamon, and Wang (`arXiv:2505.02155`,
`sidsin1251arxivNEW.tex`), proved under standard Lean axioms. Case 3 (`γ > 2`), the unified
three-regime classification theorem, and existence of solutions to the full diode IVP
`IsDiodeIVPSol` are developed in companion modules importing this file.

## Main declarations

- `IsEffectivePotentialIVP`, `isEffectivePotentialIVP_def`, `isEffectivePotentialIVP_iff`:
  global positive `C^1[0, ∞) ∩ C^2(0, ∞)` solution predicate for `\eqref{DU}`.
- `IsEffectivePotentialBoundedIVP`, `isEffectivePotentialBoundedIVP_def`,
  `isEffectivePotentialBoundedIVP_iff`:
  bounded-interval `C^1[0, a] ∩ C^2(0, a]` solution predicate for `\eqref{DU}` (Case 3, `γ > 2`).
- `quadIntegrand`, `quadIntegrand_def`, `quadTime`, `quadTime_def`, `firstIntegral_of_Ico`,
  `deriv_pos_of_quadPoly_pos`, `quadrature_eq_of_deriv_pos`:
  energy conservation, monotonicity, and quadrature time-map API.
- `case1_effectivePotential_exists`, `case2_effectivePotential_exists`,
  `eqOn_Ici_of_isEffectivePotentialIVP`:
  existence, asymptotics, and uniqueness on `[0, ∞)` for `γ < 2` and `γ = 2`.

## Source correspondence

- Section 3, Theorem 3.1 (lines 191-203 of `sidsin1251arxivNEW.tex`), initial value problem
  `\eqref{DU}` (Cases 1 and 2, plus shared quadrature infrastructure for Case 3).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2505_02155

/-! ### Effective potential IVP predicates -/

/-- A function `D : ℝ → ℝ` is a global positive solution of the effective potential IVP
`D'' = j_x * (6 * √D + 2 / √D - 4 * γ)`, `D(0) = D'(0) = 0` on `[0, ∞)` if `D ∈ C^1[0, ∞) ∩
C^2(0, ∞)`, `D 0 = 0`, `derivWithin D (Ici 0) 0 = 0`, `0 < D x` on `(0, ∞)`, and the ODE holds on
`(0, ∞)`. -/
def IsEffectivePotentialIVP (j_x γ : ℝ) (D : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 D (Ici 0) ∧ ContDiffOn ℝ 2 D (Ioi 0) ∧ D 0 = 0 ∧
    derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioi 0, 0 < D x) ∧
    ∀ x ∈ Ioi 0, deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)

/-- Definitional equality for `IsEffectivePotentialIVP`. -/
theorem isEffectivePotentialIVP_def (j_x γ : ℝ) (D : ℝ → ℝ) :
    IsEffectivePotentialIVP j_x γ D =
      (ContDiffOn ℝ 1 D (Ici 0) ∧ ContDiffOn ℝ 2 D (Ioi 0) ∧ D 0 = 0 ∧
        derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioi 0, 0 < D x) ∧
        ∀ x ∈ Ioi 0,
          deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) :=
  rfl

@[simp, grind =]
theorem isEffectivePotentialIVP_iff (j_x γ : ℝ) (D : ℝ → ℝ) :
    IsEffectivePotentialIVP j_x γ D ↔
      ContDiffOn ℝ 1 D (Ici 0) ∧ ContDiffOn ℝ 2 D (Ioi 0) ∧ D 0 = 0 ∧
        derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioi 0, 0 < D x) ∧
        ∀ x ∈ Ioi 0,
          deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) :=
  Iff.rfl

/-- A function `D : ℝ → ℝ` is a bounded-interval positive solution of the effective potential IVP
on `[0, a]` (`0 < a`) if `D ∈ C^1[0, a] ∩ C^2(0, a]`, `D 0 = 0`, `derivWithin D (Ici 0) 0 = 0`,
`0 < D x` on `(0, a]`, and `D'' = j_x * (6 * √D + 2 / √D - 4 * γ)` within `(0, a]`. -/
def IsEffectivePotentialBoundedIVP (j_x γ a : ℝ) (D : ℝ → ℝ) : Prop :=
  0 < a ∧ ContDiffOn ℝ 1 D (Icc 0 a) ∧ ContDiffOn ℝ 2 D (Ioc 0 a) ∧ D 0 = 0 ∧
    derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioc 0 a, 0 < D x) ∧
    ∀ x ∈ Ioc 0 a,
      derivWithin (derivWithin D (Ioc 0 a)) (Ioc 0 a) x =
        j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)

/-- Definitional equality for `IsEffectivePotentialBoundedIVP`. -/
theorem isEffectivePotentialBoundedIVP_def (j_x γ a : ℝ) (D : ℝ → ℝ) :
    IsEffectivePotentialBoundedIVP j_x γ a D =
      (0 < a ∧ ContDiffOn ℝ 1 D (Icc 0 a) ∧ ContDiffOn ℝ 2 D (Ioc 0 a) ∧ D 0 = 0 ∧
        derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioc 0 a, 0 < D x) ∧
        ∀ x ∈ Ioc 0 a,
          derivWithin (derivWithin D (Ioc 0 a)) (Ioc 0 a) x =
            j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) :=
  rfl

@[simp, grind =]
theorem isEffectivePotentialBoundedIVP_iff (j_x γ a : ℝ) (D : ℝ → ℝ) :
    IsEffectivePotentialBoundedIVP j_x γ a D ↔
      0 < a ∧ ContDiffOn ℝ 1 D (Icc 0 a) ∧ ContDiffOn ℝ 2 D (Ioc 0 a) ∧ D 0 = 0 ∧
        derivWithin D (Ici 0) 0 = 0 ∧ (∀ x ∈ Ioc 0 a, 0 < D x) ∧
        ∀ x ∈ Ioc 0 a,
          derivWithin (derivWithin D (Ioc 0 a)) (Ioc 0 a) x =
            j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) :=
  Iff.rfl

/-! ### General calculus and first-integral helpers -/

/-- First and second derivative witnesses on an open interval for a `C^2` function. -/
theorem hasDerivAt_of_contDiffOn_two_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hfc : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  have hd1 : DifferentiableAt ℝ f x := hfc.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv f) x := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
      simpa using hfc.fderiv_right (m := 1) (by norm_num)
    exact (hfd.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩

/-- `derivWithin f (Ico 0 b)` agrees with `deriv f` on the open interior `(0, b)`. -/
theorem derivWithin_Ico_eqOn_Ioo (f : ℝ → ℝ) {b : ℝ} :
    EqOn (derivWithin f (Ico 0 b)) (deriv f) (Ioo 0 b) := by
  intro x hx
  exact derivWithin_of_mem_nhds
    (mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ico_self)

/-- Mean-value constancy on `[a, b]` for a continuous function with zero interior derivative. -/
theorem const_on_Icc_of_deriv_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_cont : ContinuousOn g (Icc a b)) (hg_deriv : ∀ x ∈ Ioo a b, HasDerivAt g 0 x) :
    g b = g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hlt hg_cont hg_deriv
    have hsub : g b - g a = 0 :=
      (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
    exact sub_eq_zero.mp hsub

/-- Right-hand derivative on `[0, a]` at `0` agrees with `derivWithin f (Ici 0) 0` for `a > 0`. -/
theorem derivWithin_Icc_eq_derivWithin_Ici (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    derivWithin f (Icc 0 a) 0 = derivWithin f (Ici 0) 0 := by
  have hmem : Icc 0 a =ᶠ[𝓝 (0 : ℝ)] Ici 0 := by
    filter_upwards [isOpen_Iio.mem_nhds ha] with x hx
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.le⟩⟩
  exact derivWithin_congr_set hmem

/-- Left-hand derivative on `[0, a]` at `a` agrees with `derivWithin f (Iic a) a` for `a > 0`. -/
theorem derivWithin_Icc_eq_derivWithin_Iic (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    derivWithin f (Icc 0 a) a = derivWithin f (Iic a) a := by
  have hmem : Icc 0 a =ᶠ[𝓝 a] Iic a := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with x hx
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx.le, h⟩⟩
  exact derivWithin_congr_set hmem

/-- On the open interior `(0, b)`, `derivWithin (derivWithin f (Ioc 0 b)) (Ioc 0 b)` agrees with
`deriv (deriv f)`. -/
theorem derivWithin_derivWithin_Ioc_eq (f : ℝ → ℝ) {b x : ℝ} (hx : x ∈ Ioo 0 b) :
    derivWithin (derivWithin f (Ioc 0 b)) (Ioc 0 b) x = deriv (deriv f) x := by
  have hnhds : Ioc 0 b ∈ 𝓝 x := mem_of_superset (isOpen_Ioo.mem_nhds hx) Ioo_subset_Ioc_self
  rw [derivWithin_of_mem_nhds hnhds]
  have heq : derivWithin f (Ioc 0 b) =ᶠ[𝓝 x] deriv f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioo.mem_nhds hy) Ioo_subset_Ioc_self)
  exact heq.deriv_eq

/-- If `f` is `C^2` on an open set `U` containing `Ioc 0 a`, then
`derivWithin (derivWithin f (Ioc 0 a)) (Ioc 0 a)` agrees with `deriv (deriv f)` everywhere on
`Ioc 0 a`. -/
theorem derivWithin_derivWithin_Ioc_eq_of_contDiffOn {f : ℝ → ℝ} {a : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hsub : Ioc 0 a ⊆ U) (hf : ContDiffOn ℝ 2 f U) :
    ∀ x ∈ Ioc 0 a,
      derivWithin (derivWithin f (Ioc 0 a)) (Ioc 0 a) x = deriv (deriv f) x := by
  have heq : EqOn (derivWithin f (Ioc 0 a)) (deriv f) (Ioc 0 a) := by
    intro y hy
    have hd1 : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hU.mem_nhds (hsub hy))).differentiableAt (by norm_num)
    exact hd1.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 a y hy)
  intro x hx
  rw [derivWithin_congr heq (heq hx)]
  have hfc : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU.mem_nhds (hsub hx))
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
    simpa using hfc.fderiv_right (m := 1) (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv f) x :=
    (hfd.clm_apply contDiffAt_const).differentiableAt (by norm_num)
  exact hd2.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 a x hx)

/-- Quadrature integrand `√(s / (2 * j_x * (s ^ 2 - γ * s + 1)))` for the time-map of `\eqref{DU}`.
-/
noncomputable def quadIntegrand (j_x γ s : ℝ) : ℝ :=
  Real.sqrt (s / (2 * j_x * (s ^ 2 - γ * s + 1)))

/-- Definitional expansion of `quadIntegrand`. -/
theorem quadIntegrand_def (j_x γ s : ℝ) :
    quadIntegrand j_x γ s = Real.sqrt (s / (2 * j_x * (s ^ 2 - γ * s + 1))) := rfl

/-- Quadrature time-map `T(y) = ∫_0^y √(s / (2 * j_x * (s ^ 2 - γ * s + 1))) ds`. -/
noncomputable def quadTime (j_x γ y : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, quadIntegrand j_x γ s

/-- Definitional expansion of `quadTime`. -/
theorem quadTime_def (j_x γ y : ℝ) :
    quadTime j_x γ y = ∫ s in (0 : ℝ)..y, quadIntegrand j_x γ s := rfl

/-- Continuity of `quadIntegrand` on sets where `s ^ 2 - γ * s + 1 > 0`. -/
theorem quadIntegrand_continuousOn {j_x γ : ℝ} {s : Set ℝ}
    (hs : ∀ y ∈ s, 0 < y ^ 2 - γ * y + 1) (hj : 0 < j_x) :
    ContinuousOn (quadIntegrand j_x γ) s := by
  rw [show quadIntegrand j_x γ = fun y ↦ Real.sqrt (y / (2 * j_x * (y ^ 2 - γ * y + 1))) from
    funext (quadIntegrand_def j_x γ)]
  refine Real.continuous_sqrt.comp_continuousOn ?_
  refine continuousOn_id.div ?_ (fun y hy ↦ mul_ne_zero (by positivity) (hs y hy).ne')
  exact continuousOn_const.mul
    (((continuousOn_pow 2).sub (continuousOn_const.mul continuousOn_id)).add continuousOn_const)

/-- Strict positivity of `quadIntegrand j_x γ y` for `j_x > 0`, `y > 0`, and `y^2 - γ y + 1 > 0`. -/
theorem quadIntegrand_pos {j_x γ y : ℝ} (hj : 0 < j_x) (hy : 0 < y)
    (hq : 0 < y ^ 2 - γ * y + 1) : 0 < quadIntegrand j_x γ y := by
  rw [quadIntegrand_def]
  exact Real.sqrt_pos.mpr (div_pos hy (by positivity))

/-- Derivative of `quadTime j_x γ` at interior points `y > 0`. -/
theorem quadTime_hasDerivAt {j_x γ y : ℝ} (hj : 0 < j_x) (hy : 0 ≤ y)
    (hq : ∀ s ∈ Icc 0 y, 0 < s ^ 2 - γ * s + 1) (hy_pos : 0 < y) :
    HasDerivAt (quadTime j_x γ) (quadIntegrand j_x γ y) y := by
  have hq_y : 0 < y ^ 2 - γ * y + 1 := hq y ⟨hy, le_rfl⟩
  have hcont_poly : Continuous fun s : ℝ ↦ s ^ 2 - γ * s + 1 := by fun_prop
  have hmem : {s | 0 < s ^ 2 - γ * s + 1} ∈ 𝓝 y :=
    hcont_poly.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hq_y)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hmem
  let ε := min δ (y / 2)
  have hε_pos : 0 < ε := lt_min hδ_pos (half_pos hy_pos)
  have hIoo_sub : Ioo (y - ε) (y + ε) ⊆ {s | 0 < s ^ 2 - γ * s + 1} := fun s hs ↦
    hδ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2, min_le_left δ (y / 2)])
  have hcont_Ioo : ContinuousOn (quadIntegrand j_x γ) (Ioo (y - ε) (y + ε)) :=
    quadIntegrand_continuousOn (fun s hs ↦ hIoo_sub hs) hj
  have hnhds : Ioo (y - ε) (y + ε) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont_at : ContinuousAt (quadIntegrand j_x γ) y := hcont_Ioo.continuousAt hnhds
  have hint : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 y :=
    (quadIntegrand_continuousOn hq hj).intervalIntegrable_of_Icc hy
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont_Ioo.stronglyMeasurableAtFilter isOpen_Ioo y (by simp [hε_pos])) hcont_at

/-- First integral `(D')^2 = 8 j_x √D (D - γ √D + 1)` on `(0, b)` for solutions to `\eqref{DU}`. -/
theorem firstIntegral_of_Ico {j_x γ b : ℝ} {D : ℝ → ℝ} (hb : 0 < b)
    (hC1 : ContDiffOn ℝ 1 D (Ico 0 b)) (hC2 : ContDiffOn ℝ 2 D (Ioo 0 b))
    (h0 : D 0 = 0) (hd0 : derivWithin D (Ici 0) 0 = 0)
    (hpos : ∀ x ∈ Ioo 0 b, 0 < D x)
    (hode : ∀ x ∈ Ioo 0 b,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) :
    ∀ x ∈ Ioo 0 b,
      deriv D x ^ 2 = 8 * j_x * Real.sqrt (D x) * (D x - γ * Real.sqrt (D x) + 1) := by
  let H : ℝ → ℝ := fun x ↦
    derivWithin D (Ico 0 b) x ^ 2 -
      8 * j_x * Real.sqrt (D x) * (D x - γ * Real.sqrt (D x) + 1)
  have hD_cont : ContinuousOn D (Ico 0 b) := hC1.continuousOn
  have hH_cont : ContinuousOn H (Ico 0 b) := by
    have hd_cont : ContinuousOn (derivWithin D (Ico 0 b)) (Ico 0 b) :=
      hC1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 b) le_rfl
    have hsq_cont : ContinuousOn (fun x ↦ Real.sqrt (D x)) (Ico 0 b) :=
      Real.continuous_sqrt.comp_continuousOn hD_cont
    exact (hd_cont.pow 2).sub
      (((continuousOn_const.mul hsq_cont).mul
        ((hD_cont.sub (continuousOn_const.mul hsq_cont)).add continuousOn_const)))
  have hH_deriv : ∀ x ∈ Ioo 0 b, HasDerivAt H 0 x := by
    intro x hx
    obtain ⟨hD1, hD2⟩ := hasDerivAt_of_contDiffOn_two_Ioo hC2 hx
    have hDx : 0 < D x := hpos x hx
    have hsq_ne : Real.sqrt (D x) ≠ 0 := (Real.sqrt_pos.mpr hDx).ne'
    have hsq_sq : Real.sqrt (D x) ^ 2 = D x := Real.sq_sqrt hDx.le
    have hsq_d : HasDerivAt (fun t ↦ Real.sqrt (D t)) (deriv D x / (2 * Real.sqrt (D x))) x :=
      hD1.sqrt hDx.ne'
    have hF_d : HasDerivAt
        (fun t ↦ deriv D t ^ 2 -
          8 * j_x * Real.sqrt (D t) * (D t - γ * Real.sqrt (D t) + 1))
        (2 * deriv D x * deriv (deriv D) x -
          (8 * j_x * (deriv D x / (2 * Real.sqrt (D x))) * (D x - γ * Real.sqrt (D x) + 1) +
            8 * j_x * Real.sqrt (D x) *
              (deriv D x - γ * (deriv D x / (2 * Real.sqrt (D x)))))) x := by
      have hm := (hsq_d.const_mul (8 * j_x)).mul
        ((hD1.fun_sub (hsq_d.const_mul γ)).add_const 1)
      convert (hD2.fun_pow 2).fun_sub hm using 1
      ring
    have hval :
        2 * deriv D x * deriv (deriv D) x -
          (8 * j_x * (deriv D x / (2 * Real.sqrt (D x))) * (D x - γ * Real.sqrt (D x) + 1) +
            8 * j_x * Real.sqrt (D x) *
              (deriv D x - γ * (deriv D x / (2 * Real.sqrt (D x))))) = 0 := by
      rw [hode x hx]
      field_simp [hsq_ne]
      ring_nf
      rw [hsq_sq]
      ring
    rw [hval] at hF_d
    have heq : (fun t ↦ deriv D t ^ 2 -
          8 * j_x * Real.sqrt (D t) * (D t - γ * Real.sqrt (D t) + 1)) =ᶠ[𝓝 x] H := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      dsimp only [H]
      rw [derivWithin_Ico_eqOn_Ioo D ht]
    exact hF_d.congr_of_eventuallyEq heq.symm
  intro x hx
  have hHx : H x = H 0 := const_on_Icc_of_deriv_eq_zero hx.1.le
    (hH_cont.mono (Icc_subset_Ico_right hx.2))
    (fun t ht ↦ hH_deriv t (Ioo_subset_Ioo_right hx.2.le ht))
  have hH0 : H 0 = 0 := by
    dsimp only [H]
    rw [derivWithin_Ico_eq_derivWithin_Ici D hb, hd0, h0]
    norm_num
  have hHx' : H x = deriv D x ^ 2 -
      8 * j_x * Real.sqrt (D x) * (D x - γ * Real.sqrt (D x) + 1) := by
    dsimp only [H]
    rw [derivWithin_Ico_eqOn_Ioo D hx]
  linarith

/-- Local strict positivity of `D'` on `(0, δ)` near `0` for solutions to `\eqref{DU}`. -/
theorem deriv_pos_near_zero_of_Ico {j_x γ b : ℝ} {D : ℝ → ℝ}
    (hj : 0 < j_x) (hb : 0 < b) (hC1 : ContDiffOn ℝ 1 D (Ico 0 b))
    (hC2 : ContDiffOn ℝ 2 D (Ioo 0 b)) (h0 : D 0 = 0)
    (hd0 : derivWithin D (Ici 0) 0 = 0) (hpos : ∀ x ∈ Ioo 0 b, 0 < D x)
    (hode : ∀ x ∈ Ioo 0 b,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ)) :
    ∃ δ ∈ Ioo 0 b, ∀ x ∈ Ioo 0 δ, 0 < deriv D x := by
  let ε := 1 / (4 * |γ| + 2)
  have hε_pos : 0 < ε := by positivity
  have hcont : ContinuousWithinAt D (Ici 0) 0 := by
    have h := hC1.continuousOn 0 (left_mem_Ico.mpr hb)
    have hmem : Ico 0 b =ᶠ[𝓝 (0 : ℝ)] Ici 0 := by
      filter_upwards [isOpen_Iio.mem_nhds hb] with x hx
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩
    exact h.congr_set hmem
  have hD_lim : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have h1 := hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    rwa [h0] at h1
  have h_ev : ∀ᶠ x in 𝓝[>] 0, D x < ε ^ 2 := hD_lim (isOpen_Iio.mem_nhds (sq_pos_of_pos hε_pos))
  obtain ⟨δ', hδ'_pos, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h_ev
  let δ := min δ' (b / 2)
  have hδ_pos : 0 < δ := lt_min hδ'_pos (half_pos hb)
  have hδ_lt_b : δ < b := (min_le_right _ _).trans_lt (half_lt_self hb)
  refine ⟨δ, ⟨hδ_pos, hδ_lt_b⟩, fun x hx ↦ ?_⟩
  have hdd_pos : ∀ t ∈ Ioo 0 x, 0 < deriv (deriv D) t := by
    intro t ht
    have ht_b : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans (hx.2.trans hδ_lt_b)⟩
    have hDt : 0 < D t := hpos t ht_b
    have hDt_lt : D t < ε ^ 2 := hδ' ⟨ht.1, ht.2.le.trans (hx.2.le.trans (min_le_left _ _))⟩
    have hsq_lt : Real.sqrt (D t) < ε := (Real.sqrt_lt' hε_pos).mpr hDt_lt
    have hsq_pos : 0 < Real.sqrt (D t) := Real.sqrt_pos.mpr hDt
    have h2div : 4 * γ < 2 / Real.sqrt (D t) := by
      have h1 : 2 / ε < 2 / Real.sqrt (D t) := div_lt_div_of_pos_left (by norm_num) hsq_pos hsq_lt
      have h2 : 4 * γ ≤ 4 * |γ| := mul_le_mul_of_nonneg_left (le_abs_self γ) (by norm_num)
      have h3 : 2 / ε = 8 * |γ| + 4 := by
        dsimp only [ε]
        field_simp
        ring
      linarith [abs_nonneg γ]
    rw [hode t ht_b]
    refine mul_pos hj ?_
    linarith [Real.sqrt_nonneg (D t)]
  have hd_cont : ContinuousOn (derivWithin D (Ico 0 b)) (Icc 0 x) :=
    (hC1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 b) le_rfl).mono
      (Icc_subset_Ico_right (hx.2.trans hδ_lt_b))
  have hd_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt (derivWithin D (Ico 0 b)) (deriv (deriv D) t) t := by
    intro t ht
    have ht_b : t ∈ Ioo 0 b := ⟨ht.1, ht.2.trans (hx.2.trans hδ_lt_b)⟩
    have hd2 := (hasDerivAt_of_contDiffOn_two_Ioo hC2 ht_b).2
    have heq : deriv D =ᶠ[𝓝 t] derivWithin D (Ico 0 b) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_b] with y hy
      exact (derivWithin_Ico_eqOn_Ioo D hy).symm
    exact hd2.congr_of_eventuallyEq heq.symm
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (derivWithin D (Ico 0 b))
    (fun t ↦ deriv (deriv D) t) hx.1 hd_cont hd_deriv
  have hc_pos : 0 < deriv (deriv D) c := hdd_pos c hc
  have hnum : derivWithin D (Ico 0 b) x - derivWithin D (Ico 0 b) 0 = deriv D x := by
    rw [derivWithin_Ico_eqOn_Ioo D ⟨hx.1, hx.2.trans hδ_lt_b⟩,
      derivWithin_Ico_eq_derivWithin_Ici D hb, hd0, sub_zero]
  rw [hnum, sub_zero, eq_div_iff hx.1.ne'] at hslope
  have hprod : deriv (deriv D) c * x = deriv D x := hslope
  rw [← hprod]
  exact mul_pos hc_pos hx.1

/-- Strict positivity of `D'` on `(0, c)` whenever `√D ^ 2 - γ √D + 1 > 0` on `(0, c)`. -/
theorem deriv_pos_of_quadPoly_pos {j_x γ b c : ℝ} {D : ℝ → ℝ}
    (hj : 0 < j_x) (hb : 0 < b) (hcb : c ≤ b)
    (hC1 : ContDiffOn ℝ 1 D (Ico 0 b)) (hC2 : ContDiffOn ℝ 2 D (Ioo 0 b))
    (h0 : D 0 = 0) (hd0 : derivWithin D (Ici 0) 0 = 0)
    (hpos : ∀ x ∈ Ioo 0 b, 0 < D x)
    (hode : ∀ x ∈ Ioo 0 b,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ))
    (hq_pos : ∀ x ∈ Ioo 0 c, 0 < Real.sqrt (D x) ^ 2 - γ * Real.sqrt (D x) + 1) :
    ∀ x ∈ Ioo 0 c, 0 < deriv D x := by
  obtain ⟨δ, hδ, hderiv_near⟩ := deriv_pos_near_zero_of_Ico hj hb hC1 hC2 h0 hd0 hpos hode
  have hfi := firstIntegral_of_Ico hb hC1 hC2 h0 hd0 hpos hode
  intro x hx
  let x₀ := min (δ / 2) (x / 2)
  have hx₀_pos : 0 < x₀ := lt_min (half_pos hδ.1) (half_pos hx.1)
  have hx₀_lt_δ : x₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ.1)
  have hx₀_lt_x : x₀ < x := (min_le_right _ _).trans_lt (half_lt_self hx.1)
  have hdx₀ : 0 < deriv D x₀ := hderiv_near x₀ ⟨hx₀_pos, hx₀_lt_δ⟩
  by_contra hle
  push Not at hle
  have hcont : ContinuousOn (deriv D) (Icc x₀ x) :=
    (hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).mono
      (Icc_subset_Ioo hx₀_pos (hx.2.trans_le hcb))
  obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc' hx₀_lt_x.le hcont ⟨hle, hdx₀.le⟩
  have hz_c : z ∈ Ioo 0 c := ⟨hx₀_pos.trans_le hz.1, hz.2.trans_lt hx.2⟩
  have hz_b : z ∈ Ioo 0 b := ⟨hz_c.1, hz_c.2.trans_le hcb⟩
  have hsq_pos : 0 < Real.sqrt (D z) := Real.sqrt_pos.mpr (hpos z hz_b)
  have hDz_sq : Real.sqrt (D z) ^ 2 = D z := Real.sq_sqrt (hpos z hz_b).le
  have hfi_z := hfi z hz_b
  rw [hdz, zero_pow two_ne_zero] at hfi_z
  have hpoly : 0 < 8 * j_x * Real.sqrt (D z) * (D z - γ * Real.sqrt (D z) + 1) := by
    have hq := hq_pos z hz_c
    rw [hDz_sq] at hq
    positivity
  linarith

/-- Quadrature identity `quadTime j_x γ (√(D x)) = x` on `(0, c)` where `D' > 0`. -/
theorem quadrature_eq_of_deriv_pos {j_x γ b c : ℝ} {D : ℝ → ℝ}
    (hj : 0 < j_x) (hb : 0 < b) (hcb : c ≤ b)
    (hC1 : ContDiffOn ℝ 1 D (Ico 0 b)) (hC2 : ContDiffOn ℝ 2 D (Ioo 0 b))
    (h0 : D 0 = 0) (hd0 : derivWithin D (Ici 0) 0 = 0) (hpos : ∀ x ∈ Ioo 0 b, 0 < D x)
    (hode : ∀ x ∈ Ioo 0 b,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ))
    (hderiv_pos : ∀ x ∈ Ioo 0 c, 0 < deriv D x)
    (hq_pos : ∀ x ∈ Ioo 0 c, 0 < Real.sqrt (D x) ^ 2 - γ * Real.sqrt (D x) + 1) :
    ∀ x ∈ Ioo 0 c, quadTime j_x γ (Real.sqrt (D x)) = x := by
  have hfi := firstIntegral_of_Ico hb hC1 hC2 h0 hd0 hpos hode
  intro x hx
  have hxb : x < b := hx.2.trans_le hcb
  let Y : ℝ → ℝ := fun t ↦ Real.sqrt (D t)
  have hY_cont : ContinuousOn Y (Icc 0 x) :=
    Real.continuous_sqrt.comp_continuousOn (hC1.continuousOn.mono (Icc_subset_Ico_right hxb))
  have hYx_pos : 0 < Y x := Real.sqrt_pos.mpr (hpos x ⟨hx.1, hxb⟩)
  have hq_Icc : ∀ s ∈ Icc 0 (Y x), 0 < s ^ 2 - γ * s + 1 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · norm_num
    · have hY0 : Y 0 = 0 := by simp [Y, h0]
      obtain ⟨t, ht, hYt⟩ := intermediate_value_Icc hx.1.le hY_cont
        ⟨by linarith [hY0, hs.1], hs.2⟩
      have ht_pos : 0 < t := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht_p
        · linarith [hY0, hYt, hs_pos]
        · exact ht_p
      have ht_c : t ∈ Ioo 0 c := by
        rcases eq_or_lt_of_le ht.2 with rfl | ht_x
        · exact hx
        · exact ⟨ht_pos, ht_x.trans hx.2⟩
      simpa [Y, hYt] using hq_pos t ht_c
  have hint_Yx : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 (Y x) :=
    (quadIntegrand_continuousOn hq_Icc hj).intervalIntegrable_of_Icc hYx_pos.le
  have hT_cont : ContinuousOn (quadTime j_x γ) (Icc 0 (Y x)) := by
    change ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, quadIntegrand j_x γ s) (Icc 0 (Y x))
    rw [← uIcc_of_le hYx_pos.le]
    exact intervalIntegral.continuousOn_primitive_interval' hint_Yx left_mem_uIcc
  have hD_mono : MonotoneOn D (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (hC1.continuousOn.mono (Icc_subset_Ico_right hxb))
      ((hC2.differentiableOn (by norm_num)).mono
        (interior_Icc.subset.trans (Ioo_subset_Ioo_right hxb.le)))
      (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    exact (hderiv_pos t ⟨ht.1, ht.2.trans hx.2⟩).le
  let F : ℝ → ℝ := fun t ↦ quadTime j_x γ (Y t) - t
  have hF_cont : ContinuousOn F (Icc 0 x) := by
    refine (hT_cont.comp hY_cont (fun t ht ↦ ?_)).sub continuousOn_id
    exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt (hD_mono ht (right_mem_Icc.mpr hx.1.le) ht.2)⟩
  have hF_deriv : ∀ t ∈ Ioo 0 x, HasDerivAt F 0 t := by
    intro t ht
    have ht_c : t ∈ Ioo 0 c := ⟨ht.1, ht.2.trans hx.2⟩
    have ht_b : t ∈ Ioo 0 b := ⟨ht.1, ht_c.2.trans_le hcb⟩
    have hD1 := (hasDerivAt_of_contDiffOn_two_Ioo hC2 ht_b).1
    have hDt_pos : 0 < D t := hpos t ht_b
    have hYt_pos : 0 < Y t := Real.sqrt_pos.mpr hDt_pos
    have hq_t : 0 < Y t ^ 2 - γ * Y t + 1 := hq_pos t ht_c
    have hY_d : HasDerivAt Y (deriv D t / (2 * Y t)) t := hD1.sqrt hDt_pos.ne'
    have hq_Icc_t : ∀ s ∈ Icc 0 (Y t), 0 < s ^ 2 - γ * s + 1 := by
      intro s hs
      refine hq_Icc s ⟨hs.1, hs.2.trans (Real.sqrt_le_sqrt ?_)⟩
      exact hD_mono (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hx.1.le) ht.2.le
    have hT_d : HasDerivAt (quadTime j_x γ) (quadIntegrand j_x γ (Y t)) (Y t) :=
      quadTime_hasDerivAt hj hYt_pos.le hq_Icc_t hYt_pos
    have hcomp := (hT_d.comp t hY_d).sub (hasDerivAt_id t)
    have hfi_t := hfi t ht_b
    have hdt_pos : 0 < deriv D t := hderiv_pos t ht_c
    have hD_sq : D t = Y t ^ 2 := (Real.sq_sqrt hDt_pos.le).symm
    have hdt_eq : deriv D t = 2 * Real.sqrt (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1)) := by
      have hsq : deriv D t ^ 2 =
          (2 * Real.sqrt (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1))) ^ 2 := by
        rw [hfi_t, mul_pow, Real.sq_sqrt (by positivity)]
        have hY_def : √(D t) = Y t := rfl
        rw [hY_def, hD_sq]
        ring
      have hnn : 0 ≤ 2 * Real.sqrt (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1)) := by positivity
      exact (sq_eq_sq₀ hdt_pos.le hnn).mp hsq
    have hval : quadIntegrand j_x γ (Y t) * (deriv D t / (2 * Y t)) - 1 = 0 := by
      rw [hdt_eq, quadIntegrand_def]
      have h1 : Real.sqrt (Y t / (2 * j_x * (Y t ^ 2 - γ * Y t + 1))) *
          Real.sqrt (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1)) = Y t := by
        rw [← Real.sqrt_mul (by positivity)]
        have hmul : Y t / (2 * j_x * (Y t ^ 2 - γ * Y t + 1)) *
            (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1)) = Y t ^ 2 := by
          have hq_ne : Y t ^ 2 - γ * Y t + 1 ≠ 0 := hq_t.ne'
          have hden : 2 * j_x * (Y t ^ 2 - γ * Y t + 1) ≠ 0 := mul_ne_zero (by positivity) hq_ne
          rw [div_mul_eq_mul_div, div_eq_iff hden]
          ring
        rw [hmul, Real.sqrt_sq hYt_pos.le]
      have hY_ne : Y t ≠ 0 := hYt_pos.ne'
      calc
        Real.sqrt (Y t / (2 * j_x * (Y t ^ 2 - γ * Y t + 1))) *
            (2 * Real.sqrt (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1)) / (2 * Y t)) - 1
          = (Real.sqrt (Y t / (2 * j_x * (Y t ^ 2 - γ * Y t + 1))) *
              Real.sqrt (2 * j_x * Y t * (Y t ^ 2 - γ * Y t + 1))) / Y t - 1 := by ring
        _ = Y t / Y t - 1 := by rw [h1]
        _ = 0 := by rw [div_self hY_ne, sub_self]
    rw [hval] at hcomp
    exact hcomp
  have hFx := const_on_Icc_of_deriv_eq_zero hx.1.le hF_cont hF_deriv
  have hF0 : F 0 = 0 := by
    simp [F, Y, h0, quadTime_def]
  linarith [hFx, hF0]

/-! ### Monotone inverse helpers -/

/-- Inverse of a strictly monotone surjection `f : s → t` is strictly monotone on `t`. -/
theorem invFunOn_strictMonoOn {f : ℝ → ℝ} {s t : Set ℝ}
    (hs : StrictMonoOn f s) (hsurj : SurjOn f s t) :
    StrictMonoOn (Function.invFunOn f s) t := by
  intro x₁ hx₁ x₂ hx₂ hlt
  by_contra hle
  push Not at hle
  have h1 := Function.invFunOn_mem (hsurj hx₁)
  have h2 := Function.invFunOn_mem (hsurj hx₂)
  have hf := hs.monotoneOn h2 h1 hle
  rw [Function.invFunOn_eq (hsurj hx₂), Function.invFunOn_eq (hsurj hx₁)] at hf
  linarith

/-- Image of `t` under `Function.invFunOn f s` equals `s` for a bijection `s ↔ t`. -/
theorem invFunOn_image_eq {f : ℝ → ℝ} {s t : Set ℝ}
    (hmap : MapsTo f s t) (hsurj : SurjOn f s t) (hinj : InjOn f s) :
    Function.invFunOn f s '' t = s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Function.invFunOn_mem (hsurj hx)
  · intro hy
    exact ⟨f y, hmap hy, hinj.leftInvOn_invFunOn hy⟩

/-- Continuity of `Function.invFunOn f s` at interior points via monotonicity. -/
theorem invFunOn_continuousAt {f : ℝ → ℝ} {s t : Set ℝ} {x : ℝ}
    (hs : StrictMonoOn f s) (hmap : MapsTo f s t) (hsurj : SurjOn f s t)
    (ht : t ∈ 𝓝 x) (hs_nhds : s ∈ 𝓝 (Function.invFunOn f s x)) :
    ContinuousAt (Function.invFunOn f s) x := by
  refine (invFunOn_strictMonoOn hs hsurj).continuousAt_of_image_mem_nhds ht ?_
  rwa [invFunOn_image_eq hmap hsurj hs.injOn]

/-- Inverse-function derivative rule for `Function.invFunOn f s`. -/
theorem invFunOn_hasDerivAt {f : ℝ → ℝ} {s t : Set ℝ} {x f' : ℝ}
    (hs : StrictMonoOn f s) (hmap : MapsTo f s t) (hsurj : SurjOn f s t)
    (ht : t ∈ 𝓝 x) (hs_nhds : s ∈ 𝓝 (Function.invFunOn f s x))
    (hf : HasDerivAt f f' (Function.invFunOn f s x)) (hf' : f' ≠ 0) :
    HasDerivAt (Function.invFunOn f s) f'⁻¹ x :=
  hf.of_local_left_inverse (invFunOn_continuousAt hs hmap hsurj ht hs_nhds) hf'
    (eventually_of_mem ht (fun _ hz ↦ Function.invFunOn_eq (hsurj hz)))

/-- `C^2` regularity on an open set `U` for the monotone inverse `Function.invFunOn f s`. -/
theorem invFunOn_contDiffOn_two {f f' : ℝ → ℝ} {s t U V : Set ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hUt : U ⊆ t) (hVs : V ⊆ s)
    (hs : StrictMonoOn f s) (hmap : MapsTo f s t) (hsurj : SurjOn f s t)
    (hinv_maps : MapsTo (Function.invFunOn f s) U V)
    (hf_deriv : ∀ y ∈ V, HasDerivAt f (f' y) y)
    (hf'_ne : ∀ y ∈ V, f' y ≠ 0)
    (hf'_c1 : ContDiffOn ℝ 1 (fun y ↦ (f' y)⁻¹) V) :
    ContDiffOn ℝ 2 (Function.invFunOn f s) U := by
  let g := Function.invFunOn f s
  have hg_deriv : ∀ x ∈ U, HasDerivAt g (f' (g x))⁻¹ x := by
    intro x hx
    have hgx : g x ∈ V := hinv_maps hx
    exact invFunOn_hasDerivAt hs hmap hsurj (mem_of_superset (hU.mem_nhds hx) hUt)
      (mem_of_superset (hV.mem_nhds hgx) hVs) (hf_deriv (g x) hgx) (hf'_ne (g x) hgx)
  have hg_diff : DifferentiableOn ℝ g U :=
    fun x hx ↦ (hg_deriv x hx).differentiableAt.differentiableWithinAt
  have hg_eq : EqOn (deriv g) (fun x ↦ (f' (g x))⁻¹) U :=
    fun x hx ↦ (hg_deriv x hx).deriv
  have hg_cont : ContinuousOn g U := fun x hx ↦
    (invFunOn_continuousAt hs hmap hsurj (mem_of_superset (hU.mem_nhds hx) hUt)
      (mem_of_superset (hV.mem_nhds (hinv_maps hx)) hVs)).continuousWithinAt
  have hd_cont : ContinuousOn (deriv g) U :=
    (hf'_c1.continuousOn.comp hg_cont hinv_maps).congr (fun x hx ↦ hg_eq hx)
  have hg_c1 : ContDiffOn ℝ 1 g U := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
    exact ⟨hg_diff, fun h ↦ absurd h (by simp), by simpa using hd_cont⟩
  have hcomp_c1 : ContDiffOn ℝ 1 (fun x ↦ (f' (g x))⁻¹) U :=
    hf'_c1.comp hg_c1 hinv_maps
  have hd_c1 : ContDiffOn ℝ 1 (deriv g) U := hcomp_c1.congr (fun x hx ↦ hg_eq hx)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hU]
  exact ⟨hg_diff, fun h ↦ absurd h (by simp), hd_c1⟩

/-! ### Cases 1 and 2 (`γ ≤ 2`) -/

private theorem quadPoly_pos_of_lt_two {γ s : ℝ} (hγ : γ < 2) (hs : 0 ≤ s) :
    0 < s ^ 2 - γ * s + 1 := by
  by_cases hγ0 : γ ≤ 0
  · have : 0 ≤ -γ * s := mul_nonneg (neg_nonneg.mpr hγ0) hs
    nlinarith [sq_nonneg s]
  · push Not at hγ0
    have h1 : s ^ 2 - γ * s + 1 = (s - γ / 2) ^ 2 + (4 - γ ^ 2) / 4 := by ring
    have h2 : 0 < 4 - γ ^ 2 := by nlinarith
    rw [h1]
    positivity

private theorem quadPoly_pos_of_eq_two {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    0 < s ^ 2 - 2 * s + 1 := by
  have h1 : s ^ 2 - 2 * s + 1 = (1 - s) ^ 2 := by ring
  rw [h1]
  exact sq_pos_of_pos (sub_pos.mpr hs.2)

/-- `C^1` regularity of `(quadIntegrand j_x γ)⁻¹` away from zeros of `y` and `y^2 - γ y + 1`. -/
theorem quadIntegrand_inv_contDiffOn {j_x γ : ℝ} (hj : 0 < j_x) {V : Set ℝ}
    (hV_pos : ∀ y ∈ V, 0 < y) (hV_poly : ∀ y ∈ V, 0 < y ^ 2 - γ * y + 1) :
    ContDiffOn ℝ 1 (fun y ↦ (quadIntegrand j_x γ y)⁻¹) V := by
  let F : ℝ → ℝ := fun y ↦ Real.sqrt (2 * j_x * (y ^ 2 - γ * y + 1) / y)
  have heq : EqOn (fun y ↦ (quadIntegrand j_x γ y)⁻¹) F V := by
    intro y hy
    have _ := hV_pos y hy
    have _ := hV_poly y hy
    dsimp only [F]
    rw [quadIntegrand_def, ← Real.sqrt_inv, inv_div]
  have hF_c1 : ContDiffOn ℝ 1 F V := by
    have hrat : ContDiffOn ℝ 1 (fun z : ℝ ↦ 2 * j_x * (z ^ 2 - γ * z + 1) / z) V := by
      refine (contDiffOn_const.mul
        (((contDiffOn_id.pow 2).sub (contDiffOn_const.mul contDiffOn_id)).add
          contDiffOn_const)).div contDiffOn_id (fun z hz ↦ (hV_pos z hz).ne')
    refine hrat.sqrt (fun y hy ↦ ?_)
    exact div_ne_zero (mul_ne_zero (by positivity) (hV_poly y hy).ne') (hV_pos y hy).ne'
  exact hF_c1.congr heq

/-- Continuity of `quadTime j_x γ` on an interval `I ⊆ [0, ∞)` open on the right of `0`. -/
theorem quadTime_continuousOn {j_x γ : ℝ} {I : Set ℝ}
    (hj : 0 < j_x) (h0 : (0 : ℝ) ∈ I) (hI_conv : Convex ℝ I)
    (hI_nonneg : ∀ y ∈ I, 0 ≤ y) (hI_poly : ∀ y ∈ I, 0 < y ^ 2 - γ * y + 1)
    (hI_nhds0 : I ∈ 𝓝[≥] 0) (hI_nhds : ∀ y ∈ I \ {(0 : ℝ)}, I ∈ 𝓝 y) :
    ContinuousOn (quadTime j_x γ) I := by
  intro y₀ hy₀
  obtain ⟨b, hb_mem, hb_gt⟩ : ∃ b ∈ I, y₀ < b := by
    rcases eq_or_lt_of_le (hI_nonneg y₀ hy₀) with rfl | hy₀_pos
    · obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hI_nhds0
      exact ⟨δ / 2, hδ ⟨(half_pos hδ_pos).le, half_lt_self hδ_pos⟩, half_pos hδ_pos⟩
    · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp (hI_nhds y₀ ⟨hy₀, hy₀_pos.ne'⟩)
      refine ⟨y₀ + δ / 2, hδ ?_, by linarith⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
  have hIcc_sub : Icc 0 b ⊆ I := hI_conv.ordConnected.out h0 hb_mem
  have hint : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 b := by
    refine (quadIntegrand_continuousOn (fun s hs ↦ hI_poly s (hIcc_sub hs))
      hj).intervalIntegrable_of_Icc (hI_nonneg b hb_mem)
  have hcont : ContinuousOn (quadTime j_x γ) (Icc 0 b) := by
    change ContinuousOn (fun u ↦ ∫ s in (0 : ℝ)..u, quadIntegrand j_x γ s) (Icc 0 b)
    rw [← uIcc_of_le (hI_nonneg b hb_mem)]
    exact intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
  rcases eq_or_lt_of_le (hI_nonneg y₀ hy₀) with hy₀_zero | hy₀_pos
  · rw [← hy₀_zero]
    have hsub : Icc 0 b ∈ 𝓝[≥] 0 := Icc_mem_nhdsGE (by linarith [hy₀_zero, hb_gt])
    have hcont_ge : ContinuousWithinAt (quadTime j_x γ) (Ici 0) 0 :=
      (hcont 0 (left_mem_Icc.mpr (hI_nonneg b hb_mem))).mono_left (nhdsWithin_le_of_mem hsub)
    exact hcont_ge.mono (fun y hy ↦ hI_nonneg y hy)
  · exact (hcont.continuousAt (Icc_mem_nhds hy₀_pos hb_gt)).continuousWithinAt

/-- Strict monotonicity of `quadTime j_x γ` on a convex set `I ⊆ [0, ∞)` where
`y^2 - γ y + 1 > 0`. -/
theorem quadTime_strictMonoOn {j_x γ : ℝ} {I : Set ℝ}
    (hj : 0 < j_x) (h0 : (0 : ℝ) ∈ I) (hI_conv : Convex ℝ I)
    (hI_nonneg : ∀ y ∈ I, 0 ≤ y) (hI_poly : ∀ y ∈ I, 0 < y ^ 2 - γ * y + 1) :
    StrictMonoOn (quadTime j_x γ) I := by
  intro u hu v hv huv
  have hIcc_v : Icc 0 v ⊆ I := hI_conv.ordConnected.out h0 hv
  have hcont_v : ContinuousOn (quadIntegrand j_x γ) (Icc 0 v) :=
    quadIntegrand_continuousOn (fun s hs ↦ hI_poly s (hIcc_v hs)) hj
  have hint_0u : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 u :=
    (hcont_v.mono (Icc_subset_Icc_right huv.le)).intervalIntegrable_of_Icc (hI_nonneg u hu)
  have hint_uv : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume u v :=
    (hcont_v.mono (Icc_subset_Icc_left (hI_nonneg u hu))).intervalIntegrable_of_Icc huv.le
  have hdiff : quadTime j_x γ v - quadTime j_x γ u = ∫ s in u..v, quadIntegrand j_x γ s := by
    rw [quadTime_def, quadTime_def]
    linarith [intervalIntegral.integral_add_adjacent_intervals hint_0u hint_uv]
  have hmid_pos : 0 < (u + v) / 2 := by linarith [hI_nonneg u hu]
  have hmid_mem : (u + v) / 2 ∈ Icc u v := ⟨by linarith, by linarith⟩
  have hmid_I : (u + v) / 2 ∈ I := hIcc_v ⟨by linarith [hI_nonneg u hu], by linarith⟩
  have hpos_int : 0 < ∫ s in u..v, quadIntegrand j_x γ s := by
    refine intervalIntegral.integral_pos huv
      (hcont_v.mono (Icc_subset_Icc_left (hI_nonneg u hu))) (fun s _ ↦ ?_)
      ⟨(u + v) / 2, hmid_mem, quadIntegrand_pos hj hmid_pos (hI_poly _ hmid_I)⟩
    rw [quadIntegrand_def]
    exact Real.sqrt_nonneg _
  linarith

private theorem isEffectivePotentialIVP_of_quadTime {j_x γ : ℝ} {I : Set ℝ}
    (hj : 0 < j_x) (h0 : (0 : ℝ) ∈ I) (hI_conv : Convex ℝ I)
    (hI_nonneg : ∀ y ∈ I, 0 ≤ y) (hI_poly : ∀ y ∈ I, 0 < y ^ 2 - γ * y + 1)
    (hI_nhds0 : I ∈ 𝓝[≥] 0) (hI_nhds : ∀ y ∈ I \ {(0 : ℝ)}, I ∈ 𝓝 y)
    (hsurj : SurjOn (quadTime j_x γ) I (Ici 0)) :
    let Y := Function.invFunOn (quadTime j_x γ) I
    let D := fun x ↦ Y x ^ 2
    IsEffectivePotentialIVP j_x γ D ∧
      (∀ x ∈ Ici 0, Y x ∈ I ∧ quadTime j_x γ (Y x) = x) ∧ StrictMonoOn Y (Ici 0) := by
  intro Y D
  have hT_mono : StrictMonoOn (quadTime j_x γ) I :=
    quadTime_strictMonoOn hj h0 hI_conv hI_nonneg hI_poly
  have hT0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
  have hT_map : MapsTo (quadTime j_x γ) I (Ici 0) := by
    intro y hy
    rcases eq_or_lt_of_le (hI_nonneg y hy) with rfl | hy_pos
    · simp [hT0]
    · exact (hT0 ▸ hT_mono h0 hy hy_pos).le
  have hY_prop : ∀ x ∈ Ici 0, Y x ∈ I ∧ quadTime j_x γ (Y x) = x :=
    fun x hx ↦ ⟨Function.invFunOn_mem (hsurj hx), Function.invFunOn_eq (hsurj hx)⟩
  have hY_mono : StrictMonoOn Y (Ici 0) := invFunOn_strictMonoOn hT_mono hsurj
  have hY0 : Y 0 = 0 := by
    have h := hT_mono.injOn.leftInvOn_invFunOn h0
    simpa [hT0] using h
  have hY_pos : ∀ x ∈ Ioi 0, 0 < Y x := by
    intro x hx
    rw [← hY0]
    exact hY_mono self_mem_Ici (Ioi_subset_Ici_self hx) hx
  let V := interior I ∩ Ioi 0
  have hV_open : IsOpen V := isOpen_interior.inter isOpen_Ioi
  have hVs : V ⊆ I := inter_subset_left.trans interior_subset
  have hY_maps_V : MapsTo Y (Ioi 0) V := by
    intro x hx
    have hx_mem : Y x ∈ I := (hY_prop x hx.le).1
    have hx_pos : 0 < Y x := hY_pos x hx
    exact ⟨mem_interior_iff_mem_nhds.mpr (hI_nhds (Y x) ⟨hx_mem, hx_pos.ne'⟩), hx_pos⟩
  have hT_deriv_V : ∀ y ∈ V, HasDerivAt (quadTime j_x γ) (quadIntegrand j_x γ y) y := by
    intro y hy
    have hy_I : y ∈ I := hVs hy
    have hIcc_y : Icc 0 y ⊆ I := hI_conv.ordConnected.out h0 hy_I
    exact quadTime_hasDerivAt hj hy.2.le (fun s hs ↦ hI_poly s (hIcc_y hs)) hy.2
  have hg_ne_V : ∀ y ∈ V, quadIntegrand j_x γ y ≠ 0 :=
    fun y hy ↦ (quadIntegrand_pos hj hy.2 (hI_poly y (hVs hy))).ne'
  have hg_c1_V : ContDiffOn ℝ 1 (fun y ↦ (quadIntegrand j_x γ y)⁻¹) V :=
    quadIntegrand_inv_contDiffOn hj (fun _ hy ↦ hy.2) (fun y hy ↦ hI_poly y (hVs hy))
  have hY_c2 : ContDiffOn ℝ 2 Y (Ioi 0) :=
    invFunOn_contDiffOn_two isOpen_Ioi hV_open Ioi_subset_Ici_self hVs hT_mono hT_map hsurj
      hY_maps_V hT_deriv_V hg_ne_V hg_c1_V
  have hD_c2 : ContDiffOn ℝ 2 D (Ioi 0) := hY_c2.pow 2
  have hD0 : D 0 = 0 := by simp [D, hY0]
  have hD_pos : ∀ x ∈ Ioi 0, 0 < D x := fun x hx ↦ sq_pos_of_pos (hY_pos x hx)
  have hY_deriv : ∀ x ∈ Ioi 0, HasDerivAt Y (1 / quadIntegrand j_x γ (Y x)) x := by
    intro x hx
    have hx_V : Y x ∈ V := hY_maps_V hx
    have hmem : Ici (0 : ℝ) ∈ 𝓝 x := mem_of_superset (isOpen_Ioi.mem_nhds hx) Ioi_subset_Ici_self
    have h := invFunOn_hasDerivAt hT_mono hT_map hsurj hmem
      (mem_of_superset (hV_open.mem_nhds hx_V) hVs) (hT_deriv_V (Y x) hx_V) (hg_ne_V (Y x) hx_V)
    simpa [one_div] using h
  have hD_deriv_eq : ∀ x ∈ Ioi 0,
      deriv D x = 2 * Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)) := by
    intro x hx
    have hx_V : Y x ∈ V := hY_maps_V hx
    have hYx_pos : 0 < Y x := hx_V.2
    have hq_pos : 0 < Y x ^ 2 - γ * Y x + 1 := hI_poly (Y x) (hVs hx_V)
    have hDd : HasDerivAt D (2 * Y x * (1 / quadIntegrand j_x γ (Y x))) x := by
      convert (hY_deriv x hx).fun_pow 2 using 1
      ring
    rw [hDd.deriv, quadIntegrand_def]
    rw [one_div, ← Real.sqrt_inv, inv_div]
    have hsq_eq : Y x * Real.sqrt (2 * j_x * (Y x ^ 2 - γ * Y x + 1) / Y x) =
        Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)) := by
      nth_rw 1 [← Real.sqrt_sq hYx_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      have hne : Y x ≠ 0 := hYx_pos.ne'
      field_simp [hne]
    rw [mul_assoc, hsq_eq]
  have hY_cont_Ici : ContinuousOn Y (Ici 0) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · refine hY_mono.continuousWithinAt_right_of_image_mem_nhdsWithin self_mem_nhdsWithin ?_
      rw [invFunOn_image_eq hT_map hsurj hT_mono.injOn, hY0]
      exact hI_nhds0
    · exact (invFunOn_continuousAt hT_mono hT_map hsurj
        (mem_of_superset (isOpen_Ioi.mem_nhds hx_pos) Ioi_subset_Ici_self)
        (mem_of_superset (hV_open.mem_nhds (hY_maps_V hx_pos)) hVs)).continuousWithinAt
  have hD_cont_Ici : ContinuousOn D (Ici 0) := hY_cont_Ici.pow 2
  have hDd_lim : Tendsto (deriv D) (𝓝[>] 0) (𝓝 0) := by
    have hlim_Y : Tendsto Y (𝓝[>] 0) (𝓝 0) := by
      have h1 := (hY_cont_Ici 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      rwa [hY0] at h1
    have hcont_rhs : Continuous fun y : ℝ ↦
        2 * Real.sqrt (2 * j_x * y * (y ^ 2 - γ * y + 1)) := by
      fun_prop
    have hlim_rhs : Tendsto (fun x ↦ 2 * Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have hcomp : Tendsto (fun x ↦ 2 * Real.sqrt (2 * j_x * Y x * (Y x ^ 2 - γ * Y x + 1)))
          (𝓝[>] 0) (𝓝 (2 * Real.sqrt (2 * j_x * 0 * (0 ^ 2 - γ * 0 + 1)))) :=
        hcont_rhs.continuousAt.tendsto.comp hlim_Y
      simpa only [mul_zero, zero_mul, Real.sqrt_zero] using hcomp
    refine hlim_rhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hD_deriv_eq x hx).symm
  have hD_diff_Ioi : DifferentiableOn ℝ D (Ioi 0) := hD_c2.differentiableOn (by norm_num)
  have hD_hasDeriv0 : HasDerivWithinAt D 0 (Ici 0) 0 :=
    hasDerivWithinAt_Ici_of_tendsto_deriv hD_diff_Ioi
      ((hD_cont_Ici 0 self_mem_Ici).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      self_mem_nhdsWithin hDd_lim
  have hD_d0 : derivWithin D (Ici 0) 0 = 0 :=
    hD_hasDeriv0.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
  have hD_c1 : ContDiffOn ℝ 1 D (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · exact hD_hasDeriv0.differentiableWithinAt
      · exact (hD_diff_Ioi x hx_pos).differentiableAt
          (isOpen_Ioi.mem_nhds hx_pos) |>.differentiableWithinAt
    · intro x hx
      have hd_eq : EqOn (derivWithin D (Ici 0)) (deriv D) (Ioi 0) := fun z hz ↦
        derivWithin_of_mem_nhds (mem_of_superset (isOpen_Ioi.mem_nhds hz) Ioi_subset_Ici_self)
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hD_d0]
        exact hDd_lim.congr' (eventually_of_mem self_mem_nhdsWithin (fun z hz ↦ (hd_eq hz).symm))
      · exact ((hD_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt
          (isOpen_Ioi.mem_nhds hx_pos)).continuousWithinAt.congr_of_eventuallyEq
          (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos)) hd_eq)
          (hd_eq hx_pos)
  have hD_ode : ∀ x ∈ Ioi 0,
      deriv (deriv D) x = j_x * (6 * Real.sqrt (D x) + 2 / Real.sqrt (D x) - 4 * γ) := by
    intro x hx
    have hx_V : Y x ∈ V := hY_maps_V hx
    have hYx_pos : 0 < Y x := hx_V.2
    have hq_pos : 0 < Y x ^ 2 - γ * Y x + 1 := hI_poly (Y x) (hVs hx_V)
    have hY1 : HasDerivAt Y (deriv Y x) x :=
      ((hY_c2.differentiableOn (by norm_num)).differentiableAt
        (isOpen_Ioi.mem_nhds hx)).hasDerivAt
    let q3 : ℝ → ℝ := fun y ↦ 2 * j_x * y * (y ^ 2 - γ * y + 1)
    have hq3_pos : 0 < q3 (Y x) :=
      mul_pos (mul_pos (mul_pos two_pos hj) hYx_pos) hq_pos
    have hY_d_eq : deriv Y x = Real.sqrt (q3 (Y x)) / Y x := by
      have hd1 := (hY_deriv x hx).deriv
      rw [hd1, one_div, quadIntegrand_def, ← Real.sqrt_inv, inv_div]
      have h_eq : 2 * j_x * (Y x ^ 2 - γ * Y x + 1) / Y x = q3 (Y x) / Y x ^ 2 := by
        have hne : Y x ≠ 0 := hYx_pos.ne'
        dsimp only [q3]
        field_simp [hne]
      rw [h_eq, Real.sqrt_div hq3_pos.le, Real.sqrt_sq hYx_pos.le]
    have hq3_d : HasDerivAt q3 (2 * j_x * (3 * Y x ^ 2 - 2 * γ * Y x + 1)) (Y x) := by
      have hd_poly : HasDerivAt (fun y : ℝ ↦ 2 * j_x * y * (y ^ 2 - γ * y + 1))
          ((2 * j_x * 1) * (Y x ^ 2 - γ * Y x + 1) +
            2 * j_x * Y x * (2 * Y x - γ * 1)) (Y x) := by
        convert ((hasDerivAt_id' (Y x)).const_mul (2 * j_x)).fun_mul
          (((hasDerivAt_pow 2 (Y x)).fun_sub
            ((hasDerivAt_id' (Y x)).const_mul γ)).add_const 1) using 1
        norm_num
      convert hd_poly using 1
      ring
    have hcomp_d : HasDerivAt (fun t ↦ 2 * Real.sqrt (q3 (Y t)))
        (2 * ((2 * j_x * (3 * Y x ^ 2 - 2 * γ * Y x + 1) * deriv Y x) /
          (2 * Real.sqrt (q3 (Y x))))) x :=
      ((hq3_d.comp x hY1).sqrt hq3_pos.ne').const_mul 2
    have heq_d : (fun t ↦ 2 * Real.sqrt (q3 (Y t))) =ᶠ[𝓝 x] deriv D := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hD_deriv_eq t ht).symm
    have hdd := (hcomp_d.congr_of_eventuallyEq heq_d.symm).deriv
    rw [hdd, hY_d_eq]
    have hsqrt_D : Real.sqrt (D x) = Y x := Real.sqrt_sq hYx_pos.le
    rw [hsqrt_D]
    have hsq_ne : Real.sqrt (q3 (Y x)) ≠ 0 := (Real.sqrt_pos.mpr hq3_pos).ne'
    have hY_ne : Y x ≠ 0 := hYx_pos.ne'
    change 2 * (2 * j_x * (3 * Y x ^ 2 - 2 * γ * Y x + 1) *
        (Real.sqrt (q3 (Y x)) / Y x) / (2 * Real.sqrt (q3 (Y x)))) =
      j_x * (6 * Y x + 2 / Y x - 4 * γ)
    field_simp [hsq_ne, hY_ne]
    ring
  exact ⟨⟨hD_c1, hD_c2, hD0, hD_d0, hD_pos, hD_ode⟩, hY_prop, hY_mono⟩

private theorem quadTime_ge_of_lt_two {j_x γ y : ℝ} (hj : 0 < j_x) (hγ : γ < 2) (hy : 1 ≤ y) :
    (1 / Real.sqrt (2 * j_x * (2 + |γ|))) * (2 * Real.sqrt y - 2) ≤ quadTime j_x γ y := by
  let C := 2 + |γ|
  have hC_pos : 0 < C := by positivity
  let c₀ := 1 / Real.sqrt (2 * j_x * C)
  have hc₀_pos : 0 < c₀ := by positivity
  have hcont : ContinuousOn (quadIntegrand j_x γ) (Icc 0 y) :=
    quadIntegrand_continuousOn (fun s hs ↦ quadPoly_pos_of_lt_two hγ hs.1) hj
  have hint01 : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 0 1 :=
    (hcont.mono (Icc_subset_Icc_right hy)).intervalIntegrable_of_Icc zero_le_one
  have hint1y : IntervalIntegrable (quadIntegrand j_x γ) MeasureTheory.volume 1 y :=
    (hcont.mono (Icc_subset_Icc_left zero_le_one)).intervalIntegrable_of_Icc hy
  have hsplit : quadTime j_x γ y =
      (∫ s in (0 : ℝ)..1, quadIntegrand j_x γ s) + ∫ s in (1 : ℝ)..y, quadIntegrand j_x γ s := by
    rw [quadTime_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hint01 hint1y).symm
  have h01_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, quadIntegrand j_x γ s := by
    refine intervalIntegral.integral_nonneg zero_le_one (fun s _ ↦ ?_)
    rw [quadIntegrand_def]
    exact Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Icc (1 : ℝ) y, c₀ * (1 / Real.sqrt s) ≤ quadIntegrand j_x γ s := by
    intro s hs
    have hs1 : 1 ≤ s := hs.1
    have hs_pos : 0 < s := by linarith
    have hq_pos : 0 < s ^ 2 - γ * s + 1 := quadPoly_pos_of_lt_two hγ hs_pos.le
    have hq_le : s ^ 2 - γ * s + 1 ≤ C * s ^ 2 := by
      have h_abs : -γ * s ≤ |γ| * s := mul_le_mul_of_nonneg_right (neg_le_abs γ) hs_pos.le
      have h_s : s ≤ s ^ 2 := le_self_pow₀ hs1 two_ne_zero
      have h_1 : (1 : ℝ) ≤ s ^ 2 := one_le_pow₀ hs1
      have h_abs_sq : |γ| * s ≤ |γ| * s ^ 2 := mul_le_mul_of_nonneg_left h_s (abs_nonneg γ)
      dsimp only [C]
      nlinarith
    have hfrac : 1 / (2 * j_x * C * s) ≤ s / (2 * j_x * (s ^ 2 - γ * s + 1)) := by
      have h1 : 2 * j_x * (s ^ 2 - γ * s + 1) ≤ 2 * j_x * (C * s ^ 2) := by
        gcongr
      have h2 : s / (2 * j_x * (C * s ^ 2)) ≤ s / (2 * j_x * (s ^ 2 - γ * s + 1)) := by
        exact div_le_div_of_nonneg_left hs_pos.le (by positivity) h1
      have h3 : 1 / (2 * j_x * C * s) = s / (2 * j_x * (C * s ^ 2)) := by
        field_simp [hs_pos.ne']
      linarith
    have hsq := Real.sqrt_le_sqrt hfrac
    have hleft : Real.sqrt (1 / (2 * j_x * C * s)) = c₀ * (1 / Real.sqrt s) := by
      have hdiv : (1 : ℝ) / (2 * j_x * C * s) = (1 / (2 * j_x * C)) * (1 / s) := by
        field_simp
      rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_div zero_le_one, Real.sqrt_one]
    rw [quadIntegrand_def]
    linarith [hsq, hleft]
  have hlow_cont : ContinuousOn (fun s ↦ c₀ * (1 / Real.sqrt s)) (Icc 1 y) := by
    refine continuousOn_const.mul (continuousOn_const.div Real.continuous_sqrt.continuousOn ?_)
    intro s hs
    exact (Real.sqrt_pos.mpr (by linarith [hs.1])).ne'
  have hlow_int : IntervalIntegrable (fun s ↦ c₀ * (1 / Real.sqrt s)) MeasureTheory.volume 1 y :=
    hlow_cont.intervalIntegrable_of_Icc hy
  have hmono_int := intervalIntegral.integral_mono_on hy hlow_int hint1y hbound
  have heval : ∫ s in (1 : ℝ)..y, c₀ * (1 / Real.sqrt s) = c₀ * (2 * Real.sqrt y - 2) := by
    have hderiv : ∀ s ∈ uIcc 1 y, HasDerivAt (fun t ↦ c₀ * (2 * Real.sqrt t))
        (c₀ * (1 / Real.sqrt s)) s := by
      intro s hs
      rw [uIcc_of_le hy] at hs
      have hs_pos : 0 < s := by linarith [hs.1]
      have hd : HasDerivAt (fun t ↦ c₀ * (2 * Real.sqrt t))
          (c₀ * (2 * (1 / (2 * Real.sqrt s)))) s := by
        simpa only [id_eq] using (((hasDerivAt_id s).sqrt hs_pos.ne').const_mul 2).const_mul c₀
      convert hd using 1
      have hsq_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
      field_simp [hsq_ne]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlow_int]
    norm_num
    ring
  linarith [hsplit, h01_nonneg, hmono_int, heval]

private theorem quadTime_ge_of_eq_two {j_x y : ℝ} (hj : 0 < j_x) (hy : y ∈ Ico (1 / 2 : ℝ) 1) :
    (1 / (2 * Real.sqrt j_x)) * (-Real.log (1 - y) + Real.log (1 / 2)) ≤ quadTime j_x 2 y := by
  let c₁ := 1 / (2 * Real.sqrt j_x)
  have hc₁_pos : 0 < c₁ := by positivity
  have hIcc_sub : Icc (0 : ℝ) y ⊆ Ico 0 1 := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hy.2⟩
  have hcont : ContinuousOn (quadIntegrand j_x 2) (Icc 0 y) :=
    quadIntegrand_continuousOn (fun s hs ↦ quadPoly_pos_of_eq_two (hIcc_sub hs)) hj
  have hint0 : IntervalIntegrable (quadIntegrand j_x 2) MeasureTheory.volume 0 (1 / 2) :=
    (hcont.mono (Icc_subset_Icc_right hy.1)).intervalIntegrable_of_Icc (by norm_num)
  have hint1 : IntervalIntegrable (quadIntegrand j_x 2) MeasureTheory.volume (1 / 2) y :=
    (hcont.mono (Icc_subset_Icc_left (by norm_num))).intervalIntegrable_of_Icc hy.1
  have hsplit : quadTime j_x 2 y =
      (∫ s in (0 : ℝ)..(1 / 2), quadIntegrand j_x 2 s) +
        ∫ s in (1 / 2 : ℝ)..y, quadIntegrand j_x 2 s := by
    rw [quadTime_def]
    exact (intervalIntegral.integral_add_adjacent_intervals hint0 hint1).symm
  have h0_nonneg : 0 ≤ ∫ s in (0 : ℝ)..(1 / 2), quadIntegrand j_x 2 s := by
    refine intervalIntegral.integral_nonneg (by norm_num) (fun s _ ↦ ?_)
    rw [quadIntegrand_def]
    exact Real.sqrt_nonneg _
  have hbound : ∀ s ∈ Icc (1 / 2 : ℝ) y, c₁ / (1 - s) ≤ quadIntegrand j_x 2 s := by
    intro s hs
    have hs_lt : s < 1 := hs.2.trans_lt hy.2
    have h1s : 0 < 1 - s := sub_pos.mpr hs_lt
    have hfrac : 1 / (4 * j_x * (1 - s) ^ 2) ≤ s / (2 * j_x * (s ^ 2 - 2 * s + 1)) := by
      rw [show s ^ 2 - 2 * s + 1 = (1 - s) ^ 2 by ring]
      have hnum : (1 / 2 : ℝ) ≤ s := hs.1
      have h1 : (1 / 2 : ℝ) / (2 * j_x * (1 - s) ^ 2) ≤ s / (2 * j_x * (1 - s) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      have h2 : 1 / (4 * j_x * (1 - s) ^ 2) = (1 / 2) / (2 * j_x * (1 - s) ^ 2) := by
        field_simp
        ring
      linarith
    have hsq := Real.sqrt_le_sqrt hfrac
    have hleft : Real.sqrt (1 / (4 * j_x * (1 - s) ^ 2)) = c₁ / (1 - s) := by
      have h4 : 4 * j_x * (1 - s) ^ 2 = (2 * Real.sqrt j_x * (1 - s)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hj.le]
        ring
      rw [h4, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq (by positivity)]
      dsimp only [c₁]
      field_simp
    rw [quadIntegrand_def]
    linarith [hsq, hleft]
  have hlow_cont : ContinuousOn (fun s ↦ c₁ / (1 - s)) (Icc (1 / 2) y) := by
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun s hs ↦ ?_)
    linarith [hs.2, hy.2]
  have hlow_int : IntervalIntegrable (fun s ↦ c₁ / (1 - s)) MeasureTheory.volume (1 / 2) y :=
    hlow_cont.intervalIntegrable_of_Icc hy.1
  have hmono_int := intervalIntegral.integral_mono_on hy.1 hlow_int hint1 hbound
  have heval : ∫ s in (1 / 2 : ℝ)..y, c₁ / (1 - s) =
      c₁ * (-Real.log (1 - y) + Real.log (1 / 2)) := by
    have hderiv : ∀ s ∈ uIcc (1 / 2) y, HasDerivAt (fun t ↦ c₁ * (-Real.log (1 - t)))
        (c₁ / (1 - s)) s := by
      intro s hs
      rw [uIcc_of_le hy.1] at hs
      have h1s : 1 - s ≠ 0 := by linarith [hs.2, hy.2]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := by
        simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
      have hd2 := ((hd1.log h1s).neg).const_mul c₁
      convert hd2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlow_int]
    norm_num
    ring
  linarith [hsplit, h0_nonneg, hmono_int, heval]

/-- Existence and divergence `D(x) → ∞` as `x → ∞` for Case 1 (`γ < 2`) of `\eqref{DU}`. -/
theorem case1_effectivePotential_exists {j_x γ : ℝ} (hj : 0 < j_x) (hγ : γ < 2) :
    ∃ D : ℝ → ℝ, IsEffectivePotentialIVP j_x γ D ∧ Tendsto D atTop atTop := by
  have hsurj : SurjOn (quadTime j_x γ) (Ici 0) (Ici 0) := by
    intro x hx
    let c₀ := 1 / Real.sqrt (2 * j_x * (2 + |γ|))
    have hc₀_pos : 0 < c₀ := by positivity
    let y := max 1 (((x / c₀ + 2) / 2) ^ 2)
    have hy1 : 1 ≤ y := le_max_left _ _
    have hy_sq : ((x / c₀ + 2) / 2) ^ 2 ≤ y := le_max_right _ _
    have hy_rt : (x / c₀ + 2) / 2 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le hy_sq
    have hTx : x ≤ quadTime j_x γ y := by
      have h1 := quadTime_ge_of_lt_two hj hγ hy1
      have h2 : x ≤ c₀ * (2 * Real.sqrt y - 2) := by
        have hx0 : x / c₀ ≤ 2 * Real.sqrt y - 2 := by linarith
        have h3 := mul_le_mul_of_nonneg_left hx0 hc₀_pos.le
        rwa [mul_div_cancel₀ _ hc₀_pos.ne'] at h3
      exact h2.trans h1
    have hT0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
    have hcont : ContinuousOn (quadTime j_x γ) (Icc 0 y) :=
      (quadTime_continuousOn hj self_mem_Ici (convex_Ici 0) (fun _ h ↦ h)
        (fun s hs ↦ quadPoly_pos_of_lt_two hγ hs) self_mem_nhdsWithin
        (fun _ hy ↦ mem_of_superset (isOpen_Ioi.mem_nhds (lt_of_le_of_ne hy.1 (Ne.symm hy.2)))
          Ioi_subset_Ici_self)).mono (fun _ hs ↦ hs.1)
    obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ y) hcont
      (by rw [hT0]; exact ⟨hx, hTx⟩)
    exact ⟨z, hz.1, hz_eq⟩
  obtain ⟨hIVP, hY_prop, hY_mono⟩ := isEffectivePotentialIVP_of_quadTime hj self_mem_Ici
    (convex_Ici 0) (fun _ h ↦ h) (fun s hs ↦ quadPoly_pos_of_lt_two hγ hs) self_mem_nhdsWithin
    (fun _ hy ↦ mem_of_superset (isOpen_Ioi.mem_nhds (lt_of_le_of_ne hy.1 (Ne.symm hy.2)))
      Ioi_subset_Ici_self) hsurj
  refine ⟨_, hIVP, ?_⟩
  rw [tendsto_atTop_atTop]
  intro M
  let y := Real.sqrt (max M 0) + 1
  have hy_pos : 0 ≤ y := by positivity
  let X := quadTime j_x γ y
  have hX_nn : 0 ≤ X := by
    have hT_mono := quadTime_strictMonoOn hj self_mem_Ici (convex_Ici 0) (fun _ h ↦ h)
      (fun s hs ↦ quadPoly_pos_of_lt_two hγ hs)
    have hT0 : quadTime j_x γ 0 = 0 := by simp [quadTime_def]
    exact (hT0 ▸ hT_mono.monotoneOn self_mem_Ici hy_pos hy_pos)
  refine ⟨X, fun x hx ↦ ?_⟩
  have hY_X : Function.invFunOn (quadTime j_x γ) (Ici 0) X = y := by
    have hT_mono := quadTime_strictMonoOn hj self_mem_Ici (convex_Ici 0) (fun _ h ↦ h)
      (fun s hs ↦ quadPoly_pos_of_lt_two hγ hs)
    exact hT_mono.injOn.leftInvOn_invFunOn hy_pos
  have hYx : y ≤ Function.invFunOn (quadTime j_x γ) (Ici 0) x := by
    rw [← hY_X]
    exact hY_mono.monotoneOn hX_nn (hX_nn.trans hx) hx
  have hy_sq : max M 0 ≤ y ^ 2 := by
    have h1 : Real.sqrt (max M 0) ≤ y := by linarith
    have h2 : max M 0 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (le_max_right M 0)] at this
    exact h2
  have hD_ge : y ^ 2 ≤ (Function.invFunOn (quadTime j_x γ) (Ici 0) x) ^ 2 :=
    pow_le_pow_left₀ hy_pos hYx 2
  exact (le_max_left M 0).trans (hy_sq.trans hD_ge)

private theorem exists_quadTime_ge_of_eq_two {j_x : ℝ} (hj : 0 < j_x) (M : ℝ) :
    ∃ y ∈ Ico (1 / 2 : ℝ) 1, M ≤ quadTime j_x 2 y := by
  let c₁ := 1 / (2 * Real.sqrt j_x)
  have hc₁_pos : 0 < c₁ := by positivity
  let K := max 0 (M / c₁ - Real.log (1 / 2))
  let y := 1 - (1 / 2) * Real.exp (-K)
  have hexp_pos : 0 < Real.exp (-K) := Real.exp_pos (-K)
  have hexp_le : Real.exp (-K) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_max_left 0 (M / c₁ - Real.log (1 / 2))])
  have hy_mem : y ∈ Ico (1 / 2 : ℝ) 1 := ⟨by dsimp only [y]; linarith, by dsimp only [y]; linarith⟩
  have h1y : 1 - y = (1 / 2) * Real.exp (-K) := by dsimp only [y]; ring
  have hlog : -Real.log (1 - y) + Real.log (1 / 2) = K := by
    rw [h1y, Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp]
    ring
  have hge := quadTime_ge_of_eq_two hj hy_mem
  rw [hlog] at hge
  have hMc : M ≤ c₁ * K := by
    have h1 : M / c₁ - Real.log (1 / 2) ≤ K := le_max_right _ _
    have hlog_neg : Real.log (1 / 2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    have h3 : M / c₁ ≤ K := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hc₁_pos.le
    rwa [mul_div_cancel₀ _ hc₁_pos.ne'] at h4
  exact ⟨y, hy_mem, hMc.trans hge⟩

/-- Existence and convergence `D(x) → 1` as `x → ∞` for Case 2 (`γ = 2`) of `\eqref{DU}`. -/
theorem case2_effectivePotential_exists {j_x : ℝ} (hj : 0 < j_x) :
    ∃ D : ℝ → ℝ, IsEffectivePotentialIVP j_x 2 D ∧ Tendsto D atTop (𝓝 1) := by
  have hsurj : SurjOn (quadTime j_x 2) (Ico 0 1) (Ici 0) := by
    intro x hx
    obtain ⟨y, hy_mem, hy_ge⟩ := exists_quadTime_ge_of_eq_two hj x
    have hIcc : Icc 0 y ⊆ Ico 0 1 := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hy_mem.2⟩
    have hcont : ContinuousOn (quadTime j_x 2) (Icc 0 y) :=
      (quadTime_continuousOn hj (left_mem_Ico.mpr zero_lt_one) (convex_Ico 0 1) (fun _ h ↦ h.1)
        (fun _ hs ↦ quadPoly_pos_of_eq_two hs) (Ico_mem_nhdsGE zero_lt_one)
        (fun _ hy ↦ mem_of_superset
          (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hy.2), hy.1.2⟩)
          Ioo_subset_Ico_self)).mono hIcc
    have hT0 : quadTime j_x 2 0 = 0 := by simp [quadTime_def]
    obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc (by linarith [hy_mem.1] : (0 : ℝ) ≤ y) hcont
      (by rw [hT0]; exact ⟨hx, hy_ge⟩)
    exact ⟨z, hIcc hz, hz_eq⟩
  obtain ⟨hIVP, hY_prop, hY_mono⟩ := isEffectivePotentialIVP_of_quadTime hj
    (left_mem_Ico.mpr zero_lt_one) (convex_Ico 0 1) (fun _ h ↦ h.1)
    (fun _ hs ↦ quadPoly_pos_of_eq_two hs) (Ico_mem_nhdsGE zero_lt_one)
    (fun _ hy ↦ mem_of_superset
      (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hy.2), hy.1.2⟩)
      Ioo_subset_Ico_self) hsurj
  refine ⟨_, hIVP, ?_⟩
  let Y := Function.invFunOn (quadTime j_x 2) (Ico 0 1)
  have hY_lim : Tendsto Y atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_le : δ ≤ 1 / 2 := min_le_right _ _
    let y := 1 - δ
    have hy_mem : y ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    let X := quadTime j_x 2 y
    have hX_nn : 0 ≤ X := by
      have hT_mono := quadTime_strictMonoOn hj (left_mem_Ico.mpr zero_lt_one) (convex_Ico 0 1)
        (fun _ h ↦ h.1) (fun _ hs ↦ quadPoly_pos_of_eq_two hs)
      have hT0 : quadTime j_x 2 0 = 0 := by simp [quadTime_def]
      exact hT0 ▸ hT_mono.monotoneOn (left_mem_Ico.mpr zero_lt_one) hy_mem hy_mem.1
    have hYX : Y X = y := by
      have hT_mono := quadTime_strictMonoOn hj (left_mem_Ico.mpr zero_lt_one) (convex_Ico 0 1)
        (fun _ h ↦ h.1) (fun _ hs ↦ quadPoly_pos_of_eq_two hs)
      exact hT_mono.injOn.leftInvOn_invFunOn hy_mem
    refine ⟨X, fun x hx ↦ ?_⟩
    have hx_nn : 0 ≤ x := hX_nn.trans hx
    have hY_ge : y ≤ Y x := by
      rw [← hYX]
      exact hY_mono.monotoneOn hX_nn hx_nn hx
    have hY_lt : Y x < 1 := (hY_prop x hx_nn).1.2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (ε / 2) (1 / 2)]
  have hsq_lim : Tendsto (fun x ↦ Y x ^ 2) atTop (𝓝 1) := by
    simpa only [one_pow] using hY_lim.pow 2
  exact hsq_lim

/-- Uniqueness on `[0, ∞)` of positive solutions to `\eqref{DU}` for `γ ≤ 2`. -/
theorem eqOn_Ici_of_isEffectivePotentialIVP {j_x γ : ℝ} (hj : 0 < j_x) (hγ : γ ≤ 2)
    {D₁ D₂ : ℝ → ℝ} (h₁ : IsEffectivePotentialIVP j_x γ D₁)
    (h₂ : IsEffectivePotentialIVP j_x γ D₂) : EqOn D₁ D₂ (Ici 0) := by
  have hquad : ∀ D, IsEffectivePotentialIVP j_x γ D →
      ∀ x ∈ Ioi 0, quadTime j_x γ (Real.sqrt (D x)) = x ∧
        (γ = 2 → Real.sqrt (D x) < 1) := by
    intro D hD x hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hb_pos : 0 < x + 1 := by linarith
    have hC1 : ContDiffOn ℝ 1 D (Ico 0 (x + 1)) := hD.1.mono Ico_subset_Ici_self
    have hC2 : ContDiffOn ℝ 2 D (Ioo 0 (x + 1)) := hD.2.1.mono Ioo_subset_Ioi_self
    have hpos : ∀ t ∈ Ioo 0 (x + 1), 0 < D t := fun t ht ↦ hD.2.2.2.2.1 t ht.1
    have hode : ∀ t ∈ Ioo 0 (x + 1),
        deriv (deriv D) t = j_x * (6 * Real.sqrt (D t) + 2 / Real.sqrt (D t) - 4 * γ) :=
      fun t ht ↦ hD.2.2.2.2.2 t ht.1
    rcases lt_or_eq_of_le hγ with hγ_lt | rfl
    · have hq : ∀ t ∈ Ioo 0 (x + 1), 0 < Real.sqrt (D t) ^ 2 - γ * Real.sqrt (D t) + 1 :=
        fun t _ ↦ quadPoly_pos_of_lt_two hγ_lt (Real.sqrt_nonneg _)
      have hdp := deriv_pos_of_quadPoly_pos hj hb_pos le_rfl hC1 hC2 hD.2.2.1 hD.2.2.2.1
        hpos hode hq
      have hqt := quadrature_eq_of_deriv_pos hj hb_pos le_rfl hC1 hC2 hD.2.2.1 hD.2.2.2.1
        hpos hode hdp hq x ⟨hx, by linarith⟩
      exact ⟨hqt, fun h ↦ absurd h hγ_lt.ne⟩
    · have hlt1 : ∀ z ∈ Ioi 0, Real.sqrt (D z) < 1 := by
        by_contra hnot
        push Not at hnot
        let S : Set ℝ := {z ∈ Ioi 0 | 1 ≤ Real.sqrt (D z)}
        obtain ⟨z₀, hz₀⟩ := hnot
        have hS_ne : S.Nonempty := ⟨z₀, hz₀.1, hz₀.2⟩
        let c := sInf S
        have hc_pos : 0 < c := by
          have hcont0 : ContinuousWithinAt D (Ici 0) 0 := hD.1.continuousOn 0 self_mem_Ici
          have hlim0 : Tendsto D (𝓝[>] 0) (𝓝 0) := by
            have h1 := hcont0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
            rwa [hD.2.2.1] at h1
          obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
            (hlim0 (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
          have hle_c : δ ≤ c := by
            refine le_csInf hS_ne (fun z hz ↦ ?_)
            by_contra hlt
            push Not at hlt
            have hz_lt : D z < 1 / 4 := hδ ⟨hz.1, hlt.le⟩
            have hsq : Real.sqrt (D z) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
            linarith [hz.2]
          linarith [mem_Ioi.mp hδ_pos]
        have hc_mem : ∀ t ∈ Ioo 0 c, Real.sqrt (D t) < 1 := by
          intro t ht
          by_contra hge
          push Not at hge
          exact absurd (csInf_le (⟨0, fun _ hz ↦ hz.1.le⟩ : BddBelow S) ⟨ht.1, hge⟩)
            (not_le_of_gt ht.2)
        have hc_le : c + 1 > 0 := by linarith
        have hq_c : ∀ t ∈ Ioo 0 c, 0 < Real.sqrt (D t) ^ 2 - 2 * Real.sqrt (D t) + 1 :=
          fun t ht ↦ quadPoly_pos_of_eq_two ⟨Real.sqrt_nonneg _, hc_mem t ht⟩
        have hdp_c := deriv_pos_of_quadPoly_pos hj hc_le (by linarith : c ≤ c + 1)
          (hD.1.mono Ico_subset_Ici_self) (hD.2.1.mono Ioo_subset_Ioi_self)
          hD.2.2.1 hD.2.2.2.1 (fun t ht ↦ hD.2.2.2.2.1 t ht.1)
          (fun t ht ↦ hD.2.2.2.2.2 t ht.1) hq_c
        have hqt_c := quadrature_eq_of_deriv_pos hj hc_le (by linarith : c ≤ c + 1)
          (hD.1.mono Ico_subset_Ici_self) (hD.2.1.mono Ioo_subset_Ioi_self)
          hD.2.2.1 hD.2.2.2.1 (fun t ht ↦ hD.2.2.2.2.1 t ht.1)
          (fun t ht ↦ hD.2.2.2.2.2 t ht.1) hdp_c hq_c
        have hc_sq : Real.sqrt (D c) = 1 := by
          have hcont_Y : ContinuousAt (fun t ↦ Real.sqrt (D t)) c :=
            (Real.continuous_sqrt.comp_continuousOn hD.1.continuousOn).continuousAt
              (mem_of_superset (isOpen_Ioi.mem_nhds hc_pos) Ioi_subset_Ici_self)
          have hle1 : Real.sqrt (D c) ≤ 1 := by
            have hlim : Tendsto (fun t ↦ Real.sqrt (D t)) (𝓝[<] c) (𝓝 (Real.sqrt (D c))) :=
              hcont_Y.tendsto.mono_left nhdsWithin_le_nhds
            refine le_of_tendsto hlim ?_
            filter_upwards [Ioo_mem_nhdsLT hc_pos] with t ht
            exact (hc_mem t ht).le
          have hge1 : 1 ≤ Real.sqrt (D c) := by
            by_contra hlt1
            push Not at hlt1
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
              (hcont_Y.preimage_mem_nhds (isOpen_Iio.mem_nhds hlt1))
            have hcs : c + δ ≤ c := by
              have hne : (c : ℝ) < c + δ := by linarith
              obtain ⟨s, hs_S, hs_lt⟩ := exists_lt_of_csInf_lt hS_ne hne
              have hsc : c ≤ s := csInf_le ⟨0, fun _ h ↦ h.1.le⟩ hs_S
              have hdist : dist s c < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsc)]
                linarith
              exact absurd hs_S.2 (not_le_of_gt (hδ hdist))
            linarith
          linarith
        obtain ⟨y₀, hy₀_mem, hy₀_ge⟩ := exists_quadTime_ge_of_eq_two hj (c + 1)
        have hcont_Y : ContinuousAt (fun t ↦ Real.sqrt (D t)) c :=
          (Real.continuous_sqrt.comp_continuousOn hD.1.continuousOn).continuousAt
            (mem_of_superset (isOpen_Ioi.mem_nhds hc_pos) Ioi_subset_Ici_self)
        have hlt_y₀ : y₀ < Real.sqrt (D c) := by rw [hc_sq]; exact hy₀_mem.2
        have hev_gt : ∀ᶠ t in 𝓝[<] c, y₀ < Real.sqrt (D t) :=
          (hcont_Y.tendsto.mono_left nhdsWithin_le_nhds) (isOpen_Ioi.mem_nhds hlt_y₀)
        obtain ⟨t, ht_gt, ht_Ioo⟩ := (hev_gt.and (Ioo_mem_nhdsLT hc_pos)).exists
        have hT_mono := quadTime_strictMonoOn hj (left_mem_Ico.mpr zero_lt_one) (convex_Ico 0 1)
          (fun _ h ↦ h.1) (fun _ hs ↦ quadPoly_pos_of_eq_two hs)
        have ht_mem : Real.sqrt (D t) ∈ Ico (0 : ℝ) 1 := ⟨Real.sqrt_nonneg _, hc_mem t ht_Ioo⟩
        have hT_le := hT_mono.monotoneOn ⟨by linarith [hy₀_mem.1], hy₀_mem.2⟩ ht_mem ht_gt.le
        rw [hqt_c t ht_Ioo] at hT_le
        linarith [hy₀_ge, hT_le, ht_Ioo.2]
      have hq : ∀ t ∈ Ioo 0 (x + 1), 0 < Real.sqrt (D t) ^ 2 - 2 * Real.sqrt (D t) + 1 :=
        fun t ht ↦ quadPoly_pos_of_eq_two ⟨Real.sqrt_nonneg _, hlt1 t ht.1⟩
      have hdp := deriv_pos_of_quadPoly_pos hj hb_pos le_rfl hC1 hC2 hD.2.2.1 hD.2.2.2.1
        hpos hode hq
      have hqt := quadrature_eq_of_deriv_pos hj hb_pos le_rfl hC1 hC2 hD.2.2.1 hD.2.2.2.1
        hpos hode hdp hq x ⟨hx, by linarith⟩
      exact ⟨hqt, fun _ ↦ hlt1 x hx⟩
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [h₁.2.2.1, h₂.2.2.1]
  · obtain ⟨hqt₁, hlt₁⟩ := hquad D₁ h₁ x hx_pos
    obtain ⟨hqt₂, hlt₂⟩ := hquad D₂ h₂ x hx_pos
    have hsq_eq : Real.sqrt (D₁ x) = Real.sqrt (D₂ x) := by
      rcases lt_or_eq_of_le hγ with hγ_lt | rfl
      · have hT_inj := (quadTime_strictMonoOn hj self_mem_Ici (convex_Ici 0) (fun _ h ↦ h)
          (fun s hs ↦ quadPoly_pos_of_lt_two hγ_lt hs)).injOn
        exact hT_inj (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hqt₁.trans hqt₂.symm)
      · have hT_inj := (quadTime_strictMonoOn hj (left_mem_Ico.mpr zero_lt_one) (convex_Ico 0 1)
          (fun _ h ↦ h.1) (fun _ hs ↦ quadPoly_pos_of_eq_two hs)).injOn
        exact hT_inj ⟨Real.sqrt_nonneg _, hlt₁ rfl⟩ ⟨Real.sqrt_nonneg _, hlt₂ rfl⟩
          (hqt₁.trans hqt₂.symm)
    have h1_nn : 0 ≤ D₁ x := (h₁.2.2.2.2.1 x hx_pos).le
    have h2_nn : 0 ≤ D₂ x := (h₂.2.2.2.2.1 x hx_pos).le
    rw [← Real.sq_sqrt h1_nn, ← Real.sq_sqrt h2_nn, hsq_eq]

end Papers.arxiv_2505_02155

end

