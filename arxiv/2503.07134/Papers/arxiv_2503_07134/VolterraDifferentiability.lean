module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.07134/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2503_07134.LinearIntegralEquations
public import Papers.arxiv_2503_07134.NonlinearIntegralEquations
public import Papers.arxiv_2503_07134.Spaces
public import Papers.arxiv_2503_07134.VolterraExistence

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Differentiability of Nonlinear Volterra Operators and Initial-Value / Forcing Sensitivity

This module formalizes the continuous Fréchet differentiability of the nonlinear Volterra operator
(`LemmaDGLDifferenzierbarkeit`), the linear homeomorphism property of its linearized Volterra
operator, general `C¹` forcing sensitivity on `C([c, d], E)`, and continuous differentiability of
the Volterra solution map with respect to initial values (`SatzDGLDifferenzierbarkeit`) in Appendix
II.2 (`II-Differentialgleichung.tex:429-504`) of Nico Tauchnitz's monograph *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `volterraOpenTube`, `isOpen_volterraOpenTube`: open uniform neighborhood tube around a reference
  curve in `C([c, d], E)`.
* `lemmaDGLDifferenzierbarkeit_counterexample`: genuine-carrier counterexample showing that the
  displayed formulas in `LemmaDGLDifferenzierbarkeit` omit the identity/evaluation linear terms.
* `volterraOperator`, `volterraDerivOperator`: the nonlinear Volterra operator
  `(G x)(t) = x(t) - ∫_c^t φ(t, s, x(s)) ds` and its linearized continuous linear operator
  `(G'(x) y)(t) = y(t) - ∫_c^t φ_x(t, s, x(s)) y(s) ds` on `C([c, d], E)`.
* `hasFDerivAt_volterraOperator`, `contDiffOn_volterraOperator`,
  `contDiffOn_volterraOperator_const`: repaired `C¹` regularity of `volterraOperator` on open tubes
  and constant-center strips.
* `isInvertible_volterraDerivOperator`: linear homeomorphism property of `volterraDerivOperator`.
* `contDiffAt_volterra_forcing_solution`, `contDiffAt_volterra_forcing_solution_of_interior`: `C¹`
  sensitivity of the Volterra solution map with respect to continuous forcing perturbations `ζ` and
  linearized variational equation for `fderiv ℝ Ψ ζ₀ η`.
* `constContinuousMapCLM`, `contDiffAt_volterra_initialValue_tube`,
  `contDiffAt_volterra_initialValue`: `C¹` dependence of the Volterra solution on the initial state
  `z ∈ U_δ(x₀(t₀))` and linearized integral equation for `fderiv ℝ Φ (x₀ t₀) y`
  (`SatzDGLDifferenzierbarkeit`).

## Source correspondence

* `II-Differentialgleichung.tex` (`LemmaDGLDifferenzierbarkeit`, lines 429–469):
  `lemmaDGLDifferenzierbarkeit_counterexample`, `volterraOpenTube`, `isOpen_volterraOpenTube`,
  `volterraOperator`, `volterraDerivOperator`, `hasFDerivAt_volterraOperator`,
  `contDiffOn_volterraOperator`, `contDiffOn_volterraOperator_const`.
* `II-Differentialgleichung.tex` (`SatzDGLDifferenzierbarkeit`, lines 471–504):
  `isInvertible_volterraDerivOperator`, `contDiffAt_volterra_forcing_solution`,
  `contDiffAt_volterra_initialValue_tube`, `contDiffAt_volterra_initialValue`.

## Formalization notes

* `LemmaDGLDifferenzierbarkeit` (`II-Differentialgleichung.tex:434, 438`) displays
  `[G(x)](t) = x(t₀) - ∫_{t₀}^t φ(t, s, x(s)) ds` and
  `[G'(x) y](t) = ∫_{t₀}^t φ_x(t, s, x(s)) y(s) ds`, whereas the proof of
  `SatzDGLDifferenzierbarkeit` (`II-Differentialgleichung.tex:482, 485`) uses
  `[G(x)](t) = x(t) - ∫_{t₀}^t φ(t, s, x(s)) ds` and
  `[G'(x) y](t) = y(t) - ∫_{t₀}^t φ_x(t, s, x(s)) y(s) ds`. On `[0, 1]` with `E = ℝ`, `x₀ = 0`,
  `γ = 1`, `φ = 0`, `φx = 0`, neither `[G(x)](t) = x(0) - ∫_0^t φ` nor
  `[G(x)](t) = x(t) - ∫_0^t φ` has Fréchet derivative `y ↦ (t ↦ ∫_0^t φ_x y)` at `0`
  (witnessed by `lemmaDGLDifferenzierbarkeit_counterexample`). The repaired operator
  `volterraOperator` and derivative `volterraDerivOperator` formalize the operator used in lines
  482 and 485.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2503_07134

/-! ### Open Tubes in `C([c, d], E)` and Counterexample to the Unrepaired Formula -/

section OpenTubeAndErratum

/-- Open uniform tube around a reference trajectory `x_ref : ℝ → E` in `C([c, d], E)`:
`{x ∈ C([c, d], E) | ∀ s : [c, d], ‖x s - x_ref s‖ < γ}`. -/
def volterraOpenTube {E : Type*} [SeminormedAddCommGroup E]
    (x_ref : ℝ → E) (c d γ : ℝ) : Set C(Icc c d, E) :=
  {x | ∀ s : Icc c d, ‖x s - x_ref s.1‖ < γ}

/-- Definitional unfolding of `volterraOpenTube`. -/
lemma volterraOpenTube_def {E : Type*} [SeminormedAddCommGroup E]
    (x_ref : ℝ → E) (c d γ : ℝ) :
    volterraOpenTube x_ref c d γ = {x | ∀ s : Icc c d, ‖x s - x_ref s.1‖ < γ} := by
  rfl

/-- Membership characterization for `volterraOpenTube`. -/
@[simp, grind =]
lemma mem_volterraOpenTube_iff {E : Type*} [SeminormedAddCommGroup E]
    {x_ref : ℝ → E} {c d γ : ℝ} {x : C(Icc c d, E)} :
    x ∈ volterraOpenTube x_ref c d γ ↔ ∀ s : Icc c d, ‖x s - x_ref s.1‖ < γ := by
  rfl

/-- Identification of `volterraOpenTube x_ref c d γ` with the open metric ball of radius `γ > 0`
centered at the restriction of a continuous `x_ref` to `[c, d]`. -/
lemma volterraOpenTube_eq_ball {E : Type*} [SeminormedAddCommGroup E]
    {x_ref : ℝ → E} {c d γ : ℝ} (hx_ref : ContinuousOn x_ref (Icc c d)) (hγ : 0 < γ) :
    volterraOpenTube x_ref c d γ =
      Metric.ball ⟨fun s : Icc c d ↦ x_ref s.1, continuousOn_iff_continuous_domRestrict.mp hx_ref⟩
        γ := by
  ext x
  rw [mem_volterraOpenTube_iff, Metric.mem_ball, ContinuousMap.dist_lt_iff hγ]
  exact forall_congr' fun s ↦ by rw [dist_eq_norm]; rfl

/-- For any continuous reference curve `x_ref` on `[c, d]`, the tube `volterraOpenTube x_ref c d γ`
is open in `C([c, d], E)`. -/
theorem isOpen_volterraOpenTube {E : Type*} [SeminormedAddCommGroup E]
    {x_ref : ℝ → E} {c d γ : ℝ} (hx_ref : ContinuousOn x_ref (Icc c d)) :
    IsOpen (volterraOpenTube x_ref c d γ) := by
  by_cases hγ : 0 < γ
  · rw [volterraOpenTube_eq_ball hx_ref hγ]
    exact Metric.isOpen_ball
  · by_cases hcd : c ≤ d
    · have hemp : volterraOpenTube x_ref c d γ = ∅ := by
        ext x
        simp only [mem_volterraOpenTube_iff, mem_empty_iff_false, iff_false]
        intro hall
        have hc := hall ⟨c, left_mem_Icc.mpr hcd⟩
        linarith [norm_nonneg (x ⟨c, left_mem_Icc.mpr hcd⟩ - x_ref c)]
      rw [hemp]
      exact isOpen_empty
    · have huniv : volterraOpenTube x_ref c d γ = Set.univ := by
        ext x
        simp only [mem_volterraOpenTube_iff, mem_univ, iff_true]
        intro ⟨s, hs⟩
        exact absurd (hs.1.trans hs.2) hcd
      rw [huniv]
      exact isOpen_univ

/-- Counterexample on `[0, 1]` with `E = ℝ`, `x₀ = 0`, `γ = 1`, `φ = 0`, and `φx = 0` showing that
under all standing `IsVolterraUniformC1On` assumptions on `volterraStripConst 0 0 1 1`, neither
`[G(x)](t) = x(0) - ∫_0^t φ(t, s, x(s)) ds` nor `[G(x)](t) = x(t) - ∫_0^t φ(t, s, x(s)) ds` has
Fréchet derivative `y ↦ (t ↦ ∫_0^t φ_x(t, s, 0) y(s) ds)` at `0`. -/
theorem lemmaDGLDifferenzierbarkeit_counterexample :
    ∃ (φ : ℝ → ℝ → ℝ → ℝ) (φx : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ))
      (G_stated G_intended : C(Icc (0 : ℝ) 1, ℝ) → C(Icc (0 : ℝ) 1, ℝ))
      (D_stated : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ)),
      IsVolterraUniformC1On φ φx (volterraStripConst (0 : ℝ) 0 1 1) 0 1 1 1 ∧
      (0 : C(Icc (0 : ℝ) 1, ℝ)) ∈ volterraOpenTube (fun _ ↦ (0 : ℝ)) 0 1 1 ∧
      (∀ x : C(Icc (0 : ℝ) 1, ℝ), ∀ t : Icc (0 : ℝ) 1,
        G_stated x t = x ⟨0, left_mem_Icc.mpr zero_le_one⟩ -
          ∫ s in (0 : ℝ)..t.1, φ t.1 s (Set.IccExtend zero_le_one x s)) ∧
      (∀ x : C(Icc (0 : ℝ) 1, ℝ), ∀ t : Icc (0 : ℝ) 1,
        G_intended x t = x t -
          ∫ s in (0 : ℝ)..t.1, φ t.1 s (Set.IccExtend zero_le_one x s)) ∧
      (∀ y : C(Icc (0 : ℝ) 1, ℝ), ∀ t : Icc (0 : ℝ) 1,
        D_stated y t =
          ∫ s in (0 : ℝ)..t.1, φx t.1 s 0 (Set.IccExtend zero_le_one y s)) ∧
      ¬ HasFDerivAt G_stated D_stated 0 ∧
      ¬ HasFDerivAt G_intended D_stated 0 := by
  let t0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let φ : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
  let φx : ℝ → ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ _ ↦ 0
  let s_grid : Fin 2 → ℝ := fun i ↦ (i : ℝ)
  have hs_mono : StrictMono s_grid := fun i j hij ↦ by
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hij
  have hs0 : s_grid 0 = 0 := by simp [s_grid]
  have hslast : s_grid (Fin.last 1) = 1 := by simp [s_grid, Fin.last]
  have hlip : IsVolterraLipschitzOn φ (volterraStripConst (0 : ℝ) 0 1 1) 0 1 1 1 :=
    ⟨zero_lt_one, zero_lt_one, zero_lt_one,
      ⟨0, s_grid, fun _ _ ↦ 0, hs_mono, hs0, hslast, fun _ ↦ continuousOn_const,
        fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩,
      fun _ _ _ _ _ _ ↦ by simp [φ], fun _ _ _ _ ↦ by simp [φ]⟩
  have hφ : IsVolterraUniformC1On φ φx (volterraStripConst (0 : ℝ) 0 1 1) 0 1 1 1 :=
    IsVolterraUniformC1On.of_lip_deriv hlip
      ⟨0, s_grid, fun _ _ ↦ 0, hs_mono, hs0, hslast, fun _ ↦ continuousOn_const,
        fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
      (fun _ _ x _ ↦ hasFDerivAt_const (0 : ℝ) x)
      (fun _ _ _ _ ↦ by simp [φx]) (fun _ _ _ _ _ _ ↦ by simp [φx])
  let L_eval0 : C(Icc (0 : ℝ) 1, ℝ) →L[ℝ] C(Icc (0 : ℝ) 1, ℝ) :=
    (IsLinearMap.with_bound (𝕜 := ℝ)
      (f := fun x : C(Icc (0 : ℝ) 1, ℝ) ↦ ContinuousMap.const (Icc (0 : ℝ) 1) (x t0))
      ⟨fun x y ↦ by ext; simp, fun r x ↦ by ext; simp⟩ 1
      (fun x ↦ by
        rw [one_mul]
        exact ContinuousMap.norm_le _ (norm_nonneg x) |>.mpr fun _ ↦ x.norm_coe_le_norm t0))
      |>.toContinuousLinearMap
  refine ⟨φ, φx, L_eval0, id, 0, hφ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [volterraOpenTube]
  · intro x t
    simp [L_eval0, IsBoundedLinearMap.toContinuousLinearMap, IsBoundedLinearMap.toLinearMap,
      IsLinearMap.mk', φ, t0]
  · intro x t
    simp [φ]
  · intro y t
    simp [φx]
  · intro hbad
    have heq : L_eval0 = 0 := L_eval0.hasFDerivAt.unique hbad
    have hval := DFunLike.congr_fun (DFunLike.congr_fun heq (ContinuousMap.const _ 1)) t0
    norm_num [L_eval0, IsBoundedLinearMap.toContinuousLinearMap,
      IsBoundedLinearMap.toLinearMap, IsLinearMap.mk'] at hval
  · intro hbad
    have heq : ContinuousLinearMap.id ℝ C(Icc (0 : ℝ) 1, ℝ) = 0 :=
      (hasFDerivAt_id (0 : C(Icc (0 : ℝ) 1, ℝ))).unique hbad
    have hval := DFunLike.congr_fun (DFunLike.congr_fun heq (ContinuousMap.const _ 1)) t0
    norm_num at hval

end OpenTubeAndErratum

/-! ### Repaired Nonlinear Volterra Operator and Its Fréchet Derivative -/

section VolterraOperatorC1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The nonlinear Volterra operator on `C([c, d], E)` mapping `x` to
`t ↦ x(t) - ∫_c^t φ(t, s, x(s)) ds` whenever `c ≤ d` and the integral expression defines a
continuous function on `[c, d]` (and fixing `x` outside that domain). -/
noncomputable def volterraOperator (φ : ℝ → ℝ → E → E) (c d : ℝ) (x : C(Icc c d, E)) :
    C(Icc c d, E) :=
  @dite _ (∃ hcd : c ≤ d,
      Continuous (fun t : Icc c d ↦ x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd x s)))
    (Classical.propDecidable _)
    (fun h ↦ ⟨fun t ↦ x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend h.1 x s), h.2⟩)
    (fun _ ↦ x)

/-- Definitional unfolding of `volterraOperator`. -/
lemma volterraOperator_def (φ : ℝ → ℝ → E → E) (c d : ℝ) (x : C(Icc c d, E)) :
    volterraOperator φ c d x =
      @dite _ (∃ hcd : c ≤ d,
          Continuous (fun t : Icc c d ↦ x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd x s)))
        (Classical.propDecidable _)
        (fun h ↦ ⟨fun t ↦ x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend h.1 x s), h.2⟩)
        (fun _ ↦ x) := by
  rfl

/-- Pointwise evaluation of `volterraOperator φ c d x` whenever `x` stays in `R`. -/
theorem volterraOperator_apply_of_mem {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)}
    {a b L M c d : ℝ} (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) {x : C(Icc c d, E)}
    (hxR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, Set.IccExtend hcd x s) ∈ R) (t : Icc c d) :
    volterraOperator φ c d x t = x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd x s) := by
  have hcont_int : ContinuousOn (fun r ↦ ∫ s in c..r, φ r s (Set.IccExtend hcd x s)) (Icc c d) :=
    hφ.continuousOn_volterraIntegral hcd hsub
      (ContinuousMap.IccExtend hcd x).continuous.continuousOn hxR (left_mem_Icc.mpr hcd)
  have hex : ∃ hcd' : c ≤ d,
      Continuous (fun r : Icc c d ↦ x r - ∫ s in c..r.1, φ r.1 s (Set.IccExtend hcd' x s)) :=
    ⟨hcd, x.continuous.sub (continuousOn_iff_continuous_domRestrict.mp hcont_int)⟩
  rw [volterraOperator_def]
  split_ifs
  rfl

/-- Pointwise evaluation of `volterraOperator φ c d x` on `volterraOpenTube x_ref c d γ`. -/
theorem volterraOperator_apply {φ : ℝ → ℝ → E → E} {R : Set (ℝ × ℝ × E)}
    {x_ref : ℝ → E} {a b L M c d γ : ℝ} (hφ : IsVolterraLipschitzOn φ R a b L M)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R)
    {x : C(Icc c d, E)} (hx : x ∈ volterraOpenTube x_ref c d γ) (t : Icc c d) :
    volterraOperator φ c d x t = x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd x s) := by
  refine volterraOperator_apply_of_mem hφ hcd hsub (fun r hr s hs ↦ hR r hr s hs _ ?_) t
  rw [Set.IccExtend_of_mem hcd x hs]
  exact hx ⟨s, hs⟩

/-- The linearized Volterra operator `y ↦ (t ↦ y(t) - ∫_c^t φ_x(t, s, x(s)) y(s) ds)` on
`C([c, d], E)`, packaged as a continuous linear map whenever well-defined and bounded (and
defaulting to the identity map outside that domain). -/
noncomputable def volterraDerivOperator (φx : ℝ → ℝ → E → (E →L[ℝ] E)) (c d : ℝ)
    (x : C(Icc c d, E)) : C(Icc c d, E) →L[ℝ] C(Icc c d, E) :=
  @dite _ (∃ hcd : c ≤ d, ∀ y : C(Icc c d, E),
      Continuous (fun t : Icc c d ↦
        y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd x s) (Set.IccExtend hcd y s)))
    (Classical.propDecidable _)
    (fun h1 ↦ @dite _ (IsBoundedLinearMap ℝ (fun y : C(Icc c d, E) ↦
        (⟨fun t ↦ y t - ∫ s in c..t.1,
            φx t.1 s (Set.IccExtend h1.1 x s) (Set.IccExtend h1.1 y s), h1.2 y⟩ :
          C(Icc c d, E))))
      (Classical.propDecidable _)
      (fun h2 ↦ h2.toContinuousLinearMap)
      (fun _ ↦ ContinuousLinearMap.id ℝ C(Icc c d, E)))
    (fun _ ↦ ContinuousLinearMap.id ℝ C(Icc c d, E))

/-- Definitional unfolding of `volterraDerivOperator`. -/
lemma volterraDerivOperator_def (φx : ℝ → ℝ → E → (E →L[ℝ] E)) (c d : ℝ)
    (x : C(Icc c d, E)) :
    volterraDerivOperator φx c d x =
      @dite _ (∃ hcd : c ≤ d, ∀ y : C(Icc c d, E),
          Continuous (fun t : Icc c d ↦
            y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd x s) (Set.IccExtend hcd y s)))
        (Classical.propDecidable _)
        (fun h1 ↦ @dite _ (IsBoundedLinearMap ℝ (fun y : C(Icc c d, E) ↦
            (⟨fun t ↦ y t - ∫ s in c..t.1,
                φx t.1 s (Set.IccExtend h1.1 x s) (Set.IccExtend h1.1 y s), h1.2 y⟩ :
              C(Icc c d, E))))
          (Classical.propDecidable _)
          (fun h2 ↦ h2.toContinuousLinearMap)
          (fun _ ↦ ContinuousLinearMap.id ℝ C(Icc c d, E)))
        (fun _ ↦ ContinuousLinearMap.id ℝ C(Icc c d, E)) := by
  rfl

private lemma intervalIntegrable_volterraDeriv {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {a b L M c d : ℝ}
    (hφ : IsVolterraUniformC1On φ φx R a b L M) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    {x : C(Icc c d, E)}
    (hxR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, Set.IccExtend hcd.le x s) ∈ R)
    (y : C(Icc c d, E)) {t : ℝ} (ht : t ∈ Icc c d) :
    IntervalIntegrable
      (fun s ↦ φx t s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s)) volume c t := by
  obtain ⟨ψ, hψ, hψ_Ico, _⟩ := hφ.exists_isContInTPiecewiseContInS_deriv hcd hsub
    (ContinuousMap.IccExtend hcd.le x).continuous.continuousOn hxR
  have hy_pc : IsPiecewiseContinuousOn (Set.IccExtend hcd.le y) c d :=
    isPiecewiseContinuousOn_of_continuousOn
      (ContinuousMap.IccExtend hcd.le y).continuous.continuousOn
  obtain ⟨C, hC⟩ := hy_pc.bddAbove_norm
  have hsub_uIcc : uIcc c t ⊆ uIcc c d := by
    rw [uIcc_of_le hcd.le]
    exact uIcc_subset_Icc (left_mem_Icc.mpr hcd.le) ht
  have hint_ψ : IntervalIntegrable (fun s ↦ ψ t s (Set.IccExtend hcd.le y s)) volume c t :=
    (hψ.intervalIntegrable_apply ht hy_pc.aestronglyMeasurable
      ⟨C, (ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun s hs ↦ hC ⟨s, hs, rfl⟩)⟩).mono_set hsub_uIcc
  refine hint_ψ.congr_ae ?_
  change ∀ᵐ s ∂(volume.restrict (uIoc c t)),
    ψ t s (Set.IccExtend hcd.le y s) =
      φx t s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s)
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
  rw [uIoc_of_le ht.1] at hs
  rw [hψ_Ico t ht s ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans ht.2) hsd⟩]
  rfl

/-- Pointwise evaluation of `volterraDerivOperator φx c d x` whenever `x` stays in `R`. -/
theorem volterraDerivOperator_apply_of_mem {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {a b L M c d : ℝ}
    (hφ : IsVolterraUniformC1On φ φx R a b L M) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    {x : C(Icc c d, E)}
    (hxR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, Set.IccExtend hcd.le x s) ∈ R)
    (y : C(Icc c d, E)) (t : Icc c d) :
    volterraDerivOperator φx c d x y t =
      y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s) := by
  obtain ⟨ψ, hψ, hψ_Ico, _⟩ := hφ.exists_isContInTPiecewiseContInS_deriv hcd hsub
    (ContinuousMap.IccExtend hcd.le x).continuous.continuousOn hxR
  have hzero : IsPiecewiseContinuousOn (0 : ℝ → E) c d :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  have hcont_all : ∀ w : C(Icc c d, E),
      Continuous (fun r : Icc c d ↦
        w r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s)) := by
    intro w
    have hw_pc : IsPiecewiseContinuousOn (Set.IccExtend hcd.le w) c d :=
      isPiecewiseContinuousOn_of_continuousOn
        (ContinuousMap.IccExtend hcd.le w).continuous.continuousOn
    have hcont_ψ := hψ.continuousOn_volterraIntegral_of_isPiecewiseContinuousOn hzero
      (left_mem_Icc.mpr hcd.le) hw_pc
    have hcont_int : ContinuousOn
        (fun r ↦ ∫ s in c..r, φx r s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s))
        (Icc c d) := by
      refine hcont_ψ.congr fun r hr ↦ ?_
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
      rw [uIoc_of_le hr.1] at hs
      simp only [Pi.zero_apply, add_zero]
      rw [hψ_Ico r hr s ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans hr.2) hsd⟩]
      rfl
    exact w.continuous.sub (continuousOn_iff_continuous_domRestrict.mp hcont_int)
  have hex1 : ∃ hcd' : c ≤ d, ∀ w : C(Icc c d, E),
      Continuous (fun r : Icc c d ↦
        w r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd' x s) (Set.IccExtend hcd' w s)) :=
    ⟨hcd.le, hcont_all⟩
  have hblm : IsBoundedLinearMap ℝ (fun w : C(Icc c d, E) ↦
      (⟨fun r ↦ w r - ∫ s in c..r.1,
          φx r.1 s (Set.IccExtend hex1.1 x s) (Set.IccExtend hex1.1 w s), hex1.2 w⟩ :
        C(Icc c d, E))) := by
    refine IsLinearMap.with_bound ⟨fun w₁ w₂ ↦ ?_, fun k w ↦ ?_⟩ (1 + M * (d - c)) (fun w ↦ ?_)
    · ext r
      change (w₁ r + w₂ r) -
          (∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le (w₁ + w₂) s)) =
        (w₁ r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w₁ s)) +
        (w₂ r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w₂ s))
      have heq_add : (fun s ↦ φx r.1 s (Set.IccExtend hcd.le x s)
            (Set.IccExtend hcd.le (w₁ + w₂) s)) =
          fun s ↦ φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w₁ s) +
            φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w₂ s) := by
        ext s
        simp [Set.IccExtend]
      rw [heq_add, intervalIntegral.integral_add
        (intervalIntegrable_volterraDeriv hφ hcd hsub hxR w₁ r.2)
        (intervalIntegrable_volterraDeriv hφ hcd hsub hxR w₂ r.2)]
      abel
    · ext r
      change k • w r -
          (∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le (k • w) s)) =
        k • (w r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s))
      have heq_smul : (fun s ↦ φx r.1 s (Set.IccExtend hcd.le x s)
            (Set.IccExtend hcd.le (k • w) s)) =
          fun s ↦ k • φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s) := by
        ext s
        simp [Set.IccExtend]
      rw [heq_smul, intervalIntegral.integral_smul, smul_sub]
    · have hC_nn : 0 ≤ (1 + M * (d - c)) * ‖w‖ := by
        have hM : 0 < M := hφ.1.bound_pos
        have hdc : 0 < d - c := sub_pos.mpr hcd
        positivity
      rw [ContinuousMap.norm_le _ hC_nn]
      intro r
      change ‖w r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s)‖ ≤
        (1 + M * (d - c)) * ‖w‖
      have hint_le : ‖∫ s in c..r.1,
          φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s)‖ ≤
          (M * ‖w‖) * |r.1 - c| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        rw [uIoc_of_le r.2.1] at hs
        have hs_cd : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans r.2.2⟩
        rw [Set.IccExtend_of_mem hcd.le w hs_cd]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hφ.2.2.2.1 r.1 s _ (hxR r.1 r.2 s hs_cd))
            (w.norm_coe_le_norm ⟨s, hs_cd⟩) (norm_nonneg _) hφ.1.bound_pos.le)
      have hlen : |r.1 - c| ≤ d - c := by
        rw [abs_of_nonneg (sub_nonneg.mpr r.2.1)]
        linarith [r.2.2]
      calc ‖w r - ∫ s in c..r.1, φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s)‖
          ≤ ‖w r‖ + ‖∫ s in c..r.1,
              φx r.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le w s)‖ := norm_sub_le _ _
        _ ≤ ‖w‖ + (M * ‖w‖) * (d - c) := add_le_add (w.norm_coe_le_norm r)
            (hint_le.trans (mul_le_mul_of_nonneg_left hlen
              (mul_nonneg hφ.1.bound_pos.le (norm_nonneg w))))
        _ = (1 + M * (d - c)) * ‖w‖ := by ring
  rw [volterraDerivOperator_def]
  split_ifs
  rfl

/-- Pointwise evaluation of `volterraDerivOperator φx c d x` on `volterraOpenTube x_ref c d γ`. -/
theorem volterraDerivOperator_apply {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref : ℝ → E}
    {a b L M c d γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R)
    {x : C(Icc c d, E)} (hx : x ∈ volterraOpenTube x_ref c d γ)
    (y : C(Icc c d, E)) (t : Icc c d) :
    volterraDerivOperator φx c d x y t =
      y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s) := by
  refine volterraDerivOperator_apply_of_mem hφ hcd hsub (fun r hr s hs ↦ hR r hr s hs _ ?_) y t
  rw [Set.IccExtend_of_mem hcd.le x hs]
  exact hx ⟨s, hs⟩

/-- **Fréchet differentiability of the Volterra operator** on an open tube in `C([c, d], E)`: for
every `x ∈ volterraOpenTube x_ref c d γ`, `volterraOperator φ c d` has Fréchet derivative
`volterraDerivOperator φx c d x` at `x`. -/
theorem hasFDerivAt_volterraOperator {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref : ℝ → E}
    {a b L M c d γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) (hγ : 0 < γ)
    (hx_ref : ContinuousOn x_ref (Icc c d))
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R)
    {x : C(Icc c d, E)} (hx : x ∈ volterraOpenTube x_ref c d γ) :
    HasFDerivAt (volterraOperator φ c d) (volterraDerivOperator φx c d x) x := by
  let x_refC : C(Icc c d, E) :=
    ⟨fun s ↦ x_ref s.1, continuousOn_iff_continuous_domRestrict.mp hx_ref⟩
  have hdist_lt : dist x x_refC < γ := by
    rwa [← Metric.mem_ball, ← volterraOpenTube_eq_ball hx_ref hγ]
  let r : ℝ := γ - dist x x_refC
  have hr : 0 < r := sub_pos.mpr hdist_lt
  have hball_R : ∀ t ∈ Icc c d, ∀ s : Icc c d, ∀ z : E, ‖z - x s‖ < r → (t, s.1, z) ∈ R := by
    intro t ht s z hz
    refine hR t ht s.1 s.2 z ?_
    have hxs : ‖x s - x_ref s.1‖ ≤ dist x x_refC :=
      (dist_eq_norm (x s) (x_refC s)).symm.trans_le (ContinuousMap.dist_apply_le_dist s)
    calc ‖z - x_ref s.1‖ = ‖(z - x s) + (x s - x_ref s.1)‖ := by congr 1; abel
      _ ≤ ‖z - x s‖ + ‖x s - x_ref s.1‖ := norm_add_le _ _
      _ < γ := by linarith
  have hderiv_ball : ∀ t ∈ Icc c d, ∀ s : Icc c d, ∀ z : E, ‖z - x s‖ < r →
      HasFDerivAt (φ t s.1) (φx t s.1 z) z := by
    intro t ht s z hz
    refine hφ.2.2.1 t s.1 z ⟨r - ‖z - x s‖, sub_pos.mpr hz, fun w hw ↦ hball_R t ht s w ?_⟩
    calc ‖w - x s‖ = ‖(w - z) + (z - x s)‖ := by congr 1; abel
      _ ≤ ‖w - z‖ + ‖z - x s‖ := norm_add_le _ _
      _ < r := by linarith
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hdc : 0 < d - c := sub_pos.mpr hcd
  let ε₁ : ℝ := ε / (d - c)
  obtain ⟨δ, hδ, hφx_unif⟩ := hφ.2.2.2.2 ε₁ (div_pos hε hdc)
  let ρ : ℝ := min r δ
  have hρ : 0 < ρ := lt_min hr hδ
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : C(Icc c d, E)) hρ) fun y hy ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hy
  have hy_r : ‖y‖ < r := hy.trans_le (min_le_left r δ)
  have hxy_tube : x + y ∈ volterraOpenTube x_ref c d γ := by
    intro s
    have hxs : ‖x s - x_ref s.1‖ ≤ dist x x_refC :=
      (dist_eq_norm (x s) (x_refC s)).symm.trans_le (ContinuousMap.dist_apply_le_dist s)
    calc ‖(x + y) s - x_ref s.1‖ = ‖y s + (x s - x_ref s.1)‖ := by
          change ‖(x s + y s) - x_ref s.1‖ = _; congr 1; abel
      _ ≤ ‖y s‖ + ‖x s - x_ref s.1‖ := norm_add_le _ _
      _ ≤ ‖y‖ + dist x x_refC := add_le_add (y.norm_coe_le_norm s) hxs
      _ < γ := by linarith
  rw [ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg y))]
  intro t
  change ‖volterraOperator φ c d (x + y) t - volterraOperator φ c d x t -
    volterraDerivOperator φx c d x y t‖ ≤ ε * ‖y‖
  rw [volterraOperator_apply hφ.1 hcd.le hsub hR hxy_tube t,
    volterraOperator_apply hφ.1 hcd.le hsub hR hx t,
    volterraDerivOperator_apply hφ hcd hsub hR hx y t]
  have hxR : ∀ u ∈ Icc c d, ∀ s ∈ Icc c d, (u, s, Set.IccExtend hcd.le x s) ∈ R := by
    intro u hu s hs
    rw [Set.IccExtend_of_mem hcd.le x hs]
    exact hR u hu s hs _ (hx ⟨s, hs⟩)
  have hxyR : ∀ u ∈ Icc c d, ∀ s ∈ Icc c d,
      (u, s, Set.IccExtend hcd.le (x + y : C(Icc c d, E)) s) ∈ R := by
    intro u hu s hs
    rw [Set.IccExtend_of_mem hcd.le (x + y : C(Icc c d, E)) hs]
    exact hR u hu s hs _ (hxy_tube ⟨s, hs⟩)
  have hsub_uIcc : uIcc c t.1 ⊆ uIcc c d := by
    rw [uIcc_of_le hcd.le]
    exact uIcc_subset_Icc (left_mem_Icc.mpr hcd.le) t.2
  have hcont_xy : ContinuousOn (Set.IccExtend hcd.le (x + y : C(Icc c d, E))) (Icc c d) :=
    (ContinuousMap.IccExtend hcd.le (x + y)).continuous.continuousOn
  have hcont_x : ContinuousOn (Set.IccExtend hcd.le x) (Icc c d) :=
    (ContinuousMap.IccExtend hcd.le x).continuous.continuousOn
  have hint1 := (hφ.1.intervalIntegrable_comp hcd.le hsub hcont_xy hxyR t.2).mono_set hsub_uIcc
  have hint2 := (hφ.1.intervalIntegrable_comp hcd.le hsub hcont_x hxR t.2).mono_set hsub_uIcc
  have hint3 := intervalIntegrable_volterraDeriv hφ hcd hsub hxR y t.2
  have halg : (x + y) t -
      (∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le (x + y : C(Icc c d, E)) s)) -
      (x t - ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le x s)) -
      (y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s)) =
      -∫ s in c..t.1, (φ t.1 s (Set.IccExtend hcd.le (x + y : C(Icc c d, E)) s) -
        φ t.1 s (Set.IccExtend hcd.le x s) -
        φx t.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s)) := by
    rw [intervalIntegral.integral_sub (hint1.sub hint2) hint3,
      intervalIntegral.integral_sub hint1 hint2]
    change (x t + y t) - _ - _ - _ = _
    abel
  rw [halg, norm_neg]
  have hint_bd : ‖∫ s in c..t.1, (φ t.1 s (Set.IccExtend hcd.le (x + y : C(Icc c d, E)) s) -
      φ t.1 s (Set.IccExtend hcd.le x s) -
      φx t.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s))‖ ≤
      (ε₁ * ‖y‖) * |t.1 - c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    rw [uIoc_of_le t.2.1] at hs
    have hs_cd : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans t.2.2⟩
    let sPt : Icc c d := ⟨s, hs_cd⟩
    rw [Set.IccExtend_of_mem hcd.le (x + y : C(Icc c d, E)) hs_cd,
      Set.IccExtend_of_mem hcd.le x hs_cd,
      Set.IccExtend_of_mem hcd.le y hs_cd]
    change ‖φ t.1 s (x sPt + y sPt) - φ t.1 s (x sPt) - φx t.1 s (x sPt) (y sPt)‖ ≤ ε₁ * ‖y‖
    have hmvt := (convex_ball (x sPt) ρ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := φ t.1 s) (φ := φx t.1 s (x sPt)) (C := ε₁)
      (fun z hz ↦ (hderiv_ball t.1 t.2 sPt z
        ((by simpa [Metric.mem_ball, dist_eq_norm] using hz : ‖z - x sPt‖ < ρ).trans_le
          (min_le_left r δ))).differentiableAt)
      (fun z hz ↦ by
        have hz_lt : ‖z - x sPt‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        rw [(hderiv_ball t.1 t.2 sPt z (hz_lt.trans_le (min_le_left r δ))).fderiv]
        exact (hφx_unif t.1 s z (x sPt)
          (hball_R t.1 t.2 sPt z (hz_lt.trans_le (min_le_left r δ)))
          (hR t.1 t.2 s hs_cd _ (hx sPt))
          (hz_lt.trans_le (min_le_right r δ))).le)
      (Metric.mem_ball_self hρ)
      (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (y.norm_coe_le_norm sPt).trans_lt hy)
    rw [add_sub_cancel_left] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (y.norm_coe_le_norm sPt) (by positivity))
  have hlen : |t.1 - c| ≤ d - c := by
    rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
    linarith [t.2.2]
  calc ‖∫ s in c..t.1, (φ t.1 s (Set.IccExtend hcd.le (x + y : C(Icc c d, E)) s) -
        φ t.1 s (Set.IccExtend hcd.le x s) -
        φx t.1 s (Set.IccExtend hcd.le x s) (Set.IccExtend hcd.le y s))‖
      ≤ (ε₁ * ‖y‖) * |t.1 - c| := hint_bd
    _ ≤ (ε₁ * ‖y‖) * (d - c) :=
        mul_le_mul_of_nonneg_left hlen (mul_nonneg (div_pos hε hdc).le (norm_nonneg y))
    _ = ε * ‖y‖ := by dsimp [ε₁]; field_simp [hdc.ne']

/-- Continuity of `x ↦ volterraDerivOperator φx c d x` on `volterraOpenTube x_ref c d γ`. -/
theorem continuousOn_volterraDerivOperator {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref : ℝ → E}
    {a b L M c d γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R) :
    ContinuousOn (volterraDerivOperator φx c d) (volterraOpenTube x_ref c d γ) := by
  refine Metric.continuousOn_iff (f := volterraDerivOperator φx c d).mpr fun x₁ hx₁ ε hε ↦ ?_
  have hdc : 0 < d - c := sub_pos.mpr hcd
  let ε₁ : ℝ := (ε / 2) / (d - c)
  obtain ⟨δ, hδ, hφx_unif⟩ := hφ.2.2.2.2 ε₁ (div_pos (half_pos hε) hdc)
  refine ⟨δ, hδ, fun x₂ hx₂ hdist ↦ ?_⟩
  have hle : ‖volterraDerivOperator φx c d x₂ - volterraDerivOperator φx c d x₁‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun y ↦ ?_
    rw [ContinuousMap.norm_le _ (mul_nonneg (half_pos hε).le (norm_nonneg y))]
    intro t
    change ‖volterraDerivOperator φx c d x₂ y t - volterraDerivOperator φx c d x₁ y t‖ ≤
      (ε / 2) * ‖y‖
    rw [volterraDerivOperator_apply hφ hcd hsub hR hx₂ y t,
      volterraDerivOperator_apply hφ hcd hsub hR hx₁ y t]
    have hx₁R : ∀ u ∈ Icc c d, ∀ s ∈ Icc c d, (u, s, Set.IccExtend hcd.le x₁ s) ∈ R := by
      intro u hu s hs
      rw [Set.IccExtend_of_mem hcd.le x₁ hs]
      exact hR u hu s hs _ (hx₁ ⟨s, hs⟩)
    have hx₂R : ∀ u ∈ Icc c d, ∀ s ∈ Icc c d, (u, s, Set.IccExtend hcd.le x₂ s) ∈ R := by
      intro u hu s hs
      rw [Set.IccExtend_of_mem hcd.le x₂ hs]
      exact hR u hu s hs _ (hx₂ ⟨s, hs⟩)
    have hint1 := intervalIntegrable_volterraDeriv hφ hcd hsub hx₂R y t.2
    have hint2 := intervalIntegrable_volterraDeriv hφ hcd hsub hx₁R y t.2
    have halg : (y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd.le x₂ s)
          (Set.IccExtend hcd.le y s)) -
        (y t - ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd.le x₁ s)
          (Set.IccExtend hcd.le y s)) =
        -∫ s in c..t.1, (φx t.1 s (Set.IccExtend hcd.le x₂ s) (Set.IccExtend hcd.le y s) -
          φx t.1 s (Set.IccExtend hcd.le x₁ s) (Set.IccExtend hcd.le y s)) := by
      rw [intervalIntegral.integral_sub hint1 hint2]
      abel
    rw [halg, norm_neg]
    have hint_bd : ‖∫ s in c..t.1,
        (φx t.1 s (Set.IccExtend hcd.le x₂ s) (Set.IccExtend hcd.le y s) -
          φx t.1 s (Set.IccExtend hcd.le x₁ s) (Set.IccExtend hcd.le y s))‖ ≤
        (ε₁ * ‖y‖) * |t.1 - c| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      rw [uIoc_of_le t.2.1] at hs
      have hs_cd : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans t.2.2⟩
      let sPt : Icc c d := ⟨s, hs_cd⟩
      rw [Set.IccExtend_of_mem hcd.le x₂ hs_cd, Set.IccExtend_of_mem hcd.le x₁ hs_cd,
        Set.IccExtend_of_mem hcd.le y hs_cd, ← sub_apply]
      have hpt_lt : ‖x₂ sPt - x₁ sPt‖ < δ :=
        (dist_eq_norm (x₂ sPt) (x₁ sPt)).symm.trans_lt
          ((ContinuousMap.dist_apply_le_dist sPt).trans_lt hdist)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hφx_unif t.1 s _ _ (hR t.1 t.2 s hs_cd _ (hx₂ sPt))
            (hR t.1 t.2 s hs_cd _ (hx₁ sPt)) hpt_lt).le
          (y.norm_coe_le_norm sPt) (norm_nonneg _) (by positivity))
    have hlen : |t.1 - c| ≤ d - c := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.2.1)]
      linarith [t.2.2]
    calc ‖∫ s in c..t.1, (φx t.1 s (Set.IccExtend hcd.le x₂ s) (Set.IccExtend hcd.le y s) -
          φx t.1 s (Set.IccExtend hcd.le x₁ s) (Set.IccExtend hcd.le y s))‖
        ≤ (ε₁ * ‖y‖) * |t.1 - c| := hint_bd
      _ ≤ (ε₁ * ‖y‖) * (d - c) := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = (ε / 2) * ‖y‖ := by dsimp [ε₁]; field_simp [hdc.ne']
  exact (dist_eq_norm (volterraDerivOperator φx c d x₂)
    (volterraDerivOperator φx c d x₁)).trans_lt (hle.trans_lt (half_lt_self hε))

/-- **Continuous differentiability (`C¹`) of the Volterra operator** on an open tube
`volterraOpenTube x_ref c d γ` in `C([c, d], E)`. -/
theorem contDiffOn_volterraOperator {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref : ℝ → E}
    {a b L M c d γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) (hγ : 0 < γ)
    (hx_ref : ContinuousOn x_ref (Icc c d))
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R) :
    ContDiffOn ℝ 1 (volterraOperator φ c d) (volterraOpenTube x_ref c d γ) := by
  rw [contDiffOn_one_iff_hasFDerivAt (isOpen_volterraOpenTube hx_ref)]
  refine ⟨fun x hx ↦ (hasFDerivAt_volterraOperator hφ hcd hsub hγ hx_ref hR hx).differentiableAt,
    (continuousOn_volterraDerivOperator hφ hcd hsub hR).congr fun x hx ↦ ?_⟩
  exact (hasFDerivAt_volterraOperator hφ hcd hsub hγ hx_ref hR hx).fderiv

/-- Specialization of `contDiffOn_volterraOperator` to a constant-center strip
`volterraStripConst x₀ a b γ` over `[t₀, t₁] ⊆ [a, b]`. -/
theorem contDiffOn_volterraOperator_const {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {x₀ : E} {a b L M t₀ t₁ γ : ℝ}
    (hφ : IsVolterraUniformC1On φ φx (volterraStripConst x₀ a b γ) a b L M)
    (ht : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ Icc a b) (hγ : 0 < γ) :
    ContDiffOn ℝ 1 (volterraOperator φ t₀ t₁) (volterraOpenTube (fun _ ↦ x₀) t₀ t₁ γ) ∧
      ∀ x ∈ volterraOpenTube (fun _ ↦ x₀) t₀ t₁ γ,
        HasFDerivAt (volterraOperator φ t₀ t₁) (volterraDerivOperator φx t₀ t₁ x) x := by
  have hR : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ v : E,
      ‖v - x₀‖ < γ → (t, s, v) ∈ volterraStripConst x₀ a b γ :=
    fun _ ht' _ hs' _ hv ↦ ⟨hsub ht', hsub hs', hv.le⟩
  exact ⟨contDiffOn_volterraOperator hφ ht hsub hγ continuousOn_const hR,
    fun _ hx ↦ hasFDerivAt_volterraOperator hφ ht hsub hγ continuousOn_const hR hx⟩

end VolterraOperatorC1

/-! ### Linear Homeomorphism of `volterraDerivOperator` and `C¹` Sensitivity Theorems -/

section ForcingAndInitialSensitivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a Banach space `E`, `volterraDerivOperator φx c d x` is a continuous linear homeomorphism
(`ContinuousLinearMap.IsInvertible`) whenever `x` stays in `R`. -/
theorem isInvertible_volterraDerivOperator_of_mem {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {a b L M c d : ℝ}
    (hφ : IsVolterraUniformC1On φ φx R a b L M) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    {x : C(Icc c d, E)}
    (hxR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, Set.IccExtend hcd.le x s) ∈ R) :
    (volterraDerivOperator φx c d x).IsInvertible := by
  obtain ⟨ψ, hψ, hψ_Ico, _⟩ := hφ.exists_isContInTPiecewiseContInS_deriv hcd hsub
    (ContinuousMap.IccExtend hcd.le x).continuous.continuousOn hxR
  obtain ⟨M', hM'0, hM'⟩ := hψ.exists_norm_le
  have hzero_pc : IsPiecewiseContinuousOn (0 : ℝ → E) c d :=
    isPiecewiseContinuousOn_of_continuousOn continuousOn_const
  let T : C(Icc c d, E) →L[ℝ] C(Icc c d, E) := volterraDerivOperator φx c d x
  have hT_eq_ψ : ∀ w : C(Icc c d, E), ∀ t : Icc c d,
      T w t = w t - ∫ s in c..t.1, ψ t.1 s (Set.IccExtend hcd.le w s) := by
    intro w t
    rw [volterraDerivOperator_apply_of_mem hφ hcd hsub hxR w t]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ s ∂volume, s ≠ d by simp [ae_iff, measure_singleton]] with s hsd hs
    rw [uIoc_of_le t.2.1] at hs
    rw [hψ_Ico t.1 t.2 s ⟨hs.1.le, lt_of_le_of_ne (hs.2.trans t.2.2) hsd⟩]
    rfl
  have hbij : Function.Bijective T.toLinearMap := by
    refine ⟨fun w₁ w₂ hw ↦ ?_, fun ζ ↦ ?_⟩
    · obtain ⟨y, _, _, hy_uniq⟩ := existsUnique_continuousOn_volterra hψ hzero_pc
        (ContinuousMap.IccExtend hcd.le (T w₁)).continuous.continuousOn (left_mem_Icc.mpr hcd.le)
      have hsol : ∀ w : C(Icc c d, E), T w = T w₁ →
          ∀ t ∈ Icc c d, Set.IccExtend hcd.le (T w₁) t =
            Set.IccExtend hcd.le w t - ∫ s in c..t, (ψ t s (Set.IccExtend hcd.le w s) + 0) := by
        intro w hTw t ht
        simp only [add_zero, Set.IccExtend_of_mem hcd.le _ ht, ← hTw]
        exact hT_eq_ψ w ⟨t, ht⟩
      have h1 := hy_uniq (Set.IccExtend hcd.le w₁)
        (ContinuousMap.IccExtend hcd.le w₁).continuous.continuousOn (hsol w₁ rfl)
      have h2 := hy_uniq (Set.IccExtend hcd.le w₂)
        (ContinuousMap.IccExtend hcd.le w₂).continuous.continuousOn (hsol w₂ hw.symm)
      ext t
      have heq : Set.IccExtend hcd.le w₁ t.1 = Set.IccExtend hcd.le w₂ t.1 :=
        (h1 t.2).trans (h2 t.2).symm
      rwa [Set.IccExtend_val, Set.IccExtend_val] at heq
    · obtain ⟨y, hy_cont, hy_eq, _⟩ := existsUnique_continuousOn_volterra hψ hzero_pc
        (ContinuousMap.IccExtend hcd.le ζ).continuous.continuousOn (left_mem_Icc.mpr hcd.le)
      let yC : C(Icc c d, E) := ⟨fun t ↦ y t.1, continuousOn_iff_continuous_domRestrict.mp hy_cont⟩
      refine ⟨yC, ?_⟩
      ext t
      change T yC t = ζ t
      rw [hT_eq_ψ yC t]
      have h1 := hy_eq t.1 t.2
      change Set.IccExtend hcd.le ζ t.1 =
        y t.1 - ∫ s in c..t.1, (ψ t.1 s (y s) + (0 : ℝ → E) s) at h1
      rw [Set.IccExtend_val] at h1
      simp only [Pi.zero_apply, add_zero] at h1
      have hint_eq : ∫ s in c..t.1, ψ t.1 s (Set.IccExtend hcd.le yC s) =
          ∫ s in c..t.1, ψ t.1 s (y s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        have hs_cd : s ∈ Icc c d :=
          uIcc_subset_Icc (left_mem_Icc.mpr hcd.le) t.2 hs
        rw [Set.IccExtend_of_mem hcd.le yC hs_cd]
        rfl
      rw [hint_eq, h1]
      rfl
  let e_lin := LinearEquiv.ofBijective T.toLinearMap hbij
  let C_inv : ℝ := Real.exp (M' * (d - c))
  have hinv_bd : ∀ ζ : C(Icc c d, E), ‖e_lin.symm ζ‖ ≤ C_inv * ‖ζ‖ := by
    intro ζ
    let w : C(Icc c d, E) := e_lin.symm ζ
    have hTw : T w = ζ := e_lin.apply_symm_apply ζ
    let u : ℝ → ℝ := fun s ↦ ‖Set.IccExtend hcd.le w s‖
    have hu_cont : ContinuousOn u (Icc c d) :=
      continuous_norm.comp_continuousOn (ContinuousMap.IccExtend hcd.le w).continuous.continuousOn
    have hu_le : ∀ t ∈ Icc c d, u t ≤ ‖ζ‖ + M' * ∫ s in c..t, u s := by
      intro t ht
      have hval : w ⟨t, ht⟩ = ζ ⟨t, ht⟩ + ∫ s in c..t, ψ t s (Set.IccExtend hcd.le w s) := by
        have h1 := hT_eq_ψ w ⟨t, ht⟩
        rw [hTw] at h1
        calc w ⟨t, ht⟩
            = (w ⟨t, ht⟩ - ∫ s in c..t, ψ t s (Set.IccExtend hcd.le w s)) +
                ∫ s in c..t, ψ t s (Set.IccExtend hcd.le w s) := (sub_add_cancel _ _).symm
          _ = ζ ⟨t, ht⟩ + ∫ s in c..t, ψ t s (Set.IccExtend hcd.le w s) := by rw [← h1]
      have hsub_uIcc : uIcc c t ⊆ uIcc c d := by
        rw [uIcc_of_le hcd.le]
        exact uIcc_subset_Icc (left_mem_Icc.mpr hcd.le) ht
      have hint_u : IntervalIntegrable (fun s ↦ M' * u s) volume c t :=
        ((hu_cont.intervalIntegrable_of_Icc hcd.le).mono_set hsub_uIcc).const_mul M'
      have hint_le : ‖∫ s in c..t, ψ t s (Set.IccExtend hcd.le w s)‖ ≤ ∫ s in c..t, M' * u s := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hint_u
        filter_upwards with s hs
        have hs_cd : s ∈ Icc c d := ⟨hs.1.le, hs.2.trans ht.2⟩
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hM' t ht s hs_cd) le_rfl (norm_nonneg _) hM'0)
      calc u t = ‖w ⟨t, ht⟩‖ := by simp [u, Set.IccExtend_of_mem hcd.le w ht]
        _ ≤ ‖ζ ⟨t, ht⟩‖ + ‖∫ s in c..t, ψ t s (Set.IccExtend hcd.le w s)‖ := by
            rw [hval]; exact norm_add_le _ _
        _ ≤ ‖ζ‖ + ∫ s in c..t, M' * u s := add_le_add (ζ.norm_coe_le_norm ⟨t, ht⟩) hint_le
        _ = ‖ζ‖ + M' * ∫ s in c..t, u s := by rw [intervalIntegral.integral_const_mul]
    have hgron := gronwall_integral_nonneg_right hcd.le hu_cont (fun _ _ ↦ norm_nonneg _)
      (norm_nonneg ζ) hM'0 hu_le
    rw [ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le (norm_nonneg ζ))]
    intro t
    calc ‖w t‖ = u t.1 := by simp [u, Set.IccExtend_val]
      _ ≤ ‖ζ‖ * Real.exp (M' * (t.1 - c)) := hgron t.1 t.2
      _ ≤ ‖ζ‖ * Real.exp (M' * (d - c)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg ζ)
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right t.2.2 c) hM'0
      _ = C_inv * ‖ζ‖ := mul_comm _ _
  let g : C(Icc c d, E) →L[ℝ] C(Icc c d, E) := e_lin.symm.toLinearMap.mkContinuous C_inv hinv_bd
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · ext ζ t
    change e_lin (e_lin.symm ζ) t = ζ t
    rw [e_lin.apply_symm_apply]
  · ext w t
    change e_lin.symm (e_lin w) t = w t
    rw [e_lin.symm_apply_apply]

/-- Linear homeomorphism property of `volterraDerivOperator φx c d x` for `x` in
`volterraOpenTube x_ref c d γ`. -/
theorem isInvertible_volterraDerivOperator {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref : ℝ → E}
    {a b L M c d γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R)
    {x : C(Icc c d, E)} (hx : x ∈ volterraOpenTube x_ref c d γ) :
    (volterraDerivOperator φx c d x).IsInvertible := by
  refine isInvertible_volterraDerivOperator_of_mem hφ hcd hsub fun t ht s hs ↦ hR t ht s hs _ ?_
  rw [Set.IccExtend_of_mem hcd.le x hs]
  exact hx ⟨s, hs⟩

private lemma tendsto_diffQuot_of_hasFDerivAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {f' : X →L[ℝ] Y} {x₀ v : X} (hf : HasFDerivAt f f' x₀) :
    Tendsto (fun lam : ℝ ↦ lam⁻¹ • (f (x₀ + lam • v) - f x₀)) (𝓝[≠] 0) (𝓝 (f' v)) := by
  have hline : HasDerivAt (fun lam : ℝ ↦ x₀ + lam • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hf' : HasFDerivAt f f' (x₀ + (0 : ℝ) • v) := by simpa using hf
  have hcomp : HasDerivAt (fun lam : ℝ ↦ f (x₀ + lam • v)) (f' v) 0 :=
    hf'.comp_hasDerivAt (0 : ℝ) hline
  simpa using hasDerivAt_iff_tendsto_slope_zero.mp hcomp

/-- **General `C¹` forcing sensitivity for nonlinear Volterra integral equations**: around a
solution `x₀ ∈ volterraOpenTube x_ref c d γ` of `x₀(t) = ζ₀(t) + ∫_c^t φ(t, s, x₀(s)) ds`, there
exist an open neighborhood `W ⊆ C([c, d], E)` of `ζ₀` and a `C¹` solution operator
`Ψ : C([c, d], E) → C([c, d], E)` on `W` with `Ψ ζ₀ = x₀` mapping into
`volterraOpenTube x_ref c d γ`, solving the Volterra equation for each `ζ ∈ W`, agreeing with any
continuous solution staying in `R`, and whose Fréchet derivative `ξ = fderiv ℝ Ψ ζ₀ η` solves the
unique linearized Volterra integral equation. -/
theorem contDiffAt_volterra_forcing_solution {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref : ℝ → E}
    {a b L M c d γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) (hγ : 0 < γ)
    (hx_ref : ContinuousOn x_ref (Icc c d))
    (hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R)
    {ζ₀ x₀ : C(Icc c d, E)} (hx₀ : x₀ ∈ volterraOpenTube x_ref c d γ)
    (hsol₀ : ∀ t : Icc c d, x₀ t = ζ₀ t + ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le x₀ s)) :
    ∃ (W : Set C(Icc c d, E)) (Ψ : C(Icc c d, E) → C(Icc c d, E)),
      IsOpen W ∧ ζ₀ ∈ W ∧ ContDiffOn ℝ 1 Ψ W ∧ Ψ ζ₀ = x₀ ∧
      (∀ ζ ∈ W, Ψ ζ ∈ volterraOpenTube x_ref c d γ) ∧
      (∀ ζ ∈ W, ∀ t : Icc c d,
        Ψ ζ t = ζ t + ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le (Ψ ζ) s)) ∧
      (∀ ζ ∈ W, ∀ u : ℝ → E, ContinuousOn u (Icc c d) →
        (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, u s) ∈ R) →
        (∀ (t : ℝ) (ht : t ∈ Icc c d), u t = ζ ⟨t, ht⟩ + ∫ s in c..t, φ t s (u s)) →
        ∀ t : Icc c d, u t.1 = Ψ ζ t) ∧
      (∀ η : C(Icc c d, E),
        Tendsto (fun lam : ℝ ↦ lam⁻¹ • (Ψ (ζ₀ + lam • η) - Ψ ζ₀))
          (𝓝[≠] 0) (𝓝 (fderiv ℝ Ψ ζ₀ η)) ∧
        (∀ t : Icc c d, fderiv ℝ Ψ ζ₀ η t = η t +
          ∫ s in c..t.1,
            φx t.1 s (Set.IccExtend hcd.le x₀ s) (Set.IccExtend hcd.le (fderiv ℝ Ψ ζ₀ η) s)) ∧
        (∀ w : C(Icc c d, E),
          (∀ t : Icc c d, w t = η t +
            ∫ s in c..t.1, φx t.1 s (Set.IccExtend hcd.le x₀ s) (Set.IccExtend hcd.le w s)) →
          w = fderiv ℝ Ψ ζ₀ η)) := by
  let U : Set C(Icc c d, E) := volterraOpenTube x_ref c d γ
  have hU_open : IsOpen U := isOpen_volterraOpenTube hx_ref
  let G : Set (C(Icc c d, E) × C(Icc c d, E)) := Set.univ ×ˢ U
  have hG_open : IsOpen G := isOpen_univ.prod hU_open
  let F : C(Icc c d, E) × C(Icc c d, E) → C(Icc c d, E) :=
    fun p ↦ volterraOperator φ c d p.2 - p.1
  have hsnd_c1 : ContDiffOn ℝ 1 (fun p : C(Icc c d, E) × C(Icc c d, E) ↦ p.2) G :=
    (ContinuousLinearMap.snd ℝ C(Icc c d, E) C(Icc c d, E)).contDiff.contDiffOn
  have hfst_c1 : ContDiffOn ℝ 1 (fun p : C(Icc c d, E) × C(Icc c d, E) ↦ p.1) G :=
    (ContinuousLinearMap.fst ℝ C(Icc c d, E) C(Icc c d, E)).contDiff.contDiffOn
  have hF_c1 : ContDiffOn ℝ 1 F G :=
    ((contDiffOn_volterraOperator hφ hcd hsub hγ hx_ref hR).comp hsnd_c1
      (fun _ (hp : _ ∈ G) ↦ hp.2)).sub hfst_c1
  have hF_deriv : ∀ p ∈ G, HasFDerivAt F
      (volterraDerivOperator φx c d p.2 ∘L
        ContinuousLinearMap.snd ℝ C(Icc c d, E) C(Icc c d, E) -
        ContinuousLinearMap.fst ℝ C(Icc c d, E) C(Icc c d, E)) p := by
    intro p hp
    have h1 : HasFDerivAt (fun q : C(Icc c d, E) × C(Icc c d, E) ↦ volterraOperator φ c d q.2)
        (volterraDerivOperator φx c d p.2 ∘L
          ContinuousLinearMap.snd ℝ C(Icc c d, E) C(Icc c d, E)) p :=
      (hasFDerivAt_volterraOperator hφ hcd hsub hγ hx_ref hR hp.2).comp p
        ((ContinuousLinearMap.snd ℝ C(Icc c d, E) C(Icc c d, E)).hasFDerivAt (x := p))
    have h2 : HasFDerivAt (fun q : C(Icc c d, E) × C(Icc c d, E) ↦ q.1)
        (ContinuousLinearMap.fst ℝ C(Icc c d, E) C(Icc c d, E)) p :=
      (ContinuousLinearMap.fst ℝ C(Icc c d, E) C(Icc c d, E)).hasFDerivAt (x := p)
    exact h1.sub h2
  have hF0 : F (ζ₀, x₀) = 0 := by
    ext t
    change volterraOperator φ c d x₀ t - ζ₀ t = 0
    rw [volterraOperator_apply hφ.1 hcd.le hsub hR hx₀ t, hsol₀ t]
    abel
  have hFy_eq : ∀ p ∈ G,
      fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ C(Icc c d, E) C(Icc c d, E) =
        volterraDerivOperator φx c d p.2 := by
    intro p hp
    rw [(hF_deriv p hp).fderiv]
    ext y t
    simp
  have hFx_eq : ∀ p ∈ G,
      fderiv ℝ F p ∘L ContinuousLinearMap.inl ℝ C(Icc c d, E) C(Icc c d, E) =
        -ContinuousLinearMap.id ℝ C(Icc c d, E) := by
    intro p hp
    rw [(hF_deriv p hp).fderiv]
    ext y t
    simp
  have hFy_inv : (fderiv ℝ F (ζ₀, x₀) ∘L
      ContinuousLinearMap.inr ℝ C(Icc c d, E) C(Icc c d, E)).IsInvertible := by
    rw [hFy_eq (ζ₀, x₀) ⟨trivial, hx₀⟩]
    exact isInvertible_volterraDerivOperator hφ hcd hsub hR hx₀
  obtain ⟨W, Ψ, hW_open, hζ₀W, hΨ_c1, hΨ₀, hΨ_G, hF_Ψ, _, hΨ_fderiv⟩ :=
    implicit_function_c1 (hG_open.mem_nhds ⟨trivial, hx₀⟩) hF_c1 hF0 hFy_inv
  refine ⟨W, Ψ, hW_open, hζ₀W, hΨ_c1, hΨ₀, fun ζ hζ ↦ (hΨ_G ζ hζ).2,
    fun ζ hζ t ↦ ?_, fun ζ hζ u hu_cont huR hu_sol t ↦ ?_, fun η ↦ ?_⟩
  · have hΨ_mem : Ψ ζ ∈ U := (hΨ_G ζ hζ).2
    have hzero := DFunLike.congr_fun (hF_Ψ ζ hζ) t
    change volterraOperator φ c d (Ψ ζ) t - ζ t = 0 at hzero
    rw [volterraOperator_apply hφ.1 hcd.le hsub hR hΨ_mem t] at hzero
    exact eq_add_of_sub_eq (sub_eq_zero.mp hzero)
  · have hΨ_mem : Ψ ζ ∈ U := (hΨ_G ζ hζ).2
    have hΨR : ∀ r ∈ Icc c d, ∀ s ∈ Icc c d, (r, s, Set.IccExtend hcd.le (Ψ ζ) s) ∈ R := by
      intro r hr s hs
      rw [Set.IccExtend_of_mem hcd.le (Ψ ζ) hs]
      exact hR r hr s hs _ (hΨ_mem ⟨s, hs⟩)
    have hΨ_sol : ∀ r ∈ Icc c d, Set.IccExtend hcd.le (Ψ ζ) r =
        Set.IccExtend hcd.le ζ r + ∫ s in c..r, φ r s (Set.IccExtend hcd.le (Ψ ζ) s) := by
      intro r hr
      have hzero := DFunLike.congr_fun (hF_Ψ ζ hζ) ⟨r, hr⟩
      change volterraOperator φ c d (Ψ ζ) ⟨r, hr⟩ - ζ ⟨r, hr⟩ = 0 at hzero
      rw [volterraOperator_apply hφ.1 hcd.le hsub hR hΨ_mem ⟨r, hr⟩] at hzero
      simpa [Set.IccExtend_of_mem hcd.le _ hr] using eq_add_of_sub_eq (sub_eq_zero.mp hzero)
    have hu_sol' : ∀ r ∈ Icc c d, u r =
        Set.IccExtend hcd.le ζ r + ∫ s in c..r, φ r s (u s) := by
      intro r hr
      rw [Set.IccExtend_of_mem hcd.le ζ hr]
      exact hu_sol r hr
    have heq := volterra_eqOn_of_eq_forcing hφ.1 hcd.le hsub (left_mem_Icc.mpr hcd.le)
      hu_cont (ContinuousMap.IccExtend hcd.le (Ψ ζ)).continuous.continuousOn huR hΨR
      hu_sol' hΨ_sol (fun _ _ ↦ rfl) t.2
    simpa [Set.IccExtend_val] using heq
  · have hΨ_diff : DifferentiableAt ℝ Ψ ζ₀ :=
      ((contDiffOn_one_iff_hasFDerivAt hW_open).mp hΨ_c1).1 ζ₀ hζ₀W
    have hfderiv₀ : fderiv ℝ Ψ ζ₀ = (volterraDerivOperator φx c d x₀).inverse := by
      have h1 := hΨ_fderiv ζ₀ hζ₀W
      rw [hFy_eq _ (hΨ_G ζ₀ hζ₀W), hFx_eq _ (hΨ_G ζ₀ hζ₀W), hΨ₀] at h1
      rw [h1]
      ext v s
      simp
    have hinv_x₀ := isInvertible_volterraDerivOperator hφ hcd hsub hR hx₀
    have hT_ξ : volterraDerivOperator φx c d x₀ (fderiv ℝ Ψ ζ₀ η) = η := by
      have h1 : (volterraDerivOperator φx c d x₀).inverse η = fderiv ℝ Ψ ζ₀ η := by rw [hfderiv₀]
      exact (hinv_x₀.inverse_apply_eq.mp h1).symm
    refine ⟨tendsto_diffQuot_of_hasFDerivAt hΨ_diff.hasFDerivAt, fun t ↦ ?_, fun w hw ↦ ?_⟩
    · have hpt := DFunLike.congr_fun hT_ξ t
      rw [volterraDerivOperator_apply hφ hcd hsub hR hx₀ (fderiv ℝ Ψ ζ₀ η) t] at hpt
      exact eq_add_of_sub_eq hpt
    · have hTw : volterraDerivOperator φx c d x₀ w = η := by
        ext t
        rw [volterraDerivOperator_apply hφ hcd hsub hR hx₀ w t, hw t]
        abel
      have h1 : (volterraDerivOperator φx c d x₀).inverse η = w :=
        hinv_x₀.inverse_apply_eq.mpr hTw.symm
      rw [hfderiv₀, h1]

/-- Interiority-based variant of `contDiffAt_volterra_forcing_solution`: if `(t, s, x₀ s) ∈ int R`
for all `t, s ∈ [c, d]`, there exist an open neighborhood `W` of `ζ₀` and a `C¹` forcing-to-solution
operator `Ψ` on `W` with linearized variational derivative. -/
theorem contDiffAt_volterra_forcing_solution_of_interior {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)}
    {a b L M c d : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (hcd : c < d) (hsub : Icc c d ⊆ Icc a b)
    {ζ₀ : C(Icc c d, E)} {x₀ : ℝ → E} (hx₀_cont : ContinuousOn x₀ (Icc c d))
    (hx₀_int : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, x₀ s) ∈ interior R)
    (hsol₀ : ∀ t : Icc c d, x₀ t.1 = ζ₀ t + ∫ s in c..t.1, φ t.1 s (x₀ s)) :
    ∃ (W : Set C(Icc c d, E)) (Ψ : C(Icc c d, E) → C(Icc c d, E)),
      IsOpen W ∧ ζ₀ ∈ W ∧ ContDiffOn ℝ 1 Ψ W ∧
      (∀ t : Icc c d, Ψ ζ₀ t = x₀ t.1) ∧
      (∀ ζ ∈ W, ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, Set.IccExtend hcd.le (Ψ ζ) s) ∈ R) ∧
      (∀ ζ ∈ W, ∀ t : Icc c d,
        Ψ ζ t = ζ t + ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le (Ψ ζ) s)) ∧
      (∀ ζ ∈ W, ∀ u : ℝ → E, ContinuousOn u (Icc c d) →
        (∀ t ∈ Icc c d, ∀ s ∈ Icc c d, (t, s, u s) ∈ R) →
        (∀ (t : ℝ) (ht : t ∈ Icc c d), u t = ζ ⟨t, ht⟩ + ∫ s in c..t, φ t s (u s)) →
        ∀ t : Icc c d, u t.1 = Ψ ζ t) ∧
      (∀ η : C(Icc c d, E),
        Tendsto (fun lam : ℝ ↦ lam⁻¹ • (Ψ (ζ₀ + lam • η) - Ψ ζ₀))
          (𝓝[≠] 0) (𝓝 (fderiv ℝ Ψ ζ₀ η)) ∧
        (∀ t : Icc c d, fderiv ℝ Ψ ζ₀ η t = η t +
          ∫ s in c..t.1, φx t.1 s (x₀ s) (Set.IccExtend hcd.le (fderiv ℝ Ψ ζ₀ η) s)) ∧
        (∀ w : C(Icc c d, E),
          (∀ t : Icc c d, w t = η t +
            ∫ s in c..t.1, φx t.1 s (x₀ s) (Set.IccExtend hcd.le w s)) →
          w = fderiv ℝ Ψ ζ₀ η)) := by
  obtain ⟨ρ, hρ, htube⟩ := exists_tube_around_compact_image
    (isCompact_Icc.prod isCompact_Icc)
    (hx₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    (fun p hp ↦ hx₀_int p.1 hp.1 p.2 hp.2)
  have hR : ∀ t ∈ Icc c d, ∀ s ∈ Icc c d, ∀ v : E, ‖v - x₀ s‖ < ρ → (t, s, v) ∈ R :=
    fun t ht s hs v hv ↦ htube (t, s) ⟨ht, hs⟩ t s (by simp [hρ]) (by simp [hρ]) v hv
  let x₀C : C(Icc c d, E) := ⟨fun t ↦ x₀ t.1, continuousOn_iff_continuous_domRestrict.mp hx₀_cont⟩
  have hx₀_tube : x₀C ∈ volterraOpenTube x₀ c d ρ := fun s ↦ by
    change ‖x₀ s.1 - x₀ s.1‖ < ρ
    simp [hρ]
  have heq_ext : ∀ t : Icc c d, ∀ s ∈ uIcc c t.1, Set.IccExtend hcd.le x₀C s = x₀ s := by
    intro t s hs
    have hs_cd : s ∈ Icc c d := uIcc_subset_Icc (left_mem_Icc.mpr hcd.le) t.2 hs
    rw [Set.IccExtend_of_mem hcd.le x₀C hs_cd]
    rfl
  have hsol₀' : ∀ t : Icc c d, x₀C t = ζ₀ t +
      ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le x₀C s) := by
    intro t
    have hcongr : ∫ s in c..t.1, φ t.1 s (Set.IccExtend hcd.le x₀C s) =
        ∫ s in c..t.1, φ t.1 s (x₀ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [heq_ext t s hs]
    rw [hcongr]
    exact hsol₀ t
  obtain ⟨W, Ψ, hW_open, hζ₀W, hΨ_c1, hΨ₀, hΨ_tube, hΨ_sol, hΨ_uniq, hΨ_var⟩ :=
    contDiffAt_volterra_forcing_solution hφ hcd hsub hρ hx₀_cont hR hx₀_tube hsol₀'
  refine ⟨W, Ψ, hW_open, hζ₀W, hΨ_c1, fun t ↦ by rw [hΨ₀]; rfl,
    fun ζ hζ t ht s hs ↦ ?_, hΨ_sol, hΨ_uniq, fun η ↦ ?_⟩
  · rw [Set.IccExtend_of_mem hcd.le (Ψ ζ) hs]
    exact hR t ht s hs _ (hΨ_tube ζ hζ ⟨s, hs⟩)
  · obtain ⟨htend, hlin, hlin_uniq⟩ := hΨ_var η
    refine ⟨htend, fun t ↦ ?_, fun w hw ↦ hlin_uniq w fun t ↦ ?_⟩
    · rw [hlin t]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by rw [heq_ext t s hs]
    · rw [hw t]
      congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by rw [heq_ext t s hs]

omit [CompleteSpace E] in
/-- Continuous linear embedding `z ↦ ContinuousMap.const (Icc c d) z` of constant trajectories into
`C([c, d], E)`. -/
noncomputable def constContinuousMapCLM (c d : ℝ) : E →L[ℝ] C(Icc c d, E) :=
  (IsLinearMap.with_bound (𝕜 := ℝ) (f := fun z : E ↦ ContinuousMap.const (Icc c d) z)
    ⟨fun x y ↦ by ext; simp, fun r x ↦ by ext; simp⟩ 1
    (fun z ↦ by
      rw [one_mul]
      exact ContinuousMap.norm_le _ (norm_nonneg z) |>.mpr fun _ ↦ le_rfl)).toContinuousLinearMap

omit [CompleteSpace E] in
/-- Definitional unfolding of `constContinuousMapCLM`. -/
lemma constContinuousMapCLM_def (c d : ℝ) :
    constContinuousMapCLM (E := E) c d =
      (IsLinearMap.with_bound (𝕜 := ℝ) (f := fun z : E ↦ ContinuousMap.const (Icc c d) z)
        ⟨fun x y ↦ by ext; simp, fun r x ↦ by ext; simp⟩ 1
        (fun z ↦ by
          rw [one_mul]
          exact ContinuousMap.norm_le _ (norm_nonneg z) |>.mpr
            fun _ ↦ le_rfl)).toContinuousLinearMap := by
  rfl

omit [CompleteSpace E] in
/-- Evaluation of `constContinuousMapCLM`. -/
@[simp, grind =]
lemma constContinuousMapCLM_apply (c d : ℝ) (z : E) (t : Icc c d) :
    constContinuousMapCLM c d z t = z := by
  rfl

/-- **`C¹` initial-value sensitivity on an open tube**: around a continuous solution `x₀` on
`[t₀, t₁]` staying inside `volterraOpenTube x_ref t₀ t₁ γ`, there exist `δ > 0` and a `C¹` map
`Φ : E → C([t₀, t₁], E)` on `Metric.ball (x₀ t₀) δ` sending each initial value `z` to the unique
continuous Volterra solution on `[t₀, t₁]`, whose directional derivative
`ξ_y = fderiv ℝ Φ (x₀ t₀) y` solves the linearized integral equation. -/
theorem contDiffAt_volterra_initialValue_tube {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x_ref x₀ : ℝ → E}
    {a b L M t₀ t₁ γ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (ht : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ Icc a b) (hγ : 0 < γ)
    (hx_ref : ContinuousOn x_ref (Icc t₀ t₁))
    (hR : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ v : E, ‖v - x_ref s‖ < γ → (t, s, v) ∈ R)
    (hx₀_cont : ContinuousOn x₀ (Icc t₀ t₁))
    (hx₀_tube : ∀ s ∈ Icc t₀ t₁, ‖x₀ s - x_ref s‖ < γ)
    (hx₀_sol : ∀ t ∈ Icc t₀ t₁, x₀ t = x₀ t₀ + ∫ s in t₀..t, φ t s (x₀ s)) :
    ∃ (δ : ℝ) (Φ : E → C(Icc t₀ t₁, E)),
      0 < δ ∧ ContDiffOn ℝ 1 Φ (Metric.ball (x₀ t₀) δ) ∧ ContDiffAt ℝ 1 Φ (x₀ t₀) ∧
      (∀ t : Icc t₀ t₁, Φ (x₀ t₀) t = x₀ t.1) ∧
      (∀ z ∈ Metric.ball (x₀ t₀) δ, Φ z ∈ volterraOpenTube x_ref t₀ t₁ γ) ∧
      (∀ z ∈ Metric.ball (x₀ t₀) δ, ∀ t : Icc t₀ t₁,
        Φ z t = z + ∫ s in t₀..t.1, φ t.1 s (Set.IccExtend ht.le (Φ z) s)) ∧
      (∀ z ∈ Metric.ball (x₀ t₀) δ, ∀ u : ℝ → E, ContinuousOn u (Icc t₀ t₁) →
        (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, u s) ∈ R) →
        (∀ t ∈ Icc t₀ t₁, u t = z + ∫ s in t₀..t, φ t s (u s)) →
        ∀ t : Icc t₀ t₁, u t.1 = Φ z t) ∧
      (∀ y : E,
        Tendsto (fun lam : ℝ ↦ lam⁻¹ • (Φ (x₀ t₀ + lam • y) - Φ (x₀ t₀)))
          (𝓝[≠] 0) (𝓝 (fderiv ℝ Φ (x₀ t₀) y)) ∧
        (∀ t : Icc t₀ t₁, fderiv ℝ Φ (x₀ t₀) y t = y +
          ∫ s in t₀..t.1, φx t.1 s (x₀ s) (Set.IccExtend ht.le (fderiv ℝ Φ (x₀ t₀) y) s)) ∧
        (∀ w : C(Icc t₀ t₁, E),
          (∀ t : Icc t₀ t₁, w t = y +
            ∫ s in t₀..t.1, φx t.1 s (x₀ s) (Set.IccExtend ht.le w s)) →
          w = fderiv ℝ Φ (x₀ t₀) y)) := by
  let ι : E →L[ℝ] C(Icc t₀ t₁, E) := constContinuousMapCLM t₀ t₁
  let ζ₀ : C(Icc t₀ t₁, E) := ι (x₀ t₀)
  let x₀C : C(Icc t₀ t₁, E) :=
    ⟨fun t ↦ x₀ t.1, continuousOn_iff_continuous_domRestrict.mp hx₀_cont⟩
  have hx₀C_tube : x₀C ∈ volterraOpenTube x_ref t₀ t₁ γ := fun s ↦ hx₀_tube s.1 s.2
  have heq_ext : ∀ t : Icc t₀ t₁, ∀ s ∈ uIcc t₀ t.1, Set.IccExtend ht.le x₀C s = x₀ s := by
    intro t s hs
    have hs_Icc : s ∈ Icc t₀ t₁ := uIcc_subset_Icc (left_mem_Icc.mpr ht.le) t.2 hs
    rw [Set.IccExtend_of_mem ht.le x₀C hs_Icc]
    rfl
  have hsol₀ : ∀ t : Icc t₀ t₁, x₀C t = ζ₀ t +
      ∫ s in t₀..t.1, φ t.1 s (Set.IccExtend ht.le x₀C s) := by
    intro t
    have hcongr : ∫ s in t₀..t.1, φ t.1 s (Set.IccExtend ht.le x₀C s) =
        ∫ s in t₀..t.1, φ t.1 s (x₀ s) :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [heq_ext t s hs]
    rw [hcongr]
    exact hx₀_sol t.1 t.2
  obtain ⟨W, Ψ, hW_open, hζ₀W, hΨ_c1, hΨ₀, hΨ_tube, hΨ_sol, hΨ_uniq, hΨ_var⟩ :=
    contDiffAt_volterra_forcing_solution hφ ht hsub hγ hx_ref hR hx₀C_tube hsol₀
  obtain ⟨δ, hδ, hball_sub⟩ :=
    Metric.isOpen_iff.mp (hW_open.preimage ι.continuous) (x₀ t₀) hζ₀W
  let Φ : E → C(Icc t₀ t₁, E) := fun z ↦ Ψ (ι z)
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (Metric.ball (x₀ t₀) δ) :=
    hΨ_c1.comp ι.contDiff.contDiffOn (fun z hz ↦ hball_sub hz)
  have hΦ_at : ContDiffAt ℝ 1 Φ (x₀ t₀) :=
    hΦ_c1.contDiffAt (Metric.ball_mem_nhds (x₀ t₀) hδ)
  have hΨ_diff : DifferentiableAt ℝ Ψ ζ₀ :=
    ((contDiffOn_one_iff_hasFDerivAt hW_open).mp hΨ_c1).1 ζ₀ hζ₀W
  have hΦ_fderiv : fderiv ℝ Φ (x₀ t₀) = fderiv ℝ Ψ ζ₀ ∘L ι :=
    (hΨ_diff.hasFDerivAt.comp (x₀ t₀) ι.hasFDerivAt).fderiv
  refine ⟨δ, Φ, hδ, hΦ_c1, hΦ_at, fun t ↦ by change Ψ ζ₀ t = x₀ t.1; rw [hΨ₀]; rfl,
    fun z hz ↦ hΨ_tube (ι z) (hball_sub hz),
    fun z hz t ↦ hΨ_sol (ι z) (hball_sub hz) t,
    fun z hz u hu_cont huR hu_sol t ↦ hΨ_uniq (ι z) (hball_sub hz) u hu_cont huR hu_sol t,
    fun y ↦ ?_⟩
  have hΦ_diff : DifferentiableAt ℝ Φ (x₀ t₀) :=
    ((contDiffOn_one_iff_hasFDerivAt Metric.isOpen_ball).mp hΦ_c1).1 (x₀ t₀)
      (Metric.mem_ball_self hδ)
  obtain ⟨_, hlin, hlin_uniq⟩ := hΨ_var (ι y)
  have hξ_eq : fderiv ℝ Φ (x₀ t₀) y = fderiv ℝ Ψ ζ₀ (ι y) := by
    rw [hΦ_fderiv, ContinuousLinearMap.comp_apply]
  refine ⟨tendsto_diffQuot_of_hasFDerivAt hΦ_diff.hasFDerivAt, fun t ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hξ_eq, hlin t, constContinuousMapCLM_apply]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [heq_ext t s hs]
  · rw [hξ_eq]
    refine hlin_uniq w fun t ↦ ?_
    rw [hw t, constContinuousMapCLM_apply]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ by rw [heq_ext t s hs]

/-- **Differentiability with respect to initial data**: if `x₀` is a continuous solution of
`x₀(t) = x₀(t₀) + ∫_{t₀}^t φ(t, s, x₀(s)) ds` on `[t₀, t₁] ⊆ [a, b]` (`t₀ < t₁`) with
`(t, s, x₀(s)) ∈ interior R` for all `t, s ∈ [t₀, t₁]`, then there exist `δ > 0` and a `C¹`
initial-value-to-solution map `Φ : E → C([t₀, t₁], E)` on `Metric.ball (x₀ t₀) δ` assigning to each
`z ∈ Metric.ball (x₀ t₀) δ` the unique continuous Volterra solution on `[t₀, t₁]` staying in `R`,
and for every direction `y : E`, `ξ_y = fderiv ℝ Φ (x₀ t₀) y` is the limit of difference quotients
and the unique continuous solution of `ξ_y(t) = y + ∫_{t₀}^t φ_x(t, s, x₀(s)) ξ_y(s) ds`. -/
theorem contDiffAt_volterra_initialValue {φ : ℝ → ℝ → E → E}
    {φx : ℝ → ℝ → E → (E →L[ℝ] E)} {R : Set (ℝ × ℝ × E)} {x₀ : ℝ → E}
    {a b L M t₀ t₁ : ℝ} (hφ : IsVolterraUniformC1On φ φx R a b L M)
    (ht : t₀ < t₁) (hsub : Icc t₀ t₁ ⊆ Icc a b)
    (hx₀_cont : ContinuousOn x₀ (Icc t₀ t₁))
    (hx₀_int : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, x₀ s) ∈ interior R)
    (hx₀_sol : ∀ t ∈ Icc t₀ t₁, x₀ t = x₀ t₀ + ∫ s in t₀..t, φ t s (x₀ s)) :
    ∃ (δ : ℝ) (Φ : E → C(Icc t₀ t₁, E)),
      0 < δ ∧ ContDiffOn ℝ 1 Φ (Metric.ball (x₀ t₀) δ) ∧ ContDiffAt ℝ 1 Φ (x₀ t₀) ∧
      (∀ t : Icc t₀ t₁, Φ (x₀ t₀) t = x₀ t.1) ∧
      (∀ z ∈ Metric.ball (x₀ t₀) δ, ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁,
        (t, s, Set.IccExtend ht.le (Φ z) s) ∈ R) ∧
      (∀ z ∈ Metric.ball (x₀ t₀) δ, ∀ t : Icc t₀ t₁,
        Φ z t = z + ∫ s in t₀..t.1, φ t.1 s (Set.IccExtend ht.le (Φ z) s)) ∧
      (∀ z ∈ Metric.ball (x₀ t₀) δ, ∀ u : ℝ → E, ContinuousOn u (Icc t₀ t₁) →
        (∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, (t, s, u s) ∈ R) →
        (∀ t ∈ Icc t₀ t₁, u t = z + ∫ s in t₀..t, φ t s (u s)) →
        ∀ t : Icc t₀ t₁, u t.1 = Φ z t) ∧
      (∀ y : E,
        Tendsto (fun lam : ℝ ↦ lam⁻¹ • (Φ (x₀ t₀ + lam • y) - Φ (x₀ t₀)))
          (𝓝[≠] 0) (𝓝 (fderiv ℝ Φ (x₀ t₀) y)) ∧
        (∀ t : Icc t₀ t₁, fderiv ℝ Φ (x₀ t₀) y t = y +
          ∫ s in t₀..t.1, φx t.1 s (x₀ s) (Set.IccExtend ht.le (fderiv ℝ Φ (x₀ t₀) y) s)) ∧
        (∀ w : C(Icc t₀ t₁, E),
          (∀ t : Icc t₀ t₁, w t = y +
            ∫ s in t₀..t.1, φx t.1 s (x₀ s) (Set.IccExtend ht.le w s)) →
          w = fderiv ℝ Φ (x₀ t₀) y)) := by
  obtain ⟨ρ, hρ, htube⟩ := exists_tube_around_compact_image
    (isCompact_Icc.prod isCompact_Icc)
    (hx₀_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    (fun p hp ↦ hx₀_int p.1 hp.1 p.2 hp.2)
  have hR : ∀ t ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, ∀ v : E, ‖v - x₀ s‖ < ρ → (t, s, v) ∈ R :=
    fun t ht' s hs' v hv ↦ htube (t, s) ⟨ht', hs'⟩ t s (by simp [hρ]) (by simp [hρ]) v hv
  have hx₀_tube_ρ : ∀ s ∈ Icc t₀ t₁, ‖x₀ s - x₀ s‖ < ρ := fun _ _ ↦ by simp [hρ]
  obtain ⟨δ, Φ, hδ, hΦ_c1, hΦ_at, hΦ₀, hΦ_tube, hΦ_sol, hΦ_uniq, hΦ_var⟩ :=
    contDiffAt_volterra_initialValue_tube hφ ht hsub hρ hx₀_cont hR hx₀_cont hx₀_tube_ρ hx₀_sol
  refine ⟨δ, Φ, hδ, hΦ_c1, hΦ_at, hΦ₀, fun z hz t ht' s hs' ↦ ?_, hΦ_sol, hΦ_uniq, hΦ_var⟩
  rw [Set.IccExtend_of_mem ht.le (Φ z) hs']
  exact hR t ht' s hs' _ (hΦ_tube z hz ⟨s, hs'⟩)

end ForcingAndInitialSensitivity

end Papers.arxiv_2503_07134
