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

public import Papers.arxiv_2507_06408.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexamples Refuting the Planar Filippov Contraction Theorem (`arXiv:2507.06408`)

Formal refutation of `Theorem 1` (`\label{thm:existence_stability}`) of Pascal Stiefenhofer,
*A Spectral Contraction Framework for Periodic Solutions in Nonsmooth Dynamical Systems*
(`arXiv:2507.06408`), proved under standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`). On `EuclideanSpace ℝ (Fin 2)` with $\Sigma = \{x_0 = 0\}$,
$f^\pm(t, x) = (-x_0 \pm 1, -2 x_1)$, $W = 0$, and $f_{\mathrm{slide}}(t, x) = -2 x$:

1. On `counterexampleDomain` (compact, path-connected, forward-invariant, nonempty interior),
   Assumptions 1 & 2 hold (`assumptions_nonvacuous`), yet three constant $1$-periodic orbits
   coexist (`refute_existence_stability_uniqueness`) and contraction fails for all `(C, ν')`
   (`refute_existence_stability_contraction`).
2. On the compact **convex** square `counterexampleConvexDomain`, even with repaired `(A3)`
   `IsRepairedJumpDirectionalCond` and the jump magnitude inequality on `K ∩ Σ`
   (`repaired_assumptions_nonvacuous`), both failures persist
   (`refute_repaired_existence_stability`).

## Main declarations

- `Papers.«arxiv-2507.06408».counterexampleH`, `counterexamplePlus`, `counterexampleMinus`,
  `counterexampleField`, `counterexampleWeight`, `counterexampleSlide`, `counterexampleDomain`,
  `counterexampleConvexDomain`: planar counterexample Filippov system and invariant domains.
- `Papers.«arxiv-2507.06408».counterexample_isFilippovSetup`,
  `counterexample_convex_forwardInvariant`, `counterexample_forwardInvariant`: Filippov setup and
  forward invariance on both domains.
- `Papers.«arxiv-2507.06408».assumptions_nonvacuous`,
  `Papers.«arxiv-2507.06408».repaired_assumptions_nonvacuous`: joint non-vacuity of the literal
  and strengthened convex-domain hypothesis bundles.
- `Papers.«arxiv-2507.06408».refute_existence_stability_uniqueness`,
  `Papers.«arxiv-2507.06408».refute_existence_stability_contraction`,
  `Papers.«arxiv-2507.06408».refute_repaired_existence_stability`: standard-Lean-axioms
  refutations of `\label{thm:existence_stability}`.

## Source correspondence

- `special_case_final_archive.tex:101-135` (`\label{assump:filippov_system_setup}`,
  `\label{assump:structure_contraction}`): `assumptions_nonvacuous`,
  `repaired_assumptions_nonvacuous`.
- `special_case_final_archive.tex:195-200` (`\label{thm:existence_stability}`):
  `refute_existence_stability_uniqueness`, `refute_existence_stability_contraction`,
  `refute_repaired_existence_stability`.

## Formalization notes

See `README.md#formalization-notes` for full details on the refutation of
`\label{thm:existence_stability}` and omission of downstream `\label{rem:basin_of_attraction}`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2507_06408

/-! ### 1. Counterexample System Definitions and API -/

/-- Switching function $h(x) = x_0$ with switching line $\Sigma = \{x_0 = 0\}$. -/
def counterexampleH (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0
/-- Definitional unfolding of `counterexampleH`. -/
theorem counterexampleH_def :
    counterexampleH = fun x ↦ x 0 := by funext x; rw [counterexampleH]
/-- Evaluation formula for `counterexampleH`. -/
@[simp, grind =]
theorem counterexampleH_apply (x : EuclideanSpace ℝ (Fin 2)) : counterexampleH x = x 0 := by
  rw [counterexampleH]

/-- Positive-side vector field $f^+(t, x) = (-x_0 + 1, -2 x_1)$. -/
def counterexamplePlus (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 + 1, -2 * x 1]
/-- Definitional unfolding of `counterexamplePlus`. -/
theorem counterexamplePlus_def : counterexamplePlus =
    fun _ x ↦ WithLp.toLp 2 ![-x 0 + 1, -2 * x 1] := by funext t x; rw [counterexamplePlus]
/-- Evaluation formula for `counterexamplePlus`. -/
@[simp, grind =]
theorem counterexamplePlus_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexamplePlus t x = WithLp.toLp 2 ![-x 0 + 1, -2 * x 1] := by rw [counterexamplePlus]

/-- Negative-side vector field $f^-(t, x) = (-x_0 - 1, -2 x_1)$. -/
def counterexampleMinus (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-x 0 - 1, -2 * x 1]
/-- Definitional unfolding of `counterexampleMinus`. -/
theorem counterexampleMinus_def : counterexampleMinus =
    fun _ x ↦ WithLp.toLp 2 ![-x 0 - 1, -2 * x 1] := by funext t x; rw [counterexampleMinus]
/-- Evaluation formula for `counterexampleMinus`. -/
@[simp, grind =]
theorem counterexampleMinus_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleMinus t x = WithLp.toLp 2 ![-x 0 - 1, -2 * x 1] := by rw [counterexampleMinus]

/-- Piecewise-smooth vector field switching across $\{x_0 = 0\}$. -/
noncomputable def counterexampleField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if 0 < counterexampleH x then counterexamplePlus t x else counterexampleMinus t x
/-- Definitional unfolding of `counterexampleField`. -/
theorem counterexampleField_def : counterexampleField = fun t x ↦
    if 0 < counterexampleH x then counterexamplePlus t x else counterexampleMinus t x := by
  funext t x; rw [counterexampleField]
/-- Evaluation formula for `counterexampleField`. -/
@[simp, grind =]
theorem counterexampleField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleField t x = if 0 < x 0 then WithLp.toLp 2 ![-x 0 + 1, -2 * x 1]
      else WithLp.toLp 2 ![-x 0 - 1, -2 * x 1] := by
  rw [counterexampleField]; simp

/-- Zero scalar contraction weight $W(t, x) = 0$. -/
def counterexampleWeight (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) : ℝ := 0
/-- Definitional unfolding of `counterexampleWeight`. -/
theorem counterexampleWeight_def : counterexampleWeight = fun _ _ ↦ (0 : ℝ) := by
  funext t x; rw [counterexampleWeight]
/-- Evaluation formula for `counterexampleWeight`. -/
@[simp, grind =]
theorem counterexampleWeight_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleWeight t x = 0 := by rw [counterexampleWeight]

/-- Sliding vector field $f_{\mathrm{slide}}(t, x) = (-2) \cdot x$. -/
def counterexampleSlide (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (-2 : ℝ) • x
/-- Definitional unfolding of `counterexampleSlide`. -/
theorem counterexampleSlide_def : counterexampleSlide = fun _ x ↦ (-2 : ℝ) • x := by
  funext t x; rw [counterexampleSlide]
/-- Evaluation formula for `counterexampleSlide`. -/
@[simp, grind =]
theorem counterexampleSlide_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    counterexampleSlide t x = (-2 : ℝ) • x := by rw [counterexampleSlide]

/-- Compact, path-connected, forward-invariant union of two unit disks
$\overline{B}(e_0, 1) \cup \overline{B}(-e_0, 1)$ meeting $\Sigma$ only at the origin. -/
noncomputable def counterexampleDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (EuclideanSpace.single 0 1) 1 ∪
    Metric.closedBall (EuclideanSpace.single 0 (-1)) 1
/-- Definitional unfolding of `counterexampleDomain`. -/
theorem counterexampleDomain_def : counterexampleDomain =
    Metric.closedBall (EuclideanSpace.single 0 1) 1 ∪
      Metric.closedBall (EuclideanSpace.single 0 (-1)) 1 := by rw [counterexampleDomain]
/-- Membership characterization for `counterexampleDomain`. -/
@[simp, grind =]
theorem mem_counterexampleDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ counterexampleDomain ↔ dist x (EuclideanSpace.single 0 (1 : ℝ)) ≤ 1 ∨
      dist x (EuclideanSpace.single 0 (-1 : ℝ)) ≤ 1 := by
  rw [counterexampleDomain_def]; simp only [Set.mem_union, Metric.mem_closedBall]

/-- Compact, convex, forward-invariant square $[-2, 2]^2$. -/
def counterexampleConvexDomain : Set (EuclideanSpace ℝ (Fin 2)) := {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2}
/-- Definitional unfolding of `counterexampleConvexDomain`. -/
theorem counterexampleConvexDomain_def :
    counterexampleConvexDomain = {x | |x 0| ≤ 2 ∧ |x 1| ≤ 2} := by rw [counterexampleConvexDomain]
/-- Membership characterization for `counterexampleConvexDomain`. -/
@[simp, grind =]
theorem mem_counterexampleConvexDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ counterexampleConvexDomain ↔ |x 0| ≤ 2 ∧ |x 1| ≤ 2 := by
  rw [counterexampleConvexDomain_def]; rfl

/-! ### 2. Filippov Setup, Derivatives, and Contraction Conditions -/

private lemma single_zero_zero (c : ℝ) : (EuclideanSpace.single (0 : Fin 2) c) 0 = c := by
  simp [EuclideanSpace.single]
private lemma single_zero_one (c : ℝ) : (EuclideanSpace.single (0 : Fin 2) c) 1 = 0 := by
  simp [EuclideanSpace.single]

private lemma norm_le_of_sq_le {v : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖v‖ ^ 2 ≤ r ^ 2) : ‖v‖ ≤ r := by by_contra hlt; push Not at hlt; nlinarith [norm_nonneg v]

private lemma toDual_single_zero :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single 0 1) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
  ext v; simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Fin.sum_univ_two, single_zero_zero, single_zero_one]
  change v 0 * 1 + v 1 * 0 = v 0; ring

private lemma gradient_counterexampleH (x : EuclideanSpace ℝ (Fin 2)) :
    gradient counterexampleH x = EuclideanSpace.single 0 1 := by
  have hfd : HasFDerivAt counterexampleH (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall counterexampleH_apply)
  exact (hasGradientAt_iff_hasFDerivAt.mpr (toDual_single_zero ▸ hfd)).gradient

private noncomputable def counterexampleLin :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (VariationalAnalysis.euclideanCLMToMatrix 2 2).symm (Matrix.diagonal ![-1, -2])

private lemma counterexamplePlus_eq_affine (t : ℝ) :
    counterexamplePlus t = fun x ↦ counterexampleLin x + EuclideanSpace.single 0 1 := by
  funext x; apply WithLp.ofLp_injective 2; ext i
  rw [counterexamplePlus_apply, PiLp.add_apply, counterexampleLin,
    VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [EuclideanSpace.single]
private lemma counterexampleMinus_eq_affine (t : ℝ) :
    counterexampleMinus t = fun x ↦ counterexampleLin x + EuclideanSpace.single 0 (-1) := by
  funext x; apply WithLp.ofLp_injective 2; ext i
  rw [counterexampleMinus_apply, PiLp.add_apply, counterexampleLin,
    VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [EuclideanSpace.single]; ring

private lemma contDiff_counterexamplePlus (t : ℝ) : ContDiff ℝ 1 (counterexamplePlus t) := by
  rw [counterexamplePlus_eq_affine]; exact counterexampleLin.contDiff.add contDiff_const
private lemma contDiff_counterexampleMinus (t : ℝ) : ContDiff ℝ 1 (counterexampleMinus t) := by
  rw [counterexampleMinus_eq_affine]; exact counterexampleLin.contDiff.add contDiff_const

private lemma counterexampleField_eventuallyEq_pos {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : 0 < x 0) : counterexampleField t =ᶠ[𝓝 x] counterexamplePlus t := by
  refine Filter.eventually_of_mem ((isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hx) fun z hz ↦ ?_
  rw [counterexampleField_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (by rw [counterexampleH_apply]; exact hz) h
private lemma counterexampleField_eventuallyEq_neg {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x 0 < 0) : counterexampleField t =ᶠ[𝓝 x] counterexampleMinus t := by
  refine Filter.eventually_of_mem ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ)
    (0 : Fin 2)).continuous continuous_const).mem_nhds hx) fun z hz ↦ ?_
  rw [counterexampleField_def]
  exact ite_eq_right_iff.mpr fun h ↦
    absurd (by rw [counterexampleH_apply] at h; exact h) (not_lt_of_gt hz)

private lemma contDiffAt_counterexampleField {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ switchingSurface counterexampleH) : ContDiffAt ℝ 1 (counterexampleField t) x := by
  rw [mem_switchingSurface_iff, counterexampleH_apply] at hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact (contDiff_counterexampleMinus t).contDiffAt.congr_of_eventuallyEq
      (counterexampleField_eventuallyEq_neg hlt)
  · exact (contDiff_counterexamplePlus t).contDiffAt.congr_of_eventuallyEq
      (counterexampleField_eventuallyEq_pos hgt)
private lemma fderiv_counterexampleField {t : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ switchingSurface counterexampleH) :
    fderiv ℝ (counterexampleField t) x = counterexampleLin := by
  rw [mem_switchingSurface_iff, counterexampleH_apply] at hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [(counterexampleField_eventuallyEq_neg hlt).fderiv_eq, counterexampleMinus_eq_affine t]
    exact (counterexampleLin.hasFDerivAt.add_const _).fderiv
  · rw [(counterexampleField_eventuallyEq_pos hgt).fderiv_eq, counterexamplePlus_eq_affine t]
    exact (counterexampleLin.hasFDerivAt.add_const _).fderiv

/-- The counterexample system satisfies `IsFilippovSetup`. -/
theorem counterexample_isFilippovSetup :
    IsFilippovSetup counterexampleH counterexampleField counterexamplePlus counterexampleMinus := by
  rw [isFilippovSetup_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (funext counterexampleH_apply : counterexampleH = _) ▸
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · intro x _; rw [gradient_counterexampleH]; intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [single_zero_zero, PiLp.zero_apply] at h0; exact one_ne_zero h0
  · exact fun t ↦ ⟨(contDiff_counterexamplePlus t).continuous,
      (contDiff_counterexampleMinus t).continuous⟩
  · exact fun t x hx ↦ (contDiffAt_counterexampleField hx).contDiffWithinAt
  · exact fun t x hx ↦ by
      rw [counterexampleField_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  · exact fun t x hx ↦ by
      rw [counterexampleField_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_gt

private lemma counterexample_isPeriodicField : IsPeriodicField 1 counterexampleField :=
  isPeriodicField_iff.mpr ⟨zero_lt_one, fun _ _ ↦ rfl⟩

private lemma counterexample_isSmoothContractionCond (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSmoothContractionCond counterexampleH counterexampleField K counterexampleWeight 1 1 := by
  rw [isSmoothContractionCond_iff]
  have hW : Function.uncurry counterexampleWeight =
      fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) :=
    funext fun p ↦ counterexampleWeight_apply p.1 p.2
  refine ⟨zero_lt_one, hW ▸ continuous_const, fun _ _ ↦ rfl, hW ▸ contDiff_const.contDiffOn,
    fun t x hx ↦ ?_⟩
  have hW0 : orbitalDeriv counterexampleWeight counterexampleField t x = 0 := by
    rw [counterexampleWeight_def]; exact orbitalDeriv_zero counterexampleField t x
  rw [hW0, zero_add, clarkeMaxSymmEig_of_contDiffAt (contDiffAt_counterexampleField hx.2),
    fderiv_counterexampleField hx.2, counterexampleLin, LinearEquiv.apply_symm_apply,
    Matrix.lpLogNorm_diagonal]
  exact Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num

private lemma counterexampleDomain_inter_switchingSurface_subset_zero :
    ∀ x ∈ counterexampleDomain ∩ switchingSurface counterexampleH, x = 0 := by
  intro x ⟨hxK, hxS⟩
  have hx0 : x 0 = 0 := by simpa [mem_switchingSurface_iff] using hxS
  have hsq1 : ∀ c : ℝ, dist x (EuclideanSpace.single 0 c) ≤ 1 → (0 - c) ^ 2 + x 1 ^ 2 ≤ 1 :=
    fun c hc ↦ by
      have hc' : ‖x - EuclideanSpace.single 0 c‖ ≤ 1 := by simpa [dist_eq_norm] using hc
      have hle : ‖x - EuclideanSpace.single 0 c‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (x - EuclideanSpace.single 0 c)]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hle
      simpa [hx0, single_zero_zero, single_zero_one] using hle
  have hx1 : x 1 = 0 := by
    rcases mem_counterexampleDomain_iff.mp hxK with h1 | h2 <;>
      [have := hsq1 1 h1; have := hsq1 (-1) h2] <;> nlinarith [sq_nonneg (x 1)]
  ext i; fin_cases i <;> simp [hx0, hx1]

private lemma counterexample_isJumpDirectionalCond :
    IsJumpDirectionalCond counterexampleH counterexampleField counterexampleDomain 1 1 := by
  rw [isJumpDirectionalCond_iff]; refine ⟨zero_lt_one, fun t x hx y hy hne ↦ False.elim ?_⟩
  exact hne ((counterexampleDomain_inter_switchingSurface_subset_zero x hx).trans
    (counterexampleDomain_inter_switchingSurface_subset_zero y hy).symm)

private lemma counterexample_isSlidingContractionCond (K : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSlidingContractionCond counterexampleH counterexamplePlus counterexampleMinus
      counterexampleSlide K counterexampleWeight 1 := by
  rw [isSlidingContractionCond_iff]
  let smulLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hsl_eq : ∀ t, counterexampleSlide t = fun x ↦ smulLin x := fun t ↦ by
    ext x; simp [smulLin, smul_apply]
  refine ⟨fun t ↦ (hsl_eq t) ▸ smulLin.contDiff, fun t x hx _ ↦ ?_⟩
  have hx0 : x 0 = 0 := by simpa [mem_switchingSurface_iff] using hx.2
  refine ⟨?_, ?_, ?_⟩
  · rw [segment_eq_image]; refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [hx0] <;> ring
  · rw [gradient_counterexampleH, counterexampleSlide_apply, inner_smul_right,
      PiLp.inner_apply, Fin.sum_univ_two, single_zero_zero, single_zero_one]; simp [hx0]
  · have hW0 : orbitalDeriv counterexampleWeight counterexampleSlide t x = 0 := by
      rw [counterexampleWeight_def]; exact orbitalDeriv_zero counterexampleSlide t x
    have hcd : ContDiff ℝ 1 (counterexampleSlide t) := by rw [hsl_eq t]; exact smulLin.contDiff
    have hfd : fderiv ℝ (counterexampleSlide t) x = smulLin := by
      rw [hsl_eq t]; exact smulLin.hasFDerivAt.fderiv
    rw [hW0, zero_add, clarkeTangentialMaxSymmEig_of_contDiffAt hcd.contDiffAt,
      tangentialSymmRayleigh_def, hfd]
    refine csSup_le ⟨_, EuclideanSpace.single 1 1, ⟨by simp, by
      rw [gradient_counterexampleH, PiLp.inner_apply, Fin.sum_univ_two,
        single_zero_zero, single_zero_one]; simp [EuclideanSpace.single]⟩, rfl⟩ ?_
    rintro r ⟨v, ⟨hv_sph, _⟩, rfl⟩
    have hv1 : ‖v‖ = 1 := by simpa using hv_sph
    simp only [smulLin, smul_apply, ContinuousLinearMap.coe_id', id_eq, inner_smul_right,
      real_inner_self_eq_norm_sq, hv1]; norm_num

/-! ### 3. Forward Invariance, Compactness, Path-Connectedness, and Convexity -/

private lemma filippovDirectionalMap_bounds {t : ℝ} {x v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ filippovDirectionalMap counterexampleH counterexampleField t x) :
    v 1 = -2 * x 1 ∧ -1 - x 0 ≤ v 0 ∧ v 0 ≤ 1 - x 0 := by
  have hcases := filippovDirectionalMap_eq_cases counterexample_isFilippovSetup t x
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · have hmem : v ∈ {counterexampleField t x} :=
      (hcases.2.1 (by rw [counterexampleH_apply]; exact hlt)) ▸ hv
    rw [mem_singleton_iff] at hmem; subst hmem
    rw [counterexampleField_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hlt.not_gt]
    exact ⟨by simp, by simp only [Matrix.cons_val_zero]; linarith,
      by simp only [Matrix.cons_val_zero]; linarith⟩
  · have hmem : v ∈ segment ℝ (counterexampleMinus t x) (counterexamplePlus t x) :=
      (hcases.2.2 (mem_switchingSurface_iff.mpr (by rw [counterexampleH_apply]; exact heq))) ▸ hv
    rw [segment_eq_image] at hmem; obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hmem
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, counterexampleMinus_apply,
      counterexamplePlus_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ⟨by ring, by nlinarith, by nlinarith⟩
  · have hmem : v ∈ {counterexampleField t x} :=
      (hcases.1 (by rw [counterexampleH_apply]; exact hgt)) ▸ hv
    rw [mem_singleton_iff] at hmem; subst hmem
    rw [counterexampleField_apply, ite_eq_left_iff.mpr fun h ↦ absurd hgt h]
    exact ⟨by simp, by simp, by simp⟩

private lemma isFilippovSolOn_of_solution {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFilippovSolution counterexampleH counterexampleField γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ODE.IsNonautDiffInclusionSolOn
      (filippovDirectionalMap counterexampleH counterexampleField) a b γ := by
  rw [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff] at hγ
  rcases hab.eq_or_lt with rfl | hlt
  · refine ⟨0, intervalIntegrable_const, fun t ht ↦ by simp [le_antisymm ht.2 ht.1], ?_⟩
    rw [Set.Icc_self, ae_restrict_iff' (measurableSet_singleton a)]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff]] with t hne ht
    exact False.elim (hne (mem_singleton_iff.mp ht))
  · exact (hγ.2 b (ha.trans_lt hlt)).mono ha hab le_rfl

private lemma isAbsolutelyContinuousOn_clm_add_const
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hγ : ODE.IsAbsolutelyContinuousOn γ a b) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ L (γ t) + c) a b := by
  obtain ⟨v, hv, hrep⟩ := hγ
  refine ⟨fun s ↦ L (v s), ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩, fun t ht ↦ ?_⟩
  have hvt : IntervalIntegrable v volume a t :=
    hv.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Set.Icc_subset_Icc_right ht.2)
  dsimp only; rw [hrep t ht, map_add, L.intervalIntegral_comp_comm hvt]; ring

private lemma clm_add_const_le_mul_exp {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hab : a ≤ b) (hac : ODE.IsAbsolutelyContinuousOn γ a b)
    (hae : ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), HasDerivAt γ (deriv γ s) s ∧
      deriv γ s ∈ filippovDirectionalMap counterexampleH counterexampleField s (γ s))
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c r : ℝ)
    (hr : ∀ s, deriv γ s ∈ filippovDirectionalMap counterexampleH counterexampleField s (γ s) →
      L (deriv γ s) ≤ -r * (L (γ s) + c)) :
    L (γ b) + c ≤ (L (γ a) + c) * Real.exp (-r * (b - a)) := by
  refine ODE.le_mul_exp_of_isAbsolutelyContinuousOn_Icc_ae_deriv_le hab
    (isAbsolutelyContinuousOn_clm_add_const hab hac L c) ?_
  filter_upwards [hae] with s ⟨hds, hms⟩
  have hd : HasDerivAt (fun t ↦ L (γ t) + c) (L (deriv γ s)) s :=
    (L.hasFDerivAt.comp_hasDerivAt s hds).add_const c
  rw [hd.deriv]; exact hr s hms

private lemma counterexample_global_coord_bounds {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFilippovSolution counterexampleH counterexampleField γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    |γ b 1| ≤ |γ a 1| * Real.exp (-2 * (b - a)) ∧
      γ b 0 - 1 ≤ (γ a 0 - 1) * Real.exp (-(b - a)) ∧
      -1 - γ b 0 ≤ (-1 - γ a 0) * Real.exp (-(b - a)) := by
  have hsol := isFilippovSolOn_of_solution hγ ha hab
  have hac := hsol.isAbsolutelyContinuousOn; have hae := hsol.ae_hasDerivAt_mem hab
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have h1_pos := clm_add_const_le_mul_exp hab hac hae p1 0 2 fun s hms ↦ by
    dsimp [p1]; linarith [(filippovDirectionalMap_bounds hms).1]
  have h1_neg := clm_add_const_le_mul_exp hab hac hae (-p1) 0 2 fun s hms ↦ by
    simp only [neg_apply]; dsimp [p1]; linarith [(filippovDirectionalMap_bounds hms).1]
  have h0_pos := clm_add_const_le_mul_exp hab hac hae p0 (-1) 1 fun s hms ↦ by
    dsimp [p0]; linarith [(filippovDirectionalMap_bounds hms).2.2]
  have h0_neg := clm_add_const_le_mul_exp hab hac hae (-p0) (-1) 1 fun s hms ↦ by
    simp only [neg_apply]; dsimp [p0]; linarith [(filippovDirectionalMap_bounds hms).2.1]
  simp only [neg_apply, add_zero] at h1_pos h1_neg h0_neg
  dsimp [p0, p1] at h1_pos h1_neg h0_pos h0_neg
  have hexp_nn : 0 ≤ Real.exp (-2 * (b - a)) := (Real.exp_pos _).le
  refine ⟨abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right (neg_le_abs (γ a 1)) hexp_nn],
      h1_pos.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hexp_nn)⟩,
    by simpa [sub_eq_add_neg] using h0_pos, by simpa [sub_eq_add_neg, add_comm] using h0_neg⟩

/-- Forward invariance of the convex domain `counterexampleConvexDomain`. -/
theorem counterexample_convex_forwardInvariant :
    IsForwardInvariant counterexampleH counterexampleField counterexampleConvexDomain := by
  rw [isForwardInvariant_iff]; intro γ hγ hγ0 t ht
  rw [mem_counterexampleConvexDomain_iff] at hγ0 ⊢
  obtain ⟨h1, h0p, h0n⟩ := counterexample_global_coord_bounds hγ le_rfl ht
  simp only [sub_zero] at h1 h0p h0n
  have hγ1 : |γ t 1| ≤ 2 := h1.trans ((mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (by linarith)) (abs_nonneg _)).trans (by linarith [hγ0.2]))
  have hlin : ∀ u ≤ (1 : ℝ), u * Real.exp (-t) ≤ 1 := fun u hu ↦ by
    rcases le_total 0 u with h | h
    · nlinarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
    · nlinarith [Real.exp_pos (-t)]
  have htop := hlin (γ 0 0 - 1) (by linarith [(abs_le.mp hγ0.1).2])
  have hbot := hlin (-1 - γ 0 0) (by linarith [(abs_le.mp hγ0.1).1])
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hγ1⟩

private lemma norm_sub_single_le {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFilippovSolution counterexampleH counterexampleField γ)
    {a b c : ℝ} (hc : c = 1 ∨ c = -1) (ha : 0 ≤ a) (hab : a ≤ b)
    (hside : ∀ s ∈ Set.Icc a b, 0 < c * γ s 0) :
    ‖γ b - EuclideanSpace.single 0 c‖ ≤ ‖γ a - EuclideanSpace.single 0 c‖ := by
  obtain ⟨v, hv, hrep, hae⟩ := isFilippovSolOn_of_solution hγ ha hab
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 c
  have hrep_sub : ∀ t ∈ Set.Icc a b, γ t - p = (γ a - p) + ∫ s in a..t, v s :=
    fun t ht ↦ by rw [hrep t ht]; abel
  have hsq := (ODE.norm_sq_sub_eq_intervalIntegral hab hv hrep_sub).2
  have hae_nonpos : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)), ⟪γ s - p, v s⟫_ℝ ≤ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae,
      ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
    have hs_side : 0 < c * γ s 0 := hside s (Set.Ioc_subset_Icc_self hs_mem)
    have hv_eq : v s = WithLp.toLp 2 ![-(γ s 0 - c), -2 * γ s 1] := by
      rcases hc with rfl | rfl
      · have hp : 0 < γ s 0 := by linarith
        rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup s (γ s)).1
            (by rw [counterexampleH_apply]; exact hp), mem_singleton_iff,
          counterexampleField_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h] at hs
        rw [hs]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp; ring
      · have hn : γ s 0 < 0 := by linarith
        rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup s (γ s)).2.1
            (by rw [counterexampleH_apply]; exact hn), mem_singleton_iff,
          counterexampleField_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn.not_gt] at hs
        rw [hs]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp; ring
    rw [hv_eq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [p, PiLp.sub_apply, single_zero_zero, single_zero_one, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (γ s 0 - c), sq_nonneg (γ s 1)]
  have hint_nonpos : ∫ s in a..b, ⟪γ s - p, v s⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le hab]; exact MeasureTheory.integral_nonpos_of_ae hae_nonpos
  exact norm_le_of_sq_le (norm_nonneg _) (by linarith)

private lemma mem_counterexampleDomain_of_abs_le_one {a : ℝ} (ha : |a| ≤ 1) :
    a • EuclideanSpace.single 0 (1 : ℝ) ∈ counterexampleDomain := by
  rw [mem_counterexampleDomain_iff]; have ha1 := abs_le.mp ha
  rcases le_total 0 a with h0 | h0 <;> [left; right] <;>
    · rw [dist_eq_norm]; refine norm_le_of_sq_le zero_le_one ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simpa [EuclideanSpace.single] using abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isCompact_counterexampleDomain : IsCompact counterexampleDomain := by
  rw [counterexampleDomain_def]; exact (isCompact_closedBall _ _).union (isCompact_closedBall _ _)

private lemma exists_mem_counterexampleDomain_after_of_side
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsFilippovSolution counterexampleH counterexampleField γ)
    {t₀ T c : ℝ} (ht₀ : 0 ≤ t₀) (ht₀T : t₀ < T) (hc : c = 1 ∨ c = -1)
    (hmem : γ t₀ ∈ counterexampleDomain) (hside : 0 < c * γ t₀ 0) :
    ∃ t ∈ Set.Ioc t₀ T, γ t ∈ counterexampleDomain := by
  have h0_pos : ∀ d : ℝ, dist (γ t₀) (EuclideanSpace.single 0 d) ≤ 1 → |γ t₀ 0 - d| ≤ 1 :=
    fun d hd ↦ by
      have h1 := PiLp.norm_apply_le (γ t₀ - EuclideanSpace.single 0 d) 0
      rw [PiLp.sub_apply, single_zero_zero, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans hd
  have hball : dist (γ t₀) (EuclideanSpace.single 0 c) ≤ 1 := by
    rcases mem_counterexampleDomain_iff.mp hmem with h1 | h2 <;> rcases hc with rfl | rfl
    · exact h1
    · exfalso; linarith [(abs_le.mp (h0_pos 1 h1)).1]
    · exfalso; linarith [(abs_le.mp (h0_pos (-1) h2)).2]
    · exact h2
  have hcont : ContinuousWithinAt (fun s ↦ c * γ s 0) (Set.Ici 0) t₀ :=
    continuous_const.continuousWithinAt.mul ((EuclideanSpace.proj (𝕜 := ℝ)
      (0 : Fin 2)).continuous.continuousAt.comp_continuousWithinAt
      ((isFilippovSolution_iff.mp hγ).1 t₀ ht₀))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousWithinAt_iff.mp hcont (c * γ t₀ 0) hside
  let δ : ℝ := min (r / 2) (T - t₀)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (sub_pos.mpr ht₀T)
  have hside_on : ∀ s ∈ Set.Icc t₀ (t₀ + δ), 0 < c * γ s 0 := fun s hs ↦ by
    have hy := hr_ball (ht₀.trans hs.1) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, min_le_left (r / 2) (T - t₀)])
    rw [Real.dist_eq] at hy; linarith [(abs_lt.mp hy).1]
  have hdist_le : dist (γ (t₀ + δ)) (EuclideanSpace.single 0 c) ≤ 1 := by
    rw [dist_eq_norm]; exact (norm_sub_single_le hγ hc ht₀ (by linarith) hside_on).trans
      (by simpa [dist_eq_norm] using hball)
  refine ⟨t₀ + δ, ⟨by linarith, by linarith [min_le_right (r / 2) (T - t₀)]⟩, ?_⟩
  rw [mem_counterexampleDomain_iff]; rcases hc with rfl | rfl <;>
    [exact Or.inl hdist_le; exact Or.inr hdist_le]

/-- Forward invariance of the union-of-disks domain `counterexampleDomain`. -/
theorem counterexample_forwardInvariant :
    IsForwardInvariant counterexampleH counterexampleField counterexampleDomain := by
  rw [isForwardInvariant_iff]; intro γ hγ hγ0 T hT
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact hγ0
  by_contra hT_not
  let S : Set ℝ := {t ∈ Set.Icc 0 T | γ t ∈ counterexampleDomain}
  have hS_closed : IsClosed S :=
    (((isFilippovSolution_iff.mp hγ).1).mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isCompact_counterexampleDomain.isClosed
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  let t₀ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, hT_pos.le⟩, hγ0⟩ hS_bdd
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ hT_not (heq ▸ ht₀_mem.2)
  have hnot_after : ∀ t ∈ Set.Ioc t₀ T, γ t ∉ counterexampleDomain := fun t ht hmem ↦
    absurd (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hmem⟩) (not_le_of_gt ht.1)
  rcases lt_trichotomy (γ t₀ 0) 0 with hlt | heq | hgt
  · obtain ⟨t, ht, hmem⟩ := exists_mem_counterexampleDomain_after_of_side hγ ht₀_mem.1.1 ht₀_lt
      (Or.inr rfl) ht₀_mem.2 (by linarith); exact hnot_after t ht hmem
  · have ht₀_zero : γ t₀ = 0 := counterexampleDomain_inter_switchingSurface_subset_zero (γ t₀)
      ⟨ht₀_mem.2, mem_switchingSurface_iff.mpr (by rw [counterexampleH_apply]; exact heq)⟩
    obtain ⟨h1, h0p, h0n⟩ := counterexample_global_coord_bounds hγ ht₀_mem.1.1 ht₀_lt.le
    rw [ht₀_zero] at h1 h0p h0n
    simp only [PiLp.zero_apply, abs_zero, zero_mul, abs_nonpos_iff] at h1
    simp only [PiLp.zero_apply, zero_sub, sub_zero] at h0p h0n
    have hexp := (Real.exp_pos (-(T - t₀))).le
    have hT0_abs : |γ T 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hγT_eq : γ T = (γ T 0) • EuclideanSpace.single 0 (1 : ℝ) := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [h1, EuclideanSpace.single]
    exact hT_not (hγT_eq ▸ mem_counterexampleDomain_of_abs_le_one hT0_abs)
  · obtain ⟨t, ht, hmem⟩ := exists_mem_counterexampleDomain_after_of_side hγ ht₀_mem.1.1 ht₀_lt
      (Or.inl rfl) ht₀_mem.2 (by linarith); exact hnot_after t ht hmem

private lemma isPathConnected_counterexampleDomain : IsPathConnected counterexampleDomain := by
  have h0 : ∀ c : ℝ, |c| = 1 →
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall (EuclideanSpace.single 0 c) 1 :=
    fun c hc ↦ by simp [Metric.mem_closedBall, dist_zero_left, hc]
  rw [counterexampleDomain_def]
  exact IsPathConnected.union ((convex_closedBall _ _).isPathConnected ⟨0, h0 1 (by norm_num)⟩)
    ((convex_closedBall _ _).isPathConnected ⟨0, h0 (-1) (by norm_num)⟩)
    ⟨0, h0 1 (by norm_num), h0 (-1) (by norm_num)⟩

private lemma interior_counterexampleDomain_nonempty :
    (interior counterexampleDomain).Nonempty := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  have hsub : Metric.ball (EuclideanSpace.single 0 (1 : ℝ)) 1 ⊆ counterexampleDomain := by
    rw [counterexampleDomain_def]; exact Metric.ball_subset_closedBall.trans Set.subset_union_left
  exact (Metric.isOpen_ball.subset_interior_iff.mpr hsub) (Metric.mem_ball_self zero_lt_one)

private lemma counterexampleConvexDomain_eq_inter :
    counterexampleConvexDomain =
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap ⁻¹' Set.Icc (-2) 2) ∩
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap ⁻¹' Set.Icc (-2) 2) := by
  ext x; simp [mem_counterexampleConvexDomain_iff, abs_le]

private lemma convex_counterexampleConvexDomain : Convex ℝ counterexampleConvexDomain :=
  counterexampleConvexDomain_eq_inter ▸
    ((convex_Icc (-2 : ℝ) 2).linear_preimage _).inter
      ((convex_Icc (-2 : ℝ) 2).linear_preimage _)

private lemma isCompact_counterexampleConvexDomain : IsCompact counterexampleConvexDomain := by
  have hclosed : IsClosed counterexampleConvexDomain := by
    rw [counterexampleConvexDomain_eq_inter]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  have hsub : counterexampleConvexDomain ⊆ Metric.closedBall 0 3 := fun x hx ↦ by
    rw [mem_counterexampleConvexDomain_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
    refine norm_le_of_sq_le (by norm_num) ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_le.mp hx.1, abs_le.mp hx.2]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3).of_isClosed_subset hclosed hsub

private lemma interior_counterexampleConvexDomain_nonempty :
    (interior counterexampleConvexDomain).Nonempty := by
  refine ⟨0, ?_⟩
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆
      counterexampleConvexDomain := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hx; rw [mem_counterexampleConvexDomain_iff]
    exact ⟨(Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans (by linarith),
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans (by linarith)⟩
  exact (Metric.isOpen_ball.subset_interior_iff.mpr hsub) (Metric.mem_ball_self zero_lt_one)

/-! ### 4. Joint Non-Vacuity and Refutation of Theorem 1 -/

/-- Joint non-vacuity of the Filippov setup and all planar spectral contraction hypotheses:
`IsFilippovSetup`, compactness, path-connectedness, nonempty interior, forward invariance,
`IsPeriodicField`, `IsSmoothContractionCond`, `IsJumpDirectionalCond`, and
`IsSlidingContractionCond` hold jointly on `counterexampleDomain`. -/
theorem assumptions_nonvacuous :
    IsFilippovSetup counterexampleH counterexampleField counterexamplePlus counterexampleMinus ∧
      IsCompact counterexampleDomain ∧ IsPathConnected counterexampleDomain ∧
      (interior counterexampleDomain).Nonempty ∧
      IsForwardInvariant counterexampleH counterexampleField counterexampleDomain ∧
      IsPeriodicField 1 counterexampleField ∧
      IsSmoothContractionCond counterexampleH counterexampleField
        counterexampleDomain counterexampleWeight 1 1 ∧
      IsJumpDirectionalCond counterexampleH counterexampleField counterexampleDomain 1 1 ∧
      IsSlidingContractionCond counterexampleH counterexamplePlus counterexampleMinus
        counterexampleSlide counterexampleDomain counterexampleWeight 1 :=
  ⟨counterexample_isFilippovSetup, isCompact_counterexampleDomain,
    isPathConnected_counterexampleDomain, interior_counterexampleDomain_nonempty,
    counterexample_forwardInvariant, counterexample_isPeriodicField,
    counterexample_isSmoothContractionCond counterexampleDomain,
    counterexample_isJumpDirectionalCond,
    counterexample_isSlidingContractionCond counterexampleDomain⟩

private lemma const_isFilippovSolution_of_zero_mem {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : ∀ t : ℝ, (0 : EuclideanSpace ℝ (Fin 2)) ∈
      filippovDirectionalMap counterexampleH counterexampleField t p) :
    IsFilippovSolution counterexampleH counterexampleField (fun _ ↦ p) := by
  rw [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  exact ⟨continuousOn_const, fun T _ ↦ ⟨0, intervalIntegrable_const, fun _ _ ↦ by simp,
    Filter.Eventually.of_forall h0⟩⟩

private lemma isFilippovSolution_smul_e0 {ψ ψ' : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ' : Continuous ψ') (hd : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hmem : ∀ t ≥ 0, ψ' t • EuclideanSpace.single (0 : Fin 2) 1 ∈
      filippovDirectionalMap counterexampleH counterexampleField t
        (ψ t • EuclideanSpace.single (0 : Fin 2) 1)) :
    IsFilippovSolution counterexampleH counterexampleField
      (fun t ↦ ψ t • EuclideanSpace.single (0 : Fin 2) 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  rw [isFilippovSolution_iff, ODE.isNonautDiffInclusionSolFrom_iff]
  refine ⟨(hψ.smul continuous_const).continuousOn, fun T _ ↦ ?_⟩
  refine ⟨fun t ↦ ψ' t • e₀, (hψ'.smul continuous_const).intervalIntegrable 0 T, fun t _ ↦ ?_, ?_⟩
  · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (hd s).smul_const e₀) ((hψ'.smul continuous_const).intervalIntegrable 0 t)
    change ∫ s in (0 : ℝ)..t, ψ' s • e₀ = ψ t • e₀ - ψ 0 • e₀ at hftc
    rw [hftc, add_sub_cancel]
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact Filter.Eventually.of_forall fun t ht ↦ hmem t ht.1

private lemma const_periodic_solutions_exist (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hm : EuclideanSpace.single 0 (-1 : ℝ) ∈ K) (hz : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (hp : EuclideanSpace.single 0 (1 : ℝ) ∈ K) :
    ∃ γ₁ γ₂ γ₃ : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPeriodicFilippovSol counterexampleH counterexampleField K 1 γ₁ ∧
      IsPeriodicFilippovSol counterexampleH counterexampleField K 1 γ₂ ∧
      IsPeriodicFilippovSol counterexampleH counterexampleField K 1 γ₃ ∧
      Disjoint (Set.range γ₁) (Set.range γ₂) ∧ Disjoint (Set.range γ₁) (Set.range γ₃) ∧
      Disjoint (Set.range γ₂) (Set.range γ₃) := by
  let pMinus : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-1)
  let pZero : EuclideanSpace ℝ (Fin 2) := 0
  let pPlus : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hsolMinus : IsFilippovSolution counterexampleH counterexampleField (fun _ ↦ pMinus) :=
    const_isFilippovSolution_of_zero_mem fun t ↦ by
      have hneg : pMinus 0 < 0 := by simp [pMinus, EuclideanSpace.single]
      rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup t pMinus).2.1
          (by rw [counterexampleH_apply]; exact hneg), mem_singleton_iff,
        counterexampleField_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [pMinus, EuclideanSpace.single]
  have hsolZero : IsFilippovSolution counterexampleH counterexampleField (fun _ ↦ pZero) :=
    const_isFilippovSolution_of_zero_mem fun t ↦ by
      rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup t pZero).2.2
          (by simp [mem_switchingSurface_iff, pZero]), segment_eq_image]
      refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [pZero]; norm_num
  have hsolPlus : IsFilippovSolution counterexampleH counterexampleField (fun _ ↦ pPlus) :=
    const_isFilippovSolution_of_zero_mem fun t ↦ by
      have hpos : 0 < pPlus 0 := by simp [pPlus, EuclideanSpace.single]
      rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup t pPlus).1
          (by rw [counterexampleH_apply]; exact hpos), mem_singleton_iff,
        counterexampleField_apply, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [pPlus, EuclideanSpace.single]
  have hdisj : ∀ {a b : EuclideanSpace ℝ (Fin 2)}, a 0 ≠ b 0 →
      Disjoint (Set.range fun _ : ℝ ↦ a) (Set.range fun _ : ℝ ↦ b) := fun hab ↦
    Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦
      hab (congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (h1.trans h2.symm))
  refine ⟨fun _ ↦ pMinus, fun _ ↦ pZero, fun _ ↦ pPlus,
    isPeriodicFilippovSol_iff.mpr ⟨fun _ ↦ rfl, hsolMinus, fun _ _ ↦ hm⟩,
    isPeriodicFilippovSol_iff.mpr ⟨fun _ ↦ rfl, hsolZero, fun _ _ ↦ hz⟩,
    isPeriodicFilippovSol_iff.mpr ⟨fun _ ↦ rfl, hsolPlus, fun _ _ ↦ hp⟩,
    hdisj (by simp [pMinus, pZero, EuclideanSpace.single]),
    hdisj (by simp only [pMinus, pPlus, single_zero_zero]; norm_num),
    hdisj (by simp [pZero, pPlus, EuclideanSpace.single])⟩

/-- Refutation of periodic-orbit uniqueness under the planar Filippov contraction hypotheses:
there exist data satisfying `IsFilippovSetup`, compactness, path-connectedness, nonempty interior,
forward invariance, `IsPeriodicField`, `IsSmoothContractionCond`, `IsJumpDirectionalCond`, and
`IsSlidingContractionCond`, yet admitting three $T$-periodic Filippov solutions in `K` with
pairwise disjoint ranges. -/
theorem refute_existence_stability_uniqueness :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f fPlus fMinus fSlide : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (T ν ε : ℝ),
      IsFilippovSetup h f fPlus fMinus ∧ IsCompact K ∧ IsPathConnected K ∧
        (interior K).Nonempty ∧ IsForwardInvariant h f K ∧ IsPeriodicField T f ∧
        IsSmoothContractionCond h f K W T ν ∧ IsJumpDirectionalCond h f K ν ε ∧
        IsSlidingContractionCond h fPlus fMinus fSlide K W ν ∧
        ∃ γ₁ γ₂ γ₃ : ℝ → EuclideanSpace ℝ (Fin 2),
          IsPeriodicFilippovSol h f K T γ₁ ∧ IsPeriodicFilippovSol h f K T γ₂ ∧
          IsPeriodicFilippovSol h f K T γ₃ ∧ Disjoint (Set.range γ₁) (Set.range γ₂) ∧
          Disjoint (Set.range γ₁) (Set.range γ₃) ∧ Disjoint (Set.range γ₂) (Set.range γ₃) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := assumptions_nonvacuous
  exact ⟨counterexampleH, counterexampleField, counterexamplePlus, counterexampleMinus,
    counterexampleSlide, counterexampleDomain, counterexampleWeight, 1, 1, 1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, const_periodic_solutions_exist counterexampleDomain
      (by simp [mem_counterexampleDomain_iff])
      (by simp [mem_counterexampleDomain_iff, dist_zero_left])
      (by simp [mem_counterexampleDomain_iff])⟩

private lemma counterexample_contraction_failure_on (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hseg : ∀ a : ℝ, |a| ≤ 1 → a • EuclideanSpace.single 0 (1 : ℝ) ∈ K) :
    ∀ C > 0, ∀ ν' > 0, ∃ x₀ ∈ K, ∃ y₀ ∈ K, ∃ γx γy : ℝ → EuclideanSpace ℝ (Fin 2),
      IsFilippovSolution counterexampleH counterexampleField γx ∧
      IsFilippovSolution counterexampleH counterexampleField γy ∧
      γx 0 = x₀ ∧ γy 0 = y₀ ∧ (∀ t ≥ 0, γx t ∈ K ∧ γy t ∈ K) ∧
      ∃ t ≥ 0, C * Real.exp (-ν' * t) * ‖x₀ - y₀‖ < ‖γx t - γy t‖ := by
  intro C hC ν' _
  let c : ℝ := 1 - Real.exp (-1)
  have hc_pos : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let η : ℝ := min (1 / 2 : ℝ) (c / (2 * (C * Real.exp (-ν') + 1)))
  have hden_pos : 0 < 2 * (C * Real.exp (-ν') + 1) := by positivity
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hc_pos hden_pos)
  have h1mη_pos : 0 < 1 - η := sub_pos.mpr ((min_le_left _ _).trans_lt (by norm_num))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let φ : ℝ → ℝ := fun t ↦ 1 - (1 - η) * Real.exp (-t)
  let γx : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ φ t • e₀
  let γy : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (-φ t) • e₀
  have hφ_pos : ∀ t ≥ 0, 0 < φ t := fun t ht ↦ by
    have hmul : (1 - η) * Real.exp (-t) ≤ 1 - η :=
      mul_le_of_le_one_right h1mη_pos.le (Real.exp_le_one_iff.mpr (by linarith))
    dsimp only [φ]; linarith
  have hφ_abs : ∀ t ≥ 0, |φ t| ≤ 1 := fun t ht ↦ by
    have hmul : 0 ≤ (1 - η) * Real.exp (-t) := mul_nonneg h1mη_pos.le (Real.exp_pos _).le
    rw [abs_of_pos (hφ_pos t ht)]; dsimp only [φ]; linarith
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-φ t + 1) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_neg t).exp.const_mul (1 - η))).congr_deriv (by dsimp only [φ]; ring)
  have hφ_cont : Continuous φ :=
    continuous_const.sub (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
  have hsol_x : IsFilippovSolution counterexampleH counterexampleField γx := by
    refine isFilippovSolution_smul_e0 hφ_cont (hφ_cont.neg.add continuous_const) hφ_deriv
      fun t ht ↦ ?_
    have hpos : 0 < (φ t • e₀) 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, single_zero_zero, mul_one]; exact hφ_pos t ht
    rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup t _).1
        (by rw [counterexampleH_apply]; exact hpos), mem_singleton_iff,
      counterexampleField_apply, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have hsol_y : IsFilippovSolution counterexampleH counterexampleField γy := by
    refine isFilippovSolution_smul_e0 hφ_cont.neg
      (show Continuous (fun t ↦ φ t - 1) from hφ_cont.sub continuous_const)
      (fun t ↦ (hφ_deriv t).neg.congr_deriv (by ring)) fun t ht ↦ ?_
    have hneg : ((-φ t) • e₀) 0 < 0 := by
      rw [PiLp.smul_apply, smul_eq_mul, single_zero_zero, mul_one, neg_lt_zero]
      exact hφ_pos t ht
    rw [(filippovDirectionalMap_eq_cases counterexample_isFilippovSetup t _).2.1
        (by rw [counterexampleH_apply]; exact hneg), mem_singleton_iff,
      counterexampleField_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hneg.not_gt]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [EuclideanSpace.single]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨γx 0, hseg (φ 0) (hφ_abs 0 le_rfl), γy 0,
    hseg (-φ 0) (by rw [abs_neg]; exact hφ_abs 0 le_rfl), γx, γy, hsol_x, hsol_y, rfl, rfl,
    fun t ht ↦ ⟨hseg (φ t) (hφ_abs t ht), hseg (-φ t) (by rw [abs_neg]; exact hφ_abs t ht)⟩,
    1, zero_le_one, ?_⟩
  have hnorm : ∀ t ≥ 0, ‖γx t - γy t‖ = 2 * φ t := fun t ht ↦ by
    rw [show γx t - γy t = (2 * φ t) • e₀ by
        dsimp only [γx, γy]; rw [neg_smul, sub_neg_eq_add, ← add_smul, two_mul],
      norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by linarith [hφ_pos t ht])]
  have hη_bound : C * Real.exp (-ν') * (2 * η) + 2 * η ≤ c := by
    have h1 : η * (2 * (C * Real.exp (-ν') + 1)) ≤ c :=
      (le_div_iff₀ hden_pos).mp (min_le_right _ _)
    linarith [show η * (2 * (C * Real.exp (-ν') + 1)) =
      C * Real.exp (-ν') * (2 * η) + 2 * η by ring]
  have hφ1_eq : φ 1 = c + η * Real.exp (-1) := by dsimp only [c, φ]; ring
  rw [hnorm 0 le_rfl, hnorm 1 zero_le_one, show φ 0 = η by simp [φ], mul_one, hφ1_eq]
  have hexp1 : 0 < η * Real.exp (-1) := mul_pos hη_pos (Real.exp_pos _)
  linarith

/-- Refutation of global exponential contraction under the planar Filippov contraction
hypotheses: there exist data satisfying `IsFilippovSetup`, compactness, path-connectedness,
nonempty interior, forward invariance, `IsPeriodicField`, `IsSmoothContractionCond`,
`IsJumpDirectionalCond`, and `IsSlidingContractionCond` for which global exponential contraction
fails for every `C > 0` and `ν' > 0`. -/
theorem refute_existence_stability_contraction :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f fPlus fMinus fSlide : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (T ν ε : ℝ),
      IsFilippovSetup h f fPlus fMinus ∧ IsCompact K ∧ IsPathConnected K ∧
        (interior K).Nonempty ∧ IsForwardInvariant h f K ∧ IsPeriodicField T f ∧
        IsSmoothContractionCond h f K W T ν ∧ IsJumpDirectionalCond h f K ν ε ∧
        IsSlidingContractionCond h fPlus fMinus fSlide K W ν ∧
        ∀ C > 0, ∀ ν' > 0, ∃ x₀ ∈ K, ∃ y₀ ∈ K, ∃ γx γy : ℝ → EuclideanSpace ℝ (Fin 2),
          IsFilippovSolution h f γx ∧ IsFilippovSolution h f γy ∧
          γx 0 = x₀ ∧ γy 0 = y₀ ∧ (∀ t ≥ 0, γx t ∈ K ∧ γy t ∈ K) ∧
          ∃ t ≥ 0, C * Real.exp (-ν' * t) * ‖x₀ - y₀‖ < ‖γx t - γy t‖ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := assumptions_nonvacuous
  exact ⟨counterexampleH, counterexampleField, counterexamplePlus, counterexampleMinus,
    counterexampleSlide, counterexampleDomain, counterexampleWeight, 1, 1, 1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9,
    counterexample_contraction_failure_on counterexampleDomain
      fun _ ha ↦ mem_counterexampleDomain_of_abs_le_one ha⟩

/-! ### 5. Repaired-(A3) and Convex-Domain Irreparability Refutation -/

private lemma counterexample_isRepairedJumpDirectionalCond :
    IsRepairedJumpDirectionalCond counterexampleH counterexampleField
      counterexampleConvexDomain 1 1 := by
  rw [isRepairedJumpDirectionalCond_iff]
  refine ⟨zero_lt_one, fun t x hx y hy hne vx hvx vy hvy ↦ ?_⟩
  have hx0 : x 0 = 0 := by simpa [mem_switchingSurface_iff] using hx.2
  have hy0 : y 0 = 0 := by simpa [mem_switchingSurface_iff] using hy.2
  have hinner : ⟪x - y, vx - vy⟫_ℝ = -2 * ‖x - y‖ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hx0, hy0, sub_zero, (filippovDirectionalMap_bounds hvx).1,
      (filippovDirectionalMap_bounds hvy).1, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
      sq_abs]
    ring
  have hnorm_ne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  rw [inner_smul_left, conj_trivial, hinner]
  exact le_of_eq (by field_simp [hnorm_ne]; ring)

private lemma counterexample_jump_norm_ineq :
    ∀ t : ℝ, ∀ x ∈ counterexampleConvexDomain ∩ switchingSurface counterexampleH,
      Real.exp (counterexampleWeight t x) * ‖counterexamplePlus t x‖ ≤
        Real.exp (counterexampleWeight t x) * ‖counterexampleMinus t x‖ := by
  intro t x hx
  have hx0 : x 0 = 0 := by simpa [mem_switchingSurface_iff] using hx.2
  rw [show ‖counterexamplePlus t x‖ = ‖counterexampleMinus t x‖ by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hx0, Real.norm_eq_abs]]

/-- Joint non-vacuity of the strengthened convex-domain hypotheses: on `counterexampleConvexDomain`,
`IsFilippovSetup`, compactness, convexity, nonempty interior, forward invariance, `IsPeriodicField`,
`IsSmoothContractionCond`, `IsRepairedJumpDirectionalCond`, the jump magnitude inequality on
`K ∩ Σ`, and `IsSlidingContractionCond` hold jointly. -/
theorem repaired_assumptions_nonvacuous :
    IsFilippovSetup counterexampleH counterexampleField counterexamplePlus counterexampleMinus ∧
      IsCompact counterexampleConvexDomain ∧ Convex ℝ counterexampleConvexDomain ∧
      (interior counterexampleConvexDomain).Nonempty ∧
      IsForwardInvariant counterexampleH counterexampleField counterexampleConvexDomain ∧
      IsPeriodicField 1 counterexampleField ∧
      IsSmoothContractionCond counterexampleH counterexampleField
        counterexampleConvexDomain counterexampleWeight 1 1 ∧
      IsRepairedJumpDirectionalCond counterexampleH counterexampleField
        counterexampleConvexDomain 1 1 ∧
      (∀ t : ℝ, ∀ x ∈ counterexampleConvexDomain ∩ switchingSurface counterexampleH,
        Real.exp (counterexampleWeight t x) * ‖counterexamplePlus t x‖ ≤
          Real.exp (counterexampleWeight t x) * ‖counterexampleMinus t x‖) ∧
      IsSlidingContractionCond counterexampleH counterexamplePlus counterexampleMinus
        counterexampleSlide counterexampleConvexDomain counterexampleWeight 1 :=
  ⟨counterexample_isFilippovSetup, isCompact_counterexampleConvexDomain,
    convex_counterexampleConvexDomain, interior_counterexampleConvexDomain_nonempty,
    counterexample_convex_forwardInvariant, counterexample_isPeriodicField,
    counterexample_isSmoothContractionCond counterexampleConvexDomain,
    counterexample_isRepairedJumpDirectionalCond, counterexample_jump_norm_ineq,
    counterexample_isSlidingContractionCond counterexampleConvexDomain⟩

/-- Refutation on a compact convex forward-invariant domain with nonempty interior under the
norm-scaled directional switching condition `IsRepairedJumpDirectionalCond` and the jump
magnitude inequality on `K ∩ Σ`: both periodic-orbit non-uniqueness and failure of global
exponential contraction persist. -/
theorem refute_repaired_existence_stability :
    ∃ (h : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f fPlus fMinus fSlide : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (K : Set (EuclideanSpace ℝ (Fin 2))) (W : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (T ν ε : ℝ),
      IsFilippovSetup h f fPlus fMinus ∧ IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
        IsForwardInvariant h f K ∧ IsPeriodicField T f ∧
        IsSmoothContractionCond h f K W T ν ∧ IsRepairedJumpDirectionalCond h f K ν ε ∧
        (∀ t : ℝ, ∀ x ∈ K ∩ switchingSurface h,
          Real.exp (W t x) * ‖fPlus t x‖ ≤ Real.exp (W t x) * ‖fMinus t x‖) ∧
        IsSlidingContractionCond h fPlus fMinus fSlide K W ν ∧
        (∃ γ₁ γ₂ γ₃ : ℝ → EuclideanSpace ℝ (Fin 2),
          IsPeriodicFilippovSol h f K T γ₁ ∧ IsPeriodicFilippovSol h f K T γ₂ ∧
          IsPeriodicFilippovSol h f K T γ₃ ∧ Disjoint (Set.range γ₁) (Set.range γ₂) ∧
          Disjoint (Set.range γ₁) (Set.range γ₃) ∧ Disjoint (Set.range γ₂) (Set.range γ₃)) ∧
        (∀ C > 0, ∀ ν' > 0, ∃ x₀ ∈ K, ∃ y₀ ∈ K, ∃ γx γy : ℝ → EuclideanSpace ℝ (Fin 2),
          IsFilippovSolution h f γx ∧ IsFilippovSolution h f γy ∧
          γx 0 = x₀ ∧ γy 0 = y₀ ∧ (∀ t ≥ 0, γx t ∈ K ∧ γy t ∈ K) ∧
          ∃ t ≥ 0, C * Real.exp (-ν' * t) * ‖x₀ - y₀‖ < ‖γx t - γy t‖) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := repaired_assumptions_nonvacuous
  refine ⟨counterexampleH, counterexampleField, counterexamplePlus, counterexampleMinus,
    counterexampleSlide, counterexampleConvexDomain, counterexampleWeight, 1, 1, 1,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ?_, ?_⟩
  · refine const_periodic_solutions_exist counterexampleConvexDomain ?_ ?_ ?_ <;>
      simp [mem_counterexampleConvexDomain_iff]
  · refine counterexample_contraction_failure_on counterexampleConvexDomain fun a ha ↦ ?_
    rw [mem_counterexampleConvexDomain_iff]
    simp only [PiLp.smul_apply, single_zero_zero, single_zero_one, smul_eq_mul]
    exact ⟨by simpa using ha.trans (by norm_num), by simp⟩

end Papers.arxiv_2507_06408
