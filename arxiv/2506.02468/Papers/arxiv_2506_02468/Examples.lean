module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puja Sonawane, A. Sathish Kumar, "On
   Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces",
   arXiv:2506.02468, https://arxiv.org/abs/2506.02468. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02468.CardinalBSpline
public import Papers.arxiv_2506_02468.DirectTheorems
public import Papers.arxiv_2506_02468.SimultaneousApproximation
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cardinal B-Spline Bridges, Numerical Examples, and Joint Non-Vacuity Witnesses

Connects the cardinal $B$-spline kernels `cardinalBSpline n` (`B_n`) to `HasMomentSeries`,
`IsKernelOfOrder`, `eAbsMoment`, and `IsContinuousBounded`; establishes smooth compact-support
regularity helpers `isMixedCb_of_hasCompactSupport` and `isMixedCu_of_hasCompactSupport`;
formalizes Examples 1 and 2 from Section 4 of Sonawane and Sathish Kumar (`arXiv:2506.02468`);
and provides joint non-vacuity witnesses for `thm1` through `thm6`.

## Main declarations

* `cardinalBSpline_hasMomentSeries`, `cardinalBSpline_isKernelOfOrder`,
  `cardinalBSpline_eAbsMoment_lt_top`, `cardinalBSpline_iteratedDeriv_hasMomentSeries`,
  `cardinalBSpline_iteratedDeriv_eAbsMoment_lt_top`,
  `cardinalBSpline_iteratedDeriv_isContinuousBounded`: $B$-spline kernel bridges.
* `isMixedCb_of_hasCompactSupport`, `isMixedCu_of_hasCompactSupport`: compact-support regularity.
* `example1Bump`, `example1Func`, `example1Func_eq_on_prod`, `example1Func_eq_on`,
  `example1Func_isMixedCb`, `example1_thm2_iii`, `example1_thm3`: Example 1 (`B_2`, rational).
* `example2Func`, `example2Func_isMixedCb`, `example2Func_isMixedCu`,
  `example2Func_mixedPartial_one_one`, `example2_thm4`: Example 2 (`B_4`, `sin x * cos y`).
* `nonvacuity_thm1_to_thm6`, `nonvacuity_thm6_example2`: joint non-vacuity witnesses for
  `thm1`, `thm2_i`, `thm2_ii`, `thm2_iii`, `thm3`, `thm4`, `thm5`, `thm5_real`, and `thm6`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 725–829).

## Formalization Notes

None for this module; see `DirectTheorems.lean` for Theorem 1 at `n = 0`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_02468

section CardinalBSplineBridges

/-- Every cardinal $B$-spline `cardinalBSpline n` satisfies `HasMomentSeries` of all orders. -/
theorem cardinalBSpline_hasMomentSeries (n m : ℕ) :
    HasMomentSeries (cardinalBSpline n) m :=
  HasMomentSeries.of_compactSupport_bounded (hasCompactSupport_cardinalBSpline n)
    (by simpa only [iteratedDeriv_zero] using cardinalBSpline_bddAbove_iteratedDeriv n 0) m

/-- For `1 ≤ n`, `cardinalBSpline n` is a sampling kernel of every order `m : ℕ`. -/
theorem cardinalBSpline_isKernelOfOrder {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    IsKernelOfOrder (cardinalBSpline n) m :=
  ⟨fun u ↦ by
      simpa using (cardinalBSpline_hasMomentSeries n m).summable_algMoment (r := 0)
        (Nat.zero_le m) u,
    fun u ↦ sum_cardinalBSpline_eq_one hn u,
    cardinalBSpline_hasMomentSeries n m⟩

/-- Every cardinal $B$-spline `cardinalBSpline n` has finite extended absolute moment of every
order. -/
theorem cardinalBSpline_eAbsMoment_lt_top (n r : ℕ) :
    eAbsMoment (cardinalBSpline n) r < ∞ :=
  (cardinalBSpline_hasMomentSeries n r).eAbsMoment_lt_top

/-- Every iterated derivative of `cardinalBSpline n` satisfies `HasMomentSeries` of all
orders. -/
theorem cardinalBSpline_iteratedDeriv_hasMomentSeries (n q m : ℕ) :
    HasMomentSeries (iteratedDeriv q (cardinalBSpline n)) m :=
  HasMomentSeries.of_compactSupport_bounded
    (hasCompactSupport_iteratedDeriv_cardinalBSpline n q)
    (cardinalBSpline_bddAbove_iteratedDeriv n q) m

/-- Every iterated derivative of `cardinalBSpline n` has finite extended absolute moment of
every order. -/
theorem cardinalBSpline_iteratedDeriv_eAbsMoment_lt_top (n q r : ℕ) :
    eAbsMoment (iteratedDeriv q (cardinalBSpline n)) r < ∞ :=
  (cardinalBSpline_iteratedDeriv_hasMomentSeries n q r).eAbsMoment_lt_top

/-- For `q + 1 ≤ n`, the `q`-th derivative of `cardinalBSpline n` is continuous and bounded. -/
theorem cardinalBSpline_iteratedDeriv_isContinuousBounded {n q : ℕ} (hq : q + 1 ≤ n) :
    IsContinuousBounded (iteratedDeriv q (cardinalBSpline n)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  exact ⟨(cardinalBSpline_succ_contDiff m).continuous_iteratedDeriv q
      (by exact_mod_cast (by omega : q ≤ m)),
    cardinalBSpline_bddAbove_iteratedDeriv (m + 1) q⟩

private lemma cardinalBSpline_algMoment_const {n : ℕ} (hn : 1 ≤ n) {r : ℕ} (hr : r ≤ n) :
    ∃ c : ℝ, ∀ u : ℝ, algMoment (cardinalBSpline n) r u = c := by
  simpa only [algMoment_def] using cardinalBSpline_moment_eq_const hn hr

end CardinalBSplineBridges

section CompactSupportRegularity

private lemma hasCompactSupport_mixedPartial {d : ℕ} (l : ℕ) (j : Fin d → ℕ)
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : HasCompactSupport f) :
    HasCompactSupport (mixedPartial l j f) :=
  hsupp.mono' fun p hp ↦ by
    by_contra hnot
    have hev : f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
    have h0 : mixedPartial l j f p = 0 := by
      rw [mixedPartial_congr l j hev, mixedPartial_def, TauCeti.iteratedFDerivAlong_zero,
        Pi.zero_apply]
    exact hp h0

/-- Every compactly supported `C^n` function on `ℝ × EuclideanSpace ℝ (Fin d)` belongs to
`IsMixedCb d n`. -/
theorem isMixedCb_of_hasCompactSupport {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hcd : ContDiff ℝ n f)
    (hsupp : HasCompactSupport f) : IsMixedCb d n f := by
  refine ⟨hcd, fun l j hlj ↦ ?_⟩
  have hcont : Continuous (mixedPartial l j f) :=
    contDiff_zero.1 (mixedPartial_contDiff l j hcd
      (by simpa using (by exact_mod_cast hlj : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ n)))
  exact ⟨hcont, ((hasCompactSupport_mixedPartial l j hsupp).abs.isCompact_range
    hcont.abs).bddAbove⟩

/-- Every compactly supported `C^n` function on `ℝ × EuclideanSpace ℝ (Fin d)` belongs to
`IsMixedCu d n`. -/
theorem isMixedCu_of_hasCompactSupport {d n : ℕ}
    {f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hcd : ContDiff ℝ n f)
    (hsupp : HasCompactSupport f) : IsMixedCu d n f := by
  refine ⟨hcd, fun l j hlj ↦ ?_⟩
  have hcont : Continuous (mixedPartial l j f) :=
    contDiff_zero.1 (mixedPartial_contDiff l j hcd
      (by simpa using (by exact_mod_cast hlj.le : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ n)))
  have hsupp_mp : HasCompactSupport (mixedPartial l j f) :=
    hasCompactSupport_mixedPartial l j hsupp
  exact ⟨hsupp_mp.uniformContinuous_of_continuous hcont,
    (hsupp_mp.abs.isCompact_range hcont.abs).bddAbove⟩

end CompactSupportRegularity

section Example1

/-- Smooth bump cutoff on `ℝ` equal to `1` on `[-2, 2]` and supported inside `(-3, 3)`. -/
def example1Bump : ContDiffBump (0 : ℝ) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Inner radius `rIn = 2` of `example1Bump`. -/
@[simp]
theorem example1Bump_rIn : example1Bump.rIn = 2 := by rw [example1Bump]

/-- Outer radius `rOut = 3` of `example1Bump`. -/
@[simp]
theorem example1Bump_rOut : example1Bump.rOut = 3 := by rw [example1Bump]

/-- Smooth compactly supported extension of `(x, y) ↦ (1 + x) * y / (1 + x ^ 2)` from
`[-2, 2] × [-2, 2]` to `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
def example1Func (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  example1Bump p.1 * example1Bump (p.2 0) * (((1 + p.1) * p.2 0) / (1 + p.1 ^ 2))

/-- Definitional unfolding of `example1Func`. -/
theorem example1Func_def :
    example1Func = fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      example1Bump p.1 * example1Bump (p.2 0) * (((1 + p.1) * p.2 0) / (1 + p.1 ^ 2)) := by
  funext p; rw [example1Func]

/-- Pointwise evaluation of `example1Func`. -/
@[simp]
theorem example1Func_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    example1Func p =
      example1Bump p.1 * example1Bump (p.2 0) * (((1 + p.1) * p.2 0) / (1 + p.1 ^ 2)) := by
  rw [example1Func]

/-- On `[-2, 2] × [-2, 2]`, `example1Func p` agrees identically with
`(1 + p.1) * p.2 0 / (1 + p.1 ^ 2)`. -/
theorem example1Func_eq_on_prod {p : ℝ × EuclideanSpace ℝ (Fin 1)}
    (hp1 : |p.1| ≤ 2) (hp2 : |p.2 0| ≤ 2) :
    example1Func p = (1 + p.1) * p.2 0 / (1 + p.1 ^ 2) := by
  have hb1 : example1Bump p.1 = 1 :=
    example1Bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hp1)
  have hb2 : example1Bump (p.2 0) = 1 :=
    example1Bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using hp2)
  rw [example1Func_apply, hb1, hb2, one_mul, one_mul]

/-- Coordinate specialization of `example1Func_eq_on_prod` at `(x, EuclideanSpace.single 0 y)`. -/
theorem example1Func_eq_on {x y : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    example1Func (x, EuclideanSpace.single 0 y) = (1 + x) * y / (1 + x ^ 2) := by
  simpa using example1Func_eq_on_prod (p := (x, EuclideanSpace.single 0 y)) hx (by simpa using hy)

private lemma contDiff_example1Func (k : ℕ) : ContDiff ℝ k example1Func := by
  have h1 : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ example1Bump p.1) :=
    (example1Bump.contDiff (n := (k : ℕ∞))).comp contDiff_fst
  have hproj : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff (n := (k : WithTop ℕ∞))).comp
      contDiff_snd
  have h2 : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ example1Bump (p.2 0)) :=
    (example1Bump.contDiff (n := (k : ℕ∞))).comp hproj
  have hnum : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ (1 + p.1) * p.2 0) :=
    (contDiff_const.add contDiff_fst).mul hproj
  have hden : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ 1 + p.1 ^ 2) :=
    contDiff_const.add (contDiff_fst.pow 2)
  have hrat : ContDiff ℝ k (fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦
      ((1 + p.1) * p.2 0) / (1 + p.1 ^ 2)) :=
    hnum.div hden fun p ↦ by positivity
  simpa only [example1Func_def] using (h1.mul h2).mul hrat

private lemma hasCompactSupport_example1Func : HasCompactSupport example1Func := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × EuclideanSpace ℝ (Fin 1)) 3) fun p hp ↦ ?_
  rw [Function.mem_support, example1Func_apply] at hp
  have hb1 : example1Bump p.1 ≠ 0 := fun h ↦ hp (by simp [h])
  have hb2 : example1Bump (p.2 0) ≠ 0 := fun h ↦ hp (by simp [h])
  have hp1 : |p.1| < 3 := by
    have hm : p.1 ∈ Metric.ball (0 : ℝ) example1Bump.rOut := by
      rwa [← example1Bump.support_eq]
    simpa [Metric.mem_ball, Real.dist_eq] using hm
  have hp2 : |p.2 0| < 3 := by
    have hm : p.2 0 ∈ Metric.ball (0 : ℝ) example1Bump.rOut := by
      rwa [← example1Bump.support_eq]
    simpa [Metric.mem_ball, Real.dist_eq] using hm
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le (by simpa [Real.norm_eq_abs] using hp1.le) ?_
  rw [EuclideanSpace.norm_eq]
  simpa [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using hp2.le

/-- `example1Func` belongs to `IsMixedCb 1 k` for every `k : ℕ`. -/
theorem example1Func_isMixedCb (k : ℕ) : IsMixedCb 1 k example1Func :=
  isMixedCb_of_hasCompactSupport (contDiff_example1Func k) hasCompactSupport_example1Func

/-- Quantitative `O(w⁻⁽ⁿ⁺¹⁾)` approximation bound for `example1Func` with quadratic $B$-spline
kernels `B_2` at every order `n : ℕ`. -/
theorem example1_thm2_iii (n : ℕ) {w : ℝ} (hw : 0 < w) :
    supNorm (fun p ↦ kantorovichHermiteOp 1 n w (cardinalBSpline 2)
      (fun _ ↦ cardinalBSpline 2) example1Func p - example1Func p) ≤
      ((2 : ℝ) ^ ((n : ℤ) - 1) / w ^ (n + 1)) *
        ∑ l ∈ Finset.range (n + 2),
          ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range (n + 2)),
            if l + multiAbs j = n + 1 then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                supNorm (mixedPartial l j example1Func) *
                (absMoment (cardinalBSpline 2) l + absMoment (cardinalBSpline 2) 0) *
                ∏ i : Fin 1, (absMoment (cardinalBSpline 2) (j i) +
                  absMoment (cardinalBSpline 2) 0)
            else 0 :=
  thm2_iii hw (cardinalBSpline_isKernelOfOrder (by norm_num) n)
    (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) n)
    (cardinalBSpline_eAbsMoment_lt_top 2 (n + 1))
    (fun _ ↦ cardinalBSpline_eAbsMoment_lt_top 2 (n + 1))
    (example1Func_isMixedCb (n + 1))

/-- Voronovskaja asymptotic formula for `example1Func` with quadratic $B$-spline kernels `B_2`
for orders `n ≤ 1` (since `B_2` has constant discrete moments up to order `2`). -/
theorem example1_thm3 {n : ℕ} (hn : n ≤ 1) (pt : ℝ × EuclideanSpace ℝ (Fin 1)) :
    Tendsto (fun w ↦ w ^ (n + 1) * (kantorovichHermiteOp 1 n w (cardinalBSpline 2)
        (fun _ ↦ cardinalBSpline 2) example1Func pt - example1Func pt)) Filter.atTop
      (𝓝 (voronovskajaLimit 1 n (fun c ↦ algMoment (cardinalBSpline 2) c 0)
        (fun _ r ↦ algMoment (cardinalBSpline 2) r 0) example1Func pt)) :=
  thm3 (cardinalBSpline_isKernelOfOrder (by norm_num) (n + 1))
    (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) (n + 1))
    (fun r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
    (fun _ r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
    (example1Func_isMixedCb (n + 1)) pt

end Example1

section Example2

/-- Test function `f(x, y) = sin(x) * cos(y)` on `ℝ × EuclideanSpace ℝ (Fin 1)`. -/
def example2Func (p : ℝ × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sin p.1 * Real.cos (p.2 0)

/-- Definitional unfolding of `example2Func`. -/
theorem example2Func_def :
    example2Func = fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.sin p.1 * Real.cos (p.2 0) := by
  funext p; rw [example2Func]

/-- Pointwise evaluation of `example2Func`. -/
@[simp]
theorem example2Func_apply (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    example2Func p = Real.sin p.1 * Real.cos (p.2 0) := by
  rw [example2Func]

private lemma hasFDerivAt_sep_fin1 {A B : ℝ → ℝ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0))
      ((B (p.2 0) * deriv A p.1) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1)) +
        (A p.1 * deriv B (p.2 0)) •
          ((EuclideanSpace.proj 0).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1)
      (deriv A p.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))) p :=
    (hA p.1).hasDerivAt.comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ B (q.2 0))
      (deriv B (p.2 0) •
        ((EuclideanSpace.proj 0).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))) p :=
    (hB (p.2 0)).hasDerivAt.comp_hasFDerivAt p
      ((EuclideanSpace.proj 0).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1)))).hasFDerivAt
  convert h1.mul h2 using 1
  ext v <;> simp [mul_comm, mul_left_comm]

private lemma fderiv_sep_fst {A B : ℝ → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) p ((1 : ℝ), 0) =
      deriv A p.1 * B (p.2 0) := by
  rw [(hasFDerivAt_sep_fin1 hA hB p).fderiv]
  simp [mul_comm]

private lemma fderiv_sep_snd {A B : ℝ → ℝ} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B)
    (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) p
        (0, EuclideanSpace.single 0 1) =
      A p.1 * deriv B (p.2 0) := by
  rw [(hasFDerivAt_sep_fin1 hA hB p).fderiv]
  simp

private lemma mixedPartial_zero_sep_fin1 {A B : ℝ → ℝ}
    (hA : ContDiff ℝ (⊤ : WithTop ℕ∞) A) (hB : ContDiff ℝ (⊤ : WithTop ℕ∞) B) (m : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    mixedPartial 0 (fun _ ↦ m) (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) p =
      A p.1 * iteratedDeriv m B (p.2 0) := by
  induction m generalizing p with
  | zero =>
    have h0 : (fun _ : Fin 1 ↦ (0 : ℕ)) = 0 := rfl
    rw [h0, mixedPartial_zero, iteratedDeriv_zero]
  | succ m ih =>
    have hF : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) :=
      (hA.comp contDiff_fst).mul
        (hB.comp ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff.comp contDiff_snd))
    have hsuc : (fun _ : Fin 1 ↦ m + 1) = (fun _ ↦ m) + Pi.single 0 1 := by
      ext i; fin_cases i; simp
    rw [hsuc, mixedPartial_succ_snd 0 hF le_top p, show mixedPartial 0 (fun _ : Fin 1 ↦ m)
        (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) =
        fun q ↦ A q.1 * iteratedDeriv m B (q.2 0) from funext ih]
    rw [fderiv_sep_snd (hA.differentiable (by simp))
        (hB.differentiable_iteratedDeriv m (by simp)) p,
      ← iteratedDeriv_succ]

private lemma mixedPartial_sep_fin1 {A B : ℝ → ℝ}
    (hA : ContDiff ℝ (⊤ : WithTop ℕ∞) A) (hB : ContDiff ℝ (⊤ : WithTop ℕ∞) B)
    (l : ℕ) (j : Fin 1 → ℕ) (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    mixedPartial l j (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) p =
      iteratedDeriv l A p.1 * iteratedDeriv (j 0) B (p.2 0) := by
  have hj : j = fun _ ↦ j 0 := funext fun i ↦ congrArg j (Fin.eq_zero i)
  rw [hj]
  induction l generalizing p with
  | zero =>
    rw [iteratedDeriv_zero]
    exact mixedPartial_zero_sep_fin1 hA hB (j 0) p
  | succ l ih =>
    rw [mixedPartial_succ_fst, show mixedPartial l (fun _ : Fin 1 ↦ j 0)
        (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ A q.1 * B (q.2 0)) =
        fun q ↦ iteratedDeriv l A q.1 * iteratedDeriv (j 0) B (q.2 0) from funext ih]
    rw [fderiv_sep_fst (hA.differentiable_iteratedDeriv l (by simp))
        (hB.differentiable_iteratedDeriv (j 0) (by simp)) p,
      ← iteratedDeriv_succ]

private lemma abs_iteratedDeriv_sin_cos_le (a : ℕ) :
    (∀ x : ℝ, |iteratedDeriv a Real.sin x| ≤ 1) ∧
      (∀ x : ℝ, |iteratedDeriv a Real.cos x| ≤ 1) := by
  induction a with
  | zero =>
    exact ⟨fun x ↦ by simpa [iteratedDeriv_zero] using Real.abs_sin_le_one x,
      fun x ↦ by simpa [iteratedDeriv_zero] using Real.abs_cos_le_one x⟩
  | succ a ih =>
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [iteratedDeriv_succ', Real.deriv_sin]
      exact ih.2 x
    · have hdc : deriv Real.cos = -Real.sin := funext fun t ↦ Real.deriv_cos
      rw [iteratedDeriv_succ', hdc, iteratedDeriv_neg, abs_neg]
      exact ih.1 x

private lemma contDiff_example2Func {n : WithTop ℕ∞} : ContDiff ℝ n example2Func :=
  (Real.contDiff_sin.comp contDiff_fst).mul
    (Real.contDiff_cos.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff (n := n)).comp contDiff_snd))

/-- `example2Func` belongs to `IsMixedCb 1 k` for every `k : ℕ`. -/
theorem example2Func_isMixedCb (k : ℕ) : IsMixedCb 1 k example2Func := by
  refine ⟨contDiff_example2Func, fun l j hlj ↦ ⟨?_, ⟨1, Set.forall_mem_range.2 fun p ↦ ?_⟩⟩⟩
  · exact contDiff_zero.1 (mixedPartial_contDiff l j contDiff_example2Func
      (by simpa using (by exact_mod_cast hlj : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ k)))
  · rw [example2Func_def, mixedPartial_sep_fin1 Real.contDiff_sin Real.contDiff_cos l j p, abs_mul]
    exact (mul_le_mul_of_nonneg_left ((abs_iteratedDeriv_sin_cos_le (j 0)).2 (p.2 0))
      (abs_nonneg _)).trans (by simpa using (abs_iteratedDeriv_sin_cos_le l).1 p.1)

/-- `example2Func` belongs to `IsMixedCu 1 k` for every `k : ℕ`. -/
theorem example2Func_isMixedCu (k : ℕ) : IsMixedCu 1 k example2Func :=
  (example2Func_isMixedCb (k + 1)).isMixedCu_of_lt

/-- Explicit mixed partial derivative `∂_x ∂_y (sin x cos y) = -cos x sin y` for
`example2Func`. -/
theorem example2Func_mixedPartial_one_one (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    mixedPartial 1 (Pi.single 0 1) example2Func p = -Real.cos p.1 * Real.sin (p.2 0) := by
  rw [example2Func_def, mixedPartial_sep_fin1 Real.contDiff_sin Real.contDiff_cos]
  simp [iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]

/-- Simultaneous uniform convergence of `∂_x ∂_y (K_{3,w}^{B_4,B_4} example2Func)` to
`-cos x sin y` in `supNorm`. -/
theorem example2_thm4 :
    Tendsto (fun w ↦ supNorm (fun pt ↦
      mixedPartial 1 (Pi.single 0 1)
        (kantorovichHermiteOp 1 3 w (cardinalBSpline 4) (fun _ ↦ cardinalBSpline 4) example2Func)
        pt - (-Real.cos pt.1 * Real.sin (pt.2 0)))) Filter.atTop (𝓝 0) := by
  simpa only [example2Func_mixedPartial_one_one] using
    thm4 (d := 1) (n := 3) (cardinalBSpline_succ_contDiff 3)
      (fun q hq ↦ cardinalBSpline_iteratedDeriv_isContinuousBounded (by omega))
      (fun _ ↦ cardinalBSpline_succ_contDiff 3)
      (fun _ q hq ↦ cardinalBSpline_iteratedDeriv_isContinuousBounded (by omega))
      (cardinalBSpline_isKernelOfOrder (by norm_num) 3)
      (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) 3)
      (fun l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 3)
      (fun _ l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 3)
      (example2Func_isMixedCu 3) (p := 1) (q := Pi.single 0 1) (by simp)

end Example2

section JointNonVacuity

private lemma sin_fst_isMixedCb (d k : ℕ) :
    IsMixedCb d k (fun pt : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sin pt.1) := by
  let F : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun pt ↦ Real.sin pt.1
  have hF_cd {m : WithTop ℕ∞} : ContDiff ℝ m F := Real.contDiff_sin.comp contDiff_fst
  have h0 : ∀ (A : ℝ → ℝ), ContDiff ℝ (⊤ : WithTop ℕ∞) A → ∀ i : Fin d,
      mixedPartial 0 (Pi.single i 1) (fun pt : ℝ × EuclideanSpace ℝ (Fin d) ↦ A pt.1) = 0 := by
    intro A hA i; ext pt
    have hfa : ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun pt : ℝ × EuclideanSpace ℝ (Fin d) ↦ A pt.1) := hA.comp contDiff_fst
    rw [show (Pi.single i 1 : Fin d → ℕ) = 0 + Pi.single i 1 by simp,
      mixedPartial_succ_snd i hfa le_top pt, mixedPartial_zero]
    have hfd : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ A q.1)
        (deriv A pt.1 • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) pt :=
      (hA.differentiable (by simp) pt.1).hasDerivAt.comp_hasFDerivAt pt
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
    rw [hfd.fderiv]; simp
  have hsep : ∀ (l : ℕ) (j : Fin d → ℕ) (pt : ℝ × EuclideanSpace ℝ (Fin d)),
      mixedPartial l j F pt = if j = 0 then iteratedDeriv l Real.sin pt.1 else 0 := by
    intro l j pt
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]
      induction l generalizing pt with
      | zero => simp [F]
      | succ l ih =>
        rw [mixedPartial_succ_fst, show mixedPartial l (0 : Fin d → ℕ) F =
            fun q ↦ iteratedDeriv l Real.sin q.1 from funext ih]
        have hfd : HasFDerivAt
            (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedDeriv l Real.sin q.1)
            (deriv (iteratedDeriv l Real.sin) pt.1 •
              ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) pt :=
          ((Real.contDiff_sin (n := (⊤ : WithTop ℕ∞))).differentiable_iteratedDeriv
            l (by simp) pt.1).hasDerivAt.comp_hasFDerivAt pt
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
        rw [hfd.fderiv]; simp [iteratedDeriv_succ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hj
      have hi' : j i ≠ 0 := by simpa using hi
      have hj_eq : j = (j - Pi.single i 1) + Pi.single i 1 := by
        ext m; by_cases hm : m = i
        · subst hm; simp; omega
        · simp [hm]
      rw [hj_eq, ← add_zero l, mixedPartial_add (hF_cd (m := (⊤ : WithTop ℕ∞))) le_top,
        h0 Real.sin Real.contDiff_sin i, mixedPartial_def, TauCeti.iteratedFDerivAlong_zero,
        Pi.zero_apply]
  refine ⟨hF_cd, fun l j hlj ↦ ⟨?_, ⟨1, Set.forall_mem_range.2 fun pt ↦ ?_⟩⟩⟩
  · exact contDiff_zero.1 (mixedPartial_contDiff l j (hF_cd (m := (k : WithTop ℕ∞)))
      (by simpa using (by exact_mod_cast hlj : ((l + multiAbs j : ℕ) : WithTop ℕ∞) ≤ k)))
  · rw [hsep l j pt]; split_ifs
    · exact (abs_iteratedDeriv_sin_cos_le l).1 pt.1
    · norm_num

/-- Joint non-vacuity witness for `thm1`–`thm6` in every dimension `d : ℕ`, using `φ = ψ_i = B_4`
and `f(x, y) = sin x` at order `n = 2` with `p = 2`, `q = 0`, `w = 1`, and `pt = (π / 2, 0)`. -/
theorem nonvacuity_thm1_to_thm6 (d : ℕ) :
    ∃ (φ : ℝ → ℝ) (ψ : Fin d → ℝ → ℝ) (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
      (w : ℝ) (p : ℕ) (q : Fin d → ℕ) (pt : ℝ × EuclideanSpace ℝ (Fin d)),
      0 < w ∧ p + multiAbs q ≤ 2 ∧ f pt ≠ 0 ∧ mixedPartial p q f pt ≠ 0 ∧
      IsKernelOfOrder φ 3 ∧ (∀ i : Fin d, IsKernelOfOrder (ψ i) 3) ∧
      ContDiff ℝ 2 φ ∧ (∀ r ≤ 2, IsContinuousBounded (iteratedDeriv r φ)) ∧
      (∀ i : Fin d, ContDiff ℝ 2 (ψ i)) ∧
      (∀ i : Fin d, ∀ r ≤ 2, IsContinuousBounded (iteratedDeriv r (ψ i))) ∧
      (∀ l, 1 ≤ l → l ≤ 2 → HasMomentSeries (iteratedDeriv l φ) 3) ∧
      (∀ i : Fin d, ∀ l, 1 ≤ l → l ≤ 2 → HasMomentSeries (iteratedDeriv l (ψ i)) 3) ∧
      eAbsMoment φ 3 < ∞ ∧ (∀ i : Fin d, eAbsMoment (ψ i) 3 < ∞) ∧
      (∀ a, 1 ≤ a → a ≤ p → eAbsMoment (iteratedDeriv a φ) 3 < ∞) ∧
      (∀ i : Fin d, ∀ b, 1 ≤ b → b ≤ q i → eAbsMoment (iteratedDeriv b (ψ i)) 3 < ∞) ∧
      (∀ r ≤ 3, ∃ c : ℝ, ∀ u : ℝ, algMoment φ r u = c) ∧
      (∀ i : Fin d, ∀ r ≤ 3, ∃ c : ℝ, ∀ u : ℝ, algMoment (ψ i) r u = c) ∧
      IsMixedCb d 3 f ∧ IsMixedCu d 2 f ∧
      Tendsto (fun w' ↦ supNorm (fun x ↦ kantorovichHermiteOp d 1 w' φ ψ f x - f x))
        Filter.atTop (𝓝 0) ∧
      Tendsto (fun w' ↦ supNorm (fun x ↦
        mixedPartial p q (kantorovichHermiteOp d 2 w' φ ψ f) x - mixedPartial p q f x))
        Filter.atTop (𝓝 0) := by
  let φ : ℝ → ℝ := cardinalBSpline 4
  let ψ : Fin d → ℝ → ℝ := fun _ ↦ cardinalBSpline 4
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sin x.1
  let pt : ℝ × EuclideanSpace ℝ (Fin d) := (Real.pi / 2, 0)
  have hφ_cd : ContDiff ℝ 2 φ := (cardinalBSpline_succ_contDiff 3).of_le (by norm_num)
  have hφ_bdd : ∀ r ≤ 2, IsContinuousBounded (iteratedDeriv r φ) :=
    fun r hr ↦ cardinalBSpline_iteratedDeriv_isContinuousBounded (by omega)
  have hφ_ker : IsKernelOfOrder φ 3 := cardinalBSpline_isKernelOfOrder (by norm_num) 3
  have hφ_mom : ∀ l, 1 ≤ l → l ≤ 2 → HasMomentSeries (iteratedDeriv l φ) 3 :=
    fun l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 3
  have hφ_const : ∀ r ≤ 3, ∃ c : ℝ, ∀ u : ℝ, algMoment φ r u = c :=
    fun r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega)
  have hf_cb : IsMixedCb d 3 f := sin_fst_isMixedCb d 3
  have hf_cu : IsMixedCu d 2 f := hf_cb.isMixedCu_of_lt
  have hmp : mixedPartial 2 (0 : Fin d → ℕ) f pt = -1 := by
    have hstep (k : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin d)) :
        mixedPartial k (0 : Fin d → ℕ) f x = iteratedDeriv k Real.sin x.1 := by
      induction k generalizing x with
      | zero => simp [f]
      | succ k ih =>
        rw [mixedPartial_succ_fst, show mixedPartial k (0 : Fin d → ℕ) f =
            fun y ↦ iteratedDeriv k Real.sin y.1 from funext ih]
        have hfd : HasFDerivAt
            (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ iteratedDeriv k Real.sin y.1)
            (deriv (iteratedDeriv k Real.sin) x.1 •
              ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
          ((Real.contDiff_sin (n := (⊤ : WithTop ℕ∞))).differentiable_iteratedDeriv
            k (by simp) x.1).hasDerivAt.comp_hasFDerivAt x
            (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
        rw [hfd.fderiv]; simp [iteratedDeriv_succ]
    rw [hstep 2 pt, iteratedDeriv_succ', iteratedDeriv_one, Real.deriv_sin, Real.deriv_cos]
    simp [pt]
  refine ⟨φ, ψ, f, 1, 2, 0, pt, zero_lt_one, by simp,
    by simp [f, pt], by rw [hmp]; norm_num,
    hφ_ker, fun _ ↦ hφ_ker, hφ_cd, hφ_bdd, fun _ ↦ hφ_cd, fun _ ↦ hφ_bdd,
    hφ_mom, fun _ ↦ hφ_mom, cardinalBSpline_eAbsMoment_lt_top 4 3,
    fun _ ↦ cardinalBSpline_eAbsMoment_lt_top 4 3,
    fun a _ _ ↦ cardinalBSpline_iteratedDeriv_eAbsMoment_lt_top 4 a 3,
    fun _ b _ _ ↦ cardinalBSpline_iteratedDeriv_eAbsMoment_lt_top 4 b 3,
    hφ_const, fun _ ↦ hφ_const, hf_cb, hf_cu, ?_, ?_⟩
  · exact thm1 (n := 1) zero_lt_one (cardinalBSpline_isKernelOfOrder (by norm_num) 1)
      (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) 1) (hf_cb.mono (by norm_num))
  · exact thm4 hφ_cd hφ_bdd (fun _ ↦ hφ_cd) (fun _ ↦ hφ_bdd) (hφ_ker.mono (by norm_num))
      (fun _ ↦ hφ_ker.mono (by norm_num))
      (fun l hl1 hl2 ↦ (hφ_mom l hl1 hl2).mono (by norm_num))
      (fun _ l hl1 hl2 ↦ (hφ_mom l hl1 hl2).mono (by norm_num))
      hf_cu (by simp)

/-- Concrete non-vacuity witness at `d = 1`, `n = 2` (and `n = 3`), `p = 1`, `q = Pi.single 0 1`,
`φ = ψ_0 = cardinalBSpline 4`, and `f = example2Func`, verifying a nonzero mixed partial
derivative and joint satisfaction of `thm1`, `thm2_i`, `thm2_ii`, `thm2_iii`, `thm3`, `thm4`,
`thm5`, `thm5_real`, and `thm6` (both `n = 2` and `n = 3`). -/
theorem nonvacuity_thm6_example2 :
    let φ : ℝ → ℝ := cardinalBSpline 4
    let ψ : Fin 1 → ℝ → ℝ := fun _ ↦ cardinalBSpline 4
    let p : ℕ := 1
    let q : Fin 1 → ℕ := Pi.single 0 1
    let pt : ℝ × EuclideanSpace ℝ (Fin 1) := (Real.pi / 4, EuclideanSpace.single 0 (Real.pi / 4))
    p + multiAbs q ≤ 2 ∧ example2Func pt ≠ 0 ∧ mixedPartial p q example2Func pt ≠ 0 ∧
      Tendsto (fun w ↦ supNorm (fun x ↦ kantorovichHermiteOp 1 1 w φ ψ example2Func x -
        example2Func x)) Filter.atTop (𝓝 0) ∧
      Tendsto (fun w ↦ w ^ 2 * supNorm (fun x ↦ kantorovichHermiteOp 1 2 w φ ψ example2Func x -
        example2Func x)) Filter.atTop (𝓝 0) ∧
      (∀ {w : ℝ}, 0 < w → supNorm (fun x ↦ kantorovichHermiteOp 1 2 w φ ψ example2Func x -
          example2Func x) ≤
        ((2 : ℝ) ^ ((2 : ℤ) - (1 + 1)) / w ^ 2) *
          ∑ l ∈ Finset.range 3, ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range 3),
            if l + multiAbs j = 2 then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                modulusOfContinuity (mixedPartial l j example2Func) (1 / w) (fun _ ↦ 1 / w) *
                (absMoment φ (l + 1) + 2 * absMoment φ l + absMoment φ 1 + 2 * absMoment φ 0) *
                ∏ i : Fin 1, (absMoment (ψ i) (j i + 1) + 2 * absMoment (ψ i) (j i) +
                  absMoment (ψ i) 1 + 2 * absMoment (ψ i) 0)
            else 0) ∧
      (∀ {w : ℝ}, 0 < w → supNorm (fun x ↦ kantorovichHermiteOp 1 2 w φ ψ example2Func x -
          example2Func x) ≤
        ((2 : ℝ) ^ ((2 : ℤ) - 1) / w ^ 3) *
          ∑ l ∈ Finset.range 4, ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.range 4),
            if l + multiAbs j = 3 then
              (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                supNorm (mixedPartial l j example2Func) * (absMoment φ l + absMoment φ 0) *
                ∏ i : Fin 1, (absMoment (ψ i) (j i) + absMoment (ψ i) 0)
            else 0) ∧
      Tendsto (fun w ↦ w ^ 3 * (kantorovichHermiteOp 1 2 w φ ψ example2Func pt -
        example2Func pt)) Filter.atTop
        (𝓝 (voronovskajaLimit 1 2 (fun c ↦ algMoment φ c 0)
          (fun i r ↦ algMoment (ψ i) r 0) example2Func pt)) ∧
      Tendsto (fun w ↦ supNorm (fun x ↦
        mixedPartial p q (kantorovichHermiteOp 1 2 w φ ψ example2Func) x -
          mixedPartial p q example2Func x)) Filter.atTop (𝓝 0) ∧
      (∀ {w : ℝ}, 0 < w → ENNReal.ofReal (supNorm (fun x ↦
          mixedPartial p q (kantorovichHermiteOp 1 2 w φ ψ example2Func) x -
            mixedPartial p q example2Func x)) ≤
        ENNReal.ofReal (1 / w ^ (2 - (p + multiAbs q))) *
          ∑ a ∈ Finset.range (p + 1),
            ∑ b ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range (q i + 1)),
              ENNReal.ofReal ((p.choose a : ℝ) * (multiChoose q b : ℝ) *
                (2 : ℝ) ^ (((2 - (p + multiAbs q - a - multiAbs b) : ℕ) : ℤ) - (1 + 1))) *
                ∑ l ∈ Finset.range (2 - (p + multiAbs q - a - multiAbs b) + 1),
                  ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦
                      Finset.range (2 - (p + multiAbs q - a - multiAbs b) + 1)),
                    if l + multiAbs j = 2 - (p + multiAbs q - a - multiAbs b) then
                      ENNReal.ofReal ((1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                        modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) example2Func)
                          (1 / w) (fun _ ↦ 1 / w)) *
                        (eAbsMoment (iteratedDeriv a φ) (l + 1) +
                          2 * eAbsMoment (iteratedDeriv a φ) l +
                          eAbsMoment (iteratedDeriv a φ) 1 +
                          2 * eAbsMoment (iteratedDeriv a φ) 0) *
                        ∏ i : Fin 1, (eAbsMoment (iteratedDeriv (b i) (ψ i)) (j i + 1) +
                          2 * eAbsMoment (iteratedDeriv (b i) (ψ i)) (j i) +
                          eAbsMoment (iteratedDeriv (b i) (ψ i)) 1 +
                          2 * eAbsMoment (iteratedDeriv (b i) (ψ i)) 0)
                    else 0) ∧
      (∀ {w : ℝ}, 0 < w → supNorm (fun x ↦
          mixedPartial p q (kantorovichHermiteOp 1 2 w φ ψ example2Func) x -
            mixedPartial p q example2Func x) ≤
        (1 / w ^ (2 - (p + multiAbs q))) *
          ∑ a ∈ Finset.range (p + 1),
            ∑ b ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range (q i + 1)),
              (p.choose a : ℝ) * (multiChoose q b : ℝ) *
                (2 : ℝ) ^ (((2 - (p + multiAbs q - a - multiAbs b) : ℕ) : ℤ) - (1 + 1)) *
                ∑ l ∈ Finset.range (2 - (p + multiAbs q - a - multiAbs b) + 1),
                  ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦
                      Finset.range (2 - (p + multiAbs q - a - multiAbs b) + 1)),
                    if l + multiAbs j = 2 - (p + multiAbs q - a - multiAbs b) then
                      (1 / ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                        modulusOfContinuity (mixedPartial (l + p - a) (j + q - b) example2Func)
                          (1 / w) (fun _ ↦ 1 / w) *
                        (absMoment (iteratedDeriv a φ) (l + 1) +
                          2 * absMoment (iteratedDeriv a φ) l +
                          absMoment (iteratedDeriv a φ) 1 +
                          2 * absMoment (iteratedDeriv a φ) 0) *
                        ∏ i : Fin 1, (absMoment (iteratedDeriv (b i) (ψ i)) (j i + 1) +
                          2 * absMoment (iteratedDeriv (b i) (ψ i)) (j i) +
                          absMoment (iteratedDeriv (b i) (ψ i)) 1 +
                          2 * absMoment (iteratedDeriv (b i) (ψ i)) 0)
                    else 0) ∧
      Tendsto (fun w ↦ w ^ (2 - (p + multiAbs q) + 1) *
        (mixedPartial p q (kantorovichHermiteOp 1 2 w φ ψ example2Func) pt -
          mixedPartial p q example2Func pt)) Filter.atTop
        (𝓝 (∑ a ∈ Finset.range (p + 1),
          ∑ b ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range (q i + 1)),
            (p.choose a : ℝ) * (multiChoose q b : ℝ) *
              ∑ l ∈ Finset.range (2 - (p + multiAbs q - a - multiAbs b) + 2),
                ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦
                    Finset.range (2 - (p + multiAbs q - a - multiAbs b) + 2)),
                  if l + multiAbs j = 2 - (p + multiAbs q - a - multiAbs b) + 1 then
                    ((-1 : ℝ) ^ (2 - (p + multiAbs q - a - multiAbs b)) /
                      ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                    (∑ c ∈ Finset.range (l + 1),
                      ∑ d' ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range (j i + 1)),
                        (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
                        (algMoment (iteratedDeriv a φ) c 0 / ((l - c + 1 : ℕ) : ℝ)) *
                        ∏ i : Fin 1, (algMoment (iteratedDeriv (b i) (ψ i)) (d' i) 0 /
                          ((j i - d' i + 1 : ℕ) : ℝ))) *
                    mixedPartial (l + p - a) (j + q - b) example2Func pt
                  else 0)) ∧
      Tendsto (fun w ↦ w ^ (3 - (p + multiAbs q) + 1) *
        (mixedPartial p q (kantorovichHermiteOp 1 3 w φ ψ example2Func) pt -
          mixedPartial p q example2Func pt)) Filter.atTop
        (𝓝 (∑ a ∈ Finset.range (p + 1),
          ∑ b ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range (q i + 1)),
            (p.choose a : ℝ) * (multiChoose q b : ℝ) *
              ∑ l ∈ Finset.range (3 - (p + multiAbs q - a - multiAbs b) + 2),
                ∑ j ∈ Fintype.piFinset (fun _ : Fin 1 ↦
                    Finset.range (3 - (p + multiAbs q - a - multiAbs b) + 2)),
                  if l + multiAbs j = 3 - (p + multiAbs q - a - multiAbs b) + 1 then
                    ((-1 : ℝ) ^ (3 - (p + multiAbs q - a - multiAbs b)) /
                      ((Nat.factorial l : ℝ) * (multiFact j : ℝ))) *
                    (∑ c ∈ Finset.range (l + 1),
                      ∑ d' ∈ Fintype.piFinset (fun i : Fin 1 ↦ Finset.range (j i + 1)),
                        (l.choose c : ℝ) * (multiChoose j d' : ℝ) *
                        (algMoment (iteratedDeriv a φ) c 0 / ((l - c + 1 : ℕ) : ℝ)) *
                        ∏ i : Fin 1, (algMoment (iteratedDeriv (b i) (ψ i)) (d' i) 0 /
                          ((j i - d' i + 1 : ℕ) : ℝ))) *
                    mixedPartial (l + p - a) (j + q - b) example2Func pt
                  else 0)) := by
  dsimp only
  have hf_ne : example2Func (Real.pi / 4, EuclideanSpace.single 0 (Real.pi / 4)) ≠ 0 := by
    simp [example2Func_apply, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hmp_ne :
      mixedPartial 1 (Pi.single 0 1) example2Func
        (Real.pi / 4, EuclideanSpace.single 0 (Real.pi / 4)) ≠ 0 := by
    rw [example2Func_mixedPartial_one_one]
    simp [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hcd3 : ContDiff ℝ 3 (cardinalBSpline 4) := cardinalBSpline_contDiff (n := 4) (by norm_num)
  have hcd2 : ContDiff ℝ 2 (cardinalBSpline 4) := hcd3.of_le (by norm_num)
  have hker2 : IsKernelOfOrder (cardinalBSpline 4) 2 :=
    cardinalBSpline_isKernelOfOrder (by norm_num) 2
  have hbdd2 : ∀ r ≤ 2, IsContinuousBounded (iteratedDeriv r (cardinalBSpline 4)) :=
    fun r hr ↦ cardinalBSpline_iteratedDeriv_isContinuousBounded (by omega)
  have hmom2 : ∀ l, 1 ≤ l → l ≤ 2 → HasMomentSeries (iteratedDeriv l (cardinalBSpline 4)) 2 :=
    fun l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 2
  refine ⟨by simp, hf_ne, hmp_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thm1 (n := 1) zero_lt_one (cardinalBSpline_isKernelOfOrder (by norm_num) 1)
      (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) 1) (example2Func_isMixedCb 1)
  · exact thm2_i (d := 1) (n := 2) hker2 (fun _ ↦ hker2) (example2Func_isMixedCu 2)
  · exact fun {w} hw ↦ thm2_ii hw hker2 (fun _ ↦ hker2)
      (cardinalBSpline_eAbsMoment_lt_top 4 3) (fun _ ↦ cardinalBSpline_eAbsMoment_lt_top 4 3)
      (example2Func_isMixedCu 2)
  · exact fun {w} hw ↦ thm2_iii hw hker2 (fun _ ↦ hker2)
      (cardinalBSpline_eAbsMoment_lt_top 4 3) (fun _ ↦ cardinalBSpline_eAbsMoment_lt_top 4 3)
      (example2Func_isMixedCb 3)
  · exact thm3 (d := 1) (n := 2) (cardinalBSpline_isKernelOfOrder (by norm_num) 3)
      (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) 3)
      (fun r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
      (fun _ r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
      (example2Func_isMixedCb 3) _
  · exact thm4 (d := 1) (n := 2) hcd2 hbdd2 (fun _ ↦ hcd2) (fun _ ↦ hbdd2)
      hker2 (fun _ ↦ hker2) hmom2 (fun _ ↦ hmom2)
      (example2Func_isMixedCu 2) (p := 1) (q := Pi.single 0 1) (by simp)
  · exact fun {w} hw ↦ thm5 hw hcd2 hbdd2 (fun _ ↦ hcd2) (fun _ ↦ hbdd2)
      hker2 (fun _ ↦ hker2) hmom2 (fun _ ↦ hmom2)
      (cardinalBSpline_eAbsMoment_lt_top 4 3) (fun _ ↦ cardinalBSpline_eAbsMoment_lt_top 4 3)
      (example2Func_isMixedCu 2) (p := 1) (q := Pi.single 0 1) (by simp)
  · exact fun {w} hw ↦ thm5_real hw hcd2 hbdd2 (fun _ ↦ hcd2) (fun _ ↦ hbdd2)
      hker2 (fun _ ↦ hker2) hmom2 (fun _ ↦ hmom2)
      (cardinalBSpline_eAbsMoment_lt_top 4 3) (fun _ ↦ cardinalBSpline_eAbsMoment_lt_top 4 3)
      (example2Func_isMixedCu 2) (p := 1) (q := Pi.single 0 1) (by simp)
      (fun a _ _ ↦ cardinalBSpline_iteratedDeriv_eAbsMoment_lt_top 4 a 3)
      (fun _ b _ _ ↦ cardinalBSpline_iteratedDeriv_eAbsMoment_lt_top 4 b 3)
  · exact thm6 (d := 1) (n := 2) hcd2 hbdd2 (fun _ ↦ hcd2) (fun _ ↦ hbdd2)
      (cardinalBSpline_isKernelOfOrder (by norm_num) 3)
      (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) 3)
      (fun l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 3)
      (fun _ l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 3)
      (fun r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
      (fun _ r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
      (example2Func_isMixedCb 3) (p := 1) (q := Pi.single 0 1) (by simp) _
  · exact thm6 (d := 1) (n := 3) hcd3
      (fun r hr ↦ cardinalBSpline_iteratedDeriv_isContinuousBounded (by omega))
      (fun _ ↦ hcd3)
      (fun _ r hr ↦ cardinalBSpline_iteratedDeriv_isContinuousBounded (by omega))
      (cardinalBSpline_isKernelOfOrder (by norm_num) 4)
      (fun _ ↦ cardinalBSpline_isKernelOfOrder (by norm_num) 4)
      (fun l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 4)
      (fun _ l _ _ ↦ cardinalBSpline_iteratedDeriv_hasMomentSeries 4 l 4)
      (fun r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
      (fun _ r hr ↦ cardinalBSpline_algMoment_const (by norm_num) (by omega))
      (example2Func_isMixedCb 4) (p := 1) (q := Pi.single 0 1) (by simp) _

end JointNonVacuity

end Papers.arxiv_2506_02468

end
