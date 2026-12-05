module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Integer Encoding
   via Integral Balance", arXiv:2505.02259, https://arxiv.org/abs/2505.02259. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02259.Defs
public import Papers.arxiv_2505_02259.SeriesConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Piecewise-Linear Extension and Local Inverses

Formalizes Sections 8.1–8.4 of `arXiv:2505.02259` under standard Lean axioms: the piecewise-linear
continuous extension `contIntegralMap δ` for real $N \ge 0$, its continuity on $[0, \infty)$,
$C^\infty$ smoothness on open intervals $(k, k + 1)$, one-sided derivatives and jump
discontinuities at positive integers $k \ge 1$, the repaired intervalwise monotonicity and smooth
affine local inverses `localInverse δ k`, and counterexamples refuting global injectivity and
global single-valued inversion.

## Main declarations

- `Papers.arxiv_2505_02259.contIntegralMap_eq_on_Ico`,
  `Papers.arxiv_2505_02259.contIntegralMap_eq_on_Icc`,
  `Papers.arxiv_2505_02259.continuousOn_contIntegralMap`: exact affine representation on each
  $[k, k + 1]$ and global continuity on $[0, \infty)$.
- `Papers.arxiv_2505_02259.hasDerivAt_contIntegralMap_Ioo`,
  `Papers.arxiv_2505_02259.contDiffOn_contIntegralMap_Ioo`,
  `Papers.arxiv_2505_02259.hasDerivWithinAt_contIntegralMap_left`,
  `Papers.arxiv_2505_02259.hasDerivWithinAt_contIntegralMap_right`,
  `Papers.arxiv_2505_02259.not_differentiableAt_contIntegralMap_nat`,
  `Papers.arxiv_2505_02259.not_differentiableWithinAt_contIntegralMap_Ici_nat`: Theorem 8.1 on
  piecewise smoothness and derivative jump discontinuities at $N = k \ge 1$.
- `Papers.arxiv_2505_02259.strictAnti_contIntegralMap_Icc_even`,
  `Papers.arxiv_2505_02259.strictMono_contIntegralMap_Icc_odd`,
  `Papers.arxiv_2505_02259.localInverse`,
  `Papers.arxiv_2505_02259.localInverse_left_inv`,
  `Papers.arxiv_2505_02259.localInverse_right_inv`,
  `Papers.arxiv_2505_02259.contDiff_localInverse`,
  `Papers.arxiv_2505_02259.hasDerivAt_localInverse`: repaired Corollary 8.2 giving intervalwise
  monotonicity and exact smooth local inverses on $[k, k + 1]$.
- `Papers.arxiv_2505_02259.contIntegralMap_zeros_explicit`,
  `Papers.arxiv_2505_02259.exists_zero_contIntegralMap_Ioo`,
  `Papers.arxiv_2505_02259.not_injectiveOn_contIntegralMap`,
  `Papers.arxiv_2505_02259.no_global_inverse_contIntegralMap`,
  `Papers.arxiv_2505_02259.localInverse_overlap_disagree`: counterexamples refuting global
  injectivity and global single-valued inversion.

## Source correspondence

Source file: `smooth_integer_encoding.tex` (`arXiv:2505.02259`):

- Sections 8.1–8.3 (`lines 571–603`): `contIntegralMap_eq_on_Ico`, `contIntegralMap_eq_on_Icc`.
- Section 8.4 (Theorem 8.1, `lines 609–640`): `continuousOn_contIntegralMap`,
  `hasDerivAt_contIntegralMap_Ioo`, `contDiffOn_contIntegralMap_Ioo`,
  `hasDerivWithinAt_contIntegralMap_left`, `hasDerivWithinAt_contIntegralMap_right`,
  `not_differentiableAt_contIntegralMap_nat`,
  `not_differentiableWithinAt_contIntegralMap_Ici_nat`.
- Section 8.4 (Corollary 8.2, `lines 642–667`): `strictAnti_contIntegralMap_Icc_even`,
  `strictMono_contIntegralMap_Icc_odd`, `localInverse`, `localInverse_left_inv`,
  `localInverse_right_inv`, `contDiff_localInverse`, `hasDerivAt_localInverse`.

## Notes

Section 8.4 (Corollary 8.2, `lines 642–667`) asserts that the local affine inverses on intervals
$(k, k + 1)$ glue into a globally continuous, piecewise-differentiable single-valued inverse
$\mathcal{I}^{-1}(I)$ on the range of $I$. Because $S(N)$ oscillates in sign across integers,
$I(N)$ has zeros in every $(k, k + 1)$ for $k \ge 1$ (`exists_zero_contIntegralMap_Ioo`), with
explicit colliding zeros $I(0) = I(9/5) = I(17/7) = 0$ (`contIntegralMap_zeros_explicit`). Hence
$I$ is not globally injective on $[0, \infty)$ (`not_injectiveOn_contIntegralMap`), admits no
global left inverse (`no_global_inverse_contIntegralMap`), and its local inverses disagree on
overlapping range values (`localInverse_overlap_disagree`).
-/

public section

namespace Papers.arxiv_2505_02259

open Filter MeasureTheory

open scoped ContDiff Topology

/-! ### Interval Affine Representation and Continuity -/

/-- Exact affine formula for `contIntegralMap δ` on the half-open interval `[k, k + 1)`. -/
theorem contIntegralMap_eq_on_Ico {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)) :
    contIntegralMap δ N =
      δ * √(2 * Real.pi) * (partialSum k + (N - (k : ℝ)) * coeff (k + 1)) := by
  rw [contIntegralMap_eq hδ, Nat.floor_eq_on_Ico k N hN]

/-- Exact affine formula for `contIntegralMap δ` on the closed interval `[k, k + 1]`. -/
theorem contIntegralMap_eq_on_Icc {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    contIntegralMap δ N =
      δ * √(2 * Real.pi) * (partialSum k + (N - (k : ℝ)) * coeff (k + 1)) := by
  rcases lt_or_eq_of_le hN.2 with hlt | rfl
  · exact contIntegralMap_eq_on_Ico hδ ⟨hN.1, hlt⟩
  · rw [← Nat.cast_add_one, contIntegralMap_nat, integralMap_eq_mul_partialSum hδ,
      partialSum_succ]
    push_cast
    ring

/-- Interval affine formula written relative to the left endpoint value `integralMap δ k`. -/
theorem contIntegralMap_eq_integralMap_add_on_Icc {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    contIntegralMap δ N =
      integralMap δ k + δ * √(2 * Real.pi) * (N - (k : ℝ)) * coeff (k + 1) := by
  rw [contIntegralMap_eq_on_Icc hδ hN, integralMap_eq_mul_partialSum hδ]
  ring

private noncomputable def affinePiece (δ : ℝ) (k : ℕ) (N : ℝ) : ℝ :=
  δ * √(2 * Real.pi) * (partialSum k + (N - (k : ℝ)) * coeff (k + 1))

private lemma affinePiece_def (δ : ℝ) (k : ℕ) :
    affinePiece δ k =
      fun N : ℝ ↦ δ * √(2 * Real.pi) * (partialSum k + (N - (k : ℝ)) * coeff (k + 1)) :=
  rfl

private lemma contDiff_affinePiece (δ : ℝ) (k : ℕ) : ContDiff ℝ ∞ (affinePiece δ k) := by
  rw [affinePiece_def]
  exact contDiff_const.mul
    (contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const))

private lemma hasDerivAt_affinePiece (δ : ℝ) (k : ℕ) (N : ℝ) :
    HasDerivAt (affinePiece δ k) (δ * √(2 * Real.pi) * coeff (k + 1)) N := by
  have hfn :
      HasDerivAt
        (fun x : ℝ ↦ δ * √(2 * Real.pi) * (partialSum k + (x - (k : ℝ)) * coeff (k + 1)))
        (δ * √(2 * Real.pi) * (1 * coeff (k + 1))) N :=
    ((((hasDerivAt_id N).sub_const (k : ℝ)).mul_const (coeff (k + 1))).const_add
      (partialSum k)).const_mul (δ * √(2 * Real.pi))
  rw [← affinePiece_def] at hfn
  exact hfn.congr_deriv (by ring)

private lemma contIntegralMap_eventuallyEq_affine_Ioo {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    contIntegralMap δ =ᶠ[𝓝 N] affinePiece δ k := by
  refine Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hN) (fun x hx ↦ ?_)
  exact contIntegralMap_eq_on_Ico hδ ⟨hx.1.le, hx.2⟩

private lemma contIntegralMap_eventuallyEq_affine_right {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    contIntegralMap δ =ᶠ[𝓝[Set.Ici (k : ℝ)] (k : ℝ)] affinePiece δ k := by
  have hmem : Set.Ico (k : ℝ) ((k : ℝ) + 1) ∈ 𝓝[Set.Ici (k : ℝ)] (k : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith))
  refine Filter.eventuallyEq_of_mem hmem (fun x hx ↦ ?_)
  exact contIntegralMap_eq_on_Ico hδ hx

private lemma contIntegralMap_eventuallyEq_affine_left {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    contIntegralMap δ =ᶠ[𝓝[Set.Iic ((m : ℝ) + 1)] ((m : ℝ) + 1)] affinePiece δ m := by
  have hmem :
      Set.Iic ((m : ℝ) + 1) ∩ Set.Ioi (m : ℝ) ∈
        𝓝[Set.Iic ((m : ℝ) + 1)] ((m : ℝ) + 1) :=
    inter_mem_nhdsWithin _ (Ioi_mem_nhds (by linarith))
  refine Filter.eventuallyEq_of_mem hmem (fun x hx ↦ ?_)
  exact contIntegralMap_eq_on_Icc hδ ⟨hx.2.le, hx.1⟩

/-- `contIntegralMap δ` is continuous on every closed unit interval `[k, k + 1]`. -/
theorem continuousOn_contIntegralMap_Icc {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ContinuousOn (contIntegralMap δ) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  refine (contDiff_affinePiece δ k).continuous.continuousOn.congr (fun x hx ↦ ?_)
  exact contIntegralMap_eq_on_Icc hδ hx

/-- Theorem (Continuity part): for every `0 < δ`, `contIntegralMap δ` is continuous on
`[0, ∞)`. -/
theorem continuousOn_contIntegralMap {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (contIntegralMap δ) (Set.Ici (0 : ℝ)) := by
  intro N hN
  have hfloor_le : (⌊N⌋₊ : ℝ) ≤ N := Nat.floor_le hN
  have hlt_floor : N < (⌊N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one N
  rcases lt_or_eq_of_le hfloor_le with hlt | heq
  · have hcont : ContinuousAt (contIntegralMap δ) N :=
      (contDiff_affinePiece δ ⌊N⌋₊).continuous.continuousAt.congr_of_eventuallyEq
        (contIntegralMap_eventuallyEq_affine_Ioo hδ ⟨hlt, hlt_floor⟩)
    exact hcont.continuousWithinAt
  · rw [← heq]
    rcases Nat.eq_zero_or_pos ⌊N⌋₊ with hzero | hpos
    · rw [hzero, Nat.cast_zero]
      have hr := contIntegralMap_eventuallyEq_affine_right hδ 0
      rw [Nat.cast_zero] at hr
      refine (contDiff_affinePiece δ 0).continuous.continuousWithinAt.congr_of_eventuallyEq hr ?_
      exact contIntegralMap_eq_on_Icc hδ (by norm_num)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      rw [hm, Nat.cast_succ]
      have hleft :
          ContinuousWithinAt (contIntegralMap δ) (Set.Iic ((m : ℝ) + 1)) ((m : ℝ) + 1) := by
        refine (contDiff_affinePiece δ m).continuous.continuousWithinAt.congr_of_eventuallyEq
          (contIntegralMap_eventuallyEq_affine_left hδ m) ?_
        exact contIntegralMap_eq_on_Icc hδ ⟨by linarith, le_rfl⟩
      have hr := contIntegralMap_eventuallyEq_affine_right hδ (m + 1)
      rw [Nat.cast_succ] at hr
      have hright :
          ContinuousWithinAt (contIntegralMap δ) (Set.Ici ((m : ℝ) + 1)) ((m : ℝ) + 1) := by
        have hcont :
            ContinuousWithinAt (affinePiece δ (m + 1)) (Set.Ici ((m : ℝ) + 1)) ((m : ℝ) + 1) :=
          (contDiff_affinePiece δ (m + 1)).continuous.continuousWithinAt
        refine hcont.congr_of_eventuallyEq hr ?_
        rw [← Nat.cast_succ]
        exact contIntegralMap_eq_on_Icc hδ ⟨le_rfl, by linarith⟩
      exact (continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩).continuousWithinAt

/-! ### Piecewise Differentiability and Jump Discontinuities at Integers -/

/-- Theorem (Interior derivative): on each open interval `(k, k + 1)`, `contIntegralMap δ` has
exact derivative `δ * √(2π) * coeff (k + 1)`. -/
theorem hasDerivAt_contIntegralMap_Ioo {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1)) :
    HasDerivAt (contIntegralMap δ) (δ * √(2 * Real.pi) * coeff (k + 1)) N :=
  (hasDerivAt_affinePiece δ k N).congr_of_eventuallyEq
    (contIntegralMap_eventuallyEq_affine_Ioo hδ hN)

/-- Theorem (Interior smoothness): on each open interval `(k, k + 1)`, `contIntegralMap δ` is
`C^∞`. -/
theorem contDiffOn_contIntegralMap_Ioo {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ContDiffOn ℝ ∞ (contIntegralMap δ) (Set.Ioo (k : ℝ) ((k : ℝ) + 1)) := by
  refine (contDiff_affinePiece δ k).contDiffOn.congr (fun x hx ↦ ?_)
  exact contIntegralMap_eq_on_Ico hδ ⟨hx.1.le, hx.2⟩

/-- Theorem (Left derivative at integers): for every `0 < δ` and `1 ≤ k`, the left derivative of
`contIntegralMap δ` at `k` equals `δ * √(2π) * coeff k`. -/
theorem hasDerivWithinAt_contIntegralMap_left {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    HasDerivWithinAt (contIntegralMap δ) (δ * √(2 * Real.pi) * coeff k)
      (Set.Iic (k : ℝ)) (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.cast_succ]
  exact (hasDerivAt_affinePiece δ m ((m : ℝ) + 1)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (contIntegralMap_eventuallyEq_affine_left hδ m) Set.self_mem_Iic

/-- Theorem (Right derivative at integers): for every `0 < δ` and `k : ℕ`, the right derivative
of `contIntegralMap δ` at `k` equals `δ * √(2π) * coeff (k + 1)`. -/
theorem hasDerivWithinAt_contIntegralMap_right {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    HasDerivWithinAt (contIntegralMap δ) (δ * √(2 * Real.pi) * coeff (k + 1))
      (Set.Ici (k : ℝ)) (k : ℝ) :=
  (hasDerivAt_affinePiece δ k (k : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
    (contIntegralMap_eventuallyEq_affine_right hδ k) Set.self_mem_Ici

/-- Theorem (Derivative jump discontinuity): for every `0 < δ` and `1 ≤ k`, `contIntegralMap δ`
is NOT differentiable at `N = k` because `coeff k ≠ coeff (k + 1)`. -/
theorem not_differentiableAt_contIntegralMap_nat {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ DifferentiableAt ℝ (contIntegralMap δ) (k : ℝ) := by
  intro hdiff
  have hd := hdiff.hasDerivAt
  have hleft : deriv (contIntegralMap δ) (k : ℝ) = δ * √(2 * Real.pi) * coeff k :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)).symm.trans
      ((hasDerivWithinAt_contIntegralMap_left hδ hk).derivWithin (uniqueDiffWithinAt_Iic _))
  have hright : deriv (contIntegralMap δ) (k : ℝ) = δ * √(2 * Real.pi) * coeff (k + 1) :=
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      ((hasDerivWithinAt_contIntegralMap_right hδ k).derivWithin (uniqueDiffWithinAt_Ici _))
  have hpos : δ * √(2 * Real.pi) ≠ 0 := by positivity
  exact coeff_ne_coeff_succ hk (mul_left_cancel₀ hpos (hleft.symm.trans hright))

/-- Theorem (Derivative jump discontinuity within `[0, ∞)`): for every `0 < δ` and `1 ≤ k`,
`contIntegralMap δ` is NOT differentiable within `Set.Ici 0` at `N = k`. -/
theorem not_differentiableWithinAt_contIntegralMap_Ici_nat {δ : ℝ} (hδ : 0 < δ)
    {k : ℕ} (hk : 1 ≤ k) :
    ¬ DifferentiableWithinAt ℝ (contIntegralMap δ) (Set.Ici (0 : ℝ)) (k : ℝ) := by
  intro hdiff
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact not_differentiableAt_contIntegralMap_nat hδ hk
    (hdiff.differentiableAt (Ici_mem_nhds hkpos))

/-! ### Repaired Corollary: Intervalwise Monotonicity and Local Affine Inverses -/

/-- Repaired Corollary (Even intervals): for `0 < δ` and `Even k`, `contIntegralMap δ` is
strictly antitone on `[k, k + 1]`. -/
theorem strictAnti_contIntegralMap_Icc_even {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : Even k) :
    StrictAntiOn (contIntegralMap δ) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro x hx y hy hxy
  have hcoeff : coeff (k + 1) < 0 := coeff_neg_of_odd hk.add_one
  rw [contIntegralMap_eq_on_Icc hδ hx, contIntegralMap_eq_on_Icc hδ hy]
  have hsqrt : 0 < δ * √(2 * Real.pi) := by positivity
  have hneg : δ * √(2 * Real.pi) * coeff (k + 1) * (y - x) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsqrt hcoeff) (sub_pos.mpr hxy)
  linarith

/-- Repaired Corollary (Odd intervals): for `0 < δ` and `Odd k`, `contIntegralMap δ` is
strictly monotone on `[k, k + 1]`. -/
theorem strictMono_contIntegralMap_Icc_odd {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : Odd k) :
    StrictMonoOn (contIntegralMap δ) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  intro x hx y hy hxy
  have hcoeff : 0 < coeff (k + 1) := coeff_pos_of_even (by omega) hk.add_one
  rw [contIntegralMap_eq_on_Icc hδ hx, contIntegralMap_eq_on_Icc hδ hy]
  have hsqrt : 0 < δ * √(2 * Real.pi) := by positivity
  have hpos : 0 < δ * √(2 * Real.pi) * coeff (k + 1) * (y - x) := by positivity
  linarith

/-- Repaired Corollary (Intervalwise injectivity): for every `0 < δ` and `k : ℕ`,
`contIntegralMap δ` is injective on `[k, k + 1]`. -/
theorem injOn_contIntegralMap_Icc {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Set.InjOn (contIntegralMap δ) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
  rcases Nat.even_or_odd k with hk | hk
  · exact (strictAnti_contIntegralMap_Icc_even hδ hk).injOn
  · exact (strictMono_contIntegralMap_Icc_odd hδ hk).injOn

/-- Local affine inverse of `contIntegralMap δ` on the interval `[k, k + 1]`:
`localInverse δ k y = k + (y - I(k)) / (δ * √(2π) * a_{k + 1})`. -/
noncomputable def localInverse (δ : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  (k : ℝ) + (y - integralMap δ k) / (δ * √(2 * Real.pi) * coeff (k + 1))

lemma localInverse_def (δ : ℝ) (k : ℕ) :
    localInverse δ k =
      fun y : ℝ ↦ (k : ℝ) + (y - integralMap δ k) / (δ * √(2 * Real.pi) * coeff (k + 1)) := by
  rfl

lemma localInverse_apply (δ : ℝ) (k : ℕ) (y : ℝ) :
    localInverse δ k y =
      (k : ℝ) + (y - integralMap δ k) / (δ * √(2 * Real.pi) * coeff (k + 1)) := by
  rfl

private lemma mul_sqrt_mul_coeff_ne_zero {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    δ * √(2 * Real.pi) * coeff (k + 1) ≠ 0 := by
  have h1 : δ * √(2 * Real.pi) ≠ 0 := by positivity
  exact mul_ne_zero h1 (coeff_ne_zero (by omega))

private lemma integralMap_succ_sub {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    integralMap δ (k + 1) = integralMap δ k + δ * √(2 * Real.pi) * coeff (k + 1) := by
  rw [integralMap_eq_mul_partialSum hδ, integralMap_eq_mul_partialSum hδ, partialSum_succ]
  ring

/-- Repaired Corollary (Left inverse on `[k, k + 1]`): `localInverse δ k` recovers `N` from
`contIntegralMap δ N` for every `N ∈ [k, k + 1]`. -/
theorem localInverse_left_inv {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {N : ℝ}
    (hN : N ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1)) :
    localInverse δ k (contIntegralMap δ N) = N := by
  rw [localInverse_apply, contIntegralMap_eq_integralMap_add_on_Icc hδ hN]
  have hsqrt : δ * √(2 * Real.pi) ≠ 0 := by positivity
  have hcoeff : coeff (k + 1) ≠ 0 := coeff_ne_zero (by omega)
  field_simp
  ring

/-- Repaired Corollary (Range containment): for `y` between `I(k)` and `I(k + 1)`,
`localInverse δ k y ∈ [k, k + 1]`. -/
theorem localInverse_mem_Icc {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {y : ℝ}
    (hy :
      y ∈ Set.Icc (min (integralMap δ k) (integralMap δ (k + 1)))
        (max (integralMap δ k) (integralMap δ (k + 1)))) :
    localInverse δ k y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
  set c : ℝ := δ * √(2 * Real.pi) * coeff (k + 1)
  have hc_ne : c ≠ 0 := mul_sqrt_mul_coeff_ne_zero hδ k
  have hsucc : integralMap δ (k + 1) = integralMap δ k + c := integralMap_succ_sub hδ k
  have ⟨hy1, hy2⟩ := hy
  rw [localInverse_apply]
  have hfrac : 0 ≤ (y - integralMap δ k) / c ∧ (y - integralMap δ k) / c ≤ 1 := by
    rcases lt_or_gt_of_ne hc_ne with hc | hc
    · rw [hsucc, min_eq_right (by linarith)] at hy1
      rw [hsucc, max_eq_left (by linarith)] at hy2
      refine ⟨div_nonneg_of_nonpos (by linarith) hc.le, ?_⟩
      rw [div_le_iff_of_neg hc]
      linarith
    · rw [hsucc, min_eq_left (by linarith)] at hy1
      rw [hsucc, max_eq_right (by linarith)] at hy2
      exact ⟨div_nonneg (by linarith) hc.le, (div_le_one hc).mpr (by linarith)⟩
  exact ⟨by linarith, by linarith⟩

/-- Repaired Corollary (Right inverse on the interval image): for every `y` between `I(k)` and
`I(k + 1)`, `localInverse δ k y ∈ [k, k + 1]` and `contIntegralMap δ (localInverse δ k y) = y`. -/
theorem localInverse_right_inv {δ : ℝ} (hδ : 0 < δ) {k : ℕ} {y : ℝ}
    (hy :
      y ∈ Set.Icc (min (integralMap δ k) (integralMap δ (k + 1)))
        (max (integralMap δ k) (integralMap δ (k + 1)))) :
    localInverse δ k y ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) ∧
      contIntegralMap δ (localInverse δ k y) = y := by
  have hmem := localInverse_mem_Icc hδ hy
  refine ⟨hmem, ?_⟩
  rw [contIntegralMap_eq_integralMap_add_on_Icc hδ hmem, localInverse_apply]
  have hsqrt : δ * √(2 * Real.pi) ≠ 0 := by positivity
  have hcoeff : coeff (k + 1) ≠ 0 := coeff_ne_zero (by omega)
  field_simp
  ring

/-- Repaired Corollary (Exact image of `[k, k + 1]`): `(contIntegralMap δ) '' [k, k + 1]` equals
the closed interval `[min (I(k)) (I(k + 1)), max (I(k)) (I(k + 1))]`. -/
theorem image_contIntegralMap_Icc {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    contIntegralMap δ '' Set.Icc (k : ℝ) ((k : ℝ) + 1) =
      Set.Icc (min (integralMap δ k) (integralMap δ (k + 1)))
        (max (integralMap δ k) (integralMap δ (k + 1))) := by
  ext y
  constructor
  · rintro ⟨N, hN, rfl⟩
    rcases Nat.even_or_odd k with hk | hk
    · have hanti := (strictAnti_contIntegralMap_Icc_even hδ hk).antitoneOn
      have hle1 : contIntegralMap δ ((k : ℝ) + 1) ≤ contIntegralMap δ N :=
        hanti hN ⟨by linarith [hN.1], le_rfl⟩ hN.2
      have hle2 : contIntegralMap δ N ≤ contIntegralMap δ (k : ℝ) :=
        hanti ⟨le_rfl, by linarith [hN.1]⟩ hN hN.1
      rw [← Nat.cast_add_one, contIntegralMap_nat] at hle1
      rw [contIntegralMap_nat] at hle2
      exact ⟨min_le_of_right_le hle1, le_max_of_le_left hle2⟩
    · have hmono := (strictMono_contIntegralMap_Icc_odd hδ hk).monotoneOn
      have hle1 : contIntegralMap δ (k : ℝ) ≤ contIntegralMap δ N :=
        hmono ⟨le_rfl, by linarith [hN.1]⟩ hN hN.1
      have hle2 : contIntegralMap δ N ≤ contIntegralMap δ ((k : ℝ) + 1) :=
        hmono hN ⟨by linarith [hN.1], le_rfl⟩ hN.2
      rw [contIntegralMap_nat] at hle1
      rw [← Nat.cast_add_one, contIntegralMap_nat] at hle2
      exact ⟨min_le_of_left_le hle1, le_max_of_le_right hle2⟩
  · intro hy
    obtain ⟨hmem, heq⟩ := localInverse_right_inv hδ hy
    exact ⟨localInverse δ k y, hmem, heq⟩

/-- Repaired Corollary (Smoothness of local inverses): each `localInverse δ k` is globally affine
and hence `C^∞` on `ℝ`. -/
theorem contDiff_localInverse (δ : ℝ) (k : ℕ) : ContDiff ℝ ∞ (localInverse δ k) := by
  rw [localInverse_def]
  exact contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)

/-- Repaired Corollary (Derivative of local inverses): `localInverse δ k` has exact constant
derivative `(δ * √(2π) * coeff (k + 1))⁻¹`. -/
theorem hasDerivAt_localInverse (δ : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (localInverse δ k) (δ * √(2 * Real.pi) * coeff (k + 1))⁻¹ y := by
  rw [localInverse_def]
  have hd :
      HasDerivAt
        (fun z : ℝ ↦ (k : ℝ) + (z - integralMap δ k) / (δ * √(2 * Real.pi) * coeff (k + 1)))
        (1 / (δ * √(2 * Real.pi) * coeff (k + 1))) y :=
    (((hasDerivAt_id y).sub_const (integralMap δ k)).div_const _).const_add (k : ℝ)
  rwa [one_div] at hd

/-! ### Erratum 3: Zeros, Non-Injectivity, and Absence of a Global Single-Valued Inverse -/

/-- Erratum 3 witness: explicit colliding zeros `I(0) = I(9/5) = I(17/7) = 0` for all
`δ > 0`. -/
theorem contIntegralMap_zeros_explicit {δ : ℝ} (hδ : 0 < δ) :
    contIntegralMap δ 0 = 0 ∧
      contIntegralMap δ (9 / 5 : ℝ) = 0 ∧
      contIntegralMap δ (17 / 7 : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : contIntegralMap δ ((0 : ℕ) : ℝ) = 0 := by rw [contIntegralMap_nat, integralMap_zero]
    rwa [Nat.cast_zero] at h0
  · have hmem : (9 / 5 : ℝ) ∈ Set.Ico ((1 : ℕ) : ℝ) (((1 : ℕ) : ℝ) + 1) := by norm_num
    rw [contIntegralMap_eq_on_Ico hδ hmem]
    have hzero : partialSum 1 + (9 / 5 - ((1 : ℕ) : ℝ)) * coeff 2 = 0 := by
      simp only [partialSum_succ, partialSum_zero, coeff_succ]
      norm_num
    rw [show (1 : ℕ) + 1 = 2 by rfl, hzero, mul_zero]
  · have hmem : (17 / 7 : ℝ) ∈ Set.Ico ((2 : ℕ) : ℝ) (((2 : ℕ) : ℝ) + 1) := by norm_num
    rw [contIntegralMap_eq_on_Ico hδ hmem]
    have hzero : partialSum 2 + (17 / 7 - ((2 : ℕ) : ℝ)) * coeff 3 = 0 := by
      simp only [partialSum_succ, partialSum_zero, coeff_succ]
      norm_num
    rw [show (2 : ℕ) + 1 = 3 by rfl, hzero, mul_zero]

/-- Erratum 3 (Infinite family of zeros): for every `0 < δ` and every integer `k ≥ 1`, there
exists `N ∈ (k, k + 1)` with `contIntegralMap δ N = 0`. -/
theorem exists_zero_contIntegralMap_Ioo {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ N ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1), contIntegralMap δ N = 0 := by
  have hcont : ContinuousOn (contIntegralMap δ) (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
    continuousOn_contIntegralMap_Icc hδ k
  have hle : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have hleft : contIntegralMap δ (k : ℝ) = δ * √(2 * Real.pi) * partialSum k := by
    rw [contIntegralMap_nat, integralMap_eq_mul_partialSum hδ]
  have hright : contIntegralMap δ ((k : ℝ) + 1) = δ * √(2 * Real.pi) * partialSum (k + 1) := by
    rw [← Nat.cast_add_one, contIntegralMap_nat, integralMap_eq_mul_partialSum hδ]
  have hsqrt : 0 < δ * √(2 * Real.pi) := by positivity
  rcases Nat.even_or_odd k with he | ho
  · have hk2 : 2 ≤ k := by obtain ⟨m, rfl⟩ := he; omega
    have hpos : 0 < contIntegralMap δ (k : ℝ) := by
      rw [hleft]
      exact mul_pos hsqrt (partialSum_pos_of_even hk2 he)
    have hneg : contIntegralMap δ ((k : ℝ) + 1) < 0 := by
      rw [hright]
      exact mul_neg_of_pos_of_neg hsqrt (partialSum_neg_of_odd he.add_one)
    exact intermediate_value_Ioo' hle hcont ⟨hneg, hpos⟩
  · have hneg : contIntegralMap δ (k : ℝ) < 0 := by
      rw [hleft]
      exact mul_neg_of_pos_of_neg hsqrt (partialSum_neg_of_odd ho)
    have hpos : 0 < contIntegralMap δ ((k : ℝ) + 1) := by
      rw [hright]
      exact mul_pos hsqrt (partialSum_pos_of_even (by omega) ho.add_one)
    exact intermediate_value_Ioo hle hcont ⟨hneg, hpos⟩

/-- Erratum 3 (Non-injectivity): for every `0 < δ`, `contIntegralMap δ` is NOT injective on
`[0, ∞)`. -/
theorem not_injectiveOn_contIntegralMap {δ : ℝ} (hδ : 0 < δ) :
    ¬ Set.InjOn (contIntegralMap δ) (Set.Ici (0 : ℝ)) := by
  intro hinj
  have hz := contIntegralMap_zeros_explicit hδ
  have hmem0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have hmem95 : (9 / 5 : ℝ) ∈ Set.Ici (0 : ℝ) := by norm_num
  have heq : (0 : ℝ) = 9 / 5 := hinj hmem0 hmem95 (hz.1.trans hz.2.1.symm)
  norm_num at heq

/-- Erratum 3 (No global single-valued inverse): for every `0 < δ`, no function `g : ℝ → ℝ` can
invert `contIntegralMap δ` globally on `[0, ∞)`. -/
theorem no_global_inverse_contIntegralMap {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ g : ℝ → ℝ, ∀ N : ℝ, 0 ≤ N → g (contIntegralMap δ N) = N := by
  rintro ⟨g, hg⟩
  have hz := contIntegralMap_zeros_explicit hδ
  have h0 : g (contIntegralMap δ 0) = 0 := hg 0 le_rfl
  rw [hz.1] at h0
  have h95 : g (contIntegralMap δ (9 / 5 : ℝ)) = 9 / 5 := hg (9 / 5 : ℝ) (by norm_num)
  rw [hz.2.1] at h95
  linarith

/-- Erratum 3 (Local inverses disagree on overlap): `0` lies in the image intervals of `[0, 1]`,
`[1, 2]`, and `[2, 3]`, yet the local affine inverses yield three distinct values `0`, `9 / 5`,
and `17 / 7`. -/
theorem localInverse_overlap_disagree {δ : ℝ} (hδ : 0 < δ) :
    (0 : ℝ) ∈ Set.Icc (min (integralMap δ 0) (integralMap δ 1))
        (max (integralMap δ 0) (integralMap δ 1)) ∧
      (0 : ℝ) ∈ Set.Icc (min (integralMap δ 1) (integralMap δ 2))
        (max (integralMap δ 1) (integralMap δ 2)) ∧
      (0 : ℝ) ∈ Set.Icc (min (integralMap δ 2) (integralMap δ 3))
        (max (integralMap δ 2) (integralMap δ 3)) ∧
      localInverse δ 0 0 = 0 ∧
      localInverse δ 1 0 = 9 / 5 ∧
      localInverse δ 2 0 = 17 / 7 := by
  have hsqrt : 0 < δ * √(2 * Real.pi) := by positivity
  have hI0 : integralMap δ 0 = 0 := integralMap_zero δ
  have hI1 : integralMap δ 1 < 0 := by
    rw [integralMap_eq_mul_partialSum hδ]
    exact mul_neg_of_pos_of_neg hsqrt (partialSum_neg_of_odd (by decide))
  have hI2 : 0 < integralMap δ 2 := by
    rw [integralMap_eq_mul_partialSum hδ]
    exact mul_pos hsqrt (partialSum_pos_of_even (by decide) (by decide))
  have hI3 : integralMap δ 3 < 0 := by
    rw [integralMap_eq_mul_partialSum hδ]
    exact mul_neg_of_pos_of_neg hsqrt (partialSum_neg_of_odd (by decide))
  have hz := contIntegralMap_zeros_explicit hδ
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hI0 ▸ min_le_left _ _
  · exact hI0 ▸ le_max_left _ _
  · exact min_le_of_left_le hI1.le
  · exact le_max_of_le_right hI2.le
  · exact min_le_of_right_le hI3.le
  · exact le_max_of_le_left hI2.le
  · rw [localInverse_apply, hI0]
    ring
  · rw [← hz.2.1]
    exact localInverse_left_inv hδ (by norm_num)
  · rw [← hz.2.2]
    exact localInverse_left_inv hδ (by norm_num)

end Papers.arxiv_2505_02259
