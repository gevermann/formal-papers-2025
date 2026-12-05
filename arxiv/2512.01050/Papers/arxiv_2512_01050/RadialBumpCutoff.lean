module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Smooth Radial Hermite Cutoff and Localized Nonlinear Remainders

This module formalizes the smooth radial cutoff construction from Section 2 of Shamanth Sreekanth,
*"Contraction Mapping: Case Studies"* (`arXiv:2512.01050v1`, lines 583–595), constructing a `C¹`
piecewise cubic Hermite transition function `radialBump01 : ℝ → ℝ` and the product-space cutoff
`euclidProdBump S₀` on `Es × Eu` that localizes a nonlinear remainder `r` to a small Euclidean ball
while preserving `C¹` smoothness and quantitative global Lipschitz/derivative bounds.

## Main declarations

* **One-dimensional cubic Hermite transition**:
  `radialBump01`, `radialBump01_def`, `radialBump01_of_le_quarter`, `radialBump01_of_one_le`,
  `radialBump01_nonneg`, `radialBump01_le_one`, `hasDerivAt_radialBump01`, `deriv_radialBump01`,
  `contDiff_radialBump01`, `abs_deriv_radialBump01_le`.
* **Product-space radial bump and localized remainder**:
  `euclidProdBump`, `euclidProdBump_def`, `cutoffSplitRemainder`, `cutoffSplitRemainder_def`,
  `euclidProdBump_nonneg`, `euclidProdBump_le_one`, `euclidProdBump_eq_one_of_sq_le`,
  `cutoffSplitRemainder_eq_of_sq_le`, `euclidProdBump_eq_zero_of_sq_ge`,
  `cutoffSplitRemainder_eq_zero_of_sq_ge`, `contDiff_euclidProdBump`,
  `norm_fderiv_euclidProdBump_le`, `contDiff_cutoffSplitRemainder`,
  `contDiff_cutoffSplitRemainder_of_contDiff`, `norm_fderiv_cutoffSplitRemainder_le`.

## Source correspondence

Corresponds to `arXiv:2512.01050v1`, Section 2 (`ContractionMapping-2.tex`, lines 583–595):
- Smooth cutoff equal to `1` on `‖y‖² + ‖z‖² ≤ (S₀/2)²` and vanishing for `‖y‖² + ‖z‖² ≥ S₀²`
  with global derivative bound `O(a)`: `radialBump01`, `contDiff_radialBump01`,
  `abs_deriv_radialBump01_le`, `euclidProdBump`, `cutoffSplitRemainder`,
  `euclidProdBump_eq_one_of_sq_le`, `cutoffSplitRemainder_eq_of_sq_le`,
  `euclidProdBump_eq_zero_of_sq_ge`, `cutoffSplitRemainder_eq_zero_of_sq_ge`,
  `contDiff_euclidProdBump`, `norm_fderiv_euclidProdBump_le`, `contDiff_cutoffSplitRemainder`,
  `norm_fderiv_cutoffSplitRemainder_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open Filter Set
open scoped InnerProductSpace Topology

/-! ### Section 1: One-dimensional `C¹` piecewise cubic Hermite transition -/

section OneDimBump

private noncomputable def hermitePoly (u : ℝ) : ℝ :=
  ((4 / 3 : ℝ) * (1 - u)) ^ 2 * (3 - 2 * ((4 / 3 : ℝ) * (1 - u)))

private noncomputable def hermitePolyDeriv (u : ℝ) : ℝ :=
  -8 * ((4 / 3 : ℝ) * (1 - u)) * (1 - (4 / 3 : ℝ) * (1 - u))

private noncomputable def radialBump01Deriv (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 0
  else if u ≤ 1 then hermitePolyDeriv u
  else 0

private lemma hermitePoly_quarter : hermitePoly (1 / 4) = 1 := by
  unfold hermitePoly
  norm_num

private lemma hermitePoly_one : hermitePoly 1 = 0 := by
  unfold hermitePoly
  norm_num

private lemma hermitePolyDeriv_quarter : hermitePolyDeriv (1 / 4) = 0 := by
  unfold hermitePolyDeriv
  norm_num

private lemma hermitePolyDeriv_one : hermitePolyDeriv 1 = 0 := by
  unfold hermitePolyDeriv
  norm_num

private lemma hasDerivAt_hermitePoly (u : ℝ) :
    HasDerivAt hermitePoly (hermitePolyDeriv u) u := by
  have hs : HasDerivAt (fun t : ℝ ↦ (4 / 3 : ℝ) * (1 - t)) (-(4 / 3 : ℝ)) u := by
    simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (4 / 3 : ℝ)
  have hsq : HasDerivAt (fun t : ℝ ↦ ((4 / 3 : ℝ) * (1 - t)) ^ 2)
      (2 * ((4 / 3 : ℝ) * (1 - u)) ^ (2 - 1) * (-(4 / 3 : ℝ))) u :=
    hs.pow 2
  have hlin : HasDerivAt (fun t : ℝ ↦ 3 - 2 * ((4 / 3 : ℝ) * (1 - t)))
      (0 - 2 * (-(4 / 3 : ℝ))) u :=
    (hasDerivAt_const u (3 : ℝ)).sub (hs.const_mul (2 : ℝ))
  refine (hsq.mul hlin).congr_deriv ?_
  unfold hermitePolyDeriv
  ring

private lemma continuous_radialBump01Deriv : Continuous radialBump01Deriv := by
  unfold radialBump01Deriv
  refine Continuous.if_le continuous_const
    (Continuous.if_le (by unfold hermitePolyDeriv; fun_prop) continuous_const
      continuous_id continuous_const (fun u hu ↦ by rw [hu, hermitePolyDeriv_one]))
    continuous_id continuous_const (fun u hu ↦ ?_)
  rw [hu]
  split_ifs
  · exact hermitePolyDeriv_quarter.symm
  · linarith

/-- `C¹` piecewise cubic Hermite transition on `ℝ` equal to `1` for `u ≤ 1 / 4`,
`((4 / 3) * (1 - u)) ^ 2 * (3 - 2 * ((4 / 3) * (1 - u)))` for `1 / 4 < u < 1`, and `0` for
`1 ≤ u`. -/
noncomputable def radialBump01 (u : ℝ) : ℝ :=
  if u ≤ 1 / 4 then 1
  else if u < 1 then ((4 / 3 : ℝ) * (1 - u)) ^ 2 * (3 - 2 * ((4 / 3 : ℝ) * (1 - u)))
  else 0

/-- Definitional unfolding of `radialBump01`. -/
lemma radialBump01_def (u : ℝ) :
    radialBump01 u =
      if u ≤ 1 / 4 then 1
      else if u < 1 then ((4 / 3 : ℝ) * (1 - u)) ^ 2 * (3 - 2 * ((4 / 3 : ℝ) * (1 - u)))
      else 0 := rfl

/-- `radialBump01` equals `1` on `(-∞, 1 / 4]`. -/
theorem radialBump01_of_le_quarter {u : ℝ} (hu : u ≤ 1 / 4) : radialBump01 u = 1 := by
  rw [radialBump01_def]
  split_ifs
  · rfl

/-- `radialBump01` equals `0` on `[1, ∞)`. -/
theorem radialBump01_of_one_le {u : ℝ} (hu : 1 ≤ u) : radialBump01 u = 0 := by
  rw [radialBump01_def]
  split_ifs <;> linarith

/-- `radialBump01` is everywhere nonnegative. -/
theorem radialBump01_nonneg (u : ℝ) : 0 ≤ radialBump01 u := by
  rw [radialBump01_def]
  split_ifs with h1 h2
  · exact zero_le_one
  · have hs : 0 ≤ (4 / 3 : ℝ) * (1 - u) := by linarith
    have hl : 0 ≤ 3 - 2 * ((4 / 3 : ℝ) * (1 - u)) := by linarith
    exact mul_nonneg (sq_nonneg _) hl
  · exact le_rfl

/-- `radialBump01` is everywhere bounded above by `1`. -/
theorem radialBump01_le_one (u : ℝ) : radialBump01 u ≤ 1 := by
  rw [radialBump01_def]
  split_ifs with h1 h2
  · exact le_rfl
  · set s : ℝ := (4 / 3 : ℝ) * (1 - u)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    nlinarith [sq_nonneg (s - 1), sq_nonneg s]
  · exact zero_le_one

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' x : ℝ}
    (h1 : HasDerivWithinAt f f' (Iic x) x) (h2 : HasDerivWithinAt f f' (Ici x) x) :
    HasDerivAt f f' x := by
  have hu := h1.union h2
  rw [Iic_union_Ici] at hu
  exact hasDerivWithinAt_univ.mp hu

private lemma hasDerivAt_radialBump01_aux (u : ℝ) :
    HasDerivAt radialBump01 (radialBump01Deriv u) u := by
  rcases lt_trichotomy u (1 / 4 : ℝ) with hlt | rfl | hgt
  · have hd : radialBump01Deriv u = 0 := by unfold radialBump01Deriv; split_ifs <;> linarith
    rw [hd]
    refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with t ht
    exact radialBump01_of_le_quarter (le_of_lt ht)
  · have hd : radialBump01Deriv (1 / 4) = 0 := by unfold radialBump01Deriv; split_ifs <;> linarith
    rw [hd]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · refine (hasDerivAt_const (1 / 4 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (radialBump01_of_le_quarter le_rfl)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact radialBump01_of_le_quarter ht
    · refine ((hasDerivAt_hermitePoly (1 / 4)).congr_deriv
        hermitePolyDeriv_quarter).hasDerivWithinAt.congr_of_eventuallyEq
        ?_ (by rw [radialBump01_of_le_quarter le_rfl, hermitePoly_quarter])
      have hnhds : Iio (1 : ℝ) ∈ 𝓝[Ici (1 / 4 : ℝ)] (1 / 4) :=
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, hnhds] with t ht1 ht2
      have ht2' : t < 1 := ht2
      rcases eq_or_lt_of_le ht1 with rfl | hlt'
      · rw [radialBump01_of_le_quarter le_rfl, hermitePoly_quarter]
      · rw [radialBump01_def]
        split_ifs
        · linarith
        · rfl
  · rcases lt_trichotomy u 1 with hlt1 | rfl | hgt1
    · have hd : radialBump01Deriv u = hermitePolyDeriv u := by
        unfold radialBump01Deriv
        split_ifs <;> linarith
      rw [hd]
      refine (hasDerivAt_hermitePoly u).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt hlt1] with t ht
      have ht1' : 1 / 4 < t := ht.1
      have ht2' : t < 1 := ht.2
      rw [radialBump01_def]
      split_ifs
      · linarith
      · rfl
    · have hd : radialBump01Deriv 1 = 0 := by
        unfold radialBump01Deriv
        split_ifs
        · linarith
        · exact hermitePolyDeriv_one
        · rfl
      rw [hd]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · refine ((hasDerivAt_hermitePoly 1).congr_deriv
          hermitePolyDeriv_one).hasDerivWithinAt.congr_of_eventuallyEq
          ?_ (by rw [radialBump01_of_one_le le_rfl, hermitePoly_one])
        have hnhds : Ioi (1 / 4 : ℝ) ∈ 𝓝[Iic (1 : ℝ)] 1 :=
          nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hnhds] with t ht1 ht2
        have ht2' : 1 / 4 < t := ht2
        rcases eq_or_lt_of_le ht1 with rfl | hlt'
        · rw [radialBump01_of_one_le le_rfl, hermitePoly_one]
        · rw [radialBump01_def]
          split_ifs
          · linarith
          · rfl
      · refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (radialBump01_of_one_le le_rfl)
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact radialBump01_of_one_le ht
    · have hd : radialBump01Deriv u = 0 := by unfold radialBump01Deriv; split_ifs <;> linarith
      rw [hd]
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt1] with t ht
      exact radialBump01_of_one_le (le_of_lt ht)

/-- Pointwise derivative characterization of `radialBump01`. -/
theorem hasDerivAt_radialBump01 (u : ℝ) :
    HasDerivAt radialBump01
      (if u ≤ 1 / 4 then 0
       else if u < 1 then -8 * ((4 / 3 : ℝ) * (1 - u)) * (1 - (4 / 3 : ℝ) * (1 - u))
       else 0) u := by
  refine (hasDerivAt_radialBump01_aux u).congr_deriv ?_
  unfold radialBump01Deriv hermitePolyDeriv
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · rw [le_antisymm h2 (not_lt.mp h3)]
    norm_num
  · linarith
  · rfl

/-- Explicit formula for `deriv radialBump01`. -/
theorem deriv_radialBump01 (u : ℝ) :
    deriv radialBump01 u =
      if u ≤ 1 / 4 then 0
      else if u < 1 then -8 * ((4 / 3 : ℝ) * (1 - u)) * (1 - (4 / 3 : ℝ) * (1 - u))
      else 0 :=
  (hasDerivAt_radialBump01 u).deriv

/-- `radialBump01` is continuously differentiable (`C¹`) on `ℝ`. -/
theorem contDiff_radialBump01 : ContDiff ℝ 1 radialBump01 := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_radialBump01 u).differentiableAt, ?_⟩
  have hderiv : deriv radialBump01 = radialBump01Deriv :=
    funext fun u ↦ (hasDerivAt_radialBump01_aux u).deriv
  rw [hderiv]
  exact continuous_radialBump01Deriv

/-- Global derivative bound `|deriv radialBump01 u| ≤ 2` for all `u : ℝ`. -/
theorem abs_deriv_radialBump01_le (u : ℝ) : |deriv radialBump01 u| ≤ 2 := by
  rw [deriv_radialBump01]
  split_ifs with h1 h2
  · norm_num
  · set s : ℝ := (4 / 3 : ℝ) * (1 - u)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith
    have hprod : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    have hmax : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    rw [abs_of_nonpos (by nlinarith)]
    linarith
  · norm_num

end OneDimBump

/-! ### Section 2: Product-space radial cutoff and localized nonlinear remainders -/

section ProductBumpBasic

variable {Es Eu F : Type*} [SeminormedAddCommGroup Es] [SeminormedAddCommGroup Eu]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth radial bump function `p ↦ radialBump01 ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / S₀ ^ 2)` on
`Es × Eu`. -/
noncomputable def euclidProdBump (S₀ : ℝ) (p : Es × Eu) : ℝ :=
  radialBump01 ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / S₀ ^ 2)

/-- Definitional unfolding of `euclidProdBump`. -/
lemma euclidProdBump_def (S₀ : ℝ) (p : Es × Eu) :
    euclidProdBump S₀ p = radialBump01 ((‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / S₀ ^ 2) := rfl

/-- Localized remainder `p ↦ euclidProdBump S₀ p • r p` supported in `{‖y‖² + ‖z‖² ≤ S₀²}`. -/
noncomputable def cutoffSplitRemainder (S₀ : ℝ) (r : Es × Eu → F) (p : Es × Eu) : F :=
  euclidProdBump S₀ p • r p

/-- Definitional unfolding of `cutoffSplitRemainder`. -/
lemma cutoffSplitRemainder_def (S₀ : ℝ) (r : Es × Eu → F) (p : Es × Eu) :
    cutoffSplitRemainder S₀ r p = euclidProdBump S₀ p • r p := rfl

/-- `euclidProdBump S₀ p` is nonnegative everywhere. -/
theorem euclidProdBump_nonneg (S₀ : ℝ) (p : Es × Eu) : 0 ≤ euclidProdBump S₀ p :=
  radialBump01_nonneg _

/-- `euclidProdBump S₀ p` is at most `1` everywhere. -/
theorem euclidProdBump_le_one (S₀ : ℝ) (p : Es × Eu) : euclidProdBump S₀ p ≤ 1 :=
  radialBump01_le_one _

/-- Inside the inner ball `‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (S₀ / 2) ^ 2` (`0 < S₀`),
`euclidProdBump S₀ p = 1`. -/
theorem euclidProdBump_eq_one_of_sq_le {S₀ : ℝ} (hS₀ : 0 < S₀) {p : Es × Eu}
    (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (S₀ / 2) ^ 2) : euclidProdBump S₀ p = 1 := by
  rw [euclidProdBump_def]
  refine radialBump01_of_le_quarter ?_
  rw [div_le_div_iff₀ (sq_pos_of_pos hS₀) (by norm_num)]
  linarith

/-- Inside the inner ball `‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (S₀ / 2) ^ 2` (`0 < S₀`),
`cutoffSplitRemainder S₀ r p = r p`. -/
theorem cutoffSplitRemainder_eq_of_sq_le {S₀ : ℝ} (hS₀ : 0 < S₀) (r : Es × Eu → F) {p : Es × Eu}
    (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ (S₀ / 2) ^ 2) : cutoffSplitRemainder S₀ r p = r p := by
  rw [cutoffSplitRemainder_def, euclidProdBump_eq_one_of_sq_le hS₀ hp, one_smul]

/-- Outside the outer ball `S₀ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2` (`0 < S₀`),
`euclidProdBump S₀ p = 0`. -/
theorem euclidProdBump_eq_zero_of_sq_ge {S₀ : ℝ} (hS₀ : 0 < S₀) {p : Es × Eu}
    (hp : S₀ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) : euclidProdBump S₀ p = 0 := by
  rw [euclidProdBump_def]
  refine radialBump01_of_one_le ?_
  rwa [one_le_div (sq_pos_of_pos hS₀)]

/-- Outside the outer ball `S₀ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2` (`0 < S₀`),
`cutoffSplitRemainder S₀ r p = 0`. -/
theorem cutoffSplitRemainder_eq_zero_of_sq_ge {S₀ : ℝ} (hS₀ : 0 < S₀) (r : Es × Eu → F)
    {p : Es × Eu} (hp : S₀ ^ 2 ≤ ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) :
    cutoffSplitRemainder S₀ r p = 0 := by
  rw [cutoffSplitRemainder_def, euclidProdBump_eq_zero_of_sq_ge hS₀ hp, zero_smul]

end ProductBumpBasic

section ProductBumpSmooth

variable {Es Eu F : Type*} [NormedAddCommGroup Es] [InnerProductSpace ℝ Es]
  [NormedAddCommGroup Eu] [InnerProductSpace ℝ Eu]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def scaledNormSq (S₀ : ℝ) (p : Es × Eu) : ℝ :=
  (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / S₀ ^ 2

private lemma contDiff_scaledNormSq (S₀ : ℝ) :
    ContDiff ℝ 1 (scaledNormSq (Es := Es) (Eu := Eu) S₀) :=
  (((contDiff_norm_sq ℝ).comp contDiff_fst).add
    ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const (S₀ ^ 2)

private lemma hasFDerivAt_scaledNormSq (S₀ : ℝ) (p : Es × Eu) :
    HasFDerivAt (scaledNormSq (Es := Es) (Eu := Eu) S₀)
      (((S₀ ^ 2)⁻¹) • ((2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ Es Eu)) +
        (2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ Es Eu)))) p := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).norm_sq
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).norm_sq
  refine ((h1.add h2).const_mul ((S₀ ^ 2)⁻¹)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)
  simp [scaledNormSq, div_eq_inv_mul]

private lemma norm_fderiv_scaledNormSq_le {S₀ : ℝ} (hS₀ : 0 < S₀) {p : Es × Eu}
    (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2) :
    ‖fderiv ℝ (scaledNormSq (Es := Es) (Eu := Eu) S₀) p‖ ≤ 4 / S₀ := by
  rw [(hasFDerivAt_scaledNormSq S₀ p).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  have hS0_sq : 0 < S₀ ^ 2 := sq_pos_of_pos hS₀
  have h1 : |⟪p.1, v.1⟫_ℝ| ≤ ‖p.1‖ * ‖v‖ :=
    (abs_real_inner_le_norm p.1 v.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left ‖v.1‖ ‖v.2‖) (norm_nonneg _))
  have h2 : |⟪p.2, v.2⟫_ℝ| ≤ ‖p.2‖ * ‖v‖ :=
    (abs_real_inner_le_norm p.2 v.2).trans
      (mul_le_mul_of_nonneg_left (le_max_right ‖v.1‖ ‖v.2‖) (norm_nonneg _))
  have hsum_norm : ‖p.1‖ + ‖p.2‖ ≤ 2 * S₀ := by
    nlinarith [norm_nonneg p.1, norm_nonneg p.2, sq_nonneg (‖p.1‖ - ‖p.2‖), sq_nonneg S₀]
  have habs : |(S₀ ^ 2)⁻¹ * (2 * ⟪p.1, v.1⟫_ℝ + 2 * ⟪p.2, v.2⟫_ℝ)| ≤
      (S₀ ^ 2)⁻¹ * (2 * (‖p.1‖ + ‖p.2‖) * ‖v‖) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hS0_sq)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS0_sq.le)
    calc
      |2 * ⟪p.1, v.1⟫_ℝ + 2 * ⟪p.2, v.2⟫_ℝ|
        ≤ |2 * ⟪p.1, v.1⟫_ℝ| + |2 * ⟪p.2, v.2⟫_ℝ| := abs_add_le _ _
      _ = 2 * |⟪p.1, v.1⟫_ℝ| + 2 * |⟪p.2, v.2⟫_ℝ| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (‖p.1‖ * ‖v‖) + 2 * (‖p.2‖ * ‖v‖) := by linarith
      _ = 2 * (‖p.1‖ + ‖p.2‖) * ‖v‖ := by ring
  rw [Real.norm_eq_abs]
  calc
    |(S₀ ^ 2)⁻¹ * (2 * ⟪p.1, v.1⟫_ℝ + 2 * ⟪p.2, v.2⟫_ℝ)|
      ≤ (S₀ ^ 2)⁻¹ * (2 * (‖p.1‖ + ‖p.2‖) * ‖v‖) := habs
    _ ≤ (S₀ ^ 2)⁻¹ * (2 * (2 * S₀) * ‖v‖) := by gcongr
    _ = (4 / S₀) * ‖v‖ := by field_simp; ring

/-- `euclidProdBump S₀` is `C¹` on `Es × Eu` for every `S₀ : ℝ`. -/
theorem contDiff_euclidProdBump (S₀ : ℝ) :
    ContDiff ℝ 1 (euclidProdBump (Es := Es) (Eu := Eu) S₀) :=
  contDiff_radialBump01.comp (contDiff_scaledNormSq S₀)

/-- On the outer ball `‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2` (`0 < S₀`),
`‖fderiv ℝ (euclidProdBump S₀) p‖ ≤ 8 / S₀`. -/
theorem norm_fderiv_euclidProdBump_le {S₀ : ℝ} (hS₀ : 0 < S₀) {p : Es × Eu}
    (hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2) :
    ‖fderiv ℝ (euclidProdBump S₀) p‖ ≤ 8 / S₀ := by
  have hd_eq : deriv radialBump01 (scaledNormSq S₀ p) = radialBump01Deriv (scaledNormSq S₀ p) :=
    (hasDerivAt_radialBump01_aux (scaledNormSq S₀ p)).deriv
  have hcomp : HasFDerivAt (euclidProdBump S₀)
      (deriv radialBump01 (scaledNormSq S₀ p) • fderiv ℝ (scaledNormSq S₀) p) p := by
    rw [hd_eq]
    exact (hasDerivAt_radialBump01_aux (scaledNormSq S₀ p)).comp_hasFDerivAt p
      ((contDiff_scaledNormSq S₀).differentiable one_ne_zero p).hasFDerivAt
  rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs]
  calc
    |deriv radialBump01 (scaledNormSq S₀ p)| * ‖fderiv ℝ (scaledNormSq S₀) p‖
      ≤ 2 * (4 / S₀) :=
        mul_le_mul (abs_deriv_radialBump01_le _) (norm_fderiv_scaledNormSq_le hS₀ hp)
          (norm_nonneg _) (by norm_num)
    _ = 8 / S₀ := by ring

private lemma convex_sqBall (S₀ : ℝ) :
    Convex ℝ {p : Es × Eu | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2} := by
  intro x hx y hy c d hc hd hcd
  change ‖(c • x + d • y).1‖ ^ 2 + ‖(c • x + d • y).2‖ ^ 2 ≤ S₀ ^ 2
  have h1 : ‖c • x.1 + d • y.1‖ ^ 2 ≤ c * ‖x.1‖ ^ 2 + d * ‖y.1‖ ^ 2 := by
    have htri : ‖c • x.1 + d • y.1‖ ≤ c * ‖x.1‖ + d * ‖y.1‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hc,
        Real.norm_of_nonneg hd])
    have hsq : ‖c • x.1 + d • y.1‖ ^ 2 ≤ (c * ‖x.1‖ + d * ‖y.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hconv : (c * ‖x.1‖ + d * ‖y.1‖) ^ 2 ≤ c * ‖x.1‖ ^ 2 + d * ‖y.1‖ ^ 2 := by
      have hid : c * ‖x.1‖ ^ 2 + d * ‖y.1‖ ^ 2 - (c * ‖x.1‖ + d * ‖y.1‖) ^ 2 =
          c * d * (‖x.1‖ - ‖y.1‖) ^ 2 := by
        calc
          c * ‖x.1‖ ^ 2 + d * ‖y.1‖ ^ 2 - (c * ‖x.1‖ + d * ‖y.1‖) ^ 2
            = (c + d) * (c * ‖x.1‖ ^ 2 + d * ‖y.1‖ ^ 2) - (c * ‖x.1‖ + d * ‖y.1‖) ^ 2 := by
              rw [hcd, one_mul]
          _ = c * d * (‖x.1‖ - ‖y.1‖) ^ 2 := by ring
      nlinarith [mul_nonneg hc hd, sq_nonneg (‖x.1‖ - ‖y.1‖)]
    linarith
  have h2 : ‖c • x.2 + d • y.2‖ ^ 2 ≤ c * ‖x.2‖ ^ 2 + d * ‖y.2‖ ^ 2 := by
    have htri : ‖c • x.2 + d • y.2‖ ≤ c * ‖x.2‖ + d * ‖y.2‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hc,
        Real.norm_of_nonneg hd])
    have hsq : ‖c • x.2 + d • y.2‖ ^ 2 ≤ (c * ‖x.2‖ + d * ‖y.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hconv : (c * ‖x.2‖ + d * ‖y.2‖) ^ 2 ≤ c * ‖x.2‖ ^ 2 + d * ‖y.2‖ ^ 2 := by
      have hid : c * ‖x.2‖ ^ 2 + d * ‖y.2‖ ^ 2 - (c * ‖x.2‖ + d * ‖y.2‖) ^ 2 =
          c * d * (‖x.2‖ - ‖y.2‖) ^ 2 := by
        calc
          c * ‖x.2‖ ^ 2 + d * ‖y.2‖ ^ 2 - (c * ‖x.2‖ + d * ‖y.2‖) ^ 2
            = (c + d) * (c * ‖x.2‖ ^ 2 + d * ‖y.2‖ ^ 2) - (c * ‖x.2‖ + d * ‖y.2‖) ^ 2 := by
              rw [hcd, one_mul]
          _ = c * d * (‖x.2‖ - ‖y.2‖) ^ 2 := by ring
      nlinarith [mul_nonneg hc hd, sq_nonneg (‖x.2‖ - ‖y.2‖)]
    linarith
  calc
    ‖(c • x + d • y).1‖ ^ 2 + ‖(c • x + d • y).2‖ ^ 2
      ≤ (c * ‖x.1‖ ^ 2 + d * ‖y.1‖ ^ 2) + (c * ‖x.2‖ ^ 2 + d * ‖y.2‖ ^ 2) := add_le_add h1 h2
    _ = c * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + d * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) := by ring
    _ ≤ c * S₀ ^ 2 + d * S₀ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hx hc) (mul_le_mul_of_nonneg_left hy hd)
    _ = S₀ ^ 2 := by linear_combination (S₀ ^ 2) * hcd

/-- If `r` is `C¹` on an open neighborhood `U` of `{p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2}` (`0 < S₀`),
then `cutoffSplitRemainder S₀ r` is globally `C¹` on `Es × Eu`. -/
theorem contDiff_cutoffSplitRemainder {S₀ : ℝ} (hS₀ : 0 < S₀) {U : Set (Es × Eu)} (hU : IsOpen U)
    (hsub : {p : Es × Eu | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2} ⊆ U) {r : Es × Eu → F}
    (hr : ContDiffOn ℝ 1 r U) : ContDiff ℝ 1 (cutoffSplitRemainder S₀ r) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2
  · exact (((contDiff_euclidProdBump S₀).contDiffOn.smul hr).contDiffAt (hU.mem_nhds (hsub hp)))
  · have hopen : IsOpen {q : Es × Eu | S₀ ^ 2 < ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2} :=
      isOpen_lt continuous_const
        ((continuous_norm.comp continuous_fst).pow 2 |>.add
          ((continuous_norm.comp continuous_snd).pow 2))
    have hconst : ContDiffOn ℝ 1 (cutoffSplitRemainder S₀ r)
        {q : Es × Eu | S₀ ^ 2 < ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2} :=
      contDiffOn_const (c := (0 : F)).congr fun q hq ↦
        cutoffSplitRemainder_eq_zero_of_sq_ge hS₀ r (le_of_lt hq)
    exact hconst.contDiffAt (hopen.mem_nhds (not_le.mp hp))

/-- Global `C¹` version of `contDiff_cutoffSplitRemainder` when `ContDiff ℝ 1 r`. -/
theorem contDiff_cutoffSplitRemainder_of_contDiff (S₀ : ℝ) {r : Es × Eu → F} (hr : ContDiff ℝ 1 r) :
    ContDiff ℝ 1 (cutoffSplitRemainder S₀ r) :=
  (contDiff_euclidProdBump S₀).smul hr

/-- Global Fréchet derivative bound `‖fderiv ℝ (cutoffSplitRemainder S₀ r) p‖ ≤ 9 * a` when
`r 0 = 0` and `‖fderiv ℝ r p‖ ≤ a` on `{p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2}` (`0 < S₀`). -/
theorem norm_fderiv_cutoffSplitRemainder_le {S₀ a : ℝ} (hS₀ : 0 < S₀) {U : Set (Es × Eu)}
    (hU : IsOpen U) (hsub : {p : Es × Eu | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2} ⊆ U)
    {r : Es × Eu → F} (hr : ContDiffOn ℝ 1 r U) (hr0 : r 0 = 0)
    (ha : ∀ p : Es × Eu, ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2 → ‖fderiv ℝ r p‖ ≤ a)
    (p : Es × Eu) : ‖fderiv ℝ (cutoffSplitRemainder S₀ r) p‖ ≤ 9 * a := by
  have ha0 : 0 ≤ a := (norm_nonneg (fderiv ℝ r 0)).trans (ha 0 (by simp [sq_nonneg S₀]))
  by_cases hp : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ S₀ ^ 2
  · have hdiff_b : HasFDerivAt (euclidProdBump S₀) (fderiv ℝ (euclidProdBump S₀) p) p :=
      ((contDiff_euclidProdBump S₀).differentiable one_ne_zero p).hasFDerivAt
    have hdiff_r : HasFDerivAt r (fderiv ℝ r p) p :=
      ((hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hp))).hasFDerivAt
    have hprod : HasFDerivAt (cutoffSplitRemainder S₀ r)
        (euclidProdBump S₀ p • fderiv ℝ r p +
          (fderiv ℝ (euclidProdBump S₀) p).smulRight (r p)) p :=
      hdiff_b.smul hdiff_r
    rw [hprod.fderiv]
    have hball : p ∈ {q : Es × Eu | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ S₀ ^ 2} := hp
    have h0_mem : (0 : Es × Eu) ∈ {q : Es × Eu | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ S₀ ^ 2} := by
      simp [sq_nonneg S₀]
    have hrp_le : ‖r p‖ ≤ a * ‖p‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
        (s := {q : Es × Eu | ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ S₀ ^ 2})
        (fun q hq ↦ (hr.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsub hq)))
        (fun q hq ↦ ha q hq) (convex_sqBall S₀) h0_mem hball
      simpa only [hr0, sub_zero] using hmvt
    have hp_le_S0 : ‖p‖ ≤ S₀ := by
      rw [Prod.norm_def]
      exact max_le
        (by nlinarith [norm_nonneg p.1, sq_nonneg ‖p.2‖])
        (by nlinarith [norm_nonneg p.2, sq_nonneg ‖p.1‖])
    have hrp_S0 : ‖r p‖ ≤ a * S₀ :=
      hrp_le.trans (mul_le_mul_of_nonneg_left hp_le_S0 ha0)
    have hterm1 : ‖(fderiv ℝ (euclidProdBump S₀) p).smulRight (r p)‖ ≤ 8 * a := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      calc
        |fderiv ℝ (euclidProdBump S₀) p v| * ‖r p‖
          ≤ (‖fderiv ℝ (euclidProdBump S₀) p‖ * ‖v‖) * (a * S₀) :=
            mul_le_mul ((fderiv ℝ (euclidProdBump S₀) p).le_opNorm v) hrp_S0 (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ ((8 / S₀) * ‖v‖) * (a * S₀) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (norm_fderiv_euclidProdBump_le hS₀ hp) (norm_nonneg _))
              (mul_nonneg ha0 hS₀.le)
        _ = (8 * a) * ‖v‖ := by field_simp
    have hterm2 : ‖euclidProdBump S₀ p • fderiv ℝ r p‖ ≤ a := by
      rw [norm_smul, Real.norm_of_nonneg (euclidProdBump_nonneg S₀ p)]
      calc
        euclidProdBump S₀ p * ‖fderiv ℝ r p‖
          ≤ 1 * a := mul_le_mul (euclidProdBump_le_one S₀ p) (ha p hp) (norm_nonneg _) zero_le_one
        _ = a := one_mul a
    calc
      ‖euclidProdBump S₀ p • fderiv ℝ r p + (fderiv ℝ (euclidProdBump S₀) p).smulRight (r p)‖
        ≤ ‖euclidProdBump S₀ p • fderiv ℝ r p‖ +
            ‖(fderiv ℝ (euclidProdBump S₀) p).smulRight (r p)‖ := norm_add_le _ _
      _ ≤ a + 8 * a := add_le_add hterm2 hterm1
      _ = 9 * a := by ring
  · have hopen : IsOpen {q : Es × Eu | S₀ ^ 2 < ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2} :=
      isOpen_lt continuous_const
        ((continuous_norm.comp continuous_fst).pow 2 |>.add
          ((continuous_norm.comp continuous_snd).pow 2))
    have hev : cutoffSplitRemainder S₀ r =ᶠ[𝓝 p] 0 := by
      filter_upwards [hopen.mem_nhds (not_le.mp hp)] with q hq
      exact cutoffSplitRemainder_eq_zero_of_sq_ge hS₀ r (le_of_lt hq)
    rw [hev.fderiv_eq, fderiv_zero, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by norm_num) ha0

end ProductBumpSmooth

end Papers.arxiv_2512_01050
