module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Lotidis, Panayotis Mertikopoulos,
   Nicholas Bambos, Jose Blanchet, "Robust equilibria in continuous games: From strategic to
   dynamic robustness", arXiv:2512.08138 (v1), https://arxiv.org/abs/2512.08138. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.LyapunovLocalization
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2512_08138.Impossibility

import PaperLib.Probability.MarkovChain.LampertiDrift
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Boundary Non-Robust Equilibrium Converse Dichotomy (`arXiv:2512.08138v1`)

Formalization under standard Lean axioms of the 1-player boundary non-robust equilibrium example
and Proposition `prop:lim-boundary` (together with Claims `cl:dom-1` and `cl:dom-2`) from
Section 4.2 (`Body/Dynamic.tex:183-212`) and Appendix C.2 (`Appendix/App-Dynamic.tex:650-868`) of
Kyriakos Lotidis, Panayotis Mertikopoulos, Nicholas Bambos, and Jose Blanchet, *Robust equilibria
in continuous games: From strategic to dynamic robustness* (`arXiv:2512.08138v1`).

## Main declarations

- **1-player boundary non-robust game**: `boundaryCubicPayoff`, `boundaryConverseGame`,
  `liftRegularizer1D`, `isNashEquilibrium_iff_eq_zero_boundaryConverseGame`,
  `zero_notMem_intrinsicInterior_boundaryConverseGame`,
  `not_isStrategicallyRobust_zero_boundaryConverseGame`.
- **Entropic non-convergence (`prop:lim-boundary` (i) & `cl:dom-1`)**: `entropicBoundaryDrift`,
  `strictMono_id_add_entropicBoundaryDrift`, `neg_ftrlDualSFO_entropic_succ`,
  `entropicBoundaryDom_ge`, `measureReal_tendsto_ftrlPrimalSFO_entropic_eq_zero`,
  `measure_tendsto_ftrlPrimalSFO_entropic_eq_zero`.
- **Square-root convergence (`prop:lim-boundary` (ii) & `cl:dom-2`)**: `sqrtBoundaryDrift`,
  `strictMono_id_add_sqrtBoundaryDrift`, `neg_ftrlDualSFO_sqrt_succ`, `sqrtBoundaryDom_ge`,
  `ae_tendsto_ftrlPrimalSFO_sqrt_zero`, `measure_tendsto_ftrlPrimalSFO_sqrt_eq_one`,
  `measureReal_tendsto_ftrlPrimalSFO_sqrt_eq_one`.
- **Combined dichotomy & Gaussian witness**: `prop_lim_boundary_dichotomy`,
  `exists_boundaryConverse_gaussian_witness`.

## Source correspondence

- `Body/Dynamic.tex:196-203` (`prop:lim-boundary`): `boundaryCubicPayoff`, `boundaryConverseGame`,
  `prop_lim_boundary_dichotomy`.
- `Appendix/App-Dynamic.tex:656-751` (`cl:dom-1` and part (i)): `entropicBoundaryDrift`,
  `strictMono_id_add_entropicBoundaryDrift`, `neg_ftrlDualSFO_entropic_succ`,
  `entropicBoundaryDom_ge`, `measure_tendsto_ftrlPrimalSFO_entropic_eq_zero`.
- `Appendix/App-Dynamic.tex:753-868` (`cl:dom-2` and part (ii)): `sqrtBoundaryDrift`,
  `strictMono_id_add_sqrtBoundaryDrift`, `neg_ftrlDualSFO_sqrt_succ`, `sqrtBoundaryDom_ge`,
  `measure_tendsto_ftrlPrimalSFO_sqrt_eq_one`.
-/

public section

namespace Papers.arxiv_2512_08138

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

/-! ### Section 1: The 1-Player Boundary Non-Robust Game -/

section BoundaryConverseGame

/-- Smooth (`C^1`) payoff extension `u(x) = -(3 / 4) * (max x 0) ^ (4 / 3)` on `ℝ`, agreeing
identically with `-(3 / 4) * x ^ (4 / 3)` on `[0, 1]`. -/
noncomputable def boundaryCubicPayoff (x : ℝ) : ℝ :=
  -(3 / 4 : ℝ) * (max x 0) ^ ((4 : ℝ) / 3)

/-- Definitional unfolding of `boundaryCubicPayoff`. -/
theorem boundaryCubicPayoff_def :
    boundaryCubicPayoff = fun x : ℝ ↦ -(3 / 4 : ℝ) * (max x 0) ^ ((4 : ℝ) / 3) := by
  rfl

/-- Evaluation of `boundaryCubicPayoff`. -/
@[simp]
theorem boundaryCubicPayoff_apply (x : ℝ) :
    boundaryCubicPayoff x = -(3 / 4 : ℝ) * (max x 0) ^ ((4 : ℝ) / 3) := by
  rfl

/-- On `[0, ∞)`, `boundaryCubicPayoff x` simplifies to `-(3 / 4) * x ^ (4 / 3)`. -/
theorem boundaryCubicPayoff_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    boundaryCubicPayoff x = -(3 / 4 : ℝ) * x ^ ((4 : ℝ) / 3) := by
  rw [boundaryCubicPayoff_apply, max_eq_left hx]

/-- On `(-∞, 0]`, `boundaryCubicPayoff x = 0`. -/
theorem boundaryCubicPayoff_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    boundaryCubicPayoff x = 0 := by
  rw [boundaryCubicPayoff_apply, max_eq_right hx, Real.zero_rpow (by norm_num), mul_zero]

private lemma hasDerivAt_max_rpow_four_thirds (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ ((4 : ℝ) / 3))
      ((4 / 3 : ℝ) * (max x 0) ^ ((1 : ℝ) / 3)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hmax : max x 0 = 0 := max_eq_right hx.le
    rw [hmax, Real.zero_rpow (by norm_num), mul_zero]
    have hev : (fun t : ℝ ↦ (max t 0) ^ ((4 : ℝ) / 3)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [gt_mem_nhds hx] with t ht
      rw [max_eq_right ht.le, Real.zero_rpow (by norm_num)]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, Real.zero_rpow (by norm_num), mul_zero, hasDerivAt_iff_tendsto]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ : ℝ ↦ (0 : ℝ))
      (h := fun t : ℝ ↦ |t| ^ ((1 : ℝ) / 3)) tendsto_const_nhds ?_
      (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    · have hcont : Continuous (fun t : ℝ ↦ |t| ^ ((1 : ℝ) / 3)) :=
        (Real.continuous_rpow_const (by norm_num)).comp continuous_abs
      simpa [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] using hcont.tendsto 0
    · simp only [max_self, Real.zero_rpow (by norm_num : ((4 : ℝ) / 3) ≠ 0), sub_zero, smul_zero,
        norm_norm, norm_mul, norm_inv]
      by_cases ht : 0 < t
      · have hpow : t ^ ((4 : ℝ) / 3) = t * t ^ ((1 : ℝ) / 3) := by
          rw [show (4 : ℝ) / 3 = 1 + (1 : ℝ) / 3 by ring, Real.rpow_add ht, Real.rpow_one]
        rw [max_eq_left ht.le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _),
          Real.norm_eq_abs, abs_of_pos ht, hpow, inv_mul_cancel_left₀ ht.ne']
      · rw [max_eq_right (not_lt.mp ht), Real.zero_rpow (by norm_num), norm_zero, mul_zero]
        exact Real.rpow_nonneg (abs_nonneg t) _
  · have hmax : max x 0 = x := max_eq_left hx.le
    rw [hmax]
    have hev : (fun t : ℝ ↦ (max t 0) ^ ((4 : ℝ) / 3)) =ᶠ[𝓝 x] fun t ↦ t ^ ((4 : ℝ) / 3) := by
      filter_upwards [lt_mem_nhds hx] with t ht
      rw [max_eq_left ht.le]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ ((4 : ℝ) / 3))
        ((4 / 3 : ℝ) * x ^ ((1 : ℝ) / 3)) x := by
      convert Real.hasDerivAt_rpow_const (Or.inl hx.ne') using 2
      norm_num
    exact hd.congr_of_eventuallyEq hev

/-- Exact derivative `-(max x 0) ^ (1 / 3)` of `boundaryCubicPayoff` everywhere on `ℝ`. -/
theorem hasDerivAt_boundaryCubicPayoff (x : ℝ) :
    HasDerivAt boundaryCubicPayoff (-(max x 0) ^ ((1 : ℝ) / 3)) x := by
  exact ((hasDerivAt_max_rpow_four_thirds x).const_mul (-(3 / 4 : ℝ))).congr_deriv (by ring)

/-- Global continuous differentiability (`C^1`) of `boundaryCubicPayoff` on `ℝ`. -/
theorem contDiff_boundaryCubicPayoff : ContDiff ℝ 1 boundaryCubicPayoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_boundaryCubicPayoff x).differentiableAt, ?_⟩
  have hderiv : deriv boundaryCubicPayoff = fun x : ℝ ↦ -(max x 0) ^ ((1 : ℝ) / 3) :=
    funext fun x ↦ (hasDerivAt_boundaryCubicPayoff x).deriv
  rw [hderiv]
  exact ((Real.continuous_rpow_const (by norm_num)).comp
    (continuous_id.max continuous_const)).neg

/-- The 1-player boundary non-robust continuous game (`Body/Dynamic.tex:197-198`):
`X = [0, 1]` and `u(x) = -(3 / 4) * x ^ (4 / 3)` (extended globally as `boundaryCubicPayoff`). -/
noncomputable def boundaryConverseGame : ContinuousGame 1 (fun _ ↦ ℝ) where
  X _ := Set.Icc (0 : ℝ) 1
  nonempty_X _ := ⟨0, by norm_num⟩
  isCompact_X _ := isCompact_Icc
  convex_X _ := convex_Icc 0 1
  u _ x := boundaryCubicPayoff (x 0)
  contDiff_u _ := contDiff_boundaryCubicPayoff.comp (contDiff_coord_proj (0 : Fin 1))

/-- Feasibility characterization for `boundaryConverseGame`. -/
theorem mem_feasibleSet_boundaryConverseGame_iff {x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)} :
    x ∈ boundaryConverseGame.feasibleSet ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ContinuousGame.mem_feasibleSet_iff, Fin.forall_fin_one]
  rfl

/-- Exact payoff gradient coordinate `-(max (x 0) 0) ^ (1 / 3)` for `boundaryConverseGame`. -/
@[simp]
theorem payFieldCoord_boundaryConverseGame (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) :
    boundaryConverseGame.payFieldCoord 0 x = -(max (x 0) 0) ^ ((1 : ℝ) / 3) := by
  rw [ContinuousGame.payFieldCoord_def]
  have hfun : (fun z : ℝ ↦ boundaryConverseGame.u 0 (updateProfile x 0 z)) =
      boundaryCubicPayoff := by
    ext z
    simp [boundaryConverseGame]
  rw [hfun]
  have hgrad : HasGradientAt boundaryCubicPayoff (-(max (x 0) 0) ^ ((1 : ℝ) / 3)) (x 0) := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (hasDerivAt_boundaryCubicPayoff (x 0)).hasFDerivAt using 1
    exact ContinuousLinearMap.ext fun _ ↦ by simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

/-- Evaluation of `boundaryConverseGame.payField` on coordinate `0`. -/
theorem payField_boundaryConverseGame_apply (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) :
    boundaryConverseGame.payField x 0 = -(max (x 0) 0) ^ ((1 : ℝ) / 3) := by
  rw [ContinuousGame.payField_apply, payFieldCoord_boundaryConverseGame]

/-- For `0 ≤ x 0`, `boundaryConverseGame.payField x 0 = -(x 0) ^ (1 / 3)`. -/
theorem payField_boundaryConverseGame_apply_of_nonneg {x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)}
    (hx : 0 ≤ x 0) : boundaryConverseGame.payField x 0 = -(x 0) ^ ((1 : ℝ) / 3) := by
  rw [payField_boundaryConverseGame_apply, max_eq_left hx]

/-- `0` is a global Nash equilibrium of `boundaryConverseGame`. -/
theorem isNashEquilibrium_zero_boundaryConverseGame :
    boundaryConverseGame.IsNashEquilibrium 0 := by
  rw [ContinuousGame.isNashEquilibrium_iff]
  refine ⟨mem_feasibleSet_boundaryConverseGame_iff.mpr ⟨le_rfl, zero_le_one⟩, fun i z hz ↦ ?_⟩
  rw [Fin.eq_zero i]
  have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := hz
  change boundaryCubicPayoff (updateProfile (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) 0 z 0) ≤
    boundaryCubicPayoff ((0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) 0)
  rw [updateProfile_apply_self, PiLp.zero_apply, boundaryCubicPayoff_eq_of_nonneg hz_mem.1,
    boundaryCubicPayoff_eq_zero_of_nonpos le_rfl]
  have hpow : 0 ≤ z ^ ((4 : ℝ) / 3) := Real.rpow_nonneg hz_mem.1 _
  nlinarith

/-- `0` is the unique Stampacchia variational inequality solution of `boundaryConverseGame`. -/
theorem isStampacchiaVI_iff_eq_zero_boundaryConverseGame {x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)} :
    boundaryConverseGame.IsStampacchiaVI x ↔ x = 0 := by
  refine ⟨fun hvi ↦ ?_, fun h0 ↦ ?_⟩
  · have hx_feas := mem_feasibleSet_boundaryConverseGame_iff.mp hvi.mem_feasibleSet
    have hle := (boundaryConverseGame.isStampacchiaVI_iff x |>.mp hvi).2 0
      (mem_feasibleSet_boundaryConverseGame_iff.mpr ⟨le_rfl, zero_le_one⟩)
    rw [PiLp.inner_apply, Fin.sum_univ_one] at hle
    simp only [RCLike.inner_apply, conj_trivial, zero_sub, PiLp.neg_apply] at hle
    rw [payField_boundaryConverseGame_apply_of_nonneg hx_feas.1] at hle
    have hprod : x 0 * (x 0) ^ ((1 : ℝ) / 3) ≤ 0 := by linarith
    have hx0 : x 0 = 0 := by
      rcases eq_or_lt_of_le hx_feas.1 with h0 | hpos
      · exact h0.symm
      · exfalso
        have hpos_mul : 0 < x 0 * (x 0) ^ ((1 : ℝ) / 3) :=
          mul_pos hpos (Real.rpow_pos_of_pos hpos _)
        linarith
    exact PiLp.ext fun i ↦ by fin_cases i; exact hx0
  · subst h0
    exact isNashEquilibrium_zero_boundaryConverseGame.isLocalNashEquilibrium.isStampacchiaVI

/-- `0` is the unique global Nash equilibrium of `boundaryConverseGame`. -/
theorem isNashEquilibrium_iff_eq_zero_boundaryConverseGame {x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)} :
    boundaryConverseGame.IsNashEquilibrium x ↔ x = 0 :=
  ⟨fun hne ↦ isStampacchiaVI_iff_eq_zero_boundaryConverseGame.mp
    hne.isLocalNashEquilibrium.isStampacchiaVI,
   fun h0 ↦ h0 ▸ isNashEquilibrium_zero_boundaryConverseGame⟩

/-- The equilibrium `0` lies on the boundary of `boundaryConverseGame.feasibleSet`. -/
theorem zero_notMem_intrinsicInterior_boundaryConverseGame :
    (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∉ intrinsicInterior ℝ boundaryConverseGame.feasibleSet := by
  intro hx_int
  let p : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
  have hp : p ∈ boundaryConverseGame.feasibleSet :=
    mem_feasibleSet_boundaryConverseGame_iff.mpr ⟨zero_le_one, le_rfl⟩
  have hdir : p - 0 ∈ (affineSpan ℝ boundaryConverseGame.feasibleSet).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ hp (intrinsicInterior_subset hx_int)
  obtain ⟨t, ht_mem, ht_neg⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int hdir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have ht_ge := (mem_feasibleSet_boundaryConverseGame_iff.mp ht_mem).1
  simp only [zero_add, sub_zero, PiLp.smul_apply, smul_eq_mul, p, mul_one] at ht_ge
  exact not_lt_of_ge ht_ge ht_neg

/-- The equilibrium `0` of `boundaryConverseGame` is not strategically robust. -/
theorem not_isStrategicallyRobust_zero_boundaryConverseGame :
    ¬ boundaryConverseGame.IsStrategicallyRobust 0 := by
  intro hrob
  let d : PiLp 2 (fun _ : Fin 1 ↦ ℝ) := WithLp.toLp 2 (fun _ ↦ 1)
  have hd_mem : d ∈ tangentCone boundaryConverseGame.feasibleSet 0 := by
    simpa using sub_mem_tangentCone (x := (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)))
      (mem_feasibleSet_boundaryConverseGame_iff.mpr ⟨zero_le_one, le_rfl⟩)
  have hd0 : d ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun x : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ x 0) h
    simp [d] at h0
  have hneg := boundaryConverseGame.inner_neg_of_isStrategicallyRobust hrob hd_mem hd0
  have hpf0 : boundaryConverseGame.payField 0 = 0 := PiLp.ext fun i ↦ by
    rw [Fin.eq_zero i, payField_boundaryConverseGame_apply, PiLp.zero_apply, max_self,
      Real.zero_rpow (by norm_num), neg_zero]
  rw [hpf0, inner_zero_left] at hneg
  exact lt_irrefl 0 hneg

/-- Lift of a 1D regularizer on `[0, 1]` to `Regularizer (PiLp 2 (fun _ : Fin 1 ↦ ℝ))` over
`boundaryConverseGame.feasibleSet`. -/
noncomputable def liftRegularizer1D (R : Regularizer ℝ (Set.Icc (0 : ℝ) 1)) :
    Regularizer (PiLp 2 (fun _ : Fin 1 ↦ ℝ)) boundaryConverseGame.feasibleSet where
  toFun x := R (x 0)
  modulus := R.modulus
  modulus_pos := R.modulus_pos
  nonempty := boundaryConverseGame.nonempty_feasibleSet
  isCompact := boundaryConverseGame.isCompact_feasibleSet
  continuousOn := R.continuousOn.comp (PiLp.continuous_apply 2 _ 0).continuousOn
    fun _ hx ↦ mem_feasibleSet_boundaryConverseGame_iff.mp hx
  strongConvexOn := by
    refine ⟨boundaryConverseGame.convex_feasibleSet, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hnorm : ‖x - y‖ ^ 2 = ‖x 0 - y 0‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply]
    have hsc := R.strongConvexOn.2 (mem_feasibleSet_boundaryConverseGame_iff.mp hx)
      (mem_feasibleSet_boundaryConverseGame_iff.mp hy) ha hb hab
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnorm] using hsc

/-- Evaluation of `liftRegularizer1D`. -/
@[simp]
theorem liftRegularizer1D_apply (R : Regularizer ℝ (Set.Icc (0 : ℝ) 1))
    (x : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) : liftRegularizer1D R x = R (x 0) := by
  rfl

/-- Coordinate `0` of `(liftRegularizer1D R).mirrorMap y` equals `R.mirrorMap (y 0)`. -/
@[simp]
theorem mirrorMap_liftRegularizer1D_apply (R : Regularizer ℝ (Set.Icc (0 : ℝ) 1))
    (y : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) : (liftRegularizer1D R).mirrorMap y 0 = R.mirrorMap (y 0) := by
  have h : WithLp.toLp 2 (fun _ : Fin 1 ↦ R.mirrorMap (y 0)) =
      (liftRegularizer1D R).mirrorMap y := by
    rw [Regularizer.mirrorMap_eq_iff_mem_regSubdiff, mem_regSubdiff_iff]
    refine ⟨mem_feasibleSet_boundaryConverseGame_iff.mpr (R.mirrorMap_mem (y 0)), fun x' hx' ↦ ?_⟩
    have hsub := (mem_regSubdiff_iff.mp (R.mirrorMap_mem_regSubdiff (y 0))).2 (x' 0)
      (mem_feasibleSet_boundaryConverseGame_iff.mp hx')
    simpa [PiLp.inner_apply, Fin.sum_univ_one] using hsub
  exact congrArg (fun z : PiLp 2 (fun _ : Fin 1 ↦ ℝ) ↦ z 0) h.symm

/-- Full vector formula for `(liftRegularizer1D R).mirrorMap`. -/
theorem mirrorMap_liftRegularizer1D (R : Regularizer ℝ (Set.Icc (0 : ℝ) 1))
    (y : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) :
    (liftRegularizer1D R).mirrorMap y = WithLp.toLp 2 (fun _ ↦ R.mirrorMap (y 0)) := by
  ext i
  fin_cases i
  exact mirrorMap_liftRegularizer1D_apply R y

end BoundaryConverseGame

/-! ### Section 2: Shared Coordinate Convergence and Gaussian Innovation Helpers -/

section Helpers

private lemma tendsto_piLp_fin_one_zero_iff (x : ℕ → PiLp 2 (fun _ : Fin 1 ↦ ℝ)) :
    Tendsto x atTop (𝓝 0) ↔ Tendsto (fun n ↦ x n 0) atTop (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Function.comp_def] using
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto 0).comp h
  · let e : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
    have he_cont : Continuous e :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun _ ↦ continuous_id)
    have he0 : e 0 = 0 := PiLp.ext fun i ↦ by fin_cases i; rfl
    have heq : x = fun n ↦ e (x n 0) := funext fun n ↦ PiLp.ext fun i ↦ by fin_cases i; rfl
    rw [heq, ← he0]
    exact (he_cont.tendsto 0).comp h

private lemma gaussian_scaled_noise_properties {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (γ : ℝ) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    let U' : ℕ → Ω → ℝ := fun n ↦ (hU_law n).aemeasurable.mk (U n)
    let ξ : ℕ → Ω → ℝ := fun n ω ↦ -γ * U' n ω
    (∀ᵐ ω ∂μ, ∀ n, U n ω = U' n ω) ∧
      (∀ n, Measurable (ξ n)) ∧
      iIndepFun ξ μ ∧
      (∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) ∧
      (∫ ω, ξ 0 ω ∂μ = 0) ∧
      (∫ ω, ξ 0 ω ^ 2 ∂μ = γ ^ 2) ∧
      Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (2 : ℝ))) μ := by
  intro U' ξ
  have hU'_meas : ∀ n, Measurable (U' n) := fun n ↦ (hU_law n).aemeasurable.measurable_mk
  have hU'_ae : ∀ n, U n =ᵐ[μ] U' n := fun n ↦ (hU_law n).aemeasurable.ae_eq_mk
  have hall_eq : ∀ᵐ ω ∂μ, ∀ n, U n ω = U' n ω := ae_all_iff.mpr hU'_ae
  have hU'_indep : iIndepFun U' μ := (iIndepFun_congr hU'_ae).mp hU_indep
  have hU'_law : ∀ n, HasLaw (U' n) (gaussianReal 0 1) μ := fun n ↦
    (hU_law n).congr (hU'_ae n).symm
  have hξ_meas : ∀ n, Measurable (ξ n) := fun n ↦ measurable_const.mul (hU'_meas n)
  have hξ_indep : iIndepFun ξ μ :=
    hU'_indep.comp (fun _ x ↦ -γ * x) fun _ ↦ measurable_const.mul measurable_id
  have hξ_law : ∀ n, HasLaw (ξ n) ((gaussianReal 0 1).map fun x : ℝ ↦ -γ * x) μ := fun n ↦
    ⟨(hξ_meas n).aemeasurable, by
      change μ.map ((fun x : ℝ ↦ -γ * x) ∘ U' n) = _
      rw [← Measure.map_map (measurable_const_mul (-γ)) (hU'_meas n), (hU'_law n).map_eq]⟩
  have hξ_id : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ := fun n ↦
    (hξ_law n).identDistrib (hξ_law 0)
  have hmean : ∫ ω, ξ 0 ω ∂μ = 0 := by
    have h0 : ∫ ω, U' 0 ω ∂μ = 0 := by
      rw [(hU'_law 0).integral_eq, ProbabilityTheory.integral_id_gaussianReal]
    change ∫ ω, -γ * U' 0 ω ∂μ = 0
    rw [integral_const_mul, h0, mul_zero]
  have hvar : ∫ ω, ξ 0 ω ^ 2 ∂μ = γ ^ 2 := by
    have hsq : (fun ω ↦ ξ 0 ω ^ 2) = fun ω ↦ γ ^ 2 * U' 0 ω ^ 2 := by
      ext ω
      dsimp only [ξ]
      ring
    have h2 : ∫ ω, U' 0 ω ^ 2 ∂μ = 1 := by
      change ∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ U' 0) ω ∂μ = 1
      rw [(hU'_law 0).integral_comp (continuous_pow 2).measurable.aestronglyMeasurable,
        TauCeti.Probability.integral_sq_gaussianReal]
      norm_num
    rw [hsq, integral_const_mul, h2, mul_one]
  have hmom : Integrable (fun ω ↦ |ξ 0 ω| ^ (2 + (2 : ℝ))) μ := by
    have heq : (fun ω ↦ |ξ 0 ω| ^ (2 + (2 : ℝ))) = fun ω ↦ γ ^ 4 * U' 0 ω ^ 4 := by
      ext ω
      rw [show (2 : ℝ) + (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show |ξ 0 ω| ^ 4 = (ξ 0 ω) ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]]
      dsimp only [ξ]
      ring
    rw [heq]
    have hint4 : Integrable (fun ω ↦ (fun x : ℝ ↦ x ^ 4) (U' 0 ω)) μ :=
      (hU'_law 0).integrable_comp (TauCeti.integrable_pow_gaussianReal 0 1 4)
    exact hint4.const_mul (γ ^ 4)
  exact ⟨hall_eq, hξ_meas, hξ_indep, hξ_id, hmean, hvar, hmom⟩

private lemma measure_eq_zero_of_ae_congr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S S' : Set Ω} (hN : ∀ᵐ ω ∂μ, ω ∈ S → ω ∈ S') (hS' : μ S' = 0) : μ S = 0 := by
  have hsub : S ⊆ S' ∪ {ω | ¬ (ω ∈ S → ω ∈ S')} := fun ω hω ↦ by
    by_cases h : ω ∈ S'
    · exact Or.inl h
    · exact Or.inr fun himp ↦ h (himp hω)
  have hnull : μ {ω | ¬ (ω ∈ S → ω ∈ S')} = 0 := ae_iff.mp hN
  rw [← nonpos_iff_eq_zero]
  calc μ S ≤ μ (S' ∪ {ω | ¬ (ω ∈ S → ω ∈ S')}) := measure_mono hsub
    _ ≤ μ S' + μ {ω | ¬ (ω ∈ S → ω ∈ S')} := measure_union_le _ _
    _ = 0 := by rw [hS', hnull, add_zero]

private lemma measure_eq_one_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hae : ∀ᵐ ω ∂μ, ω ∈ S) : μ S = 1 := by
  have hcompl : μ Sᶜ = 0 := ae_iff.mp hae
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ (S ∪ Sᶜ) := by rw [Set.union_compl_self, measure_univ]
    _ ≤ μ S + μ Sᶜ := measure_union_le S Sᶜ
    _ = μ S := by rw [hcompl, add_zero]

end Helpers

/-! ### Section 3: Part (i) — Entropic Regularizer Non-Convergence (`prop:lim-boundary` (i)) -/

section EntropicNonConvergence

/-- Effective drift function of the negated dual process `z_n = -y_n` under the entropic
regularizer `h(x) = x * log x` (`Appendix/App-Dynamic.tex:702`). -/
noncomputable def entropicBoundaryDrift (γ z : ℝ) : ℝ :=
  if z < -1 then γ else γ * Real.exp ((-z - 1) / 3)

/-- Definitional unfolding of `entropicBoundaryDrift`. -/
theorem entropicBoundaryDrift_def (γ : ℝ) :
    entropicBoundaryDrift γ = fun z : ℝ ↦ if z < -1 then γ else γ * Real.exp ((-z - 1) / 3) := by
  rfl

/-- Evaluation of `entropicBoundaryDrift`. -/
@[simp]
theorem entropicBoundaryDrift_apply (γ z : ℝ) :
    entropicBoundaryDrift γ z = if z < -1 then γ else γ * Real.exp ((-z - 1) / 3) := by
  rfl

/-- Nonnegativity of `entropicBoundaryDrift γ z` when `0 ≤ γ`. -/
theorem entropicBoundaryDrift_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    0 ≤ entropicBoundaryDrift γ z := by
  rw [entropicBoundaryDrift_apply]
  split_ifs
  · exact hγ
  · exact mul_nonneg hγ (Real.exp_pos _).le

/-- Uniform upper bound `entropicBoundaryDrift γ z ≤ γ` when `0 ≤ γ`. -/
theorem entropicBoundaryDrift_le {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    entropicBoundaryDrift γ z ≤ γ := by
  rw [entropicBoundaryDrift_apply]
  split_ifs with hz
  · exact le_rfl
  · push Not at hz
    have hexp : Real.exp ((-z - 1) / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith

/-- Uniform absolute bound `|entropicBoundaryDrift γ z| ≤ γ` when `0 ≤ γ`. -/
theorem abs_entropicBoundaryDrift_le {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    |entropicBoundaryDrift γ z| ≤ γ :=
  abs_le.mpr ⟨by linarith [entropicBoundaryDrift_nonneg hγ z], entropicBoundaryDrift_le hγ z⟩

/-- Measurability of `entropicBoundaryDrift γ`. -/
theorem measurable_entropicBoundaryDrift (γ : ℝ) : Measurable (entropicBoundaryDrift γ) := by
  rw [entropicBoundaryDrift_def]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact measurable_const.mul (Real.measurable_exp.comp
    (((measurable_id.neg).sub measurable_const).div_const 3))

/-- Strict monotonicity of `z ↦ z + entropicBoundaryDrift γ z` on `ℝ` for `0 ≤ γ < 3`
(`Appendix/App-Dynamic.tex:723-732`). -/
theorem strictMono_id_add_entropicBoundaryDrift {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ3 : γ < 3) :
    StrictMono (fun z : ℝ ↦ z + entropicBoundaryDrift γ z) := by
  set g : ℝ → ℝ := fun z ↦ z + entropicBoundaryDrift γ z
  set gR : ℝ → ℝ := fun z ↦ z + γ * Real.exp ((-z - 1) / 3)
  have hg_left : ∀ z ≤ (-1 : ℝ), g z = z + γ := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp [g]
    · simp [g, hlt]
  have hg_right : ∀ z ≥ (-1 : ℝ), g z = gR z := fun z hz ↦ by
    have hnot : ¬ z < -1 := not_lt.mpr hz
    simp [g, gR, hnot]
  have hgR_deriv : ∀ z : ℝ, HasDerivAt gR (1 - (γ / 3) * Real.exp ((-z - 1) / 3)) z := fun z ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-s - 1) / 3) (-(1 / 3 : ℝ)) z :=
      (((hasDerivAt_id z).neg.sub_const 1).div_const 3).congr_deriv (by ring)
    have hexp := ((Real.hasDerivAt_exp _).comp z hlin).const_mul γ
    exact ((hasDerivAt_id z).add hexp).congr_deriv (by ring)
  have hgR_mono : StrictMonoOn gR (Set.Ici (-1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (-1)) ?_ fun z hz ↦ ?_
    · exact (continuous_id.add (continuous_const.mul
        (Real.continuous_exp.comp
          ((continuous_id.neg.sub continuous_const).div_const 3)))).continuousOn
    · rw [(hgR_deriv z).deriv]
      rw [interior_Ici, Set.mem_Ioi] at hz
      have hexp : Real.exp ((-z - 1) / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hexp_pos : 0 < Real.exp ((-z - 1) / 3) := Real.exp_pos _
      nlinarith
  intro a b hab
  rcases le_or_gt b (-1 : ℝ) with hb | hb
  · rw [hg_left a (hab.le.trans hb), hg_left b hb]
    linarith
  · rcases le_or_gt (-1 : ℝ) a with ha | ha
    · rw [hg_right a ha, hg_right b hb.le]
      exact hgR_mono ha hb.le hab
    · have h1 : g a < g (-1) := by
        rw [hg_left a ha.le, hg_left (-1) le_rfl]
        linarith
      have h2 : g (-1) < g b := by
        rw [hg_right (-1) le_rfl, hg_right b hb.le]
        exact hgR_mono le_rfl hb.le hb
      exact h1.trans h2

/-- Closed-loop SFO recursion for the negated dual coordinate `z_n = -y_n` under the entropic
regularizer `unitIntervalEntropicRegularizer` (`Appendix/App-Dynamic.tex:676-683`). -/
theorem neg_ftrlDualSFO_entropic_succ (γ : ℝ) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (u : ℕ → ℝ)
    (n : ℕ) :
    -(boundaryConverseGame.ftrlDualSFO (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) (n + 1) 0) =
      -(boundaryConverseGame.ftrlDualSFO (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n 0) +
        entropicBoundaryDrift γ (-(boundaryConverseGame.ftrlDualSFO
          (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
          (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n 0)) - γ * u n := by
  set R := liftRegularizer1D unitIntervalEntropicRegularizer
  set y := boundaryConverseGame.ftrlDualSFO R γ y₀ (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k))
  have hy_succ : y (n + 1) 0 =
      y n 0 + γ * (boundaryConverseGame.payField (R.mirrorMap (y n)) 0 + u n) := by
    simp [y, mul_add]
  have hx_eq : R.mirrorMap (y n) 0 = if y n 0 ≤ 1 then Real.exp (y n 0 - 1) else 1 := by
    rw [show R = liftRegularizer1D unitIntervalEntropicRegularizer from rfl,
      mirrorMap_liftRegularizer1D_apply, mirrorMap_unitIntervalEntropicRegularizer]
  have hx_nn : 0 ≤ R.mirrorMap (y n) 0 :=
    (mem_feasibleSet_boundaryConverseGame_iff.mp (R.mirrorMap_mem (y n))).1
  change -(y (n + 1) 0) = -(y n 0) + entropicBoundaryDrift γ (-(y n 0)) - γ * u n
  rw [hy_succ, payField_boundaryConverseGame_apply_of_nonneg hx_nn, hx_eq]
  by_cases hlt : -(y n 0) < -1
  · have hnot : ¬ y n 0 ≤ 1 := by linarith
    simp only [hnot, ↓reduceIte, Real.one_rpow, entropicBoundaryDrift_apply, hlt]
    ring
  · have hle : y n 0 ≤ 1 := by linarith
    have hexp_rpow :
        (Real.exp (y n 0 - 1)) ^ ((1 : ℝ) / 3) = Real.exp ((-(-(y n 0)) - 1) / 3) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
      congr 1
      ring
    simp only [hle, ↓reduceIte, entropicBoundaryDrift_apply, hlt]
    rw [hexp_rpow]
    ring

/-- **Claim `cl:dom-1`** (`Appendix/App-Dynamic.tex:695-698`): for `0 ≤ γ < 3`, the reflected
Lamperti process `z'_n = lampertiDriftProcess (entropicBoundaryDrift γ) (-y₀ 0) (-γ * U)`
dominates `z_n = -(ftrlDualSFO ... n 0)` pointwise at every step `n : ℕ`. -/
theorem entropicBoundaryDom_ge {Ω : Type*} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ3 : γ < 3)
    (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (U : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    -(boundaryConverseGame.ftrlDualSFO (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n 0) ≤
      lampertiDriftProcess (entropicBoundaryDrift γ) (fun _ ↦ -y₀ 0) (fun k ω' ↦ -γ * U k ω')
        n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [neg_ftrlDualSFO_entropic_succ, lampertiDriftProcess_succ, lampertiStep_apply]
    have hmono := (strictMono_id_add_entropicBoundaryDrift hγ0 hγ3).monotone ih
    linarith [le_max_left
      (lampertiDriftProcess (entropicBoundaryDrift γ) (fun _ ↦ -y₀ 0) (fun k ω' ↦ -γ * U k ω') n ω
        + entropicBoundaryDrift γ (lampertiDriftProcess (entropicBoundaryDrift γ) (fun _ ↦ -y₀ 0)
            (fun k ω' ↦ -γ * U k ω') n ω) + -γ * U n ω) 0]

/-- Asymptotic Lamperti recurrence drift bound `entropicBoundaryDrift γ z ≤ γ ^ 2 / (2 * z)` for
`z ≥ max 1 (36 / γ)` (`Appendix/App-Dynamic.tex:704-705`). -/
theorem entropicBoundaryDrift_le_div_two_mul {γ : ℝ} (hγ : 0 < γ) {z : ℝ}
    (hz : max 1 (36 / γ) ≤ z) : entropicBoundaryDrift γ z ≤ γ ^ 2 / (2 * z) := by
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz_pos : 0 < z := by linarith
  have hz_div : 36 / γ ≤ z := (le_max_right _ _).trans hz
  have hnot : ¬ z < -1 := by linarith
  rw [entropicBoundaryDrift_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  set t : ℝ := (z + 1) / 3
  have ht_pos : 0 ≤ t := by positivity
  have hexp_ge : t ^ 2 / 2 ≤ Real.exp t := by
    have hsum := Real.sum_le_exp_of_nonneg ht_pos 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hγz : 36 ≤ γ * z := (div_le_iff₀' hγ).mp hz_div
  have hz_sq : z ^ 2 ≤ (z + 1) ^ 2 := by nlinarith
  have hlin : 2 * z ≤ γ * Real.exp t := by
    calc 2 * z = (36 / 18) * z := by ring
      _ ≤ (γ * z / 18) * z := by nlinarith
      _ = γ * (z ^ 2 / 18) := by ring
      _ ≤ γ * ((z + 1) ^ 2 / 18) := by gcongr
      _ = γ * (t ^ 2 / 2) := by dsimp only [t]; ring
      _ ≤ γ * Real.exp t := by gcongr
  have hexp_eq : Real.exp ((-z - 1) / 3) = (Real.exp t)⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    dsimp only [t]
    ring
  rw [hexp_eq, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos t) (by positivity)]
  nlinarith

/-- Equivalence between `x_n → 0` and `z_n = -y_n → +∞` under the entropic regularizer
(`Appendix/App-Dynamic.tex:678`). -/
theorem tendsto_ftrlPrimalSFO_entropic_zero_iff_tendsto_atTop
    (γ : ℝ) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (u : ℕ → ℝ) :
    Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
        (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ -(boundaryConverseGame.ftrlDualSFO
        (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n 0)) atTop atTop := by
  let R := liftRegularizer1D unitIntervalEntropicRegularizer
  let y := boundaryConverseGame.ftrlDualSFO R γ y₀ (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k))
  let x := boundaryConverseGame.ftrlPrimalSFO R γ y₀ (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k))
  have hx_eq : ∀ n, x n 0 = if y n 0 ≤ 1 then Real.exp (y n 0 - 1) else 1 := fun n ↦ by
    dsimp only [x]
    rw [ContinuousGame.ftrlPrimalSFO_apply,
      show R = liftRegularizer1D unitIntervalEntropicRegularizer from rfl,
      mirrorMap_liftRegularizer1D_apply, mirrorMap_unitIntervalEntropicRegularizer]
  rw [tendsto_piLp_fin_one_zero_iff]
  refine ⟨fun ht ↦ tendsto_atTop.mpr fun M ↦ ?_, fun ht ↦ ?_⟩
  · set ε : ℝ := min (1 / 2 : ℝ) (Real.exp (-M - 1))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hev : ∀ᶠ n in atTop, x n 0 < ε := (tendsto_order.mp ht).2 ε hε_pos
    filter_upwards [hev] with n hn
    have hlt1 : x n 0 < 1 := hn.trans_le ((min_le_left _ _).trans (by norm_num))
    have hy1 : y n 0 ≤ 1 := by
      by_contra hnot
      rw [hx_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hlt1
      exact lt_irrefl 1 hlt1
    rw [hx_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h] at hn
    have hexp_lt : Real.exp (y n 0 - 1) < Real.exp (-M - 1) := hn.trans_le (min_le_right _ _)
    linarith [Real.exp_lt_exp.mp hexp_lt]
  · have hev : ∀ᶠ n in atTop, 0 ≤ -(y n 0) := (tendsto_atTop.mp ht 0).mono fun _ h ↦ h
    have hexp_tend : Tendsto (fun n ↦ Real.exp (-(-(y n 0)) - 1)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_atBot_add_const_right _ (-1) (tendsto_neg_atTop_atBot.comp ht))
    refine hexp_tend.congr' ?_
    filter_upwards [hev] with n hn
    have hy1 : y n 0 ≤ 1 := by linarith
    rw [hx_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h, neg_neg]

/-- **Proposition `prop:lim-boundary` (i)** (real-valued probability): under the entropic
regularizer `h(x) = x log x`, for every `0 < γ < 1`, every initial dual vector `y₀`, and i.i.d.
standard normal noise `U`, `μ.real {ω | Tendsto x_n(ω) atTop (𝓝 0)} = 0`. -/
theorem measureReal_tendsto_ftrlPrimalSFO_entropic_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    μ.real {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
      (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
      (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 0 := by
  let U' : ℕ → Ω → ℝ := fun n ↦ (hU_law n).aemeasurable.mk (U n)
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ -γ * U' n ω
  obtain ⟨hall_eq, hξ_meas, hξ_indep, hξ_id, hmean, hvar_eq, hmom⟩ :=
    gaussian_scaled_noise_properties γ hU_indep hU_law
  have hvar_pos : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ := by rw [hvar_eq]; positivity
  have hf_meas : Measurable (entropicBoundaryDrift γ) := measurable_entropicBoundaryDrift γ
  have hf_bdd : ∃ B ≥ 0, ∀ z, |entropicBoundaryDrift γ z| ≤ B :=
    ⟨γ, hγ0.le, abs_entropicBoundaryDrift_le hγ0.le⟩
  have hxmax : (0 : ℝ) < max 1 (36 / γ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf_upper : ∀ z ≥ max 1 (36 / γ),
      entropicBoundaryDrift γ z ≤ (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * z) := fun z hz ↦ by
    rw [hvar_eq]
    exact entropicBoundaryDrift_le_div_two_mul hγ0 hz
  have hlam_real :
      μ.real {ω | Tendsto (fun n ↦ lampertiDriftProcess (entropicBoundaryDrift γ) (fun _ ↦ -y₀ 0)
        ξ n ω) atTop atTop} = 0 :=
    measureReal_tendsto_lampertiDriftProcess_atTop_eq_zero hf_meas hf_bdd measurable_const
      hξ_meas (indepFun_const_left (-y₀ 0) (fun ω n ↦ ξ n ω)) hξ_indep hξ_id hmean hvar_pos
      (by norm_num : (0 : ℝ) < 2) hmom hxmax hf_upper
  have hlam_zero :
      μ {ω | Tendsto (fun n ↦ lampertiDriftProcess (entropicBoundaryDrift γ) (fun _ ↦ -y₀ 0)
        ξ n ω) atTop atTop} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hlam_real
  have hmeas_zero :
      μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
        (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 0 := by
    refine measure_eq_zero_of_ae_congr ?_ hlam_zero
    filter_upwards [hall_eq] with ω hω ht
    have hU_eq : (fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ U k ω)) =
        fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ U' k ω) := by
      ext k i
      exact hω k
    rw [hU_eq, tendsto_ftrlPrimalSFO_entropic_zero_iff_tendsto_atTop] at ht
    exact tendsto_atTop_mono (entropicBoundaryDom_ge hγ0.le (by linarith) y₀ U' ω) ht
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hmeas_zero

/-- **Proposition `prop:lim-boundary` (i)**: `μ {ω | Tendsto x_n(ω) atTop (𝓝 0)} = 0`. -/
theorem measure_tendsto_ftrlPrimalSFO_entropic_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
      (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
      (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    (measureReal_tendsto_ftrlPrimalSFO_entropic_eq_zero hγ0 hγ1 y₀ hU_indep hU_law)

end EntropicNonConvergence

/-! ### Section 4: Part (ii) — Square-Root Regularizer Convergence (`prop:lim-boundary` (ii)) -/

section SqrtConvergence

/-- Effective drift function of the negated dual process `z_n = -y_n` under the square-root
regularizer `h(x) = -2 * √x` (`Appendix/App-Dynamic.tex:796`). -/
noncomputable def sqrtBoundaryDrift (γ z : ℝ) : ℝ :=
  if z < 1 then γ else γ * z ^ (-(2 : ℝ) / 3)

/-- Definitional unfolding of `sqrtBoundaryDrift`. -/
theorem sqrtBoundaryDrift_def (γ : ℝ) :
    sqrtBoundaryDrift γ = fun z : ℝ ↦ if z < 1 then γ else γ * z ^ (-(2 : ℝ) / 3) := by
  rfl

/-- Evaluation of `sqrtBoundaryDrift`. -/
@[simp]
theorem sqrtBoundaryDrift_apply (γ z : ℝ) :
    sqrtBoundaryDrift γ z = if z < 1 then γ else γ * z ^ (-(2 : ℝ) / 3) := by
  rfl

/-- Nonnegativity of `sqrtBoundaryDrift γ z` when `0 ≤ γ`. -/
theorem sqrtBoundaryDrift_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    0 ≤ sqrtBoundaryDrift γ z := by
  rw [sqrtBoundaryDrift_apply]
  split_ifs with hz
  · exact hγ
  · push Not at hz
    exact mul_nonneg hγ (Real.rpow_nonneg (by linarith) _)

/-- Uniform upper bound `sqrtBoundaryDrift γ z ≤ γ` when `0 ≤ γ`. -/
theorem sqrtBoundaryDrift_le {γ : ℝ} (hγ : 0 ≤ γ) (z : ℝ) :
    sqrtBoundaryDrift γ z ≤ γ := by
  rw [sqrtBoundaryDrift_apply]
  split_ifs with hz
  · exact le_rfl
  · push Not at hz
    have hrpow : z ^ (-(2 : ℝ) / 3) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz (by norm_num : -(2 : ℝ) / 3 ≤ 0)
    nlinarith

/-- Antitonicity of `sqrtBoundaryDrift γ` on `ℝ` when `0 ≤ γ`. -/
theorem antitone_sqrtBoundaryDrift {γ : ℝ} (hγ : 0 ≤ γ) : Antitone (sqrtBoundaryDrift γ) := by
  intro a b hab
  simp only [sqrtBoundaryDrift_apply]
  split_ifs with hb ha ha
  · exact le_rfl
  · exfalso
    linarith
  · have hrpow : b ^ (-(2 : ℝ) / 3) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (not_lt.mp hb)
        (by norm_num : -(2 : ℝ) / 3 ≤ 0)
    nlinarith
  · have hrpow : b ^ (-(2 : ℝ) / 3) ≤ a ^ (-(2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [not_lt.mp ha]) hab (by norm_num)
    exact mul_le_mul_of_nonneg_left hrpow hγ

/-- Measurability of `sqrtBoundaryDrift γ`. -/
theorem measurable_sqrtBoundaryDrift (γ : ℝ) : Measurable (sqrtBoundaryDrift γ) := by
  rw [sqrtBoundaryDrift_def]
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact measurable_const.mul (measurable_id.pow_const (-(2 : ℝ) / 3))

/-- Strict monotonicity of `z ↦ z + sqrtBoundaryDrift γ z` on `ℝ` for `0 ≤ γ < 3 / 2`
(`Appendix/App-Dynamic.tex:837-848`). -/
theorem strictMono_id_add_sqrtBoundaryDrift {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ32 : γ < 3 / 2) :
    StrictMono (fun z : ℝ ↦ z + sqrtBoundaryDrift γ z) := by
  set g : ℝ → ℝ := fun z ↦ z + sqrtBoundaryDrift γ z
  set gR : ℝ → ℝ := fun z ↦ z + γ * z ^ (-(2 : ℝ) / 3)
  have hg_left : ∀ z ≤ (1 : ℝ), g z = z + γ := fun z hz ↦ by
    rcases eq_or_lt_of_le hz with rfl | hlt
    · simp [g]
    · simp [g, hlt]
  have hg_right : ∀ z ≥ (1 : ℝ), g z = gR z := fun z hz ↦ by
    have hnot : ¬ z < 1 := not_lt.mpr hz
    simp [g, gR, hnot]
  have hgR_cont : ContinuousOn gR (Set.Ici (1 : ℝ)) := by
    refine continuousOn_id.add (continuousOn_const.mul ?_)
    intro z hz
    have hz_pos : (z : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ z := hz
      linarith
    exact (Real.continuousAt_rpow_const z (-(2 : ℝ) / 3) (Or.inl hz_pos)).continuousWithinAt
  have hgR_deriv : ∀ z ∈ Set.Ioi (1 : ℝ),
      HasDerivAt gR (1 - (2 * γ / 3) * z ^ (-(5 : ℝ) / 3)) z := fun z hz ↦ by
    have hz_ne : z ≠ 0 := by
      have : 1 < z := hz
      linarith
    have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (-(2 : ℝ) / 3))
        ((-(2 : ℝ) / 3) * z ^ (-(5 : ℝ) / 3)) z :=
      (Real.hasDerivAt_rpow_const (Or.inl hz_ne)).congr_deriv (by
        rw [show -(2 : ℝ) / 3 - 1 = -(5 : ℝ) / 3 by norm_num])
    exact ((hasDerivAt_id z).add (hrpow.const_mul γ)).congr_deriv (by ring)
  have hgR_mono : StrictMonoOn gR (Set.Ici (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1) hgR_cont fun z hz ↦ ?_
    rw [interior_Ici] at hz
    rw [(hgR_deriv z hz).deriv]
    have hz1 : (1 : ℝ) ≤ z := hz.le
    have hrpow_le : z ^ (-(5 : ℝ) / 3) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hz1 (by norm_num : -(5 : ℝ) / 3 ≤ 0)
    have hrpow_nn : 0 ≤ z ^ (-(5 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
    nlinarith
  intro a b hab
  rcases le_or_gt b (1 : ℝ) with hb | hb
  · rw [hg_left a (hab.le.trans hb), hg_left b hb]
    linarith
  · rcases le_or_gt (1 : ℝ) a with ha | ha
    · rw [hg_right a ha, hg_right b hb.le]
      exact hgR_mono ha hb.le hab
    · have h1 : g a < g 1 := by
        rw [hg_left a ha.le, hg_left 1 le_rfl]
        linarith
      have h2 : g 1 < g b := by
        rw [hg_right 1 le_rfl, hg_right b hb.le]
        exact hgR_mono le_rfl hb.le hb
      exact h1.trans h2

/-- Closed-loop SFO recursion for the negated dual coordinate `z_n = -y_n` under the square-root
regularizer `unitIntervalSqrtRegularizer` (`Appendix/App-Dynamic.tex:771-778`). -/
theorem neg_ftrlDualSFO_sqrt_succ (γ : ℝ) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (u : ℕ → ℝ) (n : ℕ) :
    -(boundaryConverseGame.ftrlDualSFO (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) (n + 1) 0) =
      -(boundaryConverseGame.ftrlDualSFO (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n 0) +
        sqrtBoundaryDrift γ (-(boundaryConverseGame.ftrlDualSFO
          (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
          (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n 0)) - γ * u n := by
  set R := liftRegularizer1D unitIntervalSqrtRegularizer
  set y := boundaryConverseGame.ftrlDualSFO R γ y₀ (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k))
  have hy_succ : y (n + 1) 0 =
      y n 0 + γ * (boundaryConverseGame.payField (R.mirrorMap (y n)) 0 + u n) := by
    simp [y, mul_add]
  have hx_eq : R.mirrorMap (y n) 0 = if y n 0 ≤ -1 then (-(y n 0))⁻¹ ^ 2 else 1 := by
    rw [show R = liftRegularizer1D unitIntervalSqrtRegularizer from rfl,
      mirrorMap_liftRegularizer1D_apply, mirrorMap_unitIntervalSqrtRegularizer]
  have hx_nn : 0 ≤ R.mirrorMap (y n) 0 :=
    (mem_feasibleSet_boundaryConverseGame_iff.mp (R.mirrorMap_mem (y n))).1
  change -(y (n + 1) 0) = -(y n 0) + sqrtBoundaryDrift γ (-(y n 0)) - γ * u n
  rw [hy_succ, payField_boundaryConverseGame_apply_of_nonneg hx_nn, hx_eq]
  by_cases hlt : -(y n 0) < 1
  · have hnot : ¬ y n 0 ≤ -1 := by linarith
    simp only [hnot, ↓reduceIte, Real.one_rpow, sqrtBoundaryDrift_apply, hlt]
    ring
  · have hle : y n 0 ≤ -1 := by linarith
    have hz_ge : 1 ≤ -(y n 0) := by linarith
    have hz_nn : 0 ≤ -(y n 0) := by linarith
    have hrpow : ((-(y n 0))⁻¹ ^ 2) ^ ((1 : ℝ) / 3) = (-(y n 0)) ^ (-(2 : ℝ) / 3) := by
      rw [inv_pow, ← Real.rpow_natCast (-(y n 0)) 2, ← Real.rpow_neg hz_nn,
        ← Real.rpow_mul hz_nn]
      congr 1
      norm_num
    simp only [hle, ↓reduceIte, sqrtBoundaryDrift_apply, hlt]
    rw [hrpow]
    ring

/-- **Claim `cl:dom-2`** (`Appendix/App-Dynamic.tex:788-791`): for `0 ≤ γ < 3 / 2`, the reflected
Lamperti process `z'_n = lampertiDriftProcess (sqrtBoundaryDrift γ) (-y₀ 0) (-γ * U)` dominates
`z_n = -(ftrlDualSFO ... n 0)` pointwise at every step `n : ℕ`. -/
theorem sqrtBoundaryDom_ge {Ω : Type*} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ32 : γ < 3 / 2)
    (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (U : ℕ → Ω → ℝ) (ω : Ω) (n : ℕ) :
    -(boundaryConverseGame.ftrlDualSFO (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n 0) ≤
      lampertiDriftProcess (sqrtBoundaryDrift γ) (fun _ ↦ -y₀ 0) (fun k ω' ↦ -γ * U k ω')
        n ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [neg_ftrlDualSFO_sqrt_succ, lampertiDriftProcess_succ, lampertiStep_apply]
    have hmono := (strictMono_id_add_sqrtBoundaryDrift hγ0 hγ32).monotone ih
    linarith [le_max_left
      (lampertiDriftProcess (sqrtBoundaryDrift γ) (fun _ ↦ -y₀ 0) (fun k ω' ↦ -γ * U k ω') n ω +
        sqrtBoundaryDrift γ (lampertiDriftProcess (sqrtBoundaryDrift γ) (fun _ ↦ -y₀ 0)
          (fun k ω' ↦ -γ * U k ω') n ω) + -γ * U n ω) 0]

/-- Asymptotic Lamperti transience drift bound `2 * γ ^ 2 / (2 * z) ≤ sqrtBoundaryDrift γ z`
(`θ = 2 > 1`) for `z ≥ max 1 (γ ^ 3)` (`Appendix/App-Dynamic.tex:798-800`). -/
theorem two_mul_sq_div_le_sqrtBoundaryDrift {γ : ℝ} (hγ : 0 < γ) {z : ℝ}
    (hz : max 1 (γ ^ 3) ≤ z) : 2 * γ ^ 2 / (2 * z) ≤ sqrtBoundaryDrift γ z := by
  have hz1 : 1 ≤ z := (le_max_left _ _).trans hz
  have hz_pos : 0 < z := by linarith
  have hz_pow : γ ^ 3 ≤ z := (le_max_right _ _).trans hz
  have hnot : ¬ z < 1 := not_lt.mpr hz1
  rw [sqrtBoundaryDrift_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  have hγ_le_rpow : γ ≤ z ^ ((1 : ℝ) / 3) := by
    have hpow := Real.rpow_le_rpow (by positivity) hz_pow (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hcancel : (γ ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = γ := by
      rw [← Real.rpow_natCast γ 3, ← Real.rpow_mul hγ.le]
      norm_num
    rwa [hcancel] at hpow
  have hmul : γ * z⁻¹ ≤ z ^ ((1 : ℝ) / 3) * z⁻¹ :=
    mul_le_mul_of_nonneg_right hγ_le_rpow (inv_nonneg.mpr hz_pos.le)
  have hrpow_mul : z ^ ((1 : ℝ) / 3) * z⁻¹ = z ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_neg_one z, ← Real.rpow_add hz_pos]
    congr 1
    norm_num
  rw [hrpow_mul] at hmul
  calc 2 * γ ^ 2 / (2 * z) = γ * (γ * z⁻¹) := by field_simp
    _ ≤ γ * z ^ (-(2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hmul hγ.le

/-- Equivalence between `x_n → 0` and `z_n = -y_n → +∞` under the square-root regularizer
(`Appendix/App-Dynamic.tex:782`). -/
theorem tendsto_ftrlPrimalSFO_sqrt_zero_iff_tendsto_atTop
    (γ : ℝ) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) (u : ℕ → ℝ) :
    Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
        (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ -(boundaryConverseGame.ftrlDualSFO
        (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k)) n 0)) atTop atTop := by
  let R := liftRegularizer1D unitIntervalSqrtRegularizer
  let y := boundaryConverseGame.ftrlDualSFO R γ y₀ (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k))
  let x := boundaryConverseGame.ftrlPrimalSFO R γ y₀ (fun k ↦ WithLp.toLp 2 (fun _ ↦ u k))
  have hx_eq : ∀ n, x n 0 = if y n 0 ≤ -1 then (-(y n 0))⁻¹ ^ 2 else 1 := fun n ↦ by
    dsimp only [x]
    rw [ContinuousGame.ftrlPrimalSFO_apply,
      show R = liftRegularizer1D unitIntervalSqrtRegularizer from rfl,
      mirrorMap_liftRegularizer1D_apply, mirrorMap_unitIntervalSqrtRegularizer]
  rw [tendsto_piLp_fin_one_zero_iff]
  refine ⟨fun ht ↦ tendsto_atTop.mpr fun M ↦ ?_, fun ht ↦ ?_⟩
  · set K : ℝ := max 1 M
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    set ε : ℝ := min (1 / 2 : ℝ) (K⁻¹ ^ 2)
    have hε_pos : 0 < ε := lt_min (by norm_num) (pow_pos (inv_pos.mpr hK_pos) 2)
    have hev : ∀ᶠ n in atTop, x n 0 < ε := (tendsto_order.mp ht).2 ε hε_pos
    filter_upwards [hev] with n hn
    have hlt1 : x n 0 < 1 := hn.trans_le ((min_le_left _ _).trans (by norm_num))
    have hy1 : y n 0 ≤ -1 := by
      by_contra hnot
      rw [hx_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hlt1
      exact lt_irrefl 1 hlt1
    rw [hx_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h] at hn
    have hz_pos : 0 < -(y n 0) := by linarith
    have hsq_lt : (-(y n 0))⁻¹ ^ 2 < K⁻¹ ^ 2 := hn.trans_le (min_le_right _ _)
    have hsqrt_lt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [Real.sqrt_sq (inv_nonneg.mpr hz_pos.le)] at hsqrt_lt
    rw [Real.sqrt_sq (inv_nonneg.mpr hK_pos.le)] at hsqrt_lt
    have hK_lt : K < -(y n 0) := (inv_lt_inv₀ hz_pos hK_pos).mp hsqrt_lt
    exact (le_max_right 1 M).trans hK_lt.le
  · have hev : ∀ᶠ n in atTop, 1 ≤ -(y n 0) := (tendsto_atTop.mp ht 1).mono fun _ h ↦ h
    have hinv_tend : Tendsto (fun n ↦ (-(y n 0))⁻¹ ^ 2) atTop (𝓝 ((0 : ℝ) ^ 2)) :=
      (tendsto_inv_atTop_zero.comp ht).pow 2
    rw [zero_pow two_ne_zero] at hinv_tend
    refine hinv_tend.congr' ?_
    filter_upwards [hev] with n hn
    have hy1 : y n 0 ≤ -1 := by linarith
    rw [hx_eq, ite_eq_left_iff.mpr fun h ↦ absurd hy1 h]

private lemma tendsto_atTop_of_sqrtBoundaryDom {γ : ℝ} (hγ0 : 0 ≤ γ) (z z' u : ℕ → ℝ)
    (hz : ∀ n, z (n + 1) = z n + sqrtBoundaryDrift γ (z n) - γ * u n)
    (hz' : ∀ n, z' (n + 1) = max (z' n + sqrtBoundaryDrift γ (z' n) - γ * u n) 0)
    (hdom : ∀ n, z n ≤ z' n) (htend' : Tendsto z' atTop atTop) : Tendsto z atTop atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp htend' 2).mono fun _ h ↦ h)
  have hstep : ∀ n ≥ N, z' (n + 1) - z' n ≤ z (n + 1) - z n := fun n hn ↦ by
    have hz'1 : 0 < z' (n + 1) := by linarith [hN (n + 1) (Nat.le_succ_of_le hn)]
    have hmax : z' (n + 1) = z' n + sqrtBoundaryDrift γ (z' n) - γ * u n := by
      have h := hz' n
      rcases max_choice (z' n + sqrtBoundaryDrift γ (z' n) - γ * u n) 0 with h1 | h2
      · rwa [h1] at h
      · rw [h2] at h
        linarith
    have hant := antitone_sqrtBoundaryDrift hγ0 (hdom n)
    linarith [hz n]
  have hdiff : ∀ k : ℕ, z' (N + k) - z' N ≤ z (N + k) - z N := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hstep (N + k) (Nat.le_add_right N k)
      rw [Nat.add_succ]
      linarith
  have hev_lb : ∀ᶠ n in atTop, z' n + (z N - z' N) ≤ z n := by
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    linarith [hdiff k]
  exact tendsto_atTop_mono' atTop hev_lb (tendsto_atTop_add_const_right atTop _ htend')

/-- **Proposition `prop:lim-boundary` (ii)** (almost sure): under the square-root regularizer
`h(x) = -2 * √x`, for every `0 < γ < 1`, every initial dual vector `y₀`, and i.i.d. standard
normal noise `U`, `x_n(ω) → 0` almost surely. -/
theorem ae_tendsto_ftrlPrimalSFO_sqrt_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
      (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
      (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0) := by
  let U' : ℕ → Ω → ℝ := fun n ↦ (hU_law n).aemeasurable.mk (U n)
  let ξ : ℕ → Ω → ℝ := fun n ω ↦ -γ * U' n ω
  obtain ⟨hall_eq, hξ_meas, hξ_indep, hξ_id, hmean, hvar_eq, hmom⟩ :=
    gaussian_scaled_noise_properties γ hU_indep hU_law
  have hvar_pos : 0 < ∫ ω, ξ 0 ω ^ 2 ∂μ := by rw [hvar_eq]; positivity
  have hf_meas : Measurable (sqrtBoundaryDrift γ) := measurable_sqrtBoundaryDrift γ
  have hf_nn : ∀ z ≥ 0, 0 ≤ sqrtBoundaryDrift γ z := fun z _ ↦
    sqrtBoundaryDrift_nonneg hγ0.le z
  have hxmax : (0 : ℝ) < max 1 (γ ^ 3) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hf_lower : ∀ z ≥ max 1 (γ ^ 3),
      2 * (∫ ω, ξ 0 ω ^ 2 ∂μ) / (2 * z) ≤ sqrtBoundaryDrift γ z := fun z hz ↦ by
    rw [hvar_eq]
    exact two_mul_sq_div_le_sqrtBoundaryDrift hγ0 hz
  have hlam_ae :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ lampertiDriftProcess (sqrtBoundaryDrift γ) (fun _ ↦ -y₀ 0)
        ξ n ω) atTop atTop :=
    ae_tendsto_lampertiDriftProcess_const_of_nonneg hf_meas hf_nn (-y₀ 0) hξ_meas
      hξ_indep hξ_id hmean hvar_pos (by norm_num : (0 : ℝ) < 2) hmom one_lt_two hxmax hf_lower
  filter_upwards [hall_eq, hlam_ae] with ω hω hlamω
  have hU_eq : (fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ U k ω)) =
      fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ U' k ω) := by
    ext k i
    exact hω k
  rw [hU_eq, tendsto_ftrlPrimalSFO_sqrt_zero_iff_tendsto_atTop]
  refine tendsto_atTop_of_sqrtBoundaryDom hγ0.le _ _ (fun k ↦ U' k ω)
    (neg_ftrlDualSFO_sqrt_succ γ y₀ (fun k ↦ U' k ω)) (fun n ↦ ?_)
    (sqrtBoundaryDom_ge hγ0.le (by linarith) y₀ U' ω) hlamω
  rw [lampertiDriftProcess_succ, lampertiStep_apply]
  dsimp only [ξ]
  ring

/-- **Proposition `prop:lim-boundary` (ii)**: under the square-root regularizer
`h(x) = -2 * √x`, `μ {ω | Tendsto x_n(ω) atTop (𝓝 0)} = 1`. -/
theorem measure_tendsto_ftrlPrimalSFO_sqrt_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
      (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
      (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 1 :=
  measure_eq_one_of_ae (ae_tendsto_ftrlPrimalSFO_sqrt_zero hγ0 hγ1 y₀ hU_indep hU_law)

/-- **Proposition `prop:lim-boundary` (ii)** (real-valued probability):
`μ.real {ω | Tendsto x_n(ω) atTop (𝓝 0)} = 1`. -/
theorem measureReal_tendsto_ftrlPrimalSFO_sqrt_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    μ.real {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
      (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
      (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 1 := by
  rw [Measure.real, measure_tendsto_ftrlPrimalSFO_sqrt_eq_one hγ0 hγ1 y₀ hU_indep hU_law,
    ENNReal.toReal_one]

end SqrtConvergence

/-! ### Section 5: Combined Dichotomy and Concrete Standard-Normal Product Witness -/

section DichotomyAndWitness

/-- **Proposition `prop:lim-boundary` (`Body/Dynamic.tex:196-203`)**: for the 1-player boundary
non-robust game `boundaryConverseGame` (`X = [0, 1]`, `u(x) = -(3 / 4) * x ^ (4 / 3)` with unique
Nash equilibrium `x* = 0 ∉ intrinsicInterior ℝ X`), any `0 < γ < 1`, any initial dual state `y₀`,
and i.i.d. standard normal noise `U`:
(i) under the entropic regularizer `h(x) = x log x`, `P(x_n → 0) = 0`;
(ii) under the square-root regularizer `h(x) = -2 √x`, `P(x_n → 0) = 1`. -/
theorem prop_lim_boundary_dichotomy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) {U : ℕ → Ω → ℝ}
    (hU_indep : iIndepFun U μ) (hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ) :
    μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
        (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 0 ∧
      μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
        (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
        (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 1 :=
  ⟨measure_tendsto_ftrlPrimalSFO_entropic_eq_zero hγ0 hγ1 y₀ hU_indep hU_law,
   measure_tendsto_ftrlPrimalSFO_sqrt_eq_one hγ0 hγ1 y₀ hU_indep hU_law⟩

/-- Concrete non-vacuity witness on the infinite i.i.d. standard normal product space
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ gaussianReal 0 1))`, verifying joint satisfiability of the
equilibrium, boundary, non-robustness, and stochastic FTRL dichotomy hypotheses. -/
theorem exists_boundaryConverse_gaussian_witness :
    boundaryConverseGame.IsNashEquilibrium 0 ∧
      (∀ x, boundaryConverseGame.IsNashEquilibrium x ↔ x = 0) ∧
      (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∉ intrinsicInterior ℝ boundaryConverseGame.feasibleSet ∧
      ¬ boundaryConverseGame.IsStrategicallyRobust 0 ∧
      ∃ (μ : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure μ) (U : ℕ → (ℕ → ℝ) → ℝ),
        iIndepFun U μ ∧ (∀ n, HasLaw (U n) (gaussianReal 0 1) μ) ∧
          ∀ {γ : ℝ}, 0 < γ → γ < 1 → ∀ y₀ : PiLp 2 (fun _ : Fin 1 ↦ ℝ),
            μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
              (liftRegularizer1D unitIntervalEntropicRegularizer) γ y₀
              (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 0 ∧
            μ {ω | Tendsto (fun n ↦ boundaryConverseGame.ftrlPrimalSFO
              (liftRegularizer1D unitIntervalSqrtRegularizer) γ y₀
              (fun k ↦ WithLp.toLp 2 (fun _ ↦ U k ω)) n) atTop (𝓝 0)} = 1 := by
  let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let U : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hU_indep : iIndepFun U μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id
  have hU_law : ∀ n, HasLaw (U n) (gaussianReal 0 1) μ := fun n ↦
    ⟨(measurable_pi_apply n).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n⟩
  refine ⟨isNashEquilibrium_zero_boundaryConverseGame,
    fun _ ↦ isNashEquilibrium_iff_eq_zero_boundaryConverseGame,
    zero_notMem_intrinsicInterior_boundaryConverseGame,
    not_isStrategicallyRobust_zero_boundaryConverseGame,
    μ, inferInstance, U, hU_indep, hU_law, fun hγ0 hγ1 y₀ ↦
      prop_lim_boundary_dichotomy hγ0 hγ1 y₀ hU_indep hU_law⟩

end DichotomyAndWitness

end Papers.arxiv_2512_08138
