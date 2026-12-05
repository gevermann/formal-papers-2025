module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, C. Yalçın Kaya,
   "Probability Density Estimation via Optimal Control", arXiv:2510.00835 (v1),
   https://arxiv.org/abs/2510.00835. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.MeasureTheory.Function.MetricDerivative.Reparameterization
import TauCeti.MeasureTheory.Measure.Real

/-!
# Probability Density Estimation via Optimal Control: Core Definitions

Foundational definitions and analytic infrastructure for the variational and optimal control
formulation of penalized maximum log-likelihood density estimation on `[0, 1]`, based on
Markus Hegland and C. Yalçın Kaya, *Probability Density Estimation via Optimal Control*
(`arXiv:2510.00835v1`, `densities.tex`).

## Main declarations

- **Sample grids (`SampleGrid`)**: strictly increasing partitions
  `0 = t₀ < t₁ < ⋯ < t_n < t_{n+1} = 1` with `SampleGrid.isStrictIntervalSubdivision`,
  `SampleGrid.stageDuration`, `SampleGrid.samplePt`, `SampleGrid.uniform`,
  `SampleGrid.midpointOne`, and `SampleGrid.thirdsTwo`.
- **Sobolev and Lebesgue carriers on `(0, 1)`**: `densityDomain`, `DensityW1Inf`, `DensityLInf`,
  `DensityW12`, continuous representatives `evalRep`, `evalRep2`, `evalAt`, `evalAt2`, exponent
  embedding `toW12`, lifting constructors `ofAbsContLInf` and `ofPiecewiseC1`, and interval
  integrability/positivity lemmas.
- **Density estimator**: `estimatedDensity`, `HasUnitExpIntegral`, positivity, continuity,
  unit-integral normalization, constant-shift invariance, and log-integral normalization.
- **Variational and optimal control problems**: `problemPObjective`,
  `halfScaledProblemPObjective`, `IsProblemPSolution`, `IsConstrainedProblemPSolution`,
  `IsHalfScaledConstrainedProblemPSolution`, `IsOCPAdmissible`, `ocpObjective`, `IsOCPSolution`,
  `isOCPAdmissible_iff_evalAt`, `exists_x1_isOCPAdmissible_of_hasUnitExpIntegral`,
  exact objective scaling identities, and the zero-control witness `isOCPAdmissible_zero`.
- **Multistage rescaling and Hamiltonians**: `SampleGrid.stageTime`, `SampleGrid.stageCoord`,
  `stageRescaleW1Inf`, `HasStageContinuity`, `hasStageContinuity_stageRescaleW1Inf`,
  `unscaledHamiltonian`, `stageHamiltonian`, and partial-derivative `HasDerivAt` lemmas.

## Source correspondence

- `densities.tex` (Sections 1.1, 2, and start of 3,
  lines 130–261):
  - Density estimator `\label{fv}`, `\label{fv2}`: `estimatedDensity`,
    `HasUnitExpIntegral`, `estimatedDensity_pos`, `continuousOn_estimatedDensity`,
    `integral_estimatedDensity_eq_one`, `estimatedDensity_add_const`,
    `hasUnitExpIntegral_sub_log_integral`, `estimatedDensity_eq_exp_of_hasUnitExpIntegral`.
  - Problem `(P)` (lines 155–161): `problemPObjective`, `halfScaledProblemPObjective`,
    `IsProblemPSolution`, `IsConstrainedProblemPSolution`,
    `IsHalfScaledConstrainedProblemPSolution`, `problemPObjective_add_const`,
    `problemPObjective_add_const_of_beta_zero`.
  - Problem `(OCP)` (lines 201–213): `IsOCPAdmissible`, `ocpObjective`, `IsOCPSolution`,
    `isOCPAdmissible_iff_evalAt`, `exists_x1_isOCPAdmissible_of_hasUnitExpIntegral`,
    `ocpObjective_eq_halfScaled_problemPObjective`, `half_ocpObjective_eq_problemPObjective`,
    `isOCPAdmissible_zero`.
  - Ordered sample grid and multistage rescaling (lines 214–238): `SampleGrid`,
    `SampleGrid.stageTime`, `SampleGrid.stageCoord`, `stageRescaleW1Inf`, `HasStageContinuity`,
    `hasStageContinuity_stageRescaleW1Inf`.
  - Stage Hamiltonian (lines 247–260): `unscaledHamiltonian`, `stageHamiltonian`, and
    partial-derivative lemmas.

## Formalization notes

Formalization notes on `densities.tex`:
- Problem `(P)` (lines 156–161) uses smoothness coefficient `α / n`, whereas Problem `(OCP)`
  (lines 204–206) uses `1 / α` beside `1 / 2`, corresponding to `α / 2` in `(P)` (captured
  by `halfScaledProblemPObjective` and `half_ocpObjective_eq_problemPObjective`).
- The stage Hamiltonian in lines 249–252 omits the Augustin–Maurer stage-duration factor `τ_i`
  and writes `w(s)` in place of `w(t_{i-1} + s τ_i)`; `stageHamiltonian` incorporates both
  rescaling terms consistently with `unscaledHamiltonian`.
- The stage-continuity index range in line 238 writes `i = 1,...,n+1`, which is `i = 1,...,n`
  matching the `n` interior junctions (`Fin n` in `HasStageContinuity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_00835

open MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Sample Grids -/

/-- A strictly increasing grid of `n` interior sample points `0 = t₀ < t₁ < ⋯ < t_n < t_{n+1} = 1`
subdividing `[0, 1]`. -/
@[ext]
structure SampleGrid (n : ℕ) where
  /-- Ordered grid nodes `t₀, t₁, …, t_{n+1}` on `[0, 1]`. -/
  pts : Fin (n + 2) → ℝ
  /-- Strict monotonicity `t₀ < t₁ < ⋯ < t_{n+1}`. -/
  strictMono : StrictMono pts
  /-- Left endpoint condition `t₀ = 0`. -/
  pts_zero : pts 0 = 0
  /-- Right endpoint condition `t_{n+1} = 1`. -/
  pts_last : pts (Fin.last (n + 1)) = 1

namespace SampleGrid

variable {n : ℕ}

@[simp, grind =] theorem pts_zero_eq (g : SampleGrid n) : g.pts 0 = 0 := g.pts_zero
@[simp, grind =] theorem pts_last_eq (g : SampleGrid n) : g.pts (Fin.last (n + 1)) = 1 := g.pts_last

/-- Every `SampleGrid n` forms a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision (g : SampleGrid n) :
    Order.IsStrictIntervalSubdivision g.pts 0 1 :=
  Order.isStrictIntervalSubdivision_iff.mpr ⟨g.strictMono, g.pts_zero, g.pts_last⟩

/-- Every node of a sample grid lies in `[0, 1]`. -/
theorem pts_mem_Icc (g : SampleGrid n) (k : Fin (n + 2)) : g.pts k ∈ Set.Icc (0 : ℝ) 1 :=
  g.isStrictIntervalSubdivision.isIntervalSubdivision.mem_Icc k

/-- Length `τ_i = t_i - t_{i-1}` of stage `i` in `[0, 1]`. -/
@[expose] def stageDuration (g : SampleGrid n) (i : Fin (n + 1)) : ℝ :=
  g.pts i.succ - g.pts i.castSucc

theorem stageDuration_def (g : SampleGrid n) (i : Fin (n + 1)) :
    g.stageDuration i = g.pts i.succ - g.pts i.castSucc := rfl

/-- Every stage duration of a sample grid is strictly positive. -/
theorem stageDuration_pos (g : SampleGrid n) (i : Fin (n + 1)) : 0 < g.stageDuration i :=
  sub_pos.mpr (g.strictMono i.castSucc_lt_succ)

/-- Every stage duration of a sample grid is nonzero. -/
theorem stageDuration_ne_zero (g : SampleGrid n) (i : Fin (n + 1)) : g.stageDuration i ≠ 0 :=
  (g.stageDuration_pos i).ne'

/-- The stage durations of any sample grid sum to `1`. -/
@[simp, grind =]
theorem sum_stageDuration_eq_one (g : SampleGrid n) : ∑ i : Fin (n + 1), g.stageDuration i = 1 := by
  simpa only [stageDuration_def, id_eq, sub_zero] using
    Order.sum_sub_apply_of_endpoints (id : ℝ → ℝ) g.pts_zero g.pts_last

/-- The `j`-th interior sample point `t_{j+1}` (`j : Fin n`). -/
@[expose] def samplePt (g : SampleGrid n) (j : Fin n) : ℝ := g.pts j.succ.castSucc

theorem samplePt_def (g : SampleGrid n) (j : Fin n) : g.samplePt j = g.pts j.succ.castSucc := rfl

/-- The `j`-th sample point equals the right endpoint of stage `j.castSucc`. -/
theorem samplePt_eq_pts_castSucc_succ (g : SampleGrid n) (j : Fin n) :
    g.samplePt j = g.pts j.castSucc.succ := by
  rw [samplePt_def, Fin.succ_castSucc]

/-- Every interior sample point lies in `(0, 1)`. -/
theorem samplePt_mem_Ioo (g : SampleGrid n) (j : Fin n) : g.samplePt j ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : (0 : Fin (n + 2)) < j.succ.castSucc := by rw [Fin.lt_def]; simp
  have h1 : j.succ.castSucc < Fin.last (n + 1) := by rw [Fin.lt_def]; simp
  exact ⟨g.pts_zero ▸ g.strictMono h0, g.pts_last ▸ g.strictMono h1⟩

/-- Every interior sample point lies in `[0, 1]`. -/
theorem samplePt_mem_Icc (g : SampleGrid n) (j : Fin n) : g.samplePt j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (g.samplePt_mem_Ioo j)

/-- Interior sample points of a sample grid are strictly increasing. -/
theorem strictMono_samplePt (g : SampleGrid n) : StrictMono g.samplePt :=
  fun _ _ hab ↦ g.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr hab))

/-- The uniform grid on `[0, 1]` with `n` interior points `k / (n + 1)`. -/
@[expose] def uniform (n : ℕ) : SampleGrid n where
  pts k := (k : ℝ) / ((n + 1 : ℕ) : ℝ)
  strictMono _ _ hab := div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (Fin.lt_def.mp hab)) (Nat.cast_pos.mpr (Nat.succ_pos n))
  pts_zero := by rw [Fin.val_zero, Nat.cast_zero, zero_div]
  pts_last := by
    have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    rw [Fin.val_last, div_self hn]

@[simp, grind =] theorem uniform_pts (n : ℕ) (k : Fin (n + 2)) :
    (uniform n).pts k = (k : ℝ) / ((n + 1 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem uniform_stageDuration (n : ℕ) (i : Fin (n + 1)) :
    (uniform n).stageDuration i = 1 / ((n + 1 : ℕ) : ℝ) := by
  rw [stageDuration_def, uniform_pts, uniform_pts, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

@[simp, grind =] theorem uniform_samplePt (n : ℕ) (j : Fin n) :
    (uniform n).samplePt j = ((j : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) := by
  rw [samplePt_def, uniform_pts, Fin.val_castSucc, Fin.val_succ]
  push_cast
  rfl

/-- Concrete 1-sample grid `{0, 1/2, 1}` on `[0, 1]`. -/
@[expose] def midpointOne : SampleGrid 1 := uniform 1

@[simp, grind =] theorem midpointOne_pts (k : Fin 3) : midpointOne.pts k = (k : ℝ) / 2 := by
  rw [midpointOne, uniform_pts]; norm_num

@[simp, grind =] theorem midpointOne_samplePt : midpointOne.samplePt 0 = 1 / 2 := by
  rw [midpointOne, uniform_samplePt]; norm_num

/-- Concrete 2-sample grid `{0, 1/3, 2/3, 1}` on `[0, 1]`. -/
@[expose] def thirdsTwo : SampleGrid 2 := uniform 2

@[simp, grind =] theorem thirdsTwo_pts (k : Fin 4) : thirdsTwo.pts k = (k : ℝ) / 3 := by
  rw [thirdsTwo, uniform_pts]; norm_num

@[simp, grind =] theorem thirdsTwo_samplePt_zero : thirdsTwo.samplePt 0 = 1 / 3 := by
  rw [thirdsTwo, uniform_samplePt]; norm_num

@[simp, grind =] theorem thirdsTwo_samplePt_one : thirdsTwo.samplePt 1 = 2 / 3 := by
  rw [thirdsTwo, uniform_samplePt]; norm_num

end SampleGrid

/-! ### 2. Sobolev and Lebesgue Carriers on `(0, 1)` -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
abbrev densityDomain : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Lebesgue measure restricted to `(0, 1)` is finite (scoped to `Papers.arxiv_2510_00835`). -/
scoped instance instIsFiniteMeasureDensityDomain :
    MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (densityDomain : Set ℝ)) :=
  ⟨by simp⟩

/-- First-order `W^{1,∞}(0, 1)` Sobolev state space. -/
abbrev DensityW1Inf := TauCeti.W1p MeasureTheory.volume densityDomain ⊤

/-- `L^∞(0, 1)` control space. -/
abbrev DensityLInf := MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (densityDomain : Set ℝ))

/-- First-order `H^1(0, 1) = W^{1,2}(0, 1)` Sobolev space. -/
abbrev DensityW12 := TauCeti.W1p MeasureTheory.volume densityDomain 2

/-- Bounded linear map sending `v ∈ W^{1,∞}(0, 1)` to its continuous representative on `[0, 1]`. -/
@[expose] def evalRep : DensityW1Inf →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

theorem evalRep_def (v : DensityW1Inf) :
    evalRep v = TauCeti.W1p.intervalRepresentativeL zero_lt_one v := rfl

/-- Bounded linear map sending `v ∈ H^1(0, 1)` to its continuous representative on `[0, 1]`. -/
@[expose] def evalRep2 : DensityW12 →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one

theorem evalRep2_def (v : DensityW12) :
    evalRep2 v = TauCeti.W1p.intervalRepresentativeL zero_lt_one v := rfl

/-- Canonical continuous representative of `v ∈ W^{1,∞}(0, 1)`, extended constantly off `[0, 1]`. -/
@[expose] def evalAt (v : DensityW1Inf) (t : ℝ) : ℝ :=
  evalRep v (Set.projIcc 0 1 zero_le_one t)

theorem evalAt_def (v : DensityW1Inf) (t : ℝ) :
    evalAt v t = evalRep v (Set.projIcc 0 1 zero_le_one t) := rfl

/-- Canonical continuous representative of `v ∈ H^1(0, 1)`, extended constantly off `[0, 1]`. -/
@[expose] def evalAt2 (v : DensityW12) (t : ℝ) : ℝ :=
  evalRep2 v (Set.projIcc 0 1 zero_le_one t)

theorem evalAt2_def (v : DensityW12) (t : ℝ) :
    evalAt2 v t = evalRep2 v (Set.projIcc 0 1 zero_le_one t) := rfl

/-- Canonical embedding `W^{1,∞}(0, 1) ↪ H^1(0, 1)` by exponent monotonicity. -/
@[expose] def toW12 (v : DensityW1Inf) : DensityW12 := TauCeti.W1p.ofExponentLE le_top v

theorem toW12_def (v : DensityW1Inf) : toW12 v = TauCeti.W1p.ofExponentLE le_top v := rfl

@[grind =]
theorem evalRep2_toW12 (v : DensityW1Inf) : evalRep2 (toW12 v) = evalRep v := by
  rw [evalRep2_def, TauCeti.W1p.intervalRepresentativeL_eq_iff, toW12_def]
  exact (Filter.EventuallyEq.of_eq (TauCeti.W1p.coeFn_value_ofExponentLE le_top v)).trans
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v)

@[simp, grind =]
theorem evalAt2_toW12 (v : DensityW1Inf) (t : ℝ) : evalAt2 (toW12 v) t = evalAt v t := by
  rw [evalAt2_def, evalRep2_toW12, evalAt_def]

/-- The weak gradient of `toW12 v` agrees almost everywhere on `(0, 1)` with that of `v`. -/
theorem gradient_toW12_ae (v : DensityW1Inf) :
    ⇑(TauCeti.W1p.gradient (toW12 v)) =ᵐ[MeasureTheory.volume.restrict densityDomain]
      TauCeti.W1p.gradient v := by
  exact Filter.EventuallyEq.of_eq
    (by simpa only [toW12_def] using TauCeti.W1p.coeFn_gradient_ofExponentLE le_top v)

@[simp, grind =] theorem evalAt_zero (t : ℝ) : evalAt 0 t = 0 := by
  rw [evalAt_def, map_zero, ContinuousMap.zero_apply]

@[simp, grind =] theorem evalAt_const (c t : ℝ) : evalAt (TauCeti.W1p.const c) t = c := by
  rw [evalAt_def, evalRep_def, TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]

@[simp, grind =] theorem evalAt_neg (v : DensityW1Inf) (t : ℝ) : evalAt (-v) t = -evalAt v t := by
  rw [evalAt_def, map_neg, ContinuousMap.neg_apply, evalAt_def]

@[simp, grind =] theorem evalAt_add (u v : DensityW1Inf) (t : ℝ) :
    evalAt (u + v) t = evalAt u t + evalAt v t := by
  rw [evalAt_def, map_add, ContinuousMap.add_apply, evalAt_def, evalAt_def]

@[simp, grind =] theorem evalAt_sub (u v : DensityW1Inf) (t : ℝ) :
    evalAt (u - v) t = evalAt u t - evalAt v t := by
  rw [evalAt_def, map_sub, ContinuousMap.sub_apply, evalAt_def, evalAt_def]

@[simp, grind =] theorem evalAt_smul (c : ℝ) (v : DensityW1Inf) (t : ℝ) :
    evalAt (c • v) t = c * evalAt v t := by
  rw [evalAt_def, map_smul, ContinuousMap.smul_apply, smul_eq_mul, evalAt_def]

/-- The `L^∞` value component of `v` agrees almost everywhere on `(0, 1)` with `evalAt v`. -/
theorem value_ae_eq_evalAt (v : DensityW1Inf) :
    ⇑(TauCeti.W1p.value v) =ᵐ[MeasureTheory.volume.restrict densityDomain] evalAt v :=
  TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v

/-- Two elements of `W^{1,∞}(0, 1)` with identical representatives on `[0, 1]` are equal. -/
theorem eq_of_evalAt_eqOn {u v : DensityW1Inf}
    (h : Set.EqOn (evalAt u) (evalAt v) (Set.Icc 0 1)) : u = v := by
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  rw [← evalRep_def, ← evalRep_def]
  ext ⟨t, ht⟩
  have h' := h ht
  rwa [evalAt_def, evalAt_def, Set.projIcc_of_mem zero_le_one ht] at h'

/-- The continuous representative `evalAt v` is globally continuous on `ℝ`. -/
theorem continuous_evalAt (v : DensityW1Inf) : Continuous (evalAt v) :=
  (evalRep v).continuous.comp continuous_projIcc

/-- The continuous representative `evalAt v` is continuous on `[0, 1]`. -/
theorem continuousOn_evalAt (v : DensityW1Inf) : ContinuousOn (evalAt v) (Set.Icc 0 1) :=
  (continuous_evalAt v).continuousOn

/-- The continuous representative `evalAt v` is absolutely continuous on `[0, 1]`. -/
theorem absolutelyContinuousOnInterval_evalAt (v : DensityW1Inf) :
    AbsolutelyContinuousOnInterval (evalAt v) 0 1 :=
  TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v

/-- Fundamental theorem of calculus for `v ∈ W^{1,∞}(0, 1)` on `[a, b] ⊆ [0, 1]`. -/
theorem integral_gradient_eq_evalAt_sub (v : DensityW1Inf) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ∫ r in a..b, TauCeti.W1p.gradient v r = evalAt v b - evalAt v a := by
  have h := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one v
    ⟨a, ha⟩ ⟨b, hb⟩
  simpa only [evalAt_def, evalRep_def, Set.projIcc_of_mem zero_le_one ha,
    Set.projIcc_of_mem zero_le_one hb] using h

/-- Almost everywhere on `(0, 1]`, the classical derivative of `evalAt v` is `gradient v`. -/
theorem ae_hasDerivAt_evalAt (v : DensityW1Inf) :
    ∀ᵐ t, t ∈ Set.uIoc (0 : ℝ) 1 → HasDerivAt (evalAt v) (TauCeti.W1p.gradient v t) t :=
  TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one v

/-- Almost everywhere on `(0, 1)`, `evalAt v` has classical derivative `gradient v t`. -/
theorem ae_restrict_hasDerivAt_evalAt (v : DensityW1Inf) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (densityDomain : Set ℝ),
      HasDerivAt (evalAt v) (TauCeti.W1p.gradient v t) t := by
  change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_hasDerivAt_evalAt v] with t ht hmem
  exact ht (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.Ioo_subset_Ioc_self hmem)

/-- Lift an absolutely continuous function on `[0, 1]` with `L^∞` classical derivative to
`W^{1,∞}(0, 1)`. -/
def ofAbsContLInf {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hdf : MeasureTheory.MemLp (deriv f) ⊤ (MeasureTheory.volume.restrict densityDomain)) :
    DensityW1Inf :=
  (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq zero_lt_one hf hdf).choose

/-- The continuous representative of `ofAbsContLInf hf hdf` agrees with `f` on `[0, 1]`. -/
theorem evalAt_ofAbsContLInf {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hdf : MeasureTheory.MemLp (deriv f) ⊤ (MeasureTheory.volume.restrict densityDomain))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    evalAt (ofAbsContLInf hf hdf) t = f t := by
  have h := (TauCeti.W1p.existsUnique_intervalRepresentativeL_eq zero_lt_one hf hdf).choose_spec.1
    ⟨t, ht⟩
  simpa only [ofAbsContLInf, evalAt_def, evalRep_def, Set.projIcc_of_mem zero_le_one ht] using h

/-- The weak gradient of `ofAbsContLInf hf hdf` agrees almost everywhere on `(0, 1)` with
`deriv f`. -/
theorem gradient_ofAbsContLInf_ae {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hdf : MeasureTheory.MemLp (deriv f) ⊤ (MeasureTheory.volume.restrict densityDomain)) :
    ⇑(TauCeti.W1p.gradient (ofAbsContLInf hf hdf)) =ᵐ[MeasureTheory.volume.restrict densityDomain]
      deriv f := by
  change ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), _
  filter_upwards [ae_restrict_hasDerivAt_evalAt (ofAbsContLInf hf hdf),
    ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have heq : evalAt (ofAbsContLInf hf hdf) =ᶠ[nhds t] f := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
    exact evalAt_ofAbsContLInf hf hdf (Set.Ioo_subset_Icc_self hs)
  exact ((heq.hasDerivAt_iff).mp ht).deriv.symm

private lemma memLp_deriv_of_isPiecewiseC1On {f : ℝ → ℝ} (hf : TauCeti.IsPiecewiseC1On f 0 1) :
    MeasureTheory.MemLp (deriv f) ⊤ (MeasureTheory.volume.restrict densityDomain) := by
  obtain ⟨C, hC⟩ := hf.isBounded_image_deriv.exists_norm_le
  have hm : AEStronglyMeasurable (deriv f) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      hf.intervalIntegrable_deriv).aestronglyMeasurable.mono_set Set.Ioo_subset_Ioc_self
  change MeasureTheory.MemLp (deriv f) ⊤ (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
  refine MeasureTheory.memLp_top_of_bound hm C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC _ ⟨t, Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht), rfl⟩

/-- Lift a piecewise-`C¹` function on `[0, 1]` to `W^{1,∞}(0, 1)`. -/
def ofPiecewiseC1 {f : ℝ → ℝ} (hf : TauCeti.IsPiecewiseC1On f 0 1) : DensityW1Inf :=
  ofAbsContLInf hf.absolutelyContinuousOnInterval (memLp_deriv_of_isPiecewiseC1On hf)

/-- The continuous representative of `ofPiecewiseC1 hf` agrees with `f` on `[0, 1]`. -/
theorem evalAt_ofPiecewiseC1 {f : ℝ → ℝ} (hf : TauCeti.IsPiecewiseC1On f 0 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : evalAt (ofPiecewiseC1 hf) t = f t := by
  exact evalAt_ofAbsContLInf hf.absolutelyContinuousOnInterval
    (memLp_deriv_of_isPiecewiseC1On hf) ht

/-- The weak gradient of `ofPiecewiseC1 hf` agrees almost everywhere on `(0, 1)` with `deriv f`. -/
theorem gradient_ofPiecewiseC1_ae {f : ℝ → ℝ} (hf : TauCeti.IsPiecewiseC1On f 0 1) :
    ⇑(TauCeti.W1p.gradient (ofPiecewiseC1 hf)) =ᵐ[MeasureTheory.volume.restrict densityDomain]
      deriv f := by
  exact gradient_ofAbsContLInf_ae hf.absolutelyContinuousOnInterval
    (memLp_deriv_of_isPiecewiseC1On hf)

/-- For every `v ∈ W^{1,∞}(0, 1)`, `exp (evalAt v)` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_exp_evalAt (v : DensityW1Inf) :
    IntervalIntegrable (fun t ↦ Real.exp (evalAt v t)) MeasureTheory.volume 0 1 :=
  (Real.continuous_exp.comp (continuous_evalAt v)).intervalIntegrable 0 1

private lemma intervalIntegral_exp_pos_of_integrable {v : ℝ → ℝ}
    (hv : IntervalIntegrable (fun τ ↦ Real.exp (v τ)) MeasureTheory.volume 0 1) :
    0 < ∫ τ in (0 : ℝ)..1, Real.exp (v τ) := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun τ ↦ (Real.exp_pos (v τ)).le) hv.1).mpr ?_
  have hsup : Function.support (fun τ ↦ Real.exp (v τ)) = Set.univ := by
    ext τ; simp [(Real.exp_pos (v τ)).ne']
  simp [hsup]

/-- For every `v ∈ W^{1,∞}(0, 1)`, `∫₀¹ exp (evalAt v τ) dτ > 0`. -/
theorem intervalIntegral_exp_pos (v : DensityW1Inf) :
    0 < ∫ τ in (0 : ℝ)..1, Real.exp (evalAt v τ) :=
  intervalIntegral_exp_pos_of_integrable (intervalIntegrable_exp_evalAt v)

/-- For every `u ∈ L^∞(0, 1)`, `u²` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_sq_LInf (u : DensityLInf) :
    IntervalIntegrable (fun t ↦ (u t) ^ 2) MeasureTheory.volume 0 1 := by
  have hu2 : MemLp u 2 (volume.restrict (densityDomain : Set ℝ)) :=
    (Lp.memLp u).mono_exponent le_top
  have hint : IntegrableOn (fun t ↦ (u t) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
    change Integrable (fun t ↦ (u t) ^ 2) (volume.restrict (densityDomain : Set ℝ))
    simpa only [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hu2.aestronglyMeasurable).1 hu2
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hint

/-- For every `v ∈ W^{1,∞}(0, 1)`, `(gradient v)²` is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_sq_gradient (v : DensityW1Inf) :
    IntervalIntegrable (fun t ↦ (TauCeti.W1p.gradient v t) ^ 2) MeasureTheory.volume 0 1 :=
  intervalIntegrable_sq_LInf (TauCeti.W1p.gradient v)

/-- For `v ∈ W^{1,∞}(0, 1)` and `w` continuous on `[0, 1]`, `(evalAt v - w)²` is
interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_sub_sq (v : DensityW1Inf) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc 0 1)) :
    IntervalIntegrable (fun t ↦ (evalAt v t - w t) ^ 2) MeasureTheory.volume 0 1 :=
  (((continuousOn_evalAt v).sub hw).pow 2).intervalIntegrable_of_Icc zero_le_one

/-! ### 3. Density Estimator -/

/-- The exponential-family probability density estimator `f_v(t) := exp(v(t)) / ∫₀¹ exp(v(τ)) dτ`.
-/
@[expose] def estimatedDensity (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (v t) / ∫ τ in (0 : ℝ)..1, Real.exp (v τ)

theorem estimatedDensity_def (v : ℝ → ℝ) (t : ℝ) :
    estimatedDensity v t = Real.exp (v t) / ∫ τ in (0 : ℝ)..1, Real.exp (v τ) := rfl

/-- Unit-normalization constraint `∫₀¹ exp(v(τ)) dτ = 1` for the log-density `v`. -/
@[expose] def HasUnitExpIntegral (v : ℝ → ℝ) : Prop :=
  ∫ τ in (0 : ℝ)..1, Real.exp (v τ) = 1

theorem hasUnitExpIntegral_def (v : ℝ → ℝ) :
    HasUnitExpIntegral v = (∫ τ in (0 : ℝ)..1, Real.exp (v τ) = 1) := rfl

@[simp, grind =] theorem hasUnitExpIntegral_iff {v : ℝ → ℝ} :
    HasUnitExpIntegral v ↔ ∫ τ in (0 : ℝ)..1, Real.exp (v τ) = 1 := Iff.rfl

/-- Whenever `exp ∘ v` is interval-integrable on `[0, 1]`, `estimatedDensity v t > 0` everywhere. -/
theorem estimatedDensity_pos {v : ℝ → ℝ}
    (hv : IntervalIntegrable (fun τ ↦ Real.exp (v τ)) MeasureTheory.volume 0 1) (t : ℝ) :
    0 < estimatedDensity v t :=
  div_pos (Real.exp_pos (v t)) (intervalIntegral_exp_pos_of_integrable hv)

/-- If `v` is continuous on `[0, 1]`, then `estimatedDensity v` is continuous on `[0, 1]`. -/
theorem continuousOn_estimatedDensity {v : ℝ → ℝ} (hv : ContinuousOn v (Set.Icc 0 1)) :
    ContinuousOn (estimatedDensity v) (Set.Icc 0 1) := by
  have h : ContinuousOn (fun t ↦ Real.exp (v t)) (Set.Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn hv
  rw [show estimatedDensity v =
      fun t ↦ Real.exp (v t) / ∫ τ in (0 : ℝ)..1, Real.exp (v τ) from
    funext (estimatedDensity_def v)]
  exact h.div_const _

/-- Whenever `exp ∘ v` is interval-integrable on `[0, 1]`, `∫₀¹ estimatedDensity v t dt = 1`. -/
theorem integral_estimatedDensity_eq_one {v : ℝ → ℝ}
    (hv : IntervalIntegrable (fun τ ↦ Real.exp (v τ)) MeasureTheory.volume 0 1) :
    ∫ t in (0 : ℝ)..1, estimatedDensity v t = 1 := by
  have hpos : ∫ τ in (0 : ℝ)..1, Real.exp (v τ) ≠ 0 :=
    (intervalIntegral_exp_pos_of_integrable hv).ne'
  simp only [estimatedDensity_def, intervalIntegral.integral_div]
  exact div_self hpos

/-- Adding a constant to `v` leaves `estimatedDensity v` unchanged. -/
@[simp] theorem estimatedDensity_add_const (v : ℝ → ℝ) (c t : ℝ) :
    estimatedDensity (fun τ ↦ v τ + c) t = estimatedDensity v t := by
  simp only [estimatedDensity_def, Real.exp_add, intervalIntegral.integral_mul_const]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero c)

/-- Shifting `v` by `- log (∫₀¹ exp(v(τ)) dτ)` enforces the unit-integral constraint. -/
theorem hasUnitExpIntegral_sub_log_integral {v : ℝ → ℝ}
    (hv : IntervalIntegrable (fun τ ↦ Real.exp (v τ)) MeasureTheory.volume 0 1) :
    HasUnitExpIntegral (fun t ↦ v t - Real.log (∫ τ in (0 : ℝ)..1, Real.exp (v τ))) := by
  have hpos : 0 < ∫ τ in (0 : ℝ)..1, Real.exp (v τ) := intervalIntegral_exp_pos_of_integrable hv
  simp only [hasUnitExpIntegral_iff, Real.exp_sub, intervalIntegral.integral_div, Real.exp_log hpos]
  exact div_self hpos.ne'

/-- Under the unit-integral constraint, `estimatedDensity v` simplifies to `exp ∘ v`. -/
theorem estimatedDensity_eq_exp_of_hasUnitExpIntegral {v : ℝ → ℝ}
    (hv : HasUnitExpIntegral v) (t : ℝ) : estimatedDensity v t = Real.exp (v t) := by
  rw [estimatedDensity_def, hasUnitExpIntegral_iff.mp hv, div_one]

/-- The negative average log-likelihood `-(1 / n) ∑ᵢ log f_v(tᵢ)` equals the first two terms
`-(1 / n) ∑ᵢ v(tᵢ) + log ∫₀¹ exp(v(t)) dt` of Problem `(P)` (`densities.tex`, line 164). -/
theorem neg_mean_log_estimatedDensity {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n)
    (v : DensityW1Inf) :
    -(1 / (n : ℝ)) * (∑ i : Fin n, Real.log (estimatedDensity (evalAt v) (g.samplePt i))) =
      -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt v (g.samplePt i)) +
        Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpos : 0 < ∫ t in (0 : ℝ)..1, Real.exp (evalAt v t) := intervalIntegral_exp_pos v
  have hterm : ∀ i : Fin n,
      Real.log (estimatedDensity (evalAt v) (g.samplePt i)) =
        evalAt v (g.samplePt i) - Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) := by
    intro i
    rw [estimatedDensity_def, Real.log_div (Real.exp_ne_zero _) hpos.ne', Real.log_exp]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn']
  ring

/-! ### 4. Variational Problem `(P)` and Optimal Control Problem `(OCP)` -/

/-- Objective functional of the penalized maximum log-likelihood variational Problem `(P)`. -/
@[expose] def problemPObjective {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) : ℝ :=
  -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt v (g.samplePt i)) +
    Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) +
    (α / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2) +
    (α * β ^ 2 / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (evalAt v t - w t) ^ 2)

theorem problemPObjective_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) :
    problemPObjective g α β w v =
      -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt v (g.samplePt i)) +
        Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) +
        (α / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2) +
        (α * β ^ 2 / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (evalAt v t - w t) ^ 2) := rfl

/-- Half-scaled objective functional of `(P)` with `α / 2` on the regularization terms, matching
the scaling of Problem `(OCP)`. -/
@[expose] def halfScaledProblemPObjective {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) : ℝ :=
  -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt v (g.samplePt i)) +
    Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) +
    ((α / 2) / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2) +
    ((α / 2) * β ^ 2 / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (evalAt v t - w t) ^ 2)

theorem halfScaledProblemPObjective_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) :
    halfScaledProblemPObjective g α β w v =
      -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt v (g.samplePt i)) +
        Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) +
        ((α / 2) / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2) +
        ((α / 2) * β ^ 2 / (n : ℝ)) * (∫ t in (0 : ℝ)..1, (evalAt v t - w t) ^ 2) := rfl

/-- `halfScaledProblemPObjective g α` equals `problemPObjective g (α / 2)`. -/
theorem halfScaledProblemPObjective_eq_problemPObjective {n : ℕ} (g : SampleGrid n) (α β : ℝ)
    (w : ℝ → ℝ) (v : DensityW1Inf) :
    halfScaledProblemPObjective g α β w v = problemPObjective g (α / 2) β w v := rfl

/-- Global optimality predicate for unconstrained Problem `(P)`. -/
@[expose] def IsProblemPSolution {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) : Prop :=
  ∀ u : DensityW1Inf, problemPObjective g α β w v ≤ problemPObjective g α β w u

theorem isProblemPSolution_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) :
    IsProblemPSolution g α β w v =
      ∀ u : DensityW1Inf, problemPObjective g α β w v ≤ problemPObjective g α β w u := rfl

/-- Global optimality predicate for Problem `(P)` subject to `∫₀¹ exp(v) = 1`. -/
@[expose] def IsConstrainedProblemPSolution {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) : Prop :=
  HasUnitExpIntegral (evalAt v) ∧
    ∀ u : DensityW1Inf, HasUnitExpIntegral (evalAt u) →
      problemPObjective g α β w v ≤ problemPObjective g α β w u

theorem isConstrainedProblemPSolution_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (v : DensityW1Inf) :
    IsConstrainedProblemPSolution g α β w v =
      (HasUnitExpIntegral (evalAt v) ∧
        ∀ u : DensityW1Inf, HasUnitExpIntegral (evalAt u) →
          problemPObjective g α β w v ≤ problemPObjective g α β w u) := rfl

/-- Global optimality predicate for half-scaled Problem `(P)` subject to `∫₀¹ exp(v) = 1`. -/
@[expose] def IsHalfScaledConstrainedProblemPSolution {n : ℕ} (g : SampleGrid n) (α β : ℝ)
    (w : ℝ → ℝ) (v : DensityW1Inf) : Prop :=
  HasUnitExpIntegral (evalAt v) ∧
    ∀ u : DensityW1Inf, HasUnitExpIntegral (evalAt u) →
      halfScaledProblemPObjective g α β w v ≤ halfScaledProblemPObjective g α β w u

theorem isHalfScaledConstrainedProblemPSolution_def {n : ℕ} (g : SampleGrid n) (α β : ℝ)
    (w : ℝ → ℝ) (v : DensityW1Inf) :
    IsHalfScaledConstrainedProblemPSolution g α β w v =
      (HasUnitExpIntegral (evalAt v) ∧
        ∀ u : DensityW1Inf, HasUnitExpIntegral (evalAt u) →
          halfScaledProblemPObjective g α β w v ≤ halfScaledProblemPObjective g α β w u) := rfl

private lemma mean_evalAt_add_const {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n) (v : DensityW1Inf)
    (c : ℝ) :
    -(1 / (n : ℝ)) * ∑ i : Fin n, evalAt (v + TauCeti.W1p.const c) (g.samplePt i) =
      -(1 / (n : ℝ)) * (∑ i : Fin n, evalAt v (g.samplePt i)) - c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp only [evalAt_add, evalAt_const, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn']
  ring

private lemma log_integral_exp_add_const (v : DensityW1Inf) (c : ℝ) :
    Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt (v + TauCeti.W1p.const c) t)) =
      Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) + c := by
  have hpos : 0 < ∫ t in (0 : ℝ)..1, Real.exp (evalAt v t) := intervalIntegral_exp_pos v
  simp only [evalAt_add, evalAt_const, Real.exp_add, intervalIntegral.integral_mul_const]
  rw [Real.log_mul hpos.ne' (Real.exp_ne_zero c), Real.log_exp]

/-- Exact shift formula for `problemPObjective` under adding a constant function `c` when `n ≠ 0`
and `w` is continuous on `[0, 1]`. -/
theorem problemPObjective_add_const {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n) (α β : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1)) (v : DensityW1Inf) (c : ℝ) :
    problemPObjective g α β w (v + TauCeti.W1p.const c) =
      problemPObjective g α β w v +
        (α * β ^ 2 / (n : ℝ)) * (2 * c * (∫ t in (0 : ℝ)..1, (evalAt v t - w t)) + c ^ 2) := by
  have hint1 : IntervalIntegrable (fun t ↦ (evalAt v t - w t) ^ 2) volume 0 1 :=
    intervalIntegrable_sub_sq v hw
  have hint2 : IntervalIntegrable (fun t ↦ 2 * c * (evalAt v t - w t)) volume 0 1 :=
    (((continuousOn_evalAt v).sub hw).const_mul (2 * c)).intervalIntegrable_of_Icc zero_le_one
  have h4 : ∫ t in (0 : ℝ)..1, (evalAt (v + TauCeti.W1p.const c) t - w t) ^ 2 =
      (∫ t in (0 : ℝ)..1, (evalAt v t - w t) ^ 2) +
        2 * c * (∫ t in (0 : ℝ)..1, (evalAt v t - w t)) + c ^ 2 := by
    have hfun : (fun t ↦ (evalAt (v + TauCeti.W1p.const c) t - w t) ^ 2) =
        fun t ↦ ((evalAt v t - w t) ^ 2 + 2 * c * (evalAt v t - w t)) + c ^ 2 := by
      ext t; simp only [evalAt_add, evalAt_const]; ring
    rw [hfun, intervalIntegral.integral_add (hint1.add hint2) intervalIntegrable_const,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  rw [problemPObjective_def, problemPObjective_def, mean_evalAt_add_const hn g v c,
    log_integral_exp_add_const v c, h4]
  simp only [TauCeti.W1p.gradient_add_const]
  ring

/-- When `β = 0` and `n ≠ 0`, `problemPObjective` is invariant under adding any constant `c`. -/
theorem problemPObjective_add_const_of_beta_zero {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n) (α : ℝ)
    (w : ℝ → ℝ) (v : DensityW1Inf) (c : ℝ) :
    problemPObjective g α 0 w (v + TauCeti.W1p.const c) = problemPObjective g α 0 w v := by
  rw [problemPObjective_def, problemPObjective_def, mean_evalAt_add_const hn g v c,
    log_integral_exp_add_const v c]
  simp only [TauCeti.W1p.gradient_add_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_div]
  ring

/-- Admissibility predicate for Problem `(OCP)`: `x₁' = exp(x₂)` a.e. on `(0, 1)`,
`x₁(0) = 0`, `x₁(1) = 1`, and `x₂' = u` in `L^∞(0, 1)`. -/
@[expose] def IsOCPAdmissible (x₁ x₂ : DensityW1Inf) (u : DensityLInf) : Prop :=
  (∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
    TauCeti.W1p.gradient x₁ t = Real.exp (evalAt x₂ t)) ∧
    evalAt x₁ 0 = 0 ∧ evalAt x₁ 1 = 1 ∧ TauCeti.W1p.gradient x₂ = u

theorem isOCPAdmissible_def (x₁ x₂ : DensityW1Inf) (u : DensityLInf) :
    IsOCPAdmissible x₁ x₂ u =
      ((∀ᵐ t ∂MeasureTheory.volume.restrict densityDomain,
        TauCeti.W1p.gradient x₁ t = Real.exp (evalAt x₂ t)) ∧
        evalAt x₁ 0 = 0 ∧ evalAt x₁ 1 = 1 ∧ TauCeti.W1p.gradient x₂ = u) := rfl

/-- Objective functional of the optimal control formulation `(OCP)`. -/
@[expose] def ocpObjective {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₂ : DensityW1Inf) (u : DensityLInf) : ℝ :=
  -(1 / α) * (∑ i : Fin n, evalAt x₂ (g.samplePt i)) +
    (1 / 2) * (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt x₂ t - w t) ^ 2 + (u t) ^ 2))

theorem ocpObjective_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₂ : DensityW1Inf) (u : DensityLInf) :
    ocpObjective g α β w x₂ u =
      -(1 / α) * (∑ i : Fin n, evalAt x₂ (g.samplePt i)) +
        (1 / 2) * (∫ t in (0 : ℝ)..1, (β ^ 2 * (evalAt x₂ t - w t) ^ 2 + (u t) ^ 2)) := rfl

/-- Global optimality predicate for Problem `(OCP)`. -/
@[expose] def IsOCPSolution {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ : DensityW1Inf) (u : DensityLInf) : Prop :=
  IsOCPAdmissible x₁ x₂ u ∧
    ∀ y₁ y₂ : DensityW1Inf, ∀ q : DensityLInf,
      IsOCPAdmissible y₁ y₂ q → ocpObjective g α β w x₂ u ≤ ocpObjective g α β w y₂ q

theorem isOCPSolution_def {n : ℕ} (g : SampleGrid n) (α β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ : DensityW1Inf) (u : DensityLInf) :
    IsOCPSolution g α β w x₁ x₂ u =
      (IsOCPAdmissible x₁ x₂ u ∧
        ∀ y₁ y₂ : DensityW1Inf, ∀ q : DensityLInf,
          IsOCPAdmissible y₁ y₂ q → ocpObjective g α β w x₂ u ≤ ocpObjective g α β w y₂ q) := rfl

/-- Characterization of `(OCP)` admissibility via cumulative integration `x₁(t) = ∫₀ᵗ exp(x₂(τ)) dτ`
and the unit-integral normalization constraint on `x₂`. -/
theorem isOCPAdmissible_iff_evalAt (x₁ x₂ : DensityW1Inf) (u : DensityLInf) :
    IsOCPAdmissible x₁ x₂ u ↔
      (∀ t ∈ Set.Icc (0 : ℝ) 1, evalAt x₁ t = ∫ τ in (0 : ℝ)..t, Real.exp (evalAt x₂ τ)) ∧
        HasUnitExpIntegral (evalAt x₂) ∧ TauCeti.W1p.gradient x₂ = u := by
  constructor
  · rintro ⟨hgrad, h0, h1, hu⟩
    have haeIoc : ∀ᵐ τ ∂volume.restrict (Set.Ioc (0 : ℝ) 1),
        TauCeti.W1p.gradient x₁ τ = Real.exp (evalAt x₂ τ) := by
      rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc.symm]; exact hgrad
    have hfun : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        evalAt x₁ t = ∫ τ in (0 : ℝ)..t, Real.exp (evalAt x₂ τ) := by
      intro t ht
      have hftc := integral_gradient_eq_evalAt_sub x₁ (Set.left_mem_Icc.2 zero_le_one) ht
      rw [h0, sub_zero] at hftc
      rw [← hftc]
      refine intervalIntegral.integral_congr_ae ?_
      have hae' := ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) haeIoc
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hae'
      filter_upwards [hae'] with τ hτ hmem
      exact hτ (Set.uIoc_of_le ht.1 ▸ hmem)
    exact ⟨hfun, by rw [hasUnitExpIntegral_iff, ← hfun 1 (Set.right_mem_Icc.2 zero_le_one), h1],
      hu⟩
  · rintro ⟨hfun, hunit, hu⟩
    refine ⟨?_, ?_, ?_, hu⟩
    · have hcont : Continuous (fun τ ↦ Real.exp (evalAt x₂ τ)) :=
        Real.continuous_exp.comp (continuous_evalAt x₂)
      change ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
      filter_upwards [ae_restrict_hasDerivAt_evalAt x₁,
        ae_restrict_mem measurableSet_Ioo] with t ht hmem
      have heq : evalAt x₁ =ᶠ[nhds t] fun s ↦ ∫ τ in (0 : ℝ)..s, Real.exp (evalAt x₂ τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hmem] with s hs
        exact hfun s (Set.Ioo_subset_Icc_self hs)
      have hd1 := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
        (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt
      exact ht.unique ((heq.hasDerivAt_iff).mpr hd1)
    · simpa only [intervalIntegral.integral_same] using hfun 0 (Set.left_mem_Icc.2 zero_le_one)
    · rw [hfun 1 (Set.right_mem_Icc.2 zero_le_one), hasUnitExpIntegral_iff.mp hunit]

/-- Every `x₂ ∈ W^{1,∞}(0, 1)` satisfying `∫₀¹ exp(x₂) = 1` admits a cumulative-density state
`x₁ ∈ W^{1,∞}(0, 1)` making `(x₁, x₂, x₂')` admissible for Problem `(OCP)`. -/
theorem exists_x1_isOCPAdmissible_of_hasUnitExpIntegral {x₂ : DensityW1Inf}
    (hx₂ : HasUnitExpIntegral (evalAt x₂)) :
    ∃ x₁ : DensityW1Inf, IsOCPAdmissible x₁ x₂ (TauCeti.W1p.gradient x₂) := by
  let f : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, Real.exp (evalAt x₂ τ)
  have hcont : Continuous (fun τ ↦ Real.exp (evalAt x₂ τ)) :=
    Real.continuous_exp.comp (continuous_evalAt x₂)
  have hac : AbsolutelyContinuousOnInterval f 0 1 :=
    (hcont.intervalIntegrable 0 1).absolutelyContinuousOnInterval_intervalIntegral'
      Set.left_mem_uIcc
  have hderiv : ∀ t : ℝ, deriv f t = Real.exp (evalAt x₂ t) := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt).deriv
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hcont).isBounded.exists_norm_le
  have hm : AEStronglyMeasurable (deriv f) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show deriv f = fun t ↦ Real.exp (evalAt x₂ t) from funext hderiv]
    exact hcont.aestronglyMeasurable
  have hdf : MeasureTheory.MemLp (deriv f) ⊤ (volume.restrict densityDomain) := by
    change MeasureTheory.MemLp (deriv f) ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1))
    refine MeasureTheory.memLp_top_of_bound hm C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [hderiv t]
    exact hC _ ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
  exact ⟨ofAbsContLInf hac hdf, (isOCPAdmissible_iff_evalAt _ _ _).2
    ⟨fun _ ht ↦ evalAt_ofAbsContLInf hac hdf ht, hx₂, rfl⟩⟩

/-- Exact equivalence between `ocpObjective` and `halfScaledProblemPObjective` for normalized
states `v`. -/
theorem ocpObjective_eq_halfScaled_problemPObjective {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n)
    {α : ℝ} (hα : α ≠ 0) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1))
    {v : DensityW1Inf} (hv : HasUnitExpIntegral (evalAt v)) :
    ocpObjective g α β w v (TauCeti.W1p.gradient v) =
      ((n : ℝ) / α) * halfScaledProblemPObjective g α β w v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hlog : Real.log (∫ t in (0 : ℝ)..1, Real.exp (evalAt v t)) = 0 := by
    rw [hasUnitExpIntegral_iff.mp hv, Real.log_one]
  have hint1 : IntervalIntegrable (fun t ↦ β ^ 2 * (evalAt v t - w t) ^ 2) volume 0 1 :=
    (intervalIntegrable_sub_sq v hw).const_mul (β ^ 2)
  rw [ocpObjective_def, halfScaledProblemPObjective_def, hlog,
    intervalIntegral.integral_add hint1 (intervalIntegrable_sq_gradient v),
    intervalIntegral.integral_const_mul]
  set S : ℝ := ∑ i : Fin n, evalAt v (g.samplePt i)
  set I₁ : ℝ := ∫ t in (0 : ℝ)..1, (TauCeti.W1p.gradient v t) ^ 2
  set I₂ : ℝ := ∫ t in (0 : ℝ)..1, (evalAt v t - w t) ^ 2
  field_simp [hn', hα]
  ring

/-- Exact equivalence between `((n : ℝ) / (2 * α)) * problemPObjective g α β w v` and
`ocpObjective g (2 * α) β w v (gradient v)` for normalized states `v`. -/
theorem half_ocpObjective_eq_problemPObjective {n : ℕ} (hn : n ≠ 0) (g : SampleGrid n)
    {α : ℝ} (hα : α ≠ 0) (β : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 1))
    {v : DensityW1Inf} (hv : HasUnitExpIntegral (evalAt v)) :
    ((n : ℝ) / (2 * α)) * problemPObjective g α β w v =
      ocpObjective g (2 * α) β w v (TauCeti.W1p.gradient v) := by
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have hhalf : problemPObjective g α β w v = halfScaledProblemPObjective g (2 * α) β w v := by
    rw [halfScaledProblemPObjective_eq_problemPObjective, mul_div_cancel_left₀ α two_ne_zero]
  rw [hhalf, ocpObjective_eq_halfScaled_problemPObjective hn g h2α β hw hv]

/-- Non-vacuity witness: `(intervalCoord, 0, 0)` is admissible for Problem `(OCP)`. -/
theorem isOCPAdmissible_zero :
    IsOCPAdmissible (TauCeti.W1p.intervalCoord (a := 0) (b := 1) (p := ⊤)) 0 0 := by
  rw [isOCPAdmissible_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [TauCeti.W1p.gradient_intervalCoord (a := 0) (b := 1) (p := ⊤)] with t ht
    simp [ht]
  · simpa only [evalAt_def, evalRep_def, Set.projIcc_left] using
      TauCeti.W1p.intervalRepresentativeL_intervalCoord (p := ⊤) zero_lt_one
        ⟨0, Set.left_mem_Icc.2 zero_le_one⟩
  · simpa only [evalAt_def, evalRep_def, Set.projIcc_right] using
      TauCeti.W1p.intervalRepresentativeL_intervalCoord (p := ⊤) zero_lt_one
        ⟨1, Set.right_mem_Icc.2 zero_le_one⟩
  · rw [← TauCeti.W1p.gradientL_apply, map_zero]

/-! ### 5. Multistage Rescaling and Hamiltonians -/

namespace SampleGrid

variable {n : ℕ}

/-- Affine stage-to-global time map `t = t_{i-1} + s τ_i` from `[0, 1]` onto `[t_{i-1}, t_i]`. -/
@[expose] def stageTime (g : SampleGrid n) (i : Fin (n + 1)) (s : ℝ) : ℝ :=
  g.pts i.castSucc + s * g.stageDuration i

theorem stageTime_def (g : SampleGrid n) (i : Fin (n + 1)) (s : ℝ) :
    g.stageTime i s = g.pts i.castSucc + s * g.stageDuration i := rfl

/-- Affine global-to-stage coordinate map `s = (t - t_{i-1}) / τ_i` from `[t_{i-1}, t_i]` onto
`[0, 1]`. -/
@[expose] def stageCoord (g : SampleGrid n) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  (t - g.pts i.castSucc) / g.stageDuration i

theorem stageCoord_def (g : SampleGrid n) (i : Fin (n + 1)) (t : ℝ) :
    g.stageCoord i t = (t - g.pts i.castSucc) / g.stageDuration i := rfl

@[simp, grind =] theorem stageTime_zero (g : SampleGrid n) (i : Fin (n + 1)) :
    g.stageTime i 0 = g.pts i.castSucc := by simp [stageTime_def]

@[simp, grind =] theorem stageTime_one (g : SampleGrid n) (i : Fin (n + 1)) :
    g.stageTime i 1 = g.pts i.succ := by simp [stageTime_def, stageDuration_def]

@[simp, grind =] theorem stageCoord_left (g : SampleGrid n) (i : Fin (n + 1)) :
    g.stageCoord i (g.pts i.castSucc) = 0 := by simp [stageCoord_def]

@[simp, grind =] theorem stageCoord_right (g : SampleGrid n) (i : Fin (n + 1)) :
    g.stageCoord i (g.pts i.succ) = 1 := by
  rw [stageCoord_def, ← stageDuration_def, div_self (g.stageDuration_ne_zero i)]

@[simp, grind =] theorem stageCoord_stageTime (g : SampleGrid n) (i : Fin (n + 1)) (s : ℝ) :
    g.stageCoord i (g.stageTime i s) = s := by
  rw [stageCoord_def, stageTime_def, add_sub_cancel_left,
    mul_div_cancel_right₀ s (g.stageDuration_ne_zero i)]

@[simp, grind =] theorem stageTime_stageCoord (g : SampleGrid n) (i : Fin (n + 1)) (t : ℝ) :
    g.stageTime i (g.stageCoord i t) = t := by
  rw [stageTime_def, stageCoord_def, div_mul_cancel₀ _ (g.stageDuration_ne_zero i), add_sub_cancel]

/-- `stageTime g i` is strictly increasing. -/
theorem strictMono_stageTime (g : SampleGrid n) (i : Fin (n + 1)) :
    StrictMono (g.stageTime i) := fun _ _ hab ↦ by
  rw [stageTime_def, stageTime_def]
  have hpos := g.stageDuration_pos i
  gcongr

/-- `stageTime g i` is continuous on `ℝ`. -/
theorem continuous_stageTime (g : SampleGrid n) (i : Fin (n + 1)) :
    Continuous (g.stageTime i) := by
  unfold stageTime; fun_prop

/-- Derivative of `stageTime g i` is the constant stage duration `τ_i`. -/
theorem hasDerivAt_stageTime (g : SampleGrid n) (i : Fin (n + 1)) (s : ℝ) :
    HasDerivAt (g.stageTime i) (g.stageDuration i) s := by
  rw [show g.stageTime i = fun x ↦ g.pts i.castSucc + x * g.stageDuration i from
    funext (g.stageTime_def i)]
  simpa only [one_mul, id_eq] using ((hasDerivAt_id s).mul_const (g.stageDuration i)).const_add
    (g.pts i.castSucc)

/-- Derivative of `stageCoord g i` is `(τ_i)⁻¹`. -/
theorem hasDerivAt_stageCoord (g : SampleGrid n) (i : Fin (n + 1)) (t : ℝ) :
    HasDerivAt (g.stageCoord i) (g.stageDuration i)⁻¹ t := by
  rw [show g.stageCoord i = fun x ↦ (x - g.pts i.castSucc) / g.stageDuration i from
    funext (g.stageCoord_def i)]
  simpa [one_div] using ((hasDerivAt_id t).sub_const (g.pts i.castSucc)).div_const _

/-- `stageTime g i s ∈ [t_i, t_{i+1}]` if and only if `s ∈ [0, 1]`. -/
theorem stageTime_mem_Icc_iff (g : SampleGrid n) (i : Fin (n + 1)) (s : ℝ) :
    g.stageTime i s ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ) ↔ s ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← g.stageTime_zero i, ← g.stageTime_one i]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(g.strictMono_stageTime i).le_iff_le.mp h0,
    (g.strictMono_stageTime i).le_iff_le.mp h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨(g.strictMono_stageTime i).monotone h0,
      (g.strictMono_stageTime i).monotone h1⟩⟩

/-- `stageTime g i s ∈ (t_i, t_{i+1})` if and only if `s ∈ (0, 1)`. -/
theorem stageTime_mem_Ioo_iff (g : SampleGrid n) (i : Fin (n + 1)) (s : ℝ) :
    g.stageTime i s ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ) ↔ s ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [← g.stageTime_zero i, ← g.stageTime_one i]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨(g.strictMono_stageTime i).lt_iff_lt.mp h0,
    (g.strictMono_stageTime i).lt_iff_lt.mp h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨g.strictMono_stageTime i h0, g.strictMono_stageTime i h1⟩⟩

/-- `stageCoord g i t ∈ [0, 1]` if and only if `t ∈ [t_i, t_{i+1}]`. -/
theorem stageCoord_mem_Icc_iff (g : SampleGrid n) (i : Fin (n + 1)) (t : ℝ) :
    g.stageCoord i t ∈ Set.Icc (0 : ℝ) 1 ↔
      t ∈ Set.Icc (g.pts i.castSucc) (g.pts i.succ) := by
  rw [← g.stageTime_mem_Icc_iff i (g.stageCoord i t), g.stageTime_stageCoord]

/-- `stageCoord g i t ∈ (0, 1)` if and only if `t ∈ (t_i, t_{i+1})`. -/
theorem stageCoord_mem_Ioo_iff (g : SampleGrid n) (i : Fin (n + 1)) (t : ℝ) :
    g.stageCoord i t ∈ Set.Ioo (0 : ℝ) 1 ↔
      t ∈ Set.Ioo (g.pts i.castSucc) (g.pts i.succ) := by
  rw [← g.stageTime_mem_Ioo_iff i (g.stageCoord i t), g.stageTime_stageCoord]

/-- `stageTime g i` maps `[0, 1]` into `[0, 1]`. -/
theorem stageTime_mem_Icc_unit (g : SampleGrid n) (i : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : g.stageTime i s ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2
    ((g.stageTime_mem_Icc_iff i s).mpr hs)

/-- `stageTime g i` maps `(0, 1)` into `(0, 1)`. -/
theorem stageTime_mem_Ioo_unit (g : SampleGrid n) (i : Fin (n + 1)) {s : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) : g.stageTime i s ∈ Set.Ioo (0 : ℝ) 1 :=
  Set.Ioo_subset_Ioo (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2
    ((g.stageTime_mem_Ioo_iff i s).mpr hs)

end SampleGrid

private lemma quasiMeasurePreserving_stageTime {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) :
    MeasureTheory.QuasiMeasurePreserving (g.stageTime i) volume volume := by
  have hfun : g.stageTime i = fun s ↦ g.stageDuration i * s + g.pts i.castSucc := by
    ext s; rw [SampleGrid.stageTime_def]; ring
  refine ⟨(g.continuous_stageTime i).measurable.aemeasurable, ?_⟩
  rw [hfun, TauCeti.map_volume_mul_add (g.stageDuration_ne_zero i) (g.pts i.castSucc)]
  exact MeasureTheory.Measure.AbsolutelyContinuous.rfl.smul_left _

private lemma ae_restrict_comp_stageTime {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P t) :
    ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), P (g.stageTime i s) := by
  rw [ae_restrict_iff' measurableSet_Ioo] at hP ⊢
  filter_upwards [(quasiMeasurePreserving_stageTime g i).ae hP] with s hs hmem
  exact hs (g.stageTime_mem_Ioo_unit i hmem)

private lemma ac_stageRescale {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (v : DensityW1Inf) :
    AbsolutelyContinuousOnInterval (fun s ↦ evalAt v (g.stageTime i s)) 0 1 := by
  have hsub : Set.uIcc (g.pts i.castSucc) (g.pts i.succ) ⊆ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le (g.strictMono i.castSucc_lt_succ).le,
      Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc (g.pts_mem_Icc i.castSucc).1 (g.pts_mem_Icc i.succ).2
  have ha : g.stageDuration i * 0 + g.pts i.castSucc = g.pts i.castSucc := by ring
  have hb : g.stageDuration i * 1 + g.pts i.castSucc = g.pts i.succ := by
    rw [mul_one, SampleGrid.stageDuration_def]; ring
  have hac_stage : AbsolutelyContinuousOnInterval (evalAt v)
      (g.stageDuration i * 0 + g.pts i.castSucc)
      (g.stageDuration i * 1 + g.pts i.castSucc) := by
    rw [ha, hb]; exact (absolutelyContinuousOnInterval_evalAt v).mono hsub
  have hfun : (fun s ↦ evalAt v (g.stageTime i s)) =
      fun s ↦ evalAt v (g.stageDuration i * s + g.pts i.castSucc) := by
    ext s; rw [SampleGrid.stageTime_def]; ring_nf
  rw [hfun]
  exact hac_stage.comp_mul_add

private lemma memLp_deriv_stageRescale {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    (v : DensityW1Inf) :
    MeasureTheory.MemLp (deriv (fun s ↦ evalAt v (g.stageTime i s))) ⊤
      (volume.restrict densityDomain) := by
  have hm : AEStronglyMeasurable (deriv (fun s ↦ evalAt v (g.stageTime i s)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (ac_stageRescale g i v).intervalIntegrable_deriv).aestronglyMeasurable.mono_set
      Set.Ioo_subset_Ioc_self
  have h_ae : ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      HasDerivAt (fun s ↦ evalAt v (g.stageTime i s))
        (g.stageDuration i * TauCeti.W1p.gradient v (g.stageTime i s)) s := by
    filter_upwards [ae_restrict_comp_stageTime g i (ae_restrict_hasDerivAt_evalAt v)] with s hs
    simpa only [Function.comp_def, mul_comm] using hs.comp s (g.hasDerivAt_stageTime i s)
  have hbdd := ae_restrict_comp_stageTime g i
    (MeasureTheory.Lp.ae_norm_le_norm_top (TauCeti.W1p.gradient v))
  change MeasureTheory.MemLp (deriv (fun s ↦ evalAt v (g.stageTime i s))) ⊤
    (volume.restrict (Set.Ioo (0 : ℝ) 1))
  refine MeasureTheory.memLp_top_of_bound hm (g.stageDuration i * ‖TauCeti.W1p.gradient v‖) ?_
  filter_upwards [h_ae, hbdd] with s hds hnb
  rw [hds.deriv, norm_mul, Real.norm_eq_abs, abs_of_pos (g.stageDuration_pos i)]
  exact mul_le_mul_of_nonneg_left hnb (g.stageDuration_pos i).le

/-- Rescale `v ∈ W^{1,∞}(0, 1)` onto stage `i` (`[t_i, t_{i+1}] ↦ [0, 1]`). -/
def stageRescaleW1Inf {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    (v : DensityW1Inf) : DensityW1Inf :=
  ofAbsContLInf (ac_stageRescale g i v) (memLp_deriv_stageRescale g i v)

/-- The continuous representative of `stageRescaleW1Inf g i v` at `s ∈ [0, 1]` equals
`evalAt v (g.stageTime i s)`. -/
theorem evalAt_stageRescaleW1Inf {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (v : DensityW1Inf)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    evalAt (stageRescaleW1Inf g i v) s = evalAt v (g.stageTime i s) := by
  exact evalAt_ofAbsContLInf (ac_stageRescale g i v) (memLp_deriv_stageRescale g i v) hs

/-- The weak gradient of `stageRescaleW1Inf g i v` equals `τ_i * (gradient v) (g.stageTime i s)`
almost everywhere on `(0, 1)`. -/
theorem gradient_stageRescaleW1Inf_ae {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1))
    (v : DensityW1Inf) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict densityDomain,
      TauCeti.W1p.gradient (stageRescaleW1Inf g i v) s =
        g.stageDuration i * TauCeti.W1p.gradient v (g.stageTime i s) := by
  change ∀ᵐ s ∂volume.restrict (Set.Ioo (0 : ℝ) 1), _
  have hgrad_ae : ⇑(TauCeti.W1p.gradient (stageRescaleW1Inf g i v)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (fun s ↦ evalAt v (g.stageTime i s)) :=
    gradient_ofAbsContLInf_ae (ac_stageRescale g i v) (memLp_deriv_stageRescale g i v)
  filter_upwards [hgrad_ae,
    ae_restrict_comp_stageTime g i (ae_restrict_hasDerivAt_evalAt v)] with s hgrad hs
  rw [hgrad]
  simpa only [Function.comp_def, mul_comm] using (hs.comp s (g.hasDerivAt_stageTime i s)).deriv

/-- Junction continuity across adjacent stages `y^{[i]}(1) = y^{[i+1]}(0)` for `i : Fin n`. -/
@[expose] def HasStageContinuity {n : ℕ} (y : Fin (n + 1) → DensityW1Inf) : Prop :=
  ∀ i : Fin n, evalAt (y i.castSucc) 1 = evalAt (y i.succ) 0

theorem hasStageContinuity_def {n : ℕ} (y : Fin (n + 1) → DensityW1Inf) :
    HasStageContinuity y = ∀ i : Fin n, evalAt (y i.castSucc) 1 = evalAt (y i.succ) 0 := rfl

@[simp, grind =] theorem hasStageContinuity_iff {n : ℕ} {y : Fin (n + 1) → DensityW1Inf} :
    HasStageContinuity y ↔ ∀ i : Fin n, evalAt (y i.castSucc) 1 = evalAt (y i.succ) 0 := Iff.rfl

/-- Rescaling a single `v ∈ W^{1,∞}(0, 1)` across the grid satisfies stage continuity. -/
theorem hasStageContinuity_stageRescaleW1Inf {n : ℕ} (g : SampleGrid n) (v : DensityW1Inf) :
    HasStageContinuity (fun i ↦ stageRescaleW1Inf g i v) := by
  intro i
  rw [evalAt_stageRescaleW1Inf g i.castSucc v (Set.right_mem_Icc.2 zero_le_one),
    evalAt_stageRescaleW1Inf g i.succ v (Set.left_mem_Icc.2 zero_le_one),
    g.stageTime_one, g.stageTime_zero, Fin.succ_castSucc]

/-- Unscaled Pontryagin Hamiltonian `H(x₁, x₂, u, λ₀, λ₁, λ₂, t)` for Problem `(OCP)`. -/
@[expose] def unscaledHamiltonian (β : ℝ) (w : ℝ → ℝ) (_x₁ x₂ u lam₀ lam₁ lam₂ t : ℝ) : ℝ :=
  (1 / 2) * lam₀ * (β ^ 2 * (x₂ - w t) ^ 2 + u ^ 2) + lam₁ * Real.exp x₂ + lam₂ * u

theorem unscaledHamiltonian_def (β : ℝ) (w : ℝ → ℝ) (x₁ x₂ u lam₀ lam₁ lam₂ t : ℝ) :
    unscaledHamiltonian β w x₁ x₂ u lam₀ lam₁ lam₂ t =
      (1 / 2) * lam₀ * (β ^ 2 * (x₂ - w t) ^ 2 + u ^ 2) + lam₁ * Real.exp x₂ + lam₂ * u := rfl

/-- Rescaled stage-`i` Hamiltonian `H^{[i]}(x₁, x₂, u, λ₀, λ₁, λ₂, s)` incorporating the
stage-duration factor `τ_i` and global time `stageTime g i s`. -/
@[expose] def stageHamiltonian {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ u lam₀ lam₁ lam₂ s : ℝ) : ℝ :=
  g.stageDuration i * unscaledHamiltonian β w x₁ x₂ u lam₀ lam₁ lam₂ (g.stageTime i s)

theorem stageHamiltonian_def {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ u lam₀ lam₁ lam₂ s : ℝ) :
    stageHamiltonian g i β w x₁ x₂ u lam₀ lam₁ lam₂ s =
      g.stageDuration i * unscaledHamiltonian β w x₁ x₂ u lam₀ lam₁ lam₂ (g.stageTime i s) := rfl

/-- Partial derivative of `unscaledHamiltonian` with respect to `x₁` is `0`. -/
theorem hasDerivAt_unscaledHamiltonian_x1 (β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ u lam₀ lam₁ lam₂ t : ℝ) :
    HasDerivAt (fun z ↦ unscaledHamiltonian β w z x₂ u lam₀ lam₁ lam₂ t) 0 x₁ := by
  simpa only [unscaledHamiltonian_def] using hasDerivAt_const x₁ _

/-- Partial derivative of `unscaledHamiltonian` with respect to `x₂`. -/
theorem hasDerivAt_unscaledHamiltonian_x2 (β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ u lam₀ lam₁ lam₂ t : ℝ) :
    HasDerivAt (fun z ↦ unscaledHamiltonian β w x₁ z u lam₀ lam₁ lam₂ t)
      (lam₀ * β ^ 2 * (x₂ - w t) + lam₁ * Real.exp x₂) x₂ := by
  have h1 := ((((hasDerivAt_id x₂).sub_const (w t)).pow 2).const_mul (β ^ 2)).add_const
    (u ^ 2) |>.const_mul ((1 / 2) * lam₀)
  have h2 := (Real.hasDerivAt_exp x₂).const_mul lam₁
  have h3 := (h1.add h2).add_const (lam₂ * u)
  rw [show (fun z ↦ unscaledHamiltonian β w x₁ z u lam₀ lam₁ lam₂ t) =
      fun z ↦ ((1 / 2) * lam₀ * (β ^ 2 * ((id z - w t) ^ 2) + u ^ 2) + lam₁ * Real.exp z) +
        lam₂ * u from funext fun z ↦ unscaledHamiltonian_def β w x₁ z u lam₀ lam₁ lam₂ t]
  exact h3.congr_deriv (by
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring)

/-- Partial derivative of `unscaledHamiltonian` with respect to `u`. -/
theorem hasDerivAt_unscaledHamiltonian_u (β : ℝ) (w : ℝ → ℝ)
    (x₁ x₂ u lam₀ lam₁ lam₂ t : ℝ) :
    HasDerivAt (fun z ↦ unscaledHamiltonian β w x₁ x₂ z lam₀ lam₁ lam₂ t)
      (lam₀ * u + lam₂) u := by
  have h1 := (((hasDerivAt_id u).pow 2).const_add (β ^ 2 * (x₂ - w t) ^ 2)).const_mul
    ((1 / 2) * lam₀)
  have h2 := (hasDerivAt_id u).const_mul lam₂
  have h3 := (h1.add_const (lam₁ * Real.exp x₂)).add h2
  rw [show (fun z ↦ unscaledHamiltonian β w x₁ x₂ z lam₀ lam₁ lam₂ t) =
      fun z ↦ ((1 / 2) * lam₀ * (β ^ 2 * (x₂ - w t) ^ 2 + (id z) ^ 2) + lam₁ * Real.exp x₂) +
        lam₂ * id z from funext fun z ↦ unscaledHamiltonian_def β w x₁ x₂ z lam₀ lam₁ lam₂ t]
  exact h3.congr_deriv (by
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring)

/-- Partial derivative of `stageHamiltonian` with respect to `x₁` is `0`. -/
theorem hasDerivAt_stageHamiltonian_x1 {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (β : ℝ)
    (w : ℝ → ℝ) (x₁ x₂ u lam₀ lam₁ lam₂ s : ℝ) :
    HasDerivAt (fun z ↦ stageHamiltonian g i β w z x₂ u lam₀ lam₁ lam₂ s) 0 x₁ := by
  simpa only [stageHamiltonian_def, mul_zero] using
    (hasDerivAt_unscaledHamiltonian_x1 β w x₁ x₂ u lam₀ lam₁ lam₂ (g.stageTime i s)).const_mul
      (g.stageDuration i)

/-- Partial derivative of `stageHamiltonian` with respect to `x₂`. -/
theorem hasDerivAt_stageHamiltonian_x2 {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (β : ℝ)
    (w : ℝ → ℝ) (x₁ x₂ u lam₀ lam₁ lam₂ s : ℝ) :
    HasDerivAt (fun z ↦ stageHamiltonian g i β w x₁ z u lam₀ lam₁ lam₂ s)
      (g.stageDuration i * (lam₀ * β ^ 2 * (x₂ - w (g.stageTime i s)) + lam₁ * Real.exp x₂))
      x₂ :=
  (hasDerivAt_unscaledHamiltonian_x2 β w x₁ x₂ u lam₀ lam₁ lam₂ (g.stageTime i s)).const_mul
    (g.stageDuration i)

/-- Partial derivative of `stageHamiltonian` with respect to `u`. -/
theorem hasDerivAt_stageHamiltonian_u {n : ℕ} (g : SampleGrid n) (i : Fin (n + 1)) (β : ℝ)
    (w : ℝ → ℝ) (x₁ x₂ u lam₀ lam₁ lam₂ s : ℝ) :
    HasDerivAt (fun z ↦ stageHamiltonian g i β w x₁ x₂ z lam₀ lam₁ lam₂ s)
      (g.stageDuration i * (lam₀ * u + lam₂)) u :=
  (hasDerivAt_unscaledHamiltonian_u β w x₁ x₂ u lam₀ lam₁ lam₂ (g.stageTime i s)).const_mul
    (g.stageDuration i)

end Papers.arxiv_2510_00835
