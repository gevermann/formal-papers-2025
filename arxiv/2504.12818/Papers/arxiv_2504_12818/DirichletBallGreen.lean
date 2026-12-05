module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Ivanov, "An etude on a
   renormalization", arXiv:2504.12818, https://arxiv.org/abs/2504.12818, DOI:
   https://doi.org/10.1142/S0219025725500092. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.PDE.GreenFunction.Ball
public import TauCeti.Analysis.PDE.GreenFunction.Planar
public import TauCeti.Analysis.PDE.Spectrum.Basic

import PaperLib.Analysis.PDE.DirichletGreen.BallBenchmark
import PaperLib.Analysis.PDE.DirichletGreen.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gradient
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Dirichlet Green Kernel and Solution Operator on the Unit Ball

Canonical Dirichlet Green's kernel `unitBallGreenKernel n` on the `n`-dimensional unit ball
`B ⊂ ℝ^n` (`n ≥ 2`) for A. V. Ivanov's *An etude on a renormalization* (`arXiv:2504.12818`,
Example 1 `\label{34-e-7}`, `34_eng.tex:123-144`), built from `TauCeti.planarGreenKernel` (`n = 2`)
and `TauCeti.ballGreenKernel` (`n ≥ 3`).

## Main declarations

- `Papers.arxiv_2504_12818.euclidFin2EquivComplex`: canonical measure-preserving linear isometry
  `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`.
- `Papers.arxiv_2504_12818.unitBallOpens`, `unitBallGreenKernel`: unit-ball domain and Dirichlet
  Green's kernel for all `n ≥ 2`.
- `Papers.arxiv_2504_12818.unitBallGreenKernel_two_near_diag_tendsto`,
  `unitBallGreenKernel_ge_three_near_diag_tendsto`, `tendsto_unitBallGreenKernel_atTop`:
  near-diagonal asymptotics (`-(2π)⁻¹ ln |x - y|` for `n = 2`, `c_n |x - y|^{2-n}` for `n ≥ 3`)
  and interior diagonal blow-up.
- `Papers.arxiv_2504_12818.unitBallGreenOp`, `unitBallGreenOp_eq_dirichletSolutionOperator`:
  the `L²(B)` integral operator of `unitBallGreenKernel n`, proved equal to the PDE weak solution
  operator `TauCeti.PDE.dirichletSolutionOperator` for all `n ≥ 2`.
- `Papers.arxiv_2504_12818.unitBallGreenKernel_memLp_two_prod`: Hilbert–Schmidt `L²(B × B)`
  integrability of `unitBallGreenKernel n` for `n = 2, 3`.
-/

noncomputable section

namespace Papers.arxiv_2504_12818

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Convolution Distributions ENNReal InnerProductSpace NNReal RealInnerProductSpace
  Topology

public section

/-! ### Unit-ball domain and 2D Euclidean–Complex identification -/

/-- The open Euclidean unit ball `ball 0 1 ⊂ ℝ^n` as a bundled `Opens` set. -/
abbrev unitBallOpens (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem coe_unitBallOpens (n : ℕ) :
    (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball 0 1 := rfl

/-- On `EuclideanSpace ℝ (Fin n)` with `1 ≤ n`, restricting Lebesgue measure to the closed unit
ball equals restricting it to the open unit ball (`volume (sphere 0 1) = 0`). -/
theorem volume_restrict_closedBall_eq_ball {n : ℕ} (hn : 1 ≤ n) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.closedBall 0 1) =
      volume.restrict (Metric.ball 0 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hdiff : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.sphere 0 1 := by
    ext x
    simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, Metric.mem_ball,
      Metric.mem_sphere, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hsph : (volume : Measure (EuclideanSpace ℝ (Fin n))) (Metric.sphere 0 1) = 0 :=
    Measure.addHaar_sphere volume 0 1
  refine Measure.restrict_congr_set ?_
  rw [ae_eq_set]
  refine ⟨by rw [hdiff]; exact hsph, ?_⟩
  rw [Set.sdiff_eq_empty.mpr Metric.ball_subset_closedBall, measure_empty]

/-- Canonical ℝ-linear isometry equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℂ`. -/
@[expose] def euclidFin2EquivComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    apply Complex.ext <;> simp
  map_add' x y := by
    apply Complex.ext <;> simp
  map_smul' c x := by
    apply Complex.ext <;> simp
  norm_map' x := by
    have hnorm : ‖(x 0 : ℂ) + (x 1 : ℂ) * Complex.I‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hnormE : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hnorm.trans hnormE.symm)

@[simp]
theorem euclidFin2EquivComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    euclidFin2EquivComplex x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := rfl

@[simp]
theorem euclidFin2EquivComplex_symm_apply (z : ℂ) :
    euclidFin2EquivComplex.symm z = WithLp.toLp 2 ![z.re, z.im] := rfl

theorem euclidFin2EquivComplex_measurePreserving :
    MeasurePreserving euclidFin2EquivComplex volume volume := by
  have heq : (euclidFin2EquivComplex : EuclideanSpace ℝ (Fin 2) → ℂ) =
      Complex.measurableEquivPi.symm ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm := by
    ext x
    simp [Complex.measurableEquivPi_symm_apply, euclidFin2EquivComplex_apply]
  rw [heq]
  exact Complex.volume_preserving_equiv_pi.symm.comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

theorem euclidFin2EquivComplex_symm_measurePreserving :
    MeasurePreserving euclidFin2EquivComplex.symm volume volume :=
  MeasurePreserving.symm euclidFin2EquivComplex.toHomeomorph.toMeasurableEquiv
    euclidFin2EquivComplex_measurePreserving

/-! ### Dirichlet Green kernel on the `n`-dimensional unit ball (`n ≥ 2`) -/

/-- Canonical Dirichlet Green kernel of `-Δ` on the unit ball `B ⊂ ℝ^n`: `TauCeti.planarGreenKernel`
for `n = 2` (via `euclidFin2EquivComplex`) and `TauCeti.ballGreenKernel n` for `n ≥ 3`. -/
@[expose] def unitBallGreenKernel (n : ℕ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
  match n with
  | 2 => fun x y ↦ TauCeti.planarGreenKernel (euclidFin2EquivComplex x) (euclidFin2EquivComplex y)
  | m => fun x y ↦ TauCeti.ballGreenKernel m x y

@[simp]
theorem unitBallGreenKernel_two (x y : EuclideanSpace ℝ (Fin 2)) :
    unitBallGreenKernel 2 x y =
      TauCeti.planarGreenKernel (euclidFin2EquivComplex x) (euclidFin2EquivComplex y) := rfl

theorem unitBallGreenKernel_of_ne_two {n : ℕ} (hn : n ≠ 2) (x y : EuclideanSpace ℝ (Fin n)) :
    unitBallGreenKernel n x y = TauCeti.ballGreenKernel n x y := by
  cases n with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd rfl hn
      | succ l => rfl

private lemma planarGreenKernel_comm (a z : ℂ) :
    TauCeti.planarGreenKernel a z = TauCeti.planarGreenKernel z a := by
  rw [TauCeti.planarGreenKernel_def, TauCeti.planarGreenKernel_def,
    TauCeti.planarNewtonianKernel_sub_comm z a]
  congr 1
  apply TauCeti.planarNewtonianKernel_eq_of_norm_eq
  calc ‖1 - starRingEnd ℂ a * z‖ = ‖starRingEnd ℂ (1 - starRingEnd ℂ a * z)‖ :=
      (Complex.norm_conj _).symm
    _ = ‖1 - starRingEnd ℂ z * a‖ := by simp [map_sub, map_mul, mul_comm]

theorem unitBallGreenKernel_comm (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    unitBallGreenKernel n x y = unitBallGreenKernel n y x := by
  by_cases hn : n = 2
  · subst hn; simp [planarGreenKernel_comm]
  · simp [unitBallGreenKernel_of_ne_two hn, TauCeti.ballGreenKernel_comm]

theorem unitBallGreenKernel_pos {n : ℕ} (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    0 < unitBallGreenKernel n x y := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [unitBallGreenKernel_two]
    exact TauCeti.planarGreenKernel_pos (by rwa [euclidFin2EquivComplex.norm_map])
      (by rwa [euclidFin2EquivComplex.norm_map])
      (fun h ↦ hxy (euclidFin2EquivComplex.injective h.symm))
  · rw [unitBallGreenKernel_of_ne_two hn3.ne']
    exact TauCeti.ballGreenKernel_pos hn3.ne' hx hy hxy.symm

@[simp]
theorem unitBallGreenKernel_eq_zero_of_norm_eq_one_right {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ = 1) :
    unitBallGreenKernel n x y = 0 := by
  by_cases hn : n = 2
  · subst hn
    rw [unitBallGreenKernel_two]
    exact TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one
      (by rwa [euclidFin2EquivComplex.norm_map])
  · rw [unitBallGreenKernel_of_ne_two hn]
    exact TauCeti.ballGreenKernel_eq_zero_of_norm_eq_one_right x hy

@[simp]
theorem unitBallGreenKernel_eq_zero_of_norm_eq_one_left {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ = 1) (y : EuclideanSpace ℝ (Fin n)) :
    unitBallGreenKernel n x y = 0 := by
  rw [unitBallGreenKernel_comm, unitBallGreenKernel_eq_zero_of_norm_eq_one_right y hx]

theorem unitBallGreenKernel_nonneg {n : ℕ} (hn : 2 ≤ n) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : x ≠ y) :
    0 ≤ unitBallGreenKernel n x y := by
  rcases eq_or_lt_of_le hx with hx1 | hx'
  · simp [hx1]
  rcases eq_or_lt_of_le hy with hy1 | hy'
  · simp [hy1]
  exact (unitBallGreenKernel_pos hn hx' hy' hxy).le

theorem measurable_unitBallGreenKernel (n : ℕ) :
    Measurable (Function.uncurry (unitBallGreenKernel n)) := by
  by_cases hn : n = 2
  · subst hn
    have heq : Function.uncurry (unitBallGreenKernel 2) = fun p : _ × _ ↦
        -(2 * Real.pi)⁻¹ * Real.log ‖euclidFin2EquivComplex p.2 - euclidFin2EquivComplex p.1‖ +
          (2 * Real.pi)⁻¹ * Real.log
            ‖1 - starRingEnd ℂ (euclidFin2EquivComplex p.1) * euclidFin2EquivComplex p.2‖ := by
      ext p
      rw [Function.uncurry_apply_pair, unitBallGreenKernel_two, TauCeti.planarGreenKernel_def,
        TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def]
      ring
    rw [heq]
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        euclidFin2EquivComplex p.1 :=
      euclidFin2EquivComplex.continuous.measurable.comp measurable_fst
    have hm2 : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        euclidFin2EquivComplex p.2 :=
      euclidFin2EquivComplex.continuous.measurable.comp measurable_snd
    exact (measurable_const.mul ((hm2.sub hm1).norm.log)).add
      (measurable_const.mul ((measurable_const.sub
        ((continuous_star.measurable.comp hm1).mul hm2)).norm.log))
  · have heq : Function.uncurry (unitBallGreenKernel n) = fun p : _ × _ ↦
        TauCeti.newtonianKernel n (p.2 - p.1) - TauCeti.ballGreenCorrector n p.1 p.2 := by
      ext p
      rw [Function.uncurry_apply_pair, unitBallGreenKernel_of_ne_two hn,
        TauCeti.ballGreenKernel_def]
    rw [heq]
    have hm_newt : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.newtonianKernel n (p.2 - p.1) := by
      simp_rw [TauCeti.newtonianKernel_def]
      exact measurable_const.mul ((continuous_snd.sub continuous_fst).norm.measurable.pow_const _)
    have hm_corr : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        TauCeti.ballGreenCorrector n p.1 p.2 := by
      simp_rw [TauCeti.ballGreenCorrector_def]
      have hpoly : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ⟪p.1, p.2⟫_ℝ + 1 := by fun_prop
      exact measurable_const.mul (hpoly.measurable.pow_const _)
    exact hm_newt.sub hm_corr

/-! ### Near-diagonal asymptotics and diagonal blow-up (`34_eng.tex:133-138`) -/

private lemma tendsto_abs_log_norm_sub_atTop (x : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(2 * Real.pi)⁻¹ * Real.log ‖x - y‖)
      (𝓝[≠] x) atTop := by
  have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖) (𝓝[≠] x) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖x - y‖) := by fun_prop
      simpa [sub_self, norm_zero] using
        (hc.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  have hlog : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖x - y‖) (𝓝[≠] x) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hnorm
  have hneg : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ -Real.log ‖x - y‖) (𝓝[≠] x) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp hlog
  convert hneg.const_mul_atTop (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹) using 2 with y
  ring

/-- In dimension `n = 2`, the unit-disk Green kernel has leading logarithmic singularity
`-(2π)⁻¹ ln ‖x - y‖` near the diagonal `y → x` inside `ball 0 1` (`34_eng.tex:133-137`). -/
theorem unitBallGreenKernel_two_near_diag_tendsto {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < 1) :
    Tendsto (fun y ↦ unitBallGreenKernel 2 x y / (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖))
      (𝓝[≠] x) (𝓝 1) := by
  let corr : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ (euclidFin2EquivComplex x) *
      euclidFin2EquivComplex y)
  have hcont : ContinuousAt corr x := by
    have hne : 1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex x ≠ 0 := by
      have hmul : ‖starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex x‖ < 1 := by
        rw [norm_mul, Complex.norm_conj, euclidFin2EquivComplex.norm_map]
        nlinarith [norm_nonneg x]
      exact sub_ne_zero.mpr fun h ↦ by
        have hn := congrArg norm h
        simp only [norm_one] at hn
        linarith
    have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
        1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y) :=
      continuous_const.sub (continuous_const.mul euclidFin2EquivComplex.continuous)
    have hlog : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) *
          euclidFin2EquivComplex y‖) x :=
      continuousAt_const.mul ((hlin.norm.continuousAt).log (norm_ne_zero_iff.mpr hne))
    simpa only [corr, TauCeti.planarNewtonianKernel_def] using hlog
  have hdiv : Tendsto (fun y ↦ corr y / (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖))
      (𝓝[≠] x) (𝓝 0) :=
    (hcont.tendsto.mono_left nhdsWithin_le_nhds).div_atTop (tendsto_abs_log_norm_sub_atTop x)
  have hrew : (fun y ↦ unitBallGreenKernel 2 x y / (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖)) =ᶠ[𝓝[≠] x]
      fun y ↦ 1 - corr y / (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖) := by
    have hsmall : ∀ᶠ y in 𝓝[≠] x, -(2 * Real.pi)⁻¹ * Real.log ‖x - y‖ ≠ 0 :=
      (tendsto_abs_log_norm_sub_atTop x).eventually_ne_atTop 0
    filter_upwards [hsmall, self_mem_nhdsWithin] with y hy0 _
    have hsym : ‖euclidFin2EquivComplex y - euclidFin2EquivComplex x‖ = ‖x - y‖ := by
      rw [← map_sub, euclidFin2EquivComplex.norm_map, norm_sub_rev]
    rw [unitBallGreenKernel_two, TauCeti.planarGreenKernel_def,
      TauCeti.planarNewtonianKernel_def, hsym]
    change (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖ - corr y) /
      (-(2 * Real.pi)⁻¹ * Real.log ‖x - y‖) = _
    rw [sub_div, div_self hy0]
  refine Tendsto.congr' hrew.symm ?_
  simpa using tendsto_const_nhds.sub hdiv

/-- In dimension `n ≥ 3`, the unit-ball Green kernel has leading algebraic singularity
`newtonianKernel n (x - y) = c_n ‖x - y‖^{2-n}` near the diagonal `y → x` inside `ball 0 1`
(`34_eng.tex:133-137`). -/
theorem unitBallGreenKernel_ge_three_near_diag_tendsto {n : ℕ} (hn : 3 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    Tendsto (fun y ↦ unitBallGreenKernel n x y / TauCeti.newtonianKernel n (x - y))
      (𝓝[≠] x) (𝓝 1) := by
  have hnewt : Tendsto (fun y ↦ TauCeti.newtonianKernel n (x - y)) (𝓝[≠] x) atTop := by
    have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖) := by fun_prop
        simpa [sub_self, norm_zero] using
          (hc.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
    have hrpow : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (2 - (n : ℝ)))
        (𝓝[≠] x) atTop := by
      have hpos : Tendsto (fun r : ℝ ↦ r ^ ((n : ℝ) - 2)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · simpa [Real.zero_rpow (by linarith : (n : ℝ) - 2 ≠ 0)] using
            (Real.continuousAt_rpow_const 0 ((n : ℝ) - 2) (Or.inr (by linarith))).tendsto.mono_left
              nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact Real.rpow_pos_of_pos hr _
      have hinv := (tendsto_inv_nhdsGT_zero.comp hpos).comp hnorm
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_neg hyn.le]
      congr 1; ring
    have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hcpos : 0 < ((n : ℝ) * ((n : ℝ) - 2) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
      have hm0 : (0 : ℝ) < n := by linarith
      have hm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      positivity
    simpa only [TauCeti.newtonianKernel_def] using hrpow.const_mul_atTop hcpos
  have hcorr : ContinuousAt (TauCeti.ballGreenCorrector n x) x :=
    (TauCeti.harmonicOnNhd_ballGreenCorrector hx.le).contDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (by simpa using hx))
  have hdiv : Tendsto (fun y ↦ TauCeti.ballGreenCorrector n x y / TauCeti.newtonianKernel n (x - y))
      (𝓝[≠] x) (𝓝 0) :=
    (hcorr.tendsto.mono_left nhdsWithin_le_nhds).div_atTop hnewt
  have hrew : (fun y ↦ unitBallGreenKernel n x y / TauCeti.newtonianKernel n (x - y)) =ᶠ[𝓝[≠] x]
      fun y ↦ 1 - TauCeti.ballGreenCorrector n x y / TauCeti.newtonianKernel n (x - y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hpos : 0 < TauCeti.newtonianKernel n (x - y) :=
      TauCeti.newtonianKernel_pos n hn (sub_ne_zero.mpr (Ne.symm hy))
    rw [unitBallGreenKernel_of_ne_two (by omega), TauCeti.ballGreenKernel_def,
      TauCeti.newtonianKernel_def, TauCeti.newtonianKernel_def, norm_sub_rev y x]
    rw [sub_div, div_self]
    simpa [TauCeti.newtonianKernel_def] using hpos.ne'
  refine Tendsto.congr' hrew.symm ?_
  simpa using tendsto_const_nhds.sub hdiv

/-- For every dimension `n ≥ 2` and interior pole `x ∈ ball 0 1`, `unitBallGreenKernel n x y → +∞`
as `y → x` (`34_eng.tex:138`). -/
theorem tendsto_unitBallGreenKernel_atTop {n : ℕ} (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    Tendsto (unitBallGreenKernel n x) (𝓝[≠] x) atTop := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · have hr := (unitBallGreenKernel_two_near_diag_tendsto hx).pos_mul_atTop one_pos
      (tendsto_abs_log_norm_sub_atTop x)
    refine hr.congr' ?_
    filter_upwards [(tendsto_abs_log_norm_sub_atTop x).eventually_ne_atTop 0] with y hy0
    exact div_mul_cancel₀ _ hy0
  · have hpos : ∀ y ∈ ({x}ᶜ : Set (EuclideanSpace ℝ (Fin n))),
        0 < TauCeti.newtonianKernel n (x - y) :=
      fun y hy ↦ TauCeti.newtonianKernel_pos n hn3 (sub_ne_zero.mpr (Ne.symm hy))
    have hnewt : Tendsto (fun y ↦ TauCeti.newtonianKernel n (x - y)) (𝓝[≠] x) atTop := by
      have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖) (𝓝[≠] x) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖) := by fun_prop
          simpa [sub_self, norm_zero] using
            (hc.continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      have hnℝ : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hrpow : Tendsto (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (2 - (n : ℝ)))
          (𝓝[≠] x) atTop := by
        have hp : Tendsto (fun r : ℝ ↦ r ^ ((n : ℝ) - 2)) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa [Real.zero_rpow (by linarith : (n : ℝ) - 2 ≠ 0)] using
              (Real.continuousAt_rpow_const 0 ((n : ℝ) - 2)
                (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with r hr
            exact Real.rpow_pos_of_pos hr _
        refine ((tendsto_inv_nhdsGT_zero.comp hp).comp hnorm).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hyn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
        dsimp only [Function.comp_apply]
        rw [← Real.rpow_neg hyn.le]; congr 1; ring
      have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        TauCeti.volume_real_unitBall_pos n
      have hcpos : 0 < ((n : ℝ) * ((n : ℝ) - 2) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ := by
        have hm0 : (0 : ℝ) < n := by linarith
        have hm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
        positivity
      simpa only [TauCeti.newtonianKernel_def] using hrpow.const_mul_atTop hcpos
    have hr := (unitBallGreenKernel_ge_three_near_diag_tendsto hn3 hx).pos_mul_atTop
      one_pos hnewt
    refine hr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_mul_cancel₀ _ (hpos y hy).ne'

/-! ### Kernel bounds, Schur's test, and Hilbert–Schmidt integrability -/

private lemma unitBallGreenKernel_two_le_rpow {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y) :
    unitBallGreenKernel 2 x y ≤
      (2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * ‖x - y‖ ^ (-(1 / 4 : ℝ)) := by
  have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hpos : 0 < unitBallGreenKernel 2 x y := unitBallGreenKernel_pos le_rfl hx hy hxy
  have h1 : ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ ≤ 2 := by
    calc ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖
      _ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (euclidFin2EquivComplex x) *
            euclidFin2EquivComplex y‖ := norm_sub_le _ _
      _ = 1 + ‖x‖ * ‖y‖ := by
          rw [norm_one, norm_mul, Complex.norm_conj, euclidFin2EquivComplex.norm_map,
            euclidFin2EquivComplex.norm_map]
      _ ≤ 1 + 1 * 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
      _ = 2 := by norm_num
  have hnum_pos :
      0 < ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ := by
    have hmul : ‖starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ < 1 := by
      rw [norm_mul, Complex.norm_conj, euclidFin2EquivComplex.norm_map,
        euclidFin2EquivComplex.norm_map]
      nlinarith [norm_nonneg x, norm_nonneg y]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have hn := congrArg norm h
      simp only [norm_one] at hn
      linarith)
  have hsym : ‖euclidFin2EquivComplex y - euclidFin2EquivComplex x‖ = ‖x - y‖ := by
    rw [← map_sub, euclidFin2EquivComplex.norm_map, norm_sub_rev]
  have hlog : unitBallGreenKernel 2 x y ≤ (2 * Real.pi)⁻¹ * Real.log (2 / ‖x - y‖) := by
    rw [unitBallGreenKernel_two, TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
      TauCeti.planarNewtonianKernel_def, hsym]
    have hdiv : -(2 * Real.pi)⁻¹ * Real.log ‖x - y‖ - -(2 * Real.pi)⁻¹ *
          Real.log ‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ =
        (2 * Real.pi)⁻¹ * Real.log
          (‖1 - starRingEnd ℂ (euclidFin2EquivComplex x) * euclidFin2EquivComplex y‖ /
            ‖x - y‖) := by
      rw [Real.log_div hnum_pos.ne' hnorm_pos.ne']; ring
    rw [hdiv]
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hnum_pos hnorm_pos) ?_)
      (by positivity)
    exact div_le_div_of_nonneg_right h1 hnorm_pos.le
  set t : ℝ := (2 / ‖x - y‖) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos (by norm_num) hnorm_pos) _
  have ht4 : t ^ (4 : ℝ) = 2 / ‖x - y‖ := by
    dsimp only [t]
    rw [← Real.rpow_mul (div_pos (by norm_num) hnorm_pos).le]
    norm_num
  have hlog_t : Real.log (2 / ‖x - y‖) ≤ 4 * t := by
    rw [← ht4, Real.log_rpow ht_pos]
    have hl : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht_pos).trans (by linarith)
    linarith
  have ht_eq : t = (2 : ℝ) ^ (1 / 4 : ℝ) * ‖x - y‖ ^ (-(1 / 4 : ℝ)) := by
    dsimp only [t]
    rw [Real.div_rpow (by norm_num) hnorm_pos.le, Real.rpow_neg hnorm_pos.le, div_eq_mul_inv]
  calc unitBallGreenKernel 2 x y
    _ ≤ (2 * Real.pi)⁻¹ * Real.log (2 / ‖x - y‖) := hlog
    _ ≤ (2 * Real.pi)⁻¹ * (4 * t) := mul_le_mul_of_nonneg_left hlog_t (by positivity)
    _ = (2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * ‖x - y‖ ^ (-(1 / 4 : ℝ)) := by
        rw [ht_eq]; ring

private lemma unitBallGreenKernel_le_const_mul_rpow {n : ℕ} (hn : 2 ≤ n) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ -(n : ℝ) < α ∧ α ≤ 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          x ≠ y → unitBallGreenKernel n x y ≤ C * ‖x - y‖ ^ α := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · refine ⟨(2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)), -(1 / 4 : ℝ), by positivity,
      by norm_num, by norm_num, fun x hx y hy hxy ↦ ?_⟩
    exact unitBallGreenKernel_two_le_rpow (by simpa using hx) (by simpa using hy) hxy
  · set c := ((n : ℝ) * ((n : ℝ) - 2) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
    have hc : 0 < c := by
      have hm3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have hm0 : (0 : ℝ) < n := by linarith
      have hm2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        TauCeti.volume_real_unitBall_pos n
      dsimp only [c]
      positivity
    refine ⟨c, 2 - (n : ℝ), hc, by linarith, by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith, fun x hx y hy hxy ↦ ?_⟩
    have hx' : ‖x‖ < 1 := by simpa using hx
    have hy' : ‖y‖ < 1 := by simpa using hy
    have hQ : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
      TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
        (by
          have : ‖x‖ * ‖y‖ < 1 :=
            (mul_le_mul_of_nonneg_right hx'.le (norm_nonneg y)).trans_lt (by simpa using hy')
          exact this.ne)
    have hcorr : 0 ≤ TauCeti.ballGreenCorrector n x y := by
      rw [TauCeti.ballGreenCorrector_def]
      exact mul_nonneg hc.le (Real.rpow_nonneg hQ.le _)
    rw [unitBallGreenKernel_of_ne_two (by omega), TauCeti.ballGreenKernel_def,
      TauCeti.newtonianKernel_def, norm_sub_rev y x]
    change c * ‖x - y‖ ^ (2 - (n : ℝ)) - TauCeti.ballGreenCorrector n x y ≤ _
    linarith

/-- Almost every pair `(x, y)` in `ball 0 1 × ball 0 1` has `x ≠ y` (`1 ≤ n`). -/
theorem ae_ne_prod_ball {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      ∂((volume.restrict (Metric.ball 0 1)).prod (volume.restrict (Metric.ball 0 1))),
      p.1 ≠ p.2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  let diag : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := {p | p.1 = p.2}
  have hdiag : (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin n)))) diag = 0 := by
    rw [Measure.prod_apply (show MeasurableSet diag from isClosed_diagonal.measurableSet)]
    have hpre : ∀ x : EuclideanSpace ℝ (Fin n), Prod.mk x ⁻¹' diag = {x} := fun x ↦ by
      ext y; simp [diag, eq_comm]
    have hsing : ∀ x : EuclideanSpace ℝ (Fin n),
        (volume : Measure (EuclideanSpace ℝ (Fin n))) {x} = 0 := fun x ↦
      measure_singleton x
    simp_rw [hpre, hsing, lintegral_zero]
  have hsub : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).prod
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤ volume.prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  exact ae_mono hsub (compl_mem_ae_iff.mpr hdiag)

private lemma lintegral_ball_rpow_le {n : ℕ} {α : ℝ} (hα : -(n : ℝ) < α)
    (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖‖x - y‖ ^ α‖ₑ ≤
      ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ((2 : ℝ) ^ ((n : ℝ) + α) / ((n : ℝ) + α))) := by
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ Metric.closedBall x 2 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖y‖ < 1 := by simpa using hy
    have h2 : ‖x‖ < 1 := by simpa using hx
    calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
      _ ≤ 2 := by linarith
  have hm' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α := by
    simpa [finrank_euclideanSpace_fin] using hα
  have hle_enorm : ∀ y : EuclideanSpace ℝ (Fin n), ‖‖x - y‖ ^ α‖ₑ ≤ ‖x - y‖ₑ ^ α := fun y ↦ by
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, norm_zero, eNorm_zero]
      rcases eq_or_ne α 0 with h0 | h0
      · simp [h0]
      · simp [Real.zero_rpow h0]
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _),
        ← ENNReal.ofReal_rpow_of_pos hpos, ofReal_norm]
  calc ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖‖x - y‖ ^ α‖ₑ
    _ ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖x - y‖ₑ ^ α :=
      lintegral_mono hle_enorm
    _ ≤ ∫⁻ y in Metric.closedBall x 2, ‖x - y‖ₑ ^ α := lintegral_mono_set hsub
    _ = ENNReal.ofReal ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ((2 : ℝ) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + α) /
            ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) + α))) :=
      TauCeti.setLIntegral_closedBall_enorm_sub_rpow hm' (by norm_num) x
    _ = ENNReal.ofReal ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ((2 : ℝ) ^ ((n : ℝ) + α) / ((n : ℝ) + α))) := by
      simp

private lemma lintegral_unitBallGreenKernel_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ A : ℝ≥0,
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖(unitBallGreenKernel n x y) • ContinuousLinearMap.id ℝ ℝ‖ₑ ≤ A := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C, α, hC, hα_gt, _, hbd⟩ := unitBallGreenKernel_le_const_mul_rpow hn
  let M : ℝ := C * ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
    ((2 : ℝ) ^ ((n : ℝ) + α) / ((n : ℝ) + α)))
  have hM : 0 ≤ M := by
    have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hna : 0 < (n : ℝ) + α := by linarith
    dsimp only [M]
    positivity
  refine ⟨⟨M, hM⟩, fun x hx ↦ ?_⟩
  have hpt : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)),
      ‖(unitBallGreenKernel n x y) • ContinuousLinearMap.id ℝ ℝ‖ₑ ≤
        ENNReal.ofReal C * ‖‖x - y‖ ^ α‖ₑ := by
    have hne : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)), x ≠ y := by
      have hsing : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) {x} = 0 :=
        le_zero_iff.mp ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x))
      filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy
      exact Ne.symm hy
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne] with y hy hxy
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have hy1 : ‖y‖ < 1 := by simpa using hy
    have hpos : 0 < unitBallGreenKernel n x y := unitBallGreenKernel_pos hn hx1 hy1 hxy
    have hG_bd : unitBallGreenKernel n x y ≤ C * ‖x - y‖ ^ α := hbd x hx y hy hxy
    have hnorm_clm : ‖(unitBallGreenKernel n x y) • ContinuousLinearMap.id ℝ ℝ‖ =
        unitBallGreenKernel n x y := by
      rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    rw [← ofReal_norm, hnorm_clm, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg (x - y)) _), ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal hG_bd
  have hm_rhs : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖‖x - y‖ ^ α‖ₑ :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const α).eNorm
  calc ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(unitBallGreenKernel n x y) • ContinuousLinearMap.id ℝ ℝ‖ₑ
    _ ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal C * ‖‖x - y‖ ^ α‖ₑ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal C *
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖‖x - y‖ ^ α‖ₑ :=
        lintegral_const_mul _ hm_rhs
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ((n : ℝ) *
          volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
          ((2 : ℝ) ^ ((n : ℝ) + α) / ((n : ℝ) + α))) := by
        gcongr
        exact lintegral_ball_rpow_le hα_gt x hx
    _ = ENNReal.ofReal M := (ENNReal.ofReal_mul hC.le).symm
    _ = ENNReal.ofNNReal ⟨M, hM⟩ := by
        change ENNReal.ofReal ((⟨M, hM⟩ : ℝ≥0) : ℝ) = ENNReal.ofNNReal ⟨M, hM⟩
        exact ENNReal.ofReal_coe_nnreal

/-- The unit-ball Green kernel acts as a bounded linear integral operator on `L²(ball 0 1)` for
every dimension `n ≥ 2`. -/
def unitBallGreenOp (n : ℕ) (hn : 2 ≤ n) :
    Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict (Metric.ball 0 1)
  let K : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ →L[ℝ] ℝ :=
    fun x y ↦ (unitBallGreenKernel n x y) • ContinuousLinearMap.id ℝ ℝ
  let hK : AEStronglyMeasurable (Function.uncurry K) (ν.prod ν) :=
    ((measurable_unitBallGreenKernel n).smul measurable_const).aestronglyMeasurable
  let A := (lintegral_unitBallGreenKernel_bound hn).choose
  let hA_ball := (lintegral_unitBallGreenKernel_bound hn).choose_spec
  let hA : ∀ᵐ x ∂ν, ∫⁻ y, ‖K x y‖ₑ ∂ν ≤ A := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hA_ball x hx
  let hB : ∀ᵐ y ∂ν, ∫⁻ x, ‖K x y‖ₑ ∂ν ≤ A := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    simpa only [K, unitBallGreenKernel_comm] using hA_ball y hy
  TauCeti.integralOperatorLp K 2 hK hA hB

theorem coeFn_unitBallGreenOp {n : ℕ} (hn : 2 ≤ n)
    (f : Lp ℝ 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    unitBallGreenOp n hn f =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
      fun x ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        unitBallGreenKernel n x y * f y := by
  simpa only [unitBallGreenOp, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using TauCeti.coeFn_integralOperatorLp (K := fun x y ↦
      (unitBallGreenKernel n x y) • ContinuousLinearMap.id ℝ ℝ) (p := 2) f

private lemma unitBallGreenKernel_sq_le_rpow {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ∃ (C : ℝ) (α : ℝ), 0 < C ∧ -(n : ℝ) < α ∧
      ∀ {x y : EuclideanSpace ℝ (Fin n)},
        x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 →
        x ≠ y → (unitBallGreenKernel n x y) ^ 2 ≤ C * ‖x - y‖ ^ α := by
  rcases hn with rfl | rfl
  · refine ⟨((2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ))) ^ 2, -(1 / 2 : ℝ), by positivity,
      by norm_num, fun {x y} hx hy hxy ↦ ?_⟩
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have hy1 : ‖y‖ < 1 := by simpa using hy
    have hpos : 0 < unitBallGreenKernel 2 x y := unitBallGreenKernel_pos le_rfl hx1 hy1 hxy
    have hbd := unitBallGreenKernel_two_le_rpow hx1 hy1 hxy
    have hp_sq := pow_le_pow_left₀ hpos.le hbd 2
    have hrp : (‖x - y‖ ^ (-(1 / 4 : ℝ))) ^ 2 = ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num
    calc (unitBallGreenKernel 2 x y) ^ 2
      _ ≤ ((2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            ‖x - y‖ ^ (-(1 / 4 : ℝ))) ^ 2 := hp_sq
      _ = ((2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ))) ^ 2 *
            (‖x - y‖ ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
      _ = ((2 * Real.pi)⁻¹ * (4 * (2 : ℝ) ^ (1 / 4 : ℝ))) ^ 2 *
            ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by rw [hrp]
  · refine ⟨((4 * Real.pi)⁻¹) ^ 2, (-2 : ℝ), by positivity, by norm_num,
      fun {x y} hx hy hxy ↦ ?_⟩
    have hx1 : ‖x‖ < 1 := by simpa using hx
    have hy1 : ‖y‖ < 1 := by simpa using hy
    have hpos : 0 < unitBallGreenKernel 3 x y := unitBallGreenKernel_pos (by decide) hx1 hy1 hxy
    have hQ : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1 :=
      TauCeti.norm_sq_mul_norm_sq_sub_two_mul_inner_add_one_pos
        (by
          have : ‖x‖ * ‖y‖ < 1 :=
            (mul_le_mul_of_nonneg_right hx1.le (norm_nonneg y)).trans_lt (by simpa using hy1)
          exact this.ne)
    have hcorr_nn : 0 ≤ TauCeti.ballGreenCorrector 3 x y := by
      rw [TauCeti.ballGreenCorrector_def]
      have hvol3 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        TauCeti.volume_real_unitBall_pos 3
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hQ.le _)
    have hbd : unitBallGreenKernel 3 x y ≤ (4 * Real.pi)⁻¹ * ‖x - y‖ ^ (-1 : ℝ) := by
      rw [unitBallGreenKernel_of_ne_two (by decide), TauCeti.ballGreenKernel_def,
        TauCeti.newtonianKernel_three, norm_sub_rev y x, Real.rpow_neg_one, mul_inv]
      linarith
    have hp_sq := pow_le_pow_left₀ hpos.le hbd 2
    have hrp : (‖x - y‖ ^ (-1 : ℝ)) ^ 2 = ‖x - y‖ ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; norm_num
    calc (unitBallGreenKernel 3 x y) ^ 2
      _ ≤ ((4 * Real.pi)⁻¹ * ‖x - y‖ ^ (-1 : ℝ)) ^ 2 := hp_sq
      _ = ((4 * Real.pi)⁻¹) ^ 2 * (‖x - y‖ ^ (-1 : ℝ)) ^ 2 := by ring
      _ = ((4 * Real.pi)⁻¹) ^ 2 * ‖x - y‖ ^ (-2 : ℝ) := by rw [hrp]

/-- Uniform `L²` slice bound for `unitBallGreenKernel n` on `ball 0 1` (`n = 2, 3`). -/
theorem unitBallGreenKernel_lintegral_sq_le {n : ℕ} (hn : n = 2 ∨ n = 3) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ‖unitBallGreenKernel n x y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal M := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨C, α, hC, hα_gt, hbd⟩ := unitBallGreenKernel_sq_le_rpow hn
  let K : ℝ := (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
    ((2 : ℝ) ^ ((n : ℝ) + α) / ((n : ℝ) + α))
  have hM : 0 ≤ C * K := by
    have hvol : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      TauCeti.volume_real_unitBall_pos n
    have hna : 0 < (n : ℝ) + α := by linarith
    dsimp only [K]; positivity
  refine ⟨C * K, hM, fun x hx ↦ ?_⟩
  have hne : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)), x ≠ y := by
    have hsing : (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) {x} = 0 :=
      le_zero_iff.mp ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x))
    filter_upwards [compl_mem_ae_iff.mpr hsing] with y hy using Ne.symm hy
  have hpt : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)),
      ‖unitBallGreenKernel n x y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal C * ‖‖x - y‖ ^ α‖ₑ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hne] with y hy hxy
    have hpos : 0 < unitBallGreenKernel n x y :=
      unitBallGreenKernel_pos (by omega) (by simpa using hx) (by simpa using hy) hxy
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Real.eNorm_eq_ofReal_abs, abs_of_pos hpos, ← ENNReal.ofReal_pow hpos.le,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hbd hx hy hxy)
  have hm_slice : Measurable fun y : EuclideanSpace ℝ (Fin n) ↦ ‖‖x - y‖ ^ α‖ₑ :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const α).eNorm
  calc ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖unitBallGreenKernel n x y‖ₑ ^ (2 : ℝ)
    _ ≤ ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          ENNReal.ofReal C * ‖‖x - y‖ ^ α‖ₑ := lintegral_mono_ae hpt
    _ = ENNReal.ofReal C *
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖‖x - y‖ ^ α‖ₑ :=
        lintegral_const_mul _ hm_slice
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal K := by
        gcongr; exact lintegral_ball_rpow_le hα_gt x hx
    _ = ENNReal.ofReal (C * K) := (ENNReal.ofReal_mul hC.le).symm

/-- For `n = 2` and `n = 3` and every interior point `x ∈ ball 0 1`, `unitBallGreenKernel n x`
belongs to `L²(ball 0 1)`. -/
theorem unitBallGreenKernel_memLp_two_slice {n : ℕ} (hn : n = 2 ∨ n = 3)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    MemLp (unitBallGreenKernel n x) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  obtain ⟨M, _, hbd⟩ := unitBallGreenKernel_lintegral_sq_le hn
  have hmeas : AEStronglyMeasurable (unitBallGreenKernel n x)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
    ((measurable_unitBallGreenKernel n).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
  rw [ENNReal.toReal_ofNat]
  exact (hbd x (by simpa using hx)).trans_lt ENNReal.ofReal_lt_top

/-- For `n = 2` and `n = 3`, the unit-ball Dirichlet Green kernel is square-integrable on
`ball 0 1 × ball 0 1` (`MemLp _ 2 (ν.prod ν)`). -/
theorem unitBallGreenKernel_memLp_two_prod {n : ℕ} (hn : n = 2 ∨ n = 3) :
    MemLp (Function.uncurry (unitBallGreenKernel n)) 2
      ((volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).prod
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ν : Measure E := volume.restrict (Metric.ball 0 1)
  have hmeas : AEStronglyMeasurable (Function.uncurry (unitBallGreenKernel n)) (ν.prod ν) :=
    (measurable_unitBallGreenKernel n).aestronglyMeasurable
  obtain ⟨M, _, hM_bd⟩ := unitBallGreenKernel_lintegral_sq_le hn
  have hint_top : ∫⁻ p : E × E, ‖unitBallGreenKernel n p.1 p.2‖ₑ ^ (2 : ℝ) ∂(ν.prod ν) < ∞ := by
    have hm_sq : Measurable fun p : E × E ↦ ‖unitBallGreenKernel n p.1 p.2‖ₑ ^ (2 : ℝ) :=
      (measurable_unitBallGreenKernel n).eNorm.pow_const 2
    have h1 : ∫⁻ p : E × E, ‖unitBallGreenKernel n p.1 p.2‖ₑ ^ (2 : ℝ) ∂(ν.prod ν) =
        ∫⁻ x, (∫⁻ y, ‖unitBallGreenKernel n x y‖ₑ ^ (2 : ℝ) ∂ν) ∂ν :=
      lintegral_prod _ hm_sq.aemeasurable
    have h2 : ∫⁻ x, (∫⁻ y, ‖unitBallGreenKernel n x y‖ₑ ^ (2 : ℝ) ∂ν) ∂ν ≤
        ∫⁻ _ in Metric.ball (0 : E) 1, ENNReal.ofReal M := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      exact hM_bd x hx
    rw [setLIntegral_const] at h2
    exact (h1.le.trans h2).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top isBounded_ball.measure_lt_top)
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmeas]
  simpa only [Function.uncurry, ENNReal.toReal_ofNat] using hint_top

/-! ### Identification of `unitBallGreenOp` with `dirichletSolutionOperator` -/

private lemma denseRange_testFunctionLp_two (n : ℕ) :
    DenseRange (testFunctionLp (mu := volume) (Omega := unitBallOpens n) 2) := by
  have hdense := W1p0.denseRange_valueL_two (mu := volume) (Omega := unitBallOpens n)
  rw [denseRange_iff_closure_range] at hdense ⊢
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← hdense]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨u, rfl⟩
  have hu_mem : (u : W1p volume (unitBallOpens n) 2) ∈
      closure (Set.range (W1p.ofTestFunctionₗ volume (unitBallOpens n) 2)) := by
    rw [← coe_w1p0Submodule]
    exact u.2
  have hcont : Continuous
      (W1p.valueL (mu := volume) (Omega := unitBallOpens n) (p := 2)) :=
    ContinuousLinearMap.continuous _
  have him : W1p0.valueL u ∈
      closure (W1p.valueL '' Set.range (W1p.ofTestFunctionₗ volume (unitBallOpens n) 2)) := by
    rw [W1p0.valueL_apply, ← W1p.valueL_apply]
    exact image_closure_subset_closure_image hcont ⟨_, hu_mem, rfl⟩
  refine closure_mono ?_ him
  rintro _ ⟨_, ⟨ψ, rfl⟩, rfl⟩
  rw [W1p.valueL_apply, W1p.value_ofTestFunctionₗ]
  exact ⟨ψ, rfl⟩

private lemma exists_closedBall_subset_ball_testFunction {n : ℕ} (ψ : 𝓓(unitBallOpens n, ℝ)) :
    ∃ r : ℝ, (1 / 2 : ℝ) ≤ r ∧ r < 1 ∧
      tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ Metric.closedBall 0 r := by
  let K := tsupport (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hK : IsCompact K := ψ.hasCompactSupport
  by_cases hne : K.Nonempty
  · obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    have hx₀_lt : ‖x₀‖ < 1 := by simpa [coe_unitBallOpens] using ψ.tsupport_subset hx₀K
    refine ⟨max ‖x₀‖ (1 / 2), le_max_right _ _, max_lt hx₀_lt (by norm_num), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hx₀max hy).trans (le_max_left _ _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, le_rfl, by norm_num, fun y hy ↦ by simp [K, hne] at hy⟩

private lemma tsupport_comp_symm_subset_closedBall (φ : 𝓓(unitBallOpens 2, ℝ)) {r : ℝ}
    (hφ : tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ Metric.closedBall 0 r) :
    tsupport (fun z : ℂ ↦ φ (euclidFin2EquivComplex.symm z)) ⊆ Metric.closedBall 0 r := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hz
  have hcb := hφ (subset_closure (by simpa [Function.mem_support] using hz))
  rw [Metric.mem_closedBall, dist_zero_right] at hcb ⊢
  rwa [← euclidFin2EquivComplex.symm.norm_map]

private noncomputable def twoDimCorr (ψℂ : ℂ → ℝ) (a : ℂ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) 1,
    TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) * ψℂ z

private lemma twoDimCorr_properties {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1)
    {ψℂ : ℂ → ℝ} (hψℂ_cont : Continuous ψℂ) (hψℂ_cpt : HasCompactSupport ψℂ)
    (hr_sub : tsupport ψℂ ⊆ Metric.closedBall 0 r) :
    let R := (1 + (1 + r⁻¹) / 2) / 2
    1 < R ∧
    (∀ a ∈ Metric.ball (0 : ℂ) R,
      Integrable (fun z ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) * ψℂ z)
        (volume.restrict (Metric.ball (0 : ℂ) 1))) ∧
    ContDiffOn ℝ 1 (twoDimCorr ψℂ) (Metric.ball 0 R) ∧
    (∀ ηℂ : 𝓓(⟨Metric.ball (0 : ℂ) 1, isOpen_ball⟩, ℝ),
      ∫ z in Metric.ball (0 : ℂ) 1, Δ (ηℂ : ℂ → ℝ) z * twoDimCorr ψℂ z = 0) := by
  let Ωℂ : Opens ℂ := ⟨Metric.ball 0 1, isOpen_ball⟩
  let νℂ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
  have : IsFiniteMeasure νℂ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  let R₂ : ℝ := (1 + r⁻¹) / 2
  have h1_lt_R2 : 1 < R₂ := by
    have : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).mpr hr_lt
    dsimp [R₂]; linarith
  let R : ℝ := (1 + R₂) / 2
  have h1_lt_R : 1 < R := by dsimp [R]; linarith
  have hRr_lt : R * r < 1 := by
    have hR2r : R₂ * r = (r + 1) / 2 := by dsimp [R₂]; field_simp
    have hR_lt_R2 : R < R₂ := by dsimp [R]; linarith
    calc R * r < R₂ * r := mul_lt_mul_of_pos_right hR_lt_R2 hr_pos
      _ = (r + 1) / 2 := hR2r
      _ < 1 := by linarith
  let δ : ℝ := 1 - R * r
  have hδ : 0 < δ := sub_pos.mpr hRr_lt
  obtain ⟨Bψ, hBψ⟩ := hψℂ_cpt.exists_bound_of_continuousOn hψℂ_cont.continuousOn
  let Bψ' : ℝ := max Bψ 0
  have hψ_bd : ∀ z : ℂ, ‖ψℂ z‖ ≤ Bψ' := fun z ↦ by
    by_cases hz : z ∈ tsupport ψℂ
    · exact (hBψ z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right _ _
  have hkern_eq (a z : ℂ) : TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * z) =
      TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) := by
    apply TauCeti.planarNewtonianKernel_eq_of_norm_eq
    calc ‖1 - starRingEnd ℂ a * z‖ = ‖starRingEnd ℂ (1 - starRingEnd ℂ a * z)‖ :=
        (Complex.norm_conj _).symm
      _ = ‖1 - starRingEnd ℂ z * a‖ := by simp [map_sub, map_mul, mul_comm]
  have hden_lb : ∀ a ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      δ ≤ ‖1 - starRingEnd ℂ z * a‖ := fun a ha z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at ha
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hmul : ‖starRingEnd ℂ z * a‖ ≤ R * r := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg a]
    calc δ = 1 - R * r := rfl
      _ ≤ 1 - ‖starRingEnd ℂ z * a‖ := by linarith
      _ = ‖(1 : ℂ)‖ - ‖starRingEnd ℂ z * a‖ := by simp
      _ ≤ ‖1 - starRingEnd ℂ z * a‖ := norm_sub_norm_le _ _
  let F : ℂ → ℂ → ℝ := fun a z ↦
    TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) * ψℂ z
  let F' : ℂ → ℂ → ℂ →L[ℝ] ℝ := fun a z ↦
    (ψℂ z * (-(2 * Real.pi)⁻¹ * (‖1 - starRingEnd ℂ z * a‖ ^ 2)⁻¹)) •
      ((innerSL ℝ (1 - starRingEnd ℂ z * a)).comp
        (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))))
  have hF'_eq (a z : ℂ) : F' a z = ψℂ z •
      ((fderiv ℝ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a)).comp
        (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z)))) := by
    rw [TauCeti.fderiv_planarNewtonianKernel, ContinuousLinearMap.smul_comp, smul_smul]
  let M₀ : ℝ := (2 * Real.pi)⁻¹ * (max |Real.log δ| |Real.log (1 + R * r)|) * Bψ'
  let M₁ : ℝ := Bψ' * ((2 * Real.pi * δ)⁻¹ * r)
  have hF_bd : ∀ a ∈ Metric.ball (0 : ℂ) R, ∀ z : ℂ, ‖F a z‖ ≤ M₀ := fun a ha z ↦ by
    by_cases hz : z ∈ tsupport ψℂ
    · have hza : δ ≤ ‖1 - starRingEnd ℂ z * a‖ := hden_lb a ha z (hr_sub hz)
      have hza_ub : ‖1 - starRingEnd ℂ z * a‖ ≤ 1 + R * r := by
        rw [Metric.mem_ball, dist_zero_right] at ha
        have hzr : ‖z‖ ≤ r := by simpa using hr_sub hz
        calc ‖1 - starRingEnd ℂ z * a‖
          _ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ z * a‖ := norm_sub_le _ _
          _ ≤ 1 + R * r := by rw [norm_one, norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg z]
      have hlog_bd : |Real.log ‖1 - starRingEnd ℂ z * a‖| ≤
          max |Real.log δ| |Real.log (1 + R * r)| := by
        have hl1 : Real.log δ ≤ Real.log ‖1 - starRingEnd ℂ z * a‖ :=
          Real.log_le_log hδ hza
        have hl2 : Real.log ‖1 - starRingEnd ℂ z * a‖ ≤ Real.log (1 + R * r) :=
          Real.log_le_log (hδ.trans_le hza) hza_ub
        rw [abs_le]
        exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le _ |>.trans hl1),
          hl2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [show F a z = TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) * ψℂ z from rfl,
        TauCeti.planarNewtonianKernel_def, norm_mul, norm_mul, Real.norm_eq_abs,
        abs_neg, abs_inv, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
        (hψ_bd z) (norm_nonneg _) (by positivity)
    · simp only [F, image_eq_zero_of_notMem_tsupport hz, mul_zero, norm_zero]
      positivity
  have hF'_bd : ∀ a ∈ Metric.ball (0 : ℂ) R, ∀ z : ℂ, ‖F' a z‖ ≤ M₁ := fun a ha z ↦ by
    by_cases hz : z ∈ tsupport ψℂ
    · have hza : δ ≤ ‖1 - starRingEnd ℂ z * a‖ := hden_lb a ha z (hr_sub hz)
      have hzr : ‖z‖ ≤ r := by simpa using hr_sub hz
      have hfd_bd : ‖fderiv ℝ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a)‖ ≤
          (2 * Real.pi * δ)⁻¹ := by
        rw [TauCeti.norm_fderiv_planarNewtonianKernel]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hza (by positivity))
      have hlin_bd : ‖-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))‖ ≤ r := by
        rw [norm_neg]
        refine ContinuousLinearMap.opNorm_le_bound _ hr_pos.le fun v ↦ ?_
        simp only [ContinuousLinearMap.mul_apply', norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right hzr (norm_nonneg v)
      rw [hF'_eq]
      calc ‖ψℂ z • ((fderiv ℝ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a)).comp
            (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))))‖
        _ = ‖ψℂ z‖ * ‖(fderiv ℝ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a)).comp
              (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z)))‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ Bψ' * (‖fderiv ℝ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a)‖ *
              ‖-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))‖) :=
            mul_le_mul (hψ_bd z) (ContinuousLinearMap.opNorm_comp_le _ _)
              (norm_nonneg _) (le_max_right _ _)
        _ ≤ Bψ' * ((2 * Real.pi * δ)⁻¹ * r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hfd_bd hlin_bd (norm_nonneg _) (by positivity))
              (le_max_right _ _)
    · simp only [F', image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_smul, norm_zero]
      positivity
  have hF_meas : ∀ a ∈ Metric.ball (0 : ℂ) R, AEStronglyMeasurable (F a) νℂ := fun a _ ↦ by
    have hm1 : Measurable fun z : ℂ ↦
        TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) := by
      simp_rw [TauCeti.planarNewtonianKernel_def]
      exact measurable_const.mul ((measurable_const.sub
        (continuous_star.measurable.mul measurable_const)).norm.log)
    exact (hm1.mul hψℂ_cont.measurable).aestronglyMeasurable
  have hF'_meas : ∀ a ∈ Metric.ball (0 : ℂ) R, AEStronglyMeasurable (F' a) νℂ := fun a _ ↦ by
    have hm_sc : Measurable fun z : ℂ ↦
        ψℂ z * (-(2 * Real.pi)⁻¹ * (‖1 - starRingEnd ℂ z * a‖ ^ 2)⁻¹) :=
      hψℂ_cont.measurable.mul (measurable_const.mul
        (((continuous_const.sub (continuous_star.mul continuous_const)).norm.measurable.pow_const
          2).inv))
    have hc_op : Continuous fun z : ℂ ↦ (innerSL ℝ (1 - starRingEnd ℂ z * a)).comp
        (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))) :=
      Continuous.clm_comp
        ((innerSL ℝ).continuous.comp (continuous_const.sub (continuous_star.mul continuous_const)))
        (((ContinuousLinearMap.mul ℝ ℂ).continuous.comp continuous_star).neg)
    exact (hm_sc.smul hc_op.measurable).aestronglyMeasurable
  have hF_int : ∀ a ∈ Metric.ball (0 : ℂ) R, Integrable (F a) νℂ := fun a ha ↦
    (integrable_const M₀).mono' (hF_meas a ha) (ae_of_all _ fun z ↦ hF_bd a ha z)
  have hhasFDeriv : ∀ a ∈ Metric.ball (0 : ℂ) R,
      HasFDerivAt (twoDimCorr ψℂ) (∫ z, F' a z ∂νℂ) a := fun a ha ↦ by
    have hdiff : ∀ z, ∀ b ∈ Metric.ball (0 : ℂ) R, HasFDerivAt (fun w ↦ F w z) (F' b z) b := by
      intro z b hb
      by_cases hz : z ∈ tsupport ψℂ
      · have hne : 1 - starRingEnd ℂ z * b ≠ 0 :=
          norm_pos_iff.mp (hδ.trans_le (hden_lb b hb z (hr_sub hz)))
        have hlin : HasFDerivAt (fun w : ℂ ↦ (1 : ℂ) - starRingEnd ℂ z * w)
            (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))) b :=
          ((ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z)).hasFDerivAt).const_sub (1 : ℂ)
        have hcomp := ((TauCeti.hasFDerivAt_planarNewtonianKernel hne).comp b hlin).mul_const
          (ψℂ z)
        refine hcomp.congr_fderiv ?_
        ext v
        simp only [F', smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
          innerSL_apply_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
        ring
      · have h0 : (fun w ↦ F w z) = fun _ ↦ (0 : ℝ) := funext fun w ↦ by
          simp [F, image_eq_zero_of_notMem_tsupport hz]
        have h0' : F' b z = 0 := by simp [F', image_eq_zero_of_notMem_tsupport hz]
        rw [h0, h0']
        exact hasFDerivAt_const 0 b
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F') (bound := fun _ ↦ M₁)
      (isOpen_ball.mem_nhds ha) ((isOpen_ball.eventually_mem ha).mono fun b hb ↦ hF_meas b hb)
      (hF_int a ha) (hF'_meas a ha) (ae_of_all _ fun z b hb ↦ hF'_bd b hb z)
      (integrable_const M₁) (ae_of_all _ fun z b hb ↦ hdiff z b hb)
  have hcont_fd : ContinuousOn (fun a ↦ ∫ z, F' a z ∂νℂ) (Metric.ball (0 : ℂ) R) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ M₁)
      (fun a ha ↦ hF'_meas a ha) (fun a ha ↦ ae_of_all _ fun z ↦ hF'_bd a ha z)
      (integrable_const M₁) (ae_of_all _ fun z a ha ↦ ?_)
    by_cases hz : z ∈ tsupport ψℂ
    · have hcont_on : ContinuousOn (fun b ↦ F' b z) (Metric.ball (0 : ℂ) R) := by
        have hnorm_sq : ContinuousOn (fun b ↦ ‖1 - starRingEnd ℂ z * b‖ ^ 2)
            (Metric.ball (0 : ℂ) R) := by fun_prop
        have hinv : ContinuousOn (fun b ↦ (‖1 - starRingEnd ℂ z * b‖ ^ 2)⁻¹)
            (Metric.ball (0 : ℂ) R) :=
          hnorm_sq.inv₀ fun b hb ↦ pow_ne_zero 2
            (hδ.trans_le (hden_lb b hb z (hr_sub hz))).ne'
        have hsc : ContinuousOn
            (fun b ↦ ψℂ z * (-(2 * Real.pi)⁻¹ * (‖1 - starRingEnd ℂ z * b‖ ^ 2)⁻¹))
            (Metric.ball (0 : ℂ) R) :=
          continuousOn_const.mul (continuousOn_const.mul hinv)
        have hop : Continuous fun b : ℂ ↦ (innerSL ℝ (1 - starRingEnd ℂ z * b)).comp
            (-(ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ z))) :=
          Continuous.clm_comp
            ((innerSL ℝ).continuous.comp
              (continuous_const.sub (continuous_const.mul continuous_id)))
            continuous_const
        exact hsc.smul hop.continuousOn
      exact hcont_on.continuousWithinAt ha
    · have h0 : (fun b ↦ F' b z) = fun _ ↦ 0 := funext fun b ↦ by
        simp [F', image_eq_zero_of_notMem_tsupport hz]
      rw [h0]
      exact continuousWithinAt_const
  have hw_cd : ContDiffOn ℝ 1 (twoDimCorr ψℂ) (Metric.ball 0 R) := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun a ha ↦ (hhasFDeriv a ha).differentiableAt.differentiableWithinAt,
      fun htop ↦ by simp at htop,
      contDiffOn_zero.mpr (hcont_fd.congr fun a ha ↦ (hhasFDeriv a ha).fderiv)⟩
  refine ⟨h1_lt_R, hF_int, hw_cd, fun ηℂ ↦ ?_⟩
  have hΔηℂ_out : ∀ z ∉ (Ωℂ : Set ℂ), Δ (ηℂ : ℂ → ℝ) z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hz (ηℂ.tsupport_subset (tsupport_laplacian_subset _ hm))
  have hΔℂ_cont : Continuous (Δ (ηℂ : ℂ → ℝ)) :=
    (ηℂ.contDiff.of_le (by simp)).continuous_laplacian
  obtain ⟨BΔ, hBΔ⟩ := hΔℂ_cont.bounded_above_of_compact_support ηℂ.hasCompactSupport.laplacian
  let BΔ' : ℝ := max BΔ 0
  have hΔ_bd : ∀ z : ℂ, ‖Δ (ηℂ : ℂ → ℝ) z‖ ≤ BΔ' := fun z ↦ (hBΔ z).trans (le_max_left _ _)
  have hprod_int : Integrable (fun p : ℂ × ℂ ↦ Δ (ηℂ : ℂ → ℝ) p.1 * F p.1 p.2) (νℂ.prod νℂ) := by
    have hmF : Measurable (Function.uncurry F) := by
      simp_rw [F, TauCeti.planarNewtonianKernel_def]
      have hm_arg : Measurable fun p : ℂ × ℂ ↦ 1 - starRingEnd ℂ p.2 * p.1 :=
        measurable_const.sub ((continuous_star.measurable.comp measurable_snd).mul measurable_fst)
      exact (measurable_const.mul hm_arg.norm.log).mul
        (hψℂ_cont.measurable.comp measurable_snd)
    have hmem_prod : ∀ᵐ p : ℂ × ℂ ∂(νℂ.prod νℂ), p.1 ∈ (Ωℂ : Set ℂ) := by
      rw [show νℂ.prod νℂ = (volume.prod volume).restrict
          ((Ωℂ : Set ℂ) ×ˢ (Ωℂ : Set ℂ)) by simp [νℂ, Ωℂ, Measure.prod_restrict]]
      filter_upwards [ae_restrict_mem (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet)]
        with p hp using hp.1
    refine ((integrable_const (BΔ' * M₀)).mono'
      (hΔℂ_cont.aestronglyMeasurable.comp_fst.mul hmF.aestronglyMeasurable) ?_)
    filter_upwards [hmem_prod] with p hp1
    have hp1R : p.1 ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball h1_lt_R.le hp1
    rw [norm_mul]
    exact mul_le_mul (hΔ_bd p.1) (hF_bd p.1 hp1R p.2) (norm_nonneg _) (le_max_right _ _)
  change ∫ z, Δ (ηℂ : ℂ → ℝ) z * ∫ y, F z y ∂νℂ ∂νℂ = 0
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f := fun z y ↦ Δ (ηℂ : ℂ → ℝ) z * F z y) hprod_int]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  change ∫ z in (Ωℂ : Set ℂ), Δ (ηℂ : ℂ → ℝ) z * F z y = 0
  have hmul : ∫ z in (Ωℂ : Set ℂ), Δ (ηℂ : ℂ → ℝ) z * F z y =
      ψℂ y * ∫ z in (Ωℂ : Set ℂ),
        Δ (ηℂ : ℂ → ℝ) z * TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [F]
    rw [hkern_eq y z]; ring
  have harm : HarmonicOnNhd
      (fun z : ℂ ↦ TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ y * z)) Ωℂ := by
    intro z hz
    have hy1 : ‖y‖ < 1 := by simpa [Ωℂ] using hy
    have hz1 : ‖z‖ < 1 := by simpa [Ωℂ] using hz
    have hmul_lt : ‖starRingEnd ℂ y * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg y, norm_nonneg z]
    have hne : (1 : ℂ) - starRingEnd ℂ y * z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      have hn := congrArg norm h
      simp only [norm_one] at hn
      linarith
    exact (analyticAt_const.sub
      (analyticAt_const.mul analyticAt_id)).harmonicAt_planarNewtonianKernel hne
  have hz0 := harm.integral_laplacian_smul_eq_zero (μ := volume) ηℂ
  simp only [smul_eq_mul] at hz0
  rw [hmul, setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
    rw [hΔηℂ_out z hz, zero_mul]), hz0, mul_zero]

private lemma unitBall_two_exists_weakSolutionDirichlet (ψ : 𝓓(unitBallOpens 2, ℝ)) :
    ∃ u : W1p0 volume (unitBallOpens 2) 2,
      IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (testFunctionLp 2 ψ) u ∧
      (W1p.value (u : W1p volume (unitBallOpens 2) 2)
        =ᵐ[volume.restrict (unitBallOpens 2 : Set (EuclideanSpace ℝ (Fin 2)))]
          fun x ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            unitBallGreenKernel 2 x y * ψ y) := by
  let e := euclidFin2EquivComplex
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω := unitBallOpens 2
  let Ωℂ : Opens ℂ := ⟨Metric.ball 0 1, isOpen_ball⟩
  let ν : Measure E := volume.restrict (Ω : Set E)
  let νℂ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isBounded_ball.measure_lt_top⟩
  let ψℂ : ℂ → ℝ := fun z ↦ ψ (e.symm z)
  have hψℂ_cd : ContDiff ℝ 2 ψℂ := (ψ.contDiff.of_le (by simp)).comp e.symm.contDiff
  have hψℂ_cpt : HasCompactSupport ψℂ :=
    ψ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
  have hψℂ_out : ∀ z ∉ Metric.ball (0 : ℂ) 1, ψℂ z = 0 := fun z hz ↦ by
    apply ψ.zero_on_compl
    have hz' : ‖e.symm z‖ ≥ 1 := by
      rw [e.symm.norm_map]; exact not_lt.mp (by simpa [Metric.mem_ball] using hz)
    simpa [Ω, coe_unitBallOpens, not_lt] using hz'
  obtain ⟨r, hr_ge, hr_lt, hr_subE⟩ := exists_closedBall_subset_ball_testFunction ψ
  have hr_sub : tsupport ψℂ ⊆ Metric.closedBall 0 r :=
    tsupport_comp_symm_subset_closedBall ψ hr_subE
  have hr_pos : 0 < r := by linarith
  obtain ⟨h1_lt_R, hF_int, hw_cd, hw_orth⟩ :=
    twoDimCorr_properties hr_pos hr_lt hψℂ_cd.continuous hψℂ_cpt hr_sub
  let R : ℝ := (1 + (1 + r⁻¹) / 2) / 2
  have hkern_eq (a z : ℂ) : TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ a * z) =
      TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) := by
    apply TauCeti.planarNewtonianKernel_eq_of_norm_eq
    calc ‖1 - starRingEnd ℂ a * z‖ = ‖starRingEnd ℂ (1 - starRingEnd ℂ a * z)‖ :=
        (Complex.norm_conj _).symm
      _ = ‖1 - starRingEnd ℂ z * a‖ := by simp [map_sub, map_mul, mul_comm]
  let uℂ : ℂ → ℝ := fun a ↦ ∫ z in Metric.ball (0 : ℂ) 1, TauCeti.planarGreenKernel a z * ψℂ z
  have hconv_cd : ContDiff ℝ 2 (TauCeti.planarNewtonianKernel ⋆ ψℂ) :=
    TauCeti.contDiff_planarNewtonianKernel_convolution (hψℂ_cd.of_le (by simp)) hψℂ_cpt
  have huℂ_eq : ∀ a ∈ Metric.ball (0 : ℂ) R,
      uℂ a = (TauCeti.planarNewtonianKernel ⋆ ψℂ) a - twoDimCorr ψℂ a := fun a ha ↦ by
    have hni : Integrable (fun z ↦ TauCeti.planarNewtonianKernel (a - z) * ψℂ z) νℂ := by
      let g : ℂ → ℝ := fun z ↦ ψℂ (a - z)
      have hg_cont : Continuous g := hψℂ_cd.continuous.comp (continuous_const.sub continuous_id)
      have hg_cpt : HasCompactSupport g := hψℂ_cpt.comp_homeomorph (Homeomorph.subLeft a)
      have hint0 : Integrable (fun z ↦ TauCeti.planarNewtonianKernel z * ψℂ (a - z)) volume := by
        simpa [g, smul_eq_mul] using
          TauCeti.locallyIntegrable_planarNewtonianKernel.integrable_smul_right_of_hasCompactSupport
            hg_cont hg_cpt
      have hmp := (volume : Measure ℂ).measurePreserving_sub_left a
      have hint1 : Integrable
          ((fun z ↦ TauCeti.planarNewtonianKernel (a - z) * ψℂ z) ∘ (Homeomorph.subLeft a))
          volume := by
        simpa only [Function.comp_def, Homeomorph.subLeft_apply, sub_sub_cancel] using hint0
      exact ((hmp.integrable_comp_emb (Homeomorph.subLeft a).measurableEmbedding).mp hint1).restrict
    have hconv_eq : (TauCeti.planarNewtonianKernel ⋆ ψℂ) a =
        ∫ z in Metric.ball (0 : ℂ) 1, TauCeti.planarNewtonianKernel (a - z) * ψℂ z := by
      rw [MeasureTheory.convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      rw [← integral_sub_left_eq_self
        (fun t ↦ TauCeti.planarNewtonianKernel t * ψℂ (a - t)) volume a]
      simp only [sub_sub_cancel]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro z hz
      rw [hψℂ_out z hz, mul_zero]
    have hsub : (fun z ↦ TauCeti.planarGreenKernel a z * ψℂ z) = fun z ↦
        TauCeti.planarNewtonianKernel (a - z) * ψℂ z -
          TauCeti.planarNewtonianKernel (1 - starRingEnd ℂ z * a) * ψℂ z := by
      ext z
      rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_sub_comm z a,
        hkern_eq a z, sub_mul]
    dsimp only [uℂ, twoDimCorr]
    rw [hsub, integral_sub hni (hF_int a ha), hconv_eq]
  have huℂ_cd : ContDiffOn ℝ 1 uℂ (Metric.ball 0 R) :=
    ((hconv_cd.contDiffOn.of_le (by simp)).sub hw_cd).congr huℂ_eq
  let u_ψ : E → ℝ := fun x ↦
    ∫ y in Metric.ball (0 : E) 1, unitBallGreenKernel 2 x y * ψ y
  have hu_comp : ∀ x : E, u_ψ x = uℂ (e x) := fun x ↦ by
    dsimp only [u_ψ, uℂ]
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have heM : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      euclidFin2EquivComplex_measurePreserving
    rw [← heM.symm.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hsym : e.toHomeomorph.toMeasurableEquiv.symm z = e.symm z := rfl
    dsimp only
    rw [hsym]
    have hmem : e.symm z ∈ Metric.ball (0 : E) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, dist_zero_right, e.symm.norm_map]
    by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
    · have hz' : e.symm z ∈ Metric.ball (0 : E) 1 := hmem.mpr hz
      rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
      dsimp only [ψℂ]
      rw [unitBallGreenKernel_two, e.apply_symm_apply]
    · have hz' : e.symm z ∉ Metric.ball (0 : E) 1 := mt hmem.mp hz
      rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
  have hu_cd : ContDiffOn ℝ 1 u_ψ (Metric.ball 0 R) := by
    have hmaps : Set.MapsTo e (Metric.ball (0 : E) R) (Metric.ball (0 : ℂ) R) := fun x hx ↦ by
      simpa [Metric.mem_ball, dist_zero_right, e.norm_map] using hx
    exact (huℂ_cd.comp e.contDiff.contDiffOn hmaps).congr fun x _ ↦ hu_comp x
  have hcb_sub : Metric.closedBall (0 : E) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball h1_lt_R
  have hu_cont_cb : ContinuousOn u_ψ (closure (Ω : Set E)) := by
    rw [show (Ω : Set E) = Metric.ball 0 1 from rfl, closure_ball 0 one_ne_zero]
    exact hu_cd.continuousOn.mono hcb_sub
  have hu_zero_fr : ∀ x ∈ frontier (Ω : Set E), u_ψ x = 0 := by
    intro x hx
    rw [show (Ω : Set E) = Metric.ball 0 1 from rfl, frontier_ball 0 one_ne_zero,
      Metric.mem_sphere, dist_zero_right] at hx
    refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
    rw [unitBallGreenKernel_eq_zero_of_norm_eq_one_left hx, zero_mul]
  have hu_memLp : MemLp u_ψ 2 ν := by
    have hcb := hu_cd.continuousOn.mono hcb_sub
    obtain ⟨B, hB⟩ := isCompact_closedBall (0 : E) 1 |>.exists_bound_of_continuousOn hcb
    refine MemLp.of_bound
      ((hcb.mono Metric.ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet)
      (C := B) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hB x (Metric.ball_subset_closedBall hx)
  have hfd_cont_cb : ContinuousOn (fderiv ℝ u_ψ) (Metric.closedBall 0 1) :=
    (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hcb_sub
  have hfd_memLp : MemLp (fderiv ℝ u_ψ) 2 ν := by
    obtain ⟨B', hB'⟩ := isCompact_closedBall (0 : E) 1 |>.exists_bound_of_continuousOn hfd_cont_cb
    refine MemLp.of_bound
      ((hfd_cont_cb.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        isOpen_ball.measurableSet)
      (C := B') ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hB' x (Metric.ball_subset_closedBall hx)
  have hu_weak : HasWeakFDerivOn volume Ω u_ψ (fderiv ℝ u_ψ) := by
    have hΩ_sub : (Ω : Set E) ⊆ Metric.ball 0 R := Metric.ball_subset_ball h1_lt_R.le
    refine hasWeakFDerivOn_of_differentiableOn
      ((hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hΩ_sub |>.locallyIntegrableOn
        isOpen_ball.measurableSet)
      fun x hx ↦ (hu_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hΩ_sub hx))
  obtain ⟨u₀, hu_val, hu_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_memLp hfd_memLp hu_weak
  have hu_mem : u₀ ∈ w1p0Submodule volume Ω 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure ENNReal.ofNat_ne_top isBounded_ball
      hu_cont_cb hu_zero_fr hu_val
  let u : W1p0 volume Ω 2 := ⟨u₀, hu_mem⟩
  have hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
      ((0 : E → E) x) ((0 : E → ℝ) x)) ⊤ (volume.restrict (Ω : Set E)) :=
    memLp_top_const (energyIntegrand (1 : Matrix (Fin 2) (Fin 2) ℝ) (0 : E) (0 : ℝ))
  have htest_eq : ∀ η : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
        (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 η) =
        ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x * η x := by
    intro η
    have hlhs1 : ∫ x in (Ω : Set E),
        ⟪W1p.gradient (u : W1p volume Ω 2) x,
          W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 η) x⟫_ℝ =
        ∫ x in (Ω : Set E), ⟪gradient u_ψ x, gradient (η : E → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [hu_grad, gradientTestFunctionLp_apply_ae (mu := volume) 2 η] with x hx1 hx2
      rw [W1p.gradient_ofTestFunctionₗ, hx1, hx2]
      rfl
    have hlhs2 : ∫ x in (Ω : Set E), ⟪gradient u_ψ x, gradient (η : E → ℝ) x⟫_ℝ =
        ∫ x, ⟪gradient (η : E → ℝ) x, gradient u_ψ x⟫_ℝ := by
      have hcomm : ∫ x in (Ω : Set E), ⟪gradient u_ψ x, gradient (η : E → ℝ) x⟫_ℝ =
          ∫ x in (Ω : Set E), ⟪gradient (η : E → ℝ) x, gradient u_ψ x⟫_ℝ :=
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
      rw [hcomm, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hnot : x ∉ tsupport (η : E → ℝ) := fun hm ↦ hx (η.tsupport_subset hm)
      have hfd0 : gradient (η : E → ℝ) x = 0 := by simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      simp [hfd0]
    have hu_weak_grad : HasWeakFDerivOn volume Ω u_ψ (fun x ↦ innerSL ℝ (gradient u_ψ x)) :=
      hu_weak.congr_ae_deriv (ae_of_all _ fun x ↦ (toDual_gradient (f := u_ψ) (x := x)).symm)
    have hibp := hu_weak_grad.integral_laplacian_smul_eq_neg_integral_inner η
    obtain ⟨rη, _, hrη_lt, hrη_subE⟩ := exists_closedBall_subset_ball_testFunction η
    have hη_tsubℂ : tsupport (fun z : ℂ ↦ η (e.symm z)) ⊆ Ωℂ :=
      (tsupport_comp_symm_subset_closedBall η hrη_subE).trans (Metric.closedBall_subset_ball hrη_lt)
    let ηℂ : 𝓓(Ωℂ, ℝ) :=
      ⟨fun z ↦ η (e.symm z), η.contDiff.comp e.symm.contDiff,
        η.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph, hη_tsubℂ⟩
    have hΔ_out : ∀ x ∉ (Ω : Set E), Δ (η : E → ℝ) x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport
        fun hm ↦ hx (η.tsupport_subset (tsupport_laplacian_subset _ hm))
    have hΔηℂ_out : ∀ z ∉ (Ωℂ : Set ℂ), Δ (ηℂ : ℂ → ℝ) z = 0 := fun z hz ↦
      image_eq_zero_of_notMem_tsupport
        fun hm ↦ hz (ηℂ.tsupport_subset (tsupport_laplacian_subset _ hm))
    have hΔ_comp : ∀ z : ℂ, Δ (ηℂ : ℂ → ℝ) z = Δ (η : E → ℝ) (e.symm z) := fun z ↦ by
      change Δ ((η : E → ℝ) ∘ e.symm) z = Δ (η : E → ℝ) (e.symm z)
      rw [TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm (η : E → ℝ), Function.comp_apply]
    have heM : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
      euclidFin2EquivComplex_measurePreserving
    have hconv_term :
        ∫ x, Δ (η : E → ℝ) x * (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e x) =
          -∫ x in (Ω : Set E), ψ x * η x := by
      have hrew : ∫ x, Δ (η : E → ℝ) x * (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e x) =
          ∫ z, Δ (ηℂ : ℂ → ℝ) z * (TauCeti.planarNewtonianKernel ⋆ ψℂ) z := by
        rw [← heM.symm.integral_comp']
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        change Δ (η : E → ℝ) (e.symm z) * (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e (e.symm z)) = _
        rw [← hΔ_comp z, e.apply_symm_apply]
      have hcd_conv : ContDiffOn ℝ 2 (TauCeti.planarNewtonianKernel ⋆ ψℂ) (Ωℂ : Set ℂ) :=
        hconv_cd.contDiffOn
      have hsc := hcd_conv.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ηℂ
      simp only [smul_eq_mul] at hsc
      rw [hrew, hsc, TauCeti.laplacian_planarNewtonianKernel_convolution
        (hψℂ_cd.of_le (by simp)) hψℂ_cpt]
      have hneg : ∫ z, (ηℂ : ℂ → ℝ) z * (-ψℂ) z = -∫ z in (Ωℂ : Set ℂ), ψℂ z * (ηℂ : ℂ → ℝ) z := by
        rw [← integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          simp [Pi.neg_apply]; ring
        · intro z hz; rw [hψℂ_out z hz, zero_mul, neg_zero]
      rw [hneg]
      congr 1
      rw [show (Ωℂ : Set ℂ) = Metric.ball 0 1 from rfl,
        show (Ω : Set E) = Metric.ball 0 1 from rfl,
        ← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
        ← heM.symm.integral_comp']
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      have hsym : e.toHomeomorph.toMeasurableEquiv.symm z = e.symm z := rfl
      dsimp only
      rw [hsym]
      have hmem : e.symm z ∈ Metric.ball (0 : E) 1 ↔ z ∈ Metric.ball (0 : ℂ) 1 := by
        simp [Metric.mem_ball, dist_zero_right, e.symm.norm_map]
      by_cases hz : z ∈ Metric.ball (0 : ℂ) 1
      · have hz' : e.symm z ∈ Metric.ball (0 : E) 1 := hmem.mpr hz
        rw [Set.indicator_of_mem hz', Set.indicator_of_mem hz]
        rfl
      · have hz' : e.symm z ∉ Metric.ball (0 : E) 1 := mt hmem.mp hz
        rw [Set.indicator_of_notMem hz', Set.indicator_of_notMem hz]
    have hcorr_term : ∫ x, Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x) = 0 := by
      have hrew : ∫ x, Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x) =
          ∫ z in (Ωℂ : Set ℂ), Δ (ηℂ : ℂ → ℝ) z * twoDimCorr ψℂ z := by
        rw [← heM.symm.integral_comp', setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          change Δ (η : E → ℝ) (e.symm z) * twoDimCorr ψℂ (e (e.symm z)) = _
          rw [← hΔ_comp z, e.apply_symm_apply]
        · intro z hz; rw [hΔηℂ_out z hz, zero_mul]
      exact hrew.trans (hw_orth ηℂ)
    have hsplit : ∫ x, Δ (η : E → ℝ) x • u_ψ x = -∫ x in (Ω : Set E), ψ x * η x := by
      have hi1 : Integrable (fun x ↦ Δ (η : E → ℝ) x *
          (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e x)) volume := by
        have hcont : Continuous (fun x ↦ Δ (η : E → ℝ) x *
            (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e x)) :=
          (η.contDiff.of_le (by simp)).continuous_laplacian.mul
            (hconv_cd.continuous.comp e.continuous)
        exact hcont.integrable_of_hasCompactSupport
          (η.hasCompactSupport.laplacian.mul_right)
      have hi2 : Integrable (fun x ↦ Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x)) volume := by
        have hcont_on : ContinuousOn (fun x ↦ Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x))
            (Metric.closedBall 0 1) := by
          refine ((η.contDiff.of_le (by simp)).continuous_laplacian.continuousOn).mul ?_
          exact hw_cd.continuousOn.comp e.continuous.continuousOn fun x hx ↦ by
            have : ‖x‖ ≤ 1 := by simpa using hx
            simpa [Metric.mem_ball, dist_zero_right, e.norm_map] using this.trans_lt h1_lt_R
        have hi_cb : IntegrableOn (fun x ↦ Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x))
            (Metric.closedBall 0 1) volume :=
          hcont_on.integrableOn_compact (isCompact_closedBall 0 1)
        refine (integrableOn_iff_integrable_of_support_subset (s := Metric.closedBall 0 1) ?_).mp
          hi_cb
        intro x hx
        by_contra hnot
        have hxΩ : x ∉ (Ω : Set E) := fun h ↦ hnot (Metric.ball_subset_closedBall h)
        simp [Function.mem_support, hΔ_out x hxΩ] at hx
      calc ∫ x, Δ (η : E → ℝ) x • u_ψ x
        _ = ∫ x, (Δ (η : E → ℝ) x * (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e x) -
              Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x)) := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            dsimp only
            by_cases hx : x ∈ (Ω : Set E)
            · have hxR : e x ∈ Metric.ball (0 : ℂ) R := by
                have : ‖x‖ < 1 := by simpa [Ω] using hx
                simpa [Metric.mem_ball, dist_zero_right, e.norm_map] using this.trans h1_lt_R
              rw [smul_eq_mul, hu_comp x, huℂ_eq (e x) hxR, mul_sub]
            · simp [hΔ_out x hx]
        _ = (∫ x, Δ (η : E → ℝ) x * (TauCeti.planarNewtonianKernel ⋆ ψℂ) (e x)) -
              ∫ x, Δ (η : E → ℝ) x * twoDimCorr ψℂ (e x) := integral_sub hi1 hi2
        _ = -∫ x in (Ω : Set E), ψ x * η x := by rw [hconv_term, hcorr_term, sub_zero]
    have hrhs : ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x * η x =
        ∫ x in (Ω : Set E), ψ x * η x := by
      refine integral_congr_ae ?_
      filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 ψ] with x hx
      rw [hx]
    calc energyFormH1 (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0
          (u : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 η)
      _ = ⟪W1p.gradient (u : W1p volume Ω 2),
            W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 η)⟫_ℝ :=
          energyFormH1_one_zero_zero_eq_inner _ _
      _ = ∫ x in (Ω : Set E),
            ⟪W1p.gradient (u : W1p volume Ω 2) x,
              W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 η) x⟫_ℝ :=
          L2.inner_def _ _
      _ = ∫ x in (Ω : Set E), ⟪gradient u_ψ x, gradient (η : E → ℝ) x⟫_ℝ := hlhs1
      _ = ∫ x, ⟪gradient (η : E → ℝ) x, gradient u_ψ x⟫_ℝ := hlhs2
      _ = ∫ x in (Ω : Set E), ψ x * η x := neg_inj.mp (hibp.symm.trans hsplit)
      _ = ∫ x in (Ω : Set E), testFunctionLp (mu := volume) 2 ψ x * η x := hrhs.symm
  refine ⟨u, ?_, hu_val⟩
  rw [TauCeti.PDE.isWeakSolutionDirichlet_iff_forall_testFunction hcoeff _ u]
  exact htest_eq

/-- For every dimension `n ≥ 2`, the integral operator `unitBallGreenOp n hn` of
`unitBallGreenKernel n` coincides with `TauCeti.PDE.dirichletSolutionOperator` on `L²(ball 0 1)`. -/
theorem unitBallGreenOp_eq_dirichletSolutionOperator {n : ℕ} (hn : 2 ≤ n)
    (hcoeff : MemLp (fun _ : EuclideanSpace ℝ (Fin n) ↦
      energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 0) ⊤
      (volume.restrict (unitBallOpens n)))
    (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    unitBallGreenOp n hn = TauCeti.PDE.dirichletSolutionOperator hcoeff hcoercive := by
  have hdense : Dense (Set.range (testFunctionLp (mu := volume) (Omega := unitBallOpens n) 2)) :=
    dense_iff_closure_eq.mpr (denseRange_testFunctionLp_two n).closure_range
  refine DFunLike.coe_injective (Continuous.ext_on hdense
    (unitBallGreenOp n hn).continuous
    (TauCeti.PDE.dirichletSolutionOperator hcoeff hcoercive).continuous ?_)
  rintro _ ⟨ψ, rfl⟩
  have hex : ∃ u : W1p0 volume (unitBallOpens n) 2,
      IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0
        (testFunctionLp 2 ψ) u ∧
      (W1p.value (u : W1p volume (unitBallOpens n) 2)
        =ᵐ[volume.restrict (unitBallOpens n : Set (EuclideanSpace ℝ (Fin n)))]
          fun x ↦ ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            unitBallGreenKernel n x y * ψ y) := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · exact unitBall_two_exists_weakSolutionDirichlet ψ
    · obtain ⟨u, hu, hu_val⟩ :=
        (PDE.isDirichletGreenKernel_ballGreenKernel hn3).exists_weakSolutionDirichlet ψ
      refine ⟨u, hu, hu_val.mono fun x hx ↦ hx.trans ?_⟩
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only
        rw [unitBallGreenKernel_of_ne_two hn3.ne'])
  obtain ⟨u, hu, hu_val⟩ := hex
  have hueq : u = TauCeti.PDE.weakSolutionDirichlet hcoeff hcoercive (testFunctionLp 2 ψ) :=
    TauCeti.PDE.eq_weakSolutionDirichlet hcoeff hcoercive hu
  have hsol : TauCeti.PDE.dirichletSolutionOperator hcoeff hcoercive (testFunctionLp 2 ψ) =
      W1p.value (TauCeti.PDE.weakSolutionDirichlet hcoeff hcoercive (testFunctionLp 2 ψ) :
        W1p volume (unitBallOpens n) 2) :=
    TauCeti.PDE.dirichletSolutionOperator_apply hcoeff hcoercive (testFunctionLp 2 ψ)
  rw [hsol, ← hueq]
  refine Lp.ext ?_
  filter_upwards [coeFn_unitBallGreenOp hn (testFunctionLp 2 ψ), hu_val] with x hx1 hx2
  rw [hx1, hx2]
  refine integral_congr_ae ?_
  filter_upwards [testFunctionLp_apply_ae (mu := volume) (Omega := unitBallOpens n) 2 ψ] with y hy
  rw [hy]

end

end Papers.arxiv_2504_12818


