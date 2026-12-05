module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheraz Ahmed Khan, Ramon Codina, Hauke
   Gravenkamp, "A variational multiscale approach to goal-oriented error estimation in finite
   element analysis of convection-diffusion-reaction equation problems", arXiv:2505.02946,
   https://arxiv.org/abs/2505.02946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.GoalWeightedResidual
public import Papers.arxiv_2505_02946.GoalErrorEstimation
public import TauCeti.Analysis.Sobolev.W1p.Truncation

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Effectivity Index, Finite Element Bridges, and Conforming `P_1` Instantiations

Formalization of the goal-oriented effectivity index, finite element bridges, and non-degenerate
conforming finite element instantiations for `arXiv:2505.02946`:

1. **Effectivity index and finite element bridges (Section 5)**: effectivity index
   `\mathcal{I}_{\mathrm{eff}} = |Q(u) - Q(u_h)| / |\eta|`, equality of effectivity indices
   under uniform `\tau`, bridge to dual-weighted residual
   (`ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub`), and 2D bilinear `Q_1` SUPG
   nonsingularity (`Matrix.q1SUPG2D`).
2. **Genuine 1D conforming `P_1` finite element instantiation in `H^1_0((0, 1))`**: explicit
   construction of the piecewise-linear `P_1` hat function `\min(2x, 2 - 2x)` inside
   `TauCeti.W1p0 volume unitIntervalOpen 2`, identification with `Matrix.hatFun1D`,
   non-degenerate instantiation of `IsGalerkinPrimalCDR`, and an abstract predicate satisfiability
   witness (`exists_nontrivial_osgsGoalError_unitP1`) for the joint primal/dual OSGS framework.

## Main declarations

* `Papers.«arxiv-2505.02946».effectivityIndex`, `Papers.«arxiv-2505.02946».cdrEffectivityIndex`,
  `Papers.«arxiv-2505.02946».cdrEffectivityIndex_eta1_eq_eta2`,
  `Papers.«arxiv-2505.02946».cdr_dwr_linear_error_eq_weakResidual_sub`,
  `Papers.«arxiv-2505.02946».q1SUPG2D_isUnit_of_divFree`.
* `Papers.«arxiv-2505.02946».E1`, `Papers.«arxiv-2505.02946».pt1`,
  `Papers.«arxiv-2505.02946».unitIntervalOpen`, `Papers.«arxiv-2505.02946».unitP1TentFun`,
  `Papers.«arxiv-2505.02946».unitP1TentW1p0`, `Papers.«arxiv-2505.02946».unitConstField`,
  `Papers.«arxiv-2505.02946».unitP1FESubspace`,
  `Papers.«arxiv-2505.02946».exists_nontrivial_galerkinPrimalCDR_unitP1`,
  `Papers.«arxiv-2505.02946».unitConstSubspaceL2`,
  `Papers.«arxiv-2505.02946».exists_nontrivial_osgsGoalError_unitP1`.
* `Papers.«arxiv-2505.02946».not_bddAbove_printed_verfurthConvectiveQuotients`,
  `Papers.«arxiv-2505.02946».unitTwoCell`,
  `Papers.«arxiv-2505.02946».isMeasurablePartition_unitTwoCell`,
  `Papers.«arxiv-2505.02946».eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau`,
  `Papers.«arxiv-2505.02946».section5_1_printed_formula_nonzero_reaction_residual`.

## Source correspondence

* `main.tex`:
  * Section 2.2 & Section 5 (`\label{effind}`, lines 554–584): `effectivityIndex`,
    `cdrEffectivityIndex`, `cdrEffectivityIndex_eta1_eq_eta2`,
    `exists_nontrivial_galerkinPrimalCDR_unitP1`, `exists_nontrivial_osgsGoalError_unitP1`.

## Formalization notes

See `README.md#formalization-notes` for three machine-checked counterexamples and corrected
formalizations:
1. `not_bddAbove_printed_verfurthConvectiveQuotients` (Section 4.4, unnumbered display after line
   543: denominator `\|v\|_{B_2}` vs `\|w\|_{B_2}` in `\|v\|_{B_1}`).
2. `eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau` (Sections 4.3–4.4, `main.tex` lines 502–512,
   Eq. (39), and lines 523–530: element-uniformity of `\tau_K` required for global `\eta_2 =
   \eta_1`).
3. `section5_1_printed_formula_nonzero_reaction_residual` (Section 5.1, lines 587–594: printed
   analytical formula omits the reaction term `s = 0.1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

/-! ### 1. Effectivity Index and Finite Element Bridges -/

section EffectivityAndBridges

/-- Effectivity index `\mathcal{I}_{\mathrm{eff}} = |Q(u) - Q(u_h)| / |\eta|` for a goal
functional `Q`, exact solution `u`, discrete solution `u_h`, and error estimator `\eta`. -/
def effectivityIndex {V : Type*} (Q : V → ℝ) (u u_h : V) (η : ℝ) : ℝ :=
  |Q u - Q u_h| / |η|

/-- Definitional unfolding of `effectivityIndex`. -/
theorem effectivityIndex_def {V : Type*} (Q : V → ℝ) (u u_h : V) (η : ℝ) :
    effectivityIndex Q u u_h η = |Q u - Q u_h| / |η| :=
  rfl

/-- Nonnegativity of `effectivityIndex`. -/
theorem effectivityIndex_nonneg {V : Type*} (Q : V → ℝ) (u u_h : V) (η : ℝ) :
    0 ≤ effectivityIndex Q u u_h η :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- When `|Q(u) - Q(u_h)| = |\eta|` and `\eta \neq 0`, the effectivity index is `1`. -/
theorem effectivityIndex_eq_one_of_abs_eq {V : Type*} (Q : V → ℝ) (u u_h : V) {η : ℝ}
    (hη : η ≠ 0) (heq : |Q u - Q u_h| = |η|) :
    effectivityIndex Q u u_h η = 1 := by
  rw [effectivityIndex_def, heq, div_self (abs_ne_zero.mpr hη)]

/-- CDR effectivity index `\mathcal{I}_{\mathrm{eff}} = |Q(u) - Q(u_h)| / |\eta|` for the
`L^2` goal functional `cdrQoI q`. -/
def cdrEffectivityIndex {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (q : Lp ℝ 2 (mu.restrict Omega)) (u u_h : TauCeti.W1p0 mu Omega 2) (η : ℝ) : ℝ :=
  effectivityIndex (cdrQoI q) u u_h η

/-- Definitional unfolding of `cdrEffectivityIndex`. -/
theorem cdrEffectivityIndex_def {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)}
    [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    (q : Lp ℝ 2 (mu.restrict Omega)) (u u_h : TauCeti.W1p0 mu Omega 2) (η : ℝ) :
    cdrEffectivityIndex q u u_h η = |cdrQoI q u - cdrQoI q u_h| / |η| :=
  rfl

/-- Under a uniform stabilization parameter `\tau_K = \tau_0` across a measurable partition, the
explicit estimator `\eta_1` and implicit estimator `\eta_2` produce identical global effectivity
indices: `\mathcal{I}_{\mathrm{eff}}(\eta_1) = \mathcal{I}_{\mathrm{eff}}(\eta_2)`. -/
theorem cdrEffectivityIndex_eta1_eq_eta2 {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {ιK : Type*} {mesh : Finset ιK}
    {cell : ιK → Set (EuclideanSpace ℝ ι)} (hpart : IsMeasurablePartition mu Omega mesh cell)
    (τ₀ : ℝ) (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega))) [CompleteSpace W_h]
    (q r Lstar_zh : Lp ℝ 2 (mu.restrict Omega)) (u u_h : TauCeti.W1p0 mu Omega 2) :
    cdrEffectivityIndex q u u_h (eta1GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h q r) =
      cdrEffectivityIndex q u u_h
        (eta2GlobalLp mu mesh cell (fun _ ↦ τ₀) W_h (q - Lstar_zh) r Lstar_zh) := by
  rw [cdrEffectivityIndex_def, cdrEffectivityIndex_def,
    eta2GlobalLp_const_eq_eta1GlobalLp hpart τ₀ W_h q r Lstar_zh]

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Bridge to dual-weighted residual (`ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub`):
for any weak primal solution `u`, weak dual solution `z`, Galerkin primal solution `u_h \in V_h`,
and arbitrary `z_h \in V_h`, `Q(u) - Q(u_h)` equals the weak residual of `B` evaluated at
`z - z_h`. -/
theorem cdr_dwr_linear_error_eq_weakResidual_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2)) (k : ℝ)
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (s : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (hdiv : IsWeakDivFreeOn mu Omega a)
    {f q : Lp ℝ 2 (mu.restrict Omega)} {u u_h z z_h : TauCeti.W1p0 mu Omega 2}
    (hu : IsWeakPrimalCDR k a s f u) (hz : IsWeakDualCDR k a s q z)
    (hu_h : IsGalerkinPrimalCDR V_h k a s f u_h) (hz_h : z_h ∈ V_h) :
    cdrQoI q u - cdrQoI q u_h =
      ContinuousLinearMap.weakResidual
        (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound)
        (cdrForcing f) u_h (z - z_h) := by
  have hB : ∀ v : TauCeti.W1p0 mu Omega 2,
      cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound u v = cdrForcing f v :=
    fun v ↦ by rw [cdrPrimalFormL_apply]; exact hu v
  have hBstar : ∀ v : TauCeti.W1p0 mu Omega 2,
      cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound v z = cdrQoI q v :=
    fun v ↦ by
      rw [cdrPrimalFormL_apply, ← cdrDualForm_eq_cdrPrimalForm k s ha_meas ha_bound hdiv z v]
      exact hz v
  have horth : ∀ v_h ∈ V_h,
      cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound (u - u_h) v_h = 0 :=
    fun v_h hv_h ↦ by
      rw [cdrPrimalFormL_apply, cdrPrimalForm_sub_left k s ha_meas ha_bound u u_h v_h,
        hu v_h, hu_h.2 v_h hv_h, sub_self]
  have hdwr := ContinuousLinearMap.dwr_linear_error_eq_weakResidual_sub
    (cdrPrimalFormL k (a := a) s ha_meas (beta := beta) ha_bound) (cdrForcing f) (cdrQoI q)
    V_h hB hBstar horth hz_h
  simpa only [map_sub] using hdwr

/-- Bridge to 2D uniform `Q_1` bilinear finite elements (`Matrix.q1SUPG2D`): for any positive
diffusion `k > 0`, mesh step `h > 0`, stabilization `\tau \ge 0`, and divergence-free velocity
field `vel`, the discrete 2D `Q_1` convection-diffusion-SUPG matrix is invertible. -/
theorem q1SUPG2D_isUnit_of_divFree (m : ℕ) (x₀ h k τ : ℝ) (hh : 0 < h) (hk : 0 < k)
    (hτ : 0 ≤ τ) (vel : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hdiv : Matrix.IsDivFreeVelocity2D m x₀ h vel) :
    IsUnit (Matrix.q1SUPG2D m x₀ h (fun _ ↦ k) (fun _ ↦ τ) vel) :=
  Matrix.isUnit_q1SUPG2D hh continuousOn_const (fun _ _ ↦ hk)
    continuousOn_const (fun _ _ ↦ hτ) hdiv

end EffectivityAndBridges

/-! ### 2. 1D Domain `(0, 1)`, Conforming `P_1` Hat Function, and Non-Degenerate FE Instances -/

section UnitIntervalFiniteElements

/-- One-dimensional Euclidean space `EuclideanSpace ℝ (Fin 1)`. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- Canonical embedding `ℝ → E1` sending `t` to the constant `Fin 1` vector `(t)`. -/
def pt1 (t : ℝ) : E1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

@[simp] theorem pt1_apply (t : ℝ) (i : Fin 1) : pt1 t i = t := rfl

/-- Eta identity `pt1 (x 0) = x` in `E1`. -/
theorem eta_pt1 (x : E1) : pt1 (x 0) = x := by
  ext i; fin_cases i; rfl

/-- Coordinate projection `E1 →L[ℝ] ℝ` onto index `0`. -/
def e1CoordCLM : E1 →L[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ (0 : Fin 1)

@[simp] theorem e1CoordCLM_apply (x : E1) : e1CoordCLM x = x 0 := rfl

private def e1Equiv : E1 ≃ₜ ℝ where
  toFun x := x 0
  invFun t := pt1 t
  left_inv x := eta_pt1 x
  right_inv _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 _ (0 : Fin 1)
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- Open unit interval `(0, 1) \subset \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 1)`. -/
def unitIntervalOpen : Opens E1 where
  carrier := {x : E1 | x 0 ∈ Ioo (0 : ℝ) 1}
  is_open' := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1))

@[simp] theorem mem_unitIntervalOpen_iff (x : E1) :
    x ∈ unitIntervalOpen ↔ 0 < x 0 ∧ x 0 < 1 :=
  Iff.rfl

/-- Closure of `unitIntervalOpen` is `{x : E1 | x 0 \in [0, 1]}`. -/
theorem closure_unitIntervalOpen :
    closure (unitIntervalOpen : Set E1) = {x : E1 | x 0 ∈ Icc (0 : ℝ) 1} := by
  change closure (e1Equiv ⁻¹' Ioo (0 : ℝ) 1) = e1Equiv ⁻¹' Icc (0 : ℝ) 1
  rw [← e1Equiv.preimage_closure, closure_Ioo (zero_ne_one' ℝ)]

/-- Every point on `frontier unitIntervalOpen` has coordinate `0` or `1`. -/
theorem coord_eq_zero_or_one_of_mem_frontier_unitIntervalOpen {x : E1}
    (hx : x ∈ frontier (unitIntervalOpen : Set E1)) :
    x 0 = 0 ∨ x 0 = 1 := by
  rw [frontier, closure_unitIntervalOpen, interior_eq_iff_isOpen.mpr unitIntervalOpen.isOpen] at hx
  rcases hx with ⟨⟨h0, h1⟩, hnot⟩
  simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff, not_and_or, not_lt] at hnot
  rcases hnot with hle0 | hge1
  · exact Or.inl (le_antisymm hle0 h0)
  · exact Or.inr (le_antisymm h1 hge1)

/-- Boundedness of `unitIntervalOpen` inside `Metric.ball 0 2`. -/
theorem unitIntervalOpen_subset_ball :
    (unitIntervalOpen : Set E1) ⊆ Metric.ball (0 : E1) 2 := by
  intro x hx
  simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff] at hx
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq hx.1.le]
  linarith [hx.2]

/-- Boundedness of `unitIntervalOpen`. -/
theorem isBounded_unitIntervalOpen : Bornology.IsBounded (unitIntervalOpen : Set E1) :=
  Metric.isBounded_ball.subset unitIntervalOpen_subset_ball

/-- Finite measure instance on `unitIntervalOpen`. -/
theorem isFiniteMeasure_unitIntervalOpen :
    IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
  isFiniteMeasure_restrict.2 isBounded_unitIntervalOpen.measure_lt_top.ne

/-- 1D Poincaré inequality on `TauCeti.W1p0 volume unitIntervalOpen 2` with constant `P = 4`. -/
theorem poincare_unitIntervalOpen (v : TauCeti.W1p0 volume unitIntervalOpen 2) :
    ‖TauCeti.W1p.value (v : TauCeti.W1p volume unitIntervalOpen 2)‖ ≤
      4 * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume unitIntervalOpen 2)‖ := by
  have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (Omega := unitIntervalOpen) (c := 0) (R := 2) unitIntervalOpen_subset_ball v.2
  linarith

/-- Reduction of a 1D Lebesgue integral over `{x : E1 | x 0 \in (a, b)}` (`a \le b`) to an
interval integral `\int_a^b f(t)\,dt`. -/
theorem setIntegral_Ioo_e1_eq {a b : ℝ} (hab : a ≤ b) (f : E1 → ℝ) :
    ∫ x in {x : E1 | x 0 ∈ Ioo a b}, f x ∂(volume : Measure E1) =
      ∫ t in a..b, f (pt1 t) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he_mp : MeasurePreserving e (volume : Measure E1) (volume : Measure ℝ) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hpre : e ⁻¹' Ioo a b = {x : E1 | x 0 ∈ Ioo a b} := by
    ext x; rfl
  have hpush := he_mp.setIntegral_preimage_emb e.measurableEmbedding (fun t : ℝ ↦ f (pt1 t))
    (Ioo a b)
  simp_rw [show ∀ x : E1, pt1 (e x) = x from fun x ↦ eta_pt1 x] at hpush
  rw [hpre] at hpush
  rw [hpush, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

/-- Reduction of a 1D set integral over `unitIntervalOpen` to `\int_0^1 f(t)\,dt`. -/
theorem setIntegral_unitIntervalOpen_eq (f : E1 → ℝ) :
    ∫ x in unitIntervalOpen, f x ∂(volume : Measure E1) = ∫ t in (0 : ℝ)..1, f (pt1 t) :=
  setIntegral_Ioo_e1_eq zero_le_one f

/-- Piecewise-linear `P_1` interior tent function on `(0, 1)` for `N = 1` (`h = 1 / 2`):
`\phi_1(x) = \min(2x, 2 - 2x)`. -/
def unitP1TentFun (x : E1) : ℝ := min (2 * x 0) (2 - 2 * x 0)

/-- Definitional unfolding of `unitP1TentFun`. -/
theorem unitP1TentFun_def (x : E1) :
    unitP1TentFun x = min (2 * x 0) (2 - 2 * x 0) :=
  rfl

/-- Agreement of `unitP1TentFun` on `(0, 1)` with `Matrix.hatFun1D (m := 1) 0 (1 / 2) 0` from
`PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin`. -/
theorem unitP1TentFun_eq_hatFun1D {x : E1} (hx : x ∈ (unitIntervalOpen : Set E1)) :
    unitP1TentFun x = Matrix.hatFun1D (m := 1) 0 (1 / 2) 0 (x 0) := by
  simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff] at hx
  rw [unitP1TentFun_def, Matrix.hatFun1D_def, Matrix.gridNode1D_def]
  norm_num
  by_cases hhalf : x 0 ≤ 1 / 2
  · rw [abs_of_nonpos (by linarith), min_eq_left (by linarith)]
    have hpos : 0 ≤ 1 - -(x 0 - 1 / 2) / (1 / 2) := by linarith
    rw [max_eq_right hpos]
    ring
  · push Not at hhalf
    rw [abs_of_pos (by linarith), min_eq_right (by linarith)]
    have hpos : 0 ≤ 1 - (x 0 - 1 / 2) / (1 / 2) := by linarith
    rw [max_eq_right hpos]
    ring

end UnitIntervalFiniteElements

end Papers.arxiv_2505_02946

end

end

public section

noncomputable section

namespace Papers.arxiv_2505_02946

open InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Gradient InnerProductSpace Topology

section UnitIntervalW1pInstances

/-- Constructor for `TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2` from a `C^1((0, 1))`
function with bounded value and bounded classical gradient. -/
def unitIntervalW1pOfBounded {f : E1 → ℝ} {g : E1 → E1}
    (hf : ContDiffOn ℝ 1 f unitIntervalOpen) (M₁ M₂ : ℝ)
    (hbound₁ : ∀ x ∈ (unitIntervalOpen : Set E1), |f x| ≤ M₁)
    (hgrad : ∀ x : E1, ∇ f x = g x) (hg_meas : Measurable g)
    (hbound₂ : ∀ x ∈ (unitIntervalOpen : Set E1), ‖g x‖ ≤ M₂) :
    TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 := by
  have hfin : IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
    isFiniteMeasure_unitIntervalOpen
  have hv_mem : MemLp f 2 ((volume : Measure E1).restrict unitIntervalOpen) := by
    refine MemLp.of_bound
      (hf.continuousOn.aestronglyMeasurable unitIntervalOpen.isOpen.measurableSet) M₁ ?_
    filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hbound₁ x hx
  have hgrad_mem : MemLp (∇ f) 2 ((volume : Measure E1).restrict unitIntervalOpen) := by
    have hgrad_fun : ∇ f = g := funext hgrad
    rw [hgrad_fun]
    refine MemLp.of_bound hg_meas.aestronglyMeasurable M₂ ?_
    filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    exact hbound₂ x hx
  exact (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hf hv_mem hgrad_mem).choose

/-- A.e. value and gradient characterization of `unitIntervalW1pOfBounded`. -/
theorem unitIntervalW1pOfBounded_spec {f : E1 → ℝ} {g : E1 → E1}
    (hf : ContDiffOn ℝ 1 f unitIntervalOpen) (M₁ M₂ : ℝ)
    (hbound₁ : ∀ x ∈ (unitIntervalOpen : Set E1), |f x| ≤ M₁)
    (hgrad : ∀ x : E1, ∇ f x = g x) (hg_meas : Measurable g)
    (hbound₂ : ∀ x ∈ (unitIntervalOpen : Set E1), ‖g x‖ ≤ M₂) :
    TauCeti.W1p.value (unitIntervalW1pOfBounded hf M₁ M₂ hbound₁ hgrad hg_meas hbound₂) =ᵐ[
        (volume : Measure E1).restrict unitIntervalOpen] f ∧
      TauCeti.W1p.gradient (unitIntervalW1pOfBounded hf M₁ M₂ hbound₁ hgrad hg_meas hbound₂) =ᵐ[
        (volume : Measure E1).restrict unitIntervalOpen] g := by
  have hfin : IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
    isFiniteMeasure_unitIntervalOpen
  have hv_mem : MemLp f 2 ((volume : Measure E1).restrict unitIntervalOpen) := by
    refine MemLp.of_bound
      (hf.continuousOn.aestronglyMeasurable unitIntervalOpen.isOpen.measurableSet) M₁ ?_
    filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs]
    exact hbound₁ x hx
  have hgrad_mem : MemLp (∇ f) 2 ((volume : Measure E1).restrict unitIntervalOpen) := by
    have hgrad_fun : ∇ f = g := funext hgrad
    rw [hgrad_fun]
    refine MemLp.of_bound hg_meas.aestronglyMeasurable M₂ ?_
    filter_upwards [ae_restrict_mem unitIntervalOpen.isOpen.measurableSet] with x hx
    exact hbound₂ x hx
  have hsp :=
    (TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hf hv_mem hgrad_mem).choose_spec
  exact ⟨hsp.1, hsp.2.trans (ae_of_all _ hgrad)⟩

/-- Affine `W^{1, 2}((0, 1))` auxiliary element `x \mapsto 2x - 1`. -/
def affineMidW1p : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 :=
  unitIntervalW1pOfBounded
    (f := fun y : E1 ↦ 2 * y 0 - 1) (g := fun _ : E1 ↦ pt1 2)
    ((contDiff_const.mul e1CoordCLM.contDiff).sub contDiff_const).contDiffOn
    1 2
    (fun x hx ↦ by
      simp only [SetLike.mem_coe, mem_unitIntervalOpen_iff] at hx
      rw [abs_le]
      constructor <;> linarith)
    (fun x ↦ by
      have hfd : HasFDerivAt (fun y : E1 ↦ 2 * y 0 - 1) ((2 : ℝ) • e1CoordCLM) x := by
        simpa using (e1CoordCLM.hasFDerivAt.const_mul 2).sub_const 1
      rw [gradient, hfd.fderiv, map_smul]
      ext i; fin_cases i
      have hinner : ⟪(toDual ℝ E1).symm e1CoordCLM, pt1 1⟫_ℝ = e1CoordCLM (pt1 1) :=
        InnerProductSpace.toDual_symm_apply
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      have hcoord : ((toDual ℝ E1).symm e1CoordCLM) 0 = 1 := by
        simpa [pt1_apply, e1CoordCLM_apply, dotProduct, Finset.univ_unique] using hinner
      change (2 : ℝ) * ((toDual ℝ E1).symm e1CoordCLM) 0 = (pt1 2) 0
      rw [hcoord, pt1_apply]
      ring)
    measurable_const
    (fun _ _ ↦ by
      rw [EuclideanSpace.norm_eq]
      simp [pt1_apply])

private lemma value_affineMidW1p_ae :
    TauCeti.W1p.value affineMidW1p =ᵐ[(volume : Measure E1).restrict unitIntervalOpen]
      fun x : E1 ↦ 2 * x 0 - 1 :=
  (unitIntervalW1pOfBounded_spec (f := fun y : E1 ↦ 2 * y 0 - 1) (g := fun _ : E1 ↦ pt1 2)
    _ _ _ _ _ _ _).1

/-- Raw `W^{1, 2}((0, 1))` tent element `1 - (2x - 1)_+ - (1 - 2x)_+` before boundary trace
packaging. -/
def unitP1TentRaw : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2 :=
  have _ : IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
    isFiniteMeasure_unitIntervalOpen
  TauCeti.W1p.const 1 - TauCeti.W1p.posPart (by norm_num) affineMidW1p -
    TauCeti.W1p.posPart (by norm_num) (-affineMidW1p)

private lemma value_unitP1TentRaw_ae :
    TauCeti.W1p.value unitP1TentRaw =ᵐ[(volume : Measure E1).restrict unitIntervalOpen]
      unitP1TentFun := by
  have _ : IsFiniteMeasure ((volume : Measure E1).restrict unitIntervalOpen) :=
    isFiniteMeasure_unitIntervalOpen
  have hsub1 : TauCeti.W1p.value (TauCeti.W1p.const 1 -
        TauCeti.W1p.posPart (by norm_num) affineMidW1p :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =
      TauCeti.W1p.value (TauCeti.W1p.const 1 :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) -
        TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) affineMidW1p) := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
  have hsub2 : TauCeti.W1p.value unitP1TentRaw =
      TauCeti.W1p.value (TauCeti.W1p.const 1 -
        TauCeti.W1p.posPart (by norm_num) affineMidW1p :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) -
        TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) (-affineMidW1p)) := by
    rw [unitP1TentRaw, ← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply]
  filter_upwards [Lp.coeFn_sub
      (TauCeti.W1p.value (TauCeti.W1p.const 1 -
        TauCeti.W1p.posPart (by norm_num) affineMidW1p :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2))
      (TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) (-affineMidW1p))),
    Lp.coeFn_sub
      (TauCeti.W1p.value (TauCeti.W1p.const 1 :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2))
      (TauCeti.W1p.value (TauCeti.W1p.posPart (by norm_num) affineMidW1p)),
    Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ),
    Lp.coeFn_posPart (TauCeti.W1p.value affineMidW1p),
    Lp.coeFn_posPart (TauCeti.W1p.value (-affineMidW1p)),
    TauCeti.W1p.value_neg_ae affineMidW1p,
    value_affineMidW1p_ae] with x hs2 hs1 hc hp1 hp2 hneg haff
  rw [hsub2, hs2, Pi.sub_apply, hsub1, hs1, Pi.sub_apply, TauCeti.W1p.value_const, hc,
    Function.const_apply, TauCeti.W1p.value_posPart, TauCeti.W1p.value_posPart, hp1, hp2,
    hneg, Pi.neg_apply, haff, unitP1TentFun_def]
  change 1 - max (2 * x 0 - 1) 0 - max (-(2 * x 0 - 1)) 0 = min (2 * x 0) (2 - 2 * x 0)
  rcases le_total (2 * x 0) 1 with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
    ring

/-- The 1D conforming `P_1` hat function `\phi_1 \in H^1_0((0, 1))` (`TauCeti.W1p0`). -/
def unitP1TentW1p0 : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 :=
  ⟨unitP1TentRaw, by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      isBounded_unitIntervalOpen ?_ (fun x hx ↦ ?_) value_unitP1TentRaw_ae
    · have hcont : Continuous unitP1TentFun :=
        (continuous_const.mul e1CoordCLM.continuous).min
          (continuous_const.sub (continuous_const.mul e1CoordCLM.continuous))
      exact hcont.continuousOn
    · rw [unitP1TentFun_def]
      rcases coord_eq_zero_or_one_of_mem_frontier_unitIntervalOpen hx with h0 | h1
      · simp [h0]
      · simp [h1]⟩

/-- A.e. value identification of `unitP1TentW1p0` with `unitP1TentFun`. -/
theorem value_unitP1TentW1p0_ae :
    TauCeti.W1p.value (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =ᵐ[
      (volume : Measure E1).restrict unitIntervalOpen] unitP1TentFun :=
  value_unitP1TentRaw_ae

/-- Exact `L^2((0, 1))` squared norm `\|\phi_1\|_{L^2((0, 1))}^2 = 1 / 3` of the `N = 1`
conforming `P_1` hat function. -/
theorem norm_value_unitP1TentW1p0_sq :
    ‖TauCeti.W1p.value (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ^
        2 = 1 / 3 := by
  have hint_eq :
      ‖TauCeti.W1p.value
          (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ^ 2 =
        ∫ x in unitIntervalOpen, unitP1TentFun x * unitP1TentFun x ∂(volume : Measure E1) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [value_unitP1TentW1p0_ae] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial]
  rw [hint_eq, setIntegral_unitIntervalOpen_eq]
  have hcont : Continuous (fun t : ℝ ↦ unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t)) := by
    have ht : Continuous (fun t : ℝ ↦ unitP1TentFun (pt1 t)) :=
      (continuous_const.mul continuous_id).min
        (continuous_const.sub (continuous_const.mul continuous_id))
    exact ht.mul ht
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t) = 1 / 6 := by
    have hcongr : ∫ t in (0 : ℝ)..(1 / 2), unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t) =
        ∫ t in (0 : ℝ)..(1 / 2), 4 * t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      rw [unitP1TentFun_def, pt1_apply, min_eq_left (by linarith [ht.2])]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, @integral_pow (0 : ℝ) (1 / 2) 2]
    norm_num
  have hR : ∫ t in (1 / 2 : ℝ)..1, unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t) = 1 / 6 := by
    have hcongr : ∫ t in (1 / 2 : ℝ)..1, unitP1TentFun (pt1 t) * unitP1TentFun (pt1 t) =
        ∫ t in (1 / 2 : ℝ)..1, 4 * (1 - t) ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      rw [unitP1TentFun_def, pt1_apply, min_eq_right (by linarith [ht.1])]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 3) ((1 - t) ^ 2) t := fun t _ ↦ by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 3).neg.div_const 3
        using 1
      simp only [Pi.sub_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2).intervalIntegrable (1 / 2) 1)]
    norm_num
  rw [hL, hR]
  norm_num

/-- Non-degeneracy of the 1D `P_1` hat function `unitP1TentW1p0 \neq 0`. -/
theorem unitP1TentW1p0_ne_zero : unitP1TentW1p0 ≠ 0 := by
  intro h0
  have hn := norm_value_unitP1TentW1p0_sq
  have hv0 : TauCeti.W1p.value
      (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := by
    have hzero : ((0 : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := rfl
    rw [h0, hzero, ← TauCeti.W1p.valueL_apply, map_zero]
  rw [hv0, norm_zero, zero_pow two_ne_zero] at hn
  norm_num at hn

/-- Constant `L^2((0, 1))` unit forcing function `f \equiv 1`. -/
def unitConstOneL2 : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen) :=
  have _ := isFiniteMeasure_unitIntervalOpen
  MeasureTheory.Lp.const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ)

/-- Inner product of `unitConstOneL2` against the `P_1` hat function `\phi_1` equals `1 / 2`. -/
theorem cdrForcing_unitConstOneL2_tent :
    cdrForcing unitConstOneL2 unitP1TentW1p0 = 1 / 2 := by
  rw [cdrForcing_eq_setIntegral]
  have hint_eq : ∫ x in unitIntervalOpen,
        unitConstOneL2 x * TauCeti.W1p.value (unitP1TentW1p0 :
          TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) x ∂(volume : Measure E1) =
      ∫ x in unitIntervalOpen, unitP1TentFun x ∂(volume : Measure E1) := by
    have _ := isFiniteMeasure_unitIntervalOpen
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ),
      value_unitP1TentW1p0_ae] with x hfx htx
    change (MeasureTheory.Lp.const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ)) x *
      _ = _
    rw [hfx, Function.const_apply, one_mul, htx]
  rw [hint_eq, setIntegral_unitIntervalOpen_eq]
  have hcont : Continuous (fun t : ℝ ↦ unitP1TentFun (pt1 t)) :=
    (continuous_const.mul continuous_id).min
      (continuous_const.sub (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)]
  have hL : ∫ t in (0 : ℝ)..(1 / 2), unitP1TentFun (pt1 t) = 1 / 4 := by
    have hcongr : ∫ t in (0 : ℝ)..(1 / 2), unitP1TentFun (pt1 t) =
        ∫ t in (0 : ℝ)..(1 / 2), 2 * t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      rw [unitP1TentFun_def, pt1_apply, min_eq_left (by linarith [ht.2])]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hpow := @integral_pow (0 : ℝ) (1 / 2) 1
    simp only [pow_one] at hpow
    rw [hpow]
    norm_num
  have hR : ∫ t in (1 / 2 : ℝ)..1, unitP1TentFun (pt1 t) = 1 / 4 := by
    have hcongr : ∫ t in (1 / 2 : ℝ)..1, unitP1TentFun (pt1 t) =
        ∫ t in (1 / 2 : ℝ)..1, 2 * (1 - t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by norm_num)] at ht
      rw [unitP1TentFun_def, pt1_apply, min_eq_right (by linarith [ht.1])]
      ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 2 / 2) (1 - t) t := fun t _ ↦ by
      convert (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).pow 2).neg.div_const 2
        using 1
      simp only [Pi.sub_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t).intervalIntegrable (1 / 2) 1)]
    norm_num
  rw [hL, hR]
  norm_num

/-- Constant vector field `a(x) = (a_0)` on `E1`. -/
def unitConstField (a₀ : ℝ) : E1 → E1 := fun _ ↦ pt1 a₀

private lemma norm_unitConstField_le (a₀ : ℝ) (x : E1) : ‖unitConstField a₀ x‖ ≤ |a₀| := by
  rw [EuclideanSpace.norm_eq]
  simp [unitConstField, pt1_apply, Real.sqrt_sq_eq_abs]

private lemma isWeakDivFreeOn_unitConstField (a₀ : ℝ) :
    IsWeakDivFreeOn (volume : Measure E1) unitIntervalOpen (unitConstField a₀) := by
  refine isWeakDivFreeOn_of_contDiffOn contDiffOn_const fun x _ ↦ ?_
  have hf0 : fderiv ℝ (unitConstField a₀) x = 0 := fderiv_const_apply (pt1 a₀)
  simp [hf0]

/-- One-dimensional conforming `P_1` finite element subspace `V_h = \mathrm{span}\{\phi_1\} \le
H^1_0((0, 1))` (`h = 1 / 2`). -/
def unitP1FESubspace : Submodule ℝ (TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :=
  Submodule.span ℝ {unitP1TentW1p0}

/-- `unitP1FESubspace` is complete (as a finite-dimensional subspace of `H^1_0((0, 1))`). -/
theorem completeSpace_unitP1FESubspace : CompleteSpace unitP1FESubspace :=
  have _ : FiniteDimensional ℝ unitP1FESubspace :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton unitP1TentW1p0)
  FiniteDimensional.completeSpace ℝ unitP1FESubspace

/-- Non-degenerate conforming `P_1` Galerkin CDR instantiation on `(0, 1)`: for any `k > 0`,
`s \ge 0`, constant convection `a`, and constant forcing `f = 1`, `IsGalerkinPrimalCDR
unitP1FESubspace k a s f u_h` admits a unique solution `u_h` with `u_h \neq 0`. -/
theorem exists_nontrivial_galerkinPrimalCDR_unitP1 {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    ∃! u_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      IsGalerkinPrimalCDR unitP1FESubspace k (unitConstField a₀) s unitConstOneL2 u_h ∧
        u_h ≠ 0 := by
  have _ : CompleteSpace unitP1FESubspace := completeSpace_unitP1FESubspace
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) :=
    aestronglyMeasurable_const
  have hcoer := isCoercive_cdrPrimalFormL_of_poincare (a := unitConstField a₀) hk hs ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀)
    poincare_unitIntervalOpen
  obtain ⟨u_h, hu_h, hu_uniq⟩ :=
    existsUnique_isGalerkinPrimalCDR hcoer unitP1FESubspace unitConstOneL2
  have hu_ne : u_h ≠ 0 := by
    intro hzero
    have htent_mem : unitP1TentW1p0 ∈ unitP1FESubspace :=
      Submodule.subset_span (Set.mem_singleton unitP1TentW1p0)
    have hgal := hu_h.2 unitP1TentW1p0 htent_mem
    have hzero_left : cdrPrimalForm k (unitConstField a₀) s 0 unitP1TentW1p0 = 0 := by
      have hmap := DFunLike.congr_fun
        ((cdrPrimalFormL k (a := unitConstField a₀) s ha_meas
          (fun x _ ↦ norm_unitConstField_le a₀ x)).map_zero)
        unitP1TentW1p0
      simpa only [zero_apply, cdrPrimalFormL_apply] using hmap
    rw [hzero, hzero_left, cdrForcing_unitConstOneL2_tent] at hgal
    norm_num at hgal
  refine ⟨u_h, ⟨hu_h, hu_ne⟩, fun y ⟨hy, _⟩ ↦ hu_uniq y hy⟩

/-- Constant subspace `W_h = \mathrm{span}\{1\} \le L^2((0, 1))`. -/
def unitConstSubspaceL2 : Submodule ℝ (Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) :=
  Submodule.span ℝ {unitConstOneL2}

/-- `unitConstSubspaceL2` is complete. -/
theorem completeSpace_unitConstSubspaceL2 : CompleteSpace unitConstSubspaceL2 :=
  have _ : FiniteDimensional ℝ unitConstSubspaceL2 :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton unitConstOneL2)
  FiniteDimensional.completeSpace ℝ unitConstSubspaceL2

private lemma unitP1TentW1p0_mem_unitP1FESubspace : unitP1TentW1p0 ∈ unitP1FESubspace :=
  Submodule.subset_span (Set.mem_singleton unitP1TentW1p0)

private lemma unitConstOneL2_mem_unitConstSubspaceL2 : unitConstOneL2 ∈ unitConstSubspaceL2 :=
  Submodule.subset_span (Set.mem_singleton unitConstOneL2)

private lemma exists_smul_tent_of_mem_unitP1FESubspace
    {v : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2}
    (hv : v ∈ unitP1FESubspace) :
    ∃ c : ℝ, c • unitP1TentW1p0 = v :=
  Submodule.mem_span_singleton.mp hv

private lemma unitP1_weak_solutions_exist {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    ∃ u z : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      ‖TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 ∧
      ‖TauCeti.W1p.value (z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 ∧
      IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u ∧
      IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z := by
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) :=
    aestronglyMeasurable_const
  have hcoerP := isCoercive_cdrPrimalFormL_of_poincare (a := unitConstField a₀) hk hs ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀)
    poincare_unitIntervalOpen
  have hcoerD := isCoercive_cdrDualFormL_of_poincare (a := unitConstField a₀) hk hs ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀)
    poincare_unitIntervalOpen
  let u := weakPrimalCDR hcoerP unitConstOneL2
  let z := weakDualCDR hcoerD unitConstOneL2
  have hu : IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u :=
    isWeakPrimalCDR_weakPrimalCDR hcoerP unitConstOneL2
  have hz : IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z :=
    isWeakDualCDR_weakDualCDR hcoerD unitConstOneL2
  have hu_val :
      ‖TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 := by
    intro hnorm
    have hval : TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 :=
      norm_eq_zero.mp hnorm
    have hzero : u = 0 := Subtype.ext (TauCeti.W1p.ext_value
      (hval.trans (by simp [← TauCeti.W1p.valueL_apply])))
    have hu_tent := hu unitP1TentW1p0
    have hzero_left : cdrPrimalForm k (unitConstField a₀) s 0 unitP1TentW1p0 = 0 := by
      have hmap := DFunLike.congr_fun
        ((cdrPrimalFormL k (a := unitConstField a₀) s ha_meas
          (fun x _ ↦ norm_unitConstField_le a₀ x)).map_zero)
        unitP1TentW1p0
      simpa only [zero_apply, cdrPrimalFormL_apply] using hmap
    rw [hzero, hzero_left, cdrForcing_unitConstOneL2_tent] at hu_tent
    norm_num at hu_tent
  have hz_val :
      ‖TauCeti.W1p.value (z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 := by
    intro hnorm
    have hval : TauCeti.W1p.value (z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 :=
      norm_eq_zero.mp hnorm
    have hzero : z = 0 := Subtype.ext (TauCeti.W1p.ext_value
      (hval.trans (by simp [← TauCeti.W1p.valueL_apply])))
    have hz_tent := hz unitP1TentW1p0
    have hzero_left : cdrDualForm k (unitConstField a₀) s 0 unitP1TentW1p0 = 0 := by
      have hmap := DFunLike.congr_fun
        ((cdrDualFormL k (a := unitConstField a₀) s ha_meas
          (fun x _ ↦ norm_unitConstField_le a₀ x)).map_zero)
        unitP1TentW1p0
      simpa only [zero_apply, cdrDualFormL_apply] using hmap
    rw [hzero, hzero_left, cdrQoI_def, cdrForcing_unitConstOneL2_tent] at hz_tent
    norm_num at hz_tent
  exact ⟨u, z, hu_val, hz_val, hu, hz⟩

private structure UnitP1WeakData (k s a₀ : ℝ) where
  u : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2
  z : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2
  hu_val : ‖TauCeti.W1p.value (u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0
  hz_val : ‖TauCeti.W1p.value (z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0
  hu : IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u
  hz : IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z

private noncomputable def unitP1WeakData {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    UnitP1WeakData k s a₀ :=
  let h := unitP1_weak_solutions_exist (a₀ := a₀) hk hs
  { u := h.choose
    z := h.choose_spec.choose
    hu_val := h.choose_spec.choose_spec.1
    hz_val := h.choose_spec.choose_spec.2.1
    hu := h.choose_spec.choose_spec.2.2.1
    hz := h.choose_spec.choose_spec.2.2.2 }

private lemma unitP1_galerkin_solution_exists {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    ∃ u_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2,
      IsGalerkinPrimalCDR unitP1FESubspace k (unitConstField a₀) s unitConstOneL2 u_h ∧
      ‖TauCeti.W1p.value (u_h : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 := by
  have hex := (exists_nontrivial_galerkinPrimalCDR_unitP1 (a₀ := a₀) hk hs).exists
  let u_h := hex.choose
  have huh_gal : IsGalerkinPrimalCDR unitP1FESubspace k (unitConstField a₀) s unitConstOneL2 u_h :=
    hex.choose_spec.1
  have huh_ne : u_h ≠ 0 := hex.choose_spec.2
  rcases Submodule.mem_span_singleton.mp huh_gal.1 with ⟨c, hcu⟩
  have hc : c ≠ 0 := fun h0 ↦ huh_ne (by rw [← hcu, h0, zero_smul])
  refine ⟨u_h, huh_gal, ?_⟩
  rw [← hcu]
  have hval_smul : TauCeti.W1p.value
      ((c • unitP1TentW1p0 : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =
      c • TauCeti.W1p.value
        (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) := by
    have hcoe : ((c • unitP1TentW1p0 : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
        TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) =
      c • (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) := rfl
    rw [hcoe, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  rw [hval_smul, norm_smul, Real.norm_eq_abs]
  have htent_ne : ‖TauCeti.W1p.value
      (unitP1TentW1p0 : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 := by
    intro h0
    have hsq := norm_value_unitP1TentW1p0_sq
    rw [h0] at hsq
    norm_num at hsq
  exact mul_ne_zero (abs_ne_zero.mpr hc) htent_ne

private lemma unitP1_cdrDualForm_eq_primal {k s a₀ : ℝ}
    (v : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) :
    cdrDualForm k (unitConstField a₀) s v v =
      cdrPrimalForm k (unitConstField a₀) s v v := by
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) :=
    aestronglyMeasurable_const
  exact cdrDualForm_eq_cdrPrimalForm k s ha_meas
    (fun x _ ↦ norm_unitConstField_le a₀ x) (isWeakDivFreeOn_unitConstField a₀) v v

private lemma integral_osgsOrthProj_mul_eq_zero_of_mem
    {ι : Type*} {mu : Measure (EuclideanSpace ℝ ι)} (Omega : Opens (EuclideanSpace ℝ ι))
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h]
    (r f : Lp ℝ 2 (mu.restrict Omega))
    (hf : f ∈ W_h) :
    ∫ x in Omega, (osgsOrthProj W_h r) x * f x ∂mu = 0 := by
  have horth : ⟪osgsOrthProj W_h r, f⟫_ℝ = 0 :=
    inner_osgsOrthProj_eq_zero_of_mem W_h r hf
  have hL2 : ∫ x in Omega, (osgsOrthProj W_h r) x * f x ∂mu =
      ⟪osgsOrthProj W_h r, f⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hL2, horth]

section OSGSInnerProductSection

attribute [local instance 2000] TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace
attribute [local instance] TauCeti.PDE.instSeminormedAddCommGroupW1p TauCeti.PDE.instNormedSpaceW1p

/-- Abstract predicate satisfiability helper: constructs a rank-1 continuous linear operator
`L_op = (innerSL ℝ tent).smulRight f1` (not a differential operator) so that any 1D Galerkin
solution `u_h` in `span {tent}` also satisfies `IsOSGSPrimalSolution` and `IsOSGSDualSolution`
with `z_h = u_h`. -/
private lemma unitP1_osgs_abstract
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    (Omega : Opens (EuclideanSpace ℝ ι))
    {k s : ℝ} {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (τ₀ : ℝ)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    {beta : ℝ} (ha_bound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖a x‖ ≤ beta)
    (V_h : Submodule ℝ (TauCeti.W1p0 mu Omega 2))
    (W_h : Submodule ℝ (Lp ℝ 2 (mu.restrict Omega)))
    [CompleteSpace W_h]
    (tent u_h : TauCeti.W1p0 mu Omega 2)
    (f1 : Lp ℝ 2 (mu.restrict Omega))
    (hf1_mem : f1 ∈ W_h)
    (hspan : ∀ v ∈ V_h, ∃ c : ℝ, c • tent = v)
    (hdual_tent : cdrDualForm k a s tent tent = cdrPrimalForm k a s tent tent)
    (hu_h_mem : u_h ∈ V_h)
    (hu_h_gal : ∀ v_h ∈ V_h, cdrPrimalForm k a s u_h v_h = cdrForcing f1 v_h) :
    ∃ L_h L_h_star : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega),
      IsOSGSPrimalSolution V_h k a s
        f1 (Finset.univ : Finset Unit) (fun _ ↦ Omega) (fun _ ↦ τ₀)
        W_h L_h L_h_star u_h ∧
      IsOSGSDualSolution V_h k a s
        f1 (Finset.univ : Finset Unit) (fun _ ↦ Omega) (fun _ ↦ τ₀)
        W_h L_h_star L_h u_h := by
  let L_op : TauCeti.W1p0 mu Omega 2 →L[ℝ] Lp ℝ 2 (mu.restrict Omega) :=
    (innerSL ℝ tent).smulRight f1
  have hstab_zero : ∀ v_h : TauCeti.W1p0 mu Omega 2,
      osgsStabPairing mu (Finset.univ : Finset Unit)
        (fun _ ↦ Omega) (fun _ ↦ τ₀) W_h (f1 - L_op u_h) (L_op v_h) = 0 := by
    intro v_h
    rw [osgsStabPairing_def, Finset.univ_unique, Finset.sum_singleton]
    have hsub : (L_op v_h : Lp ℝ 2 (mu.restrict Omega)) =
        (⟪tent, v_h⟫_ℝ) • f1 := rfl
    rw [elemInner_def]
    have hae : (fun x ↦ osgsSubscale (fun _ ↦ τ₀)
          (osgsOrthProj W_h (f1 - L_op u_h)) () x * (L_op v_h) x) =ᵐ[mu.restrict Omega]
        fun x ↦ (τ₀ * ⟪tent, v_h⟫_ℝ) *
          ((osgsOrthProj W_h (f1 - L_op u_h)) x * f1 x) := by
      filter_upwards [Lp.coeFn_smul (⟪tent, v_h⟫_ℝ) f1] with x hx
      change τ₀ * (osgsOrthProj W_h (f1 - L_op u_h)) x * (L_op v_h) x = _
      simp only [hsub, hx, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [integral_congr_ae hae, integral_const_mul,
      integral_osgsOrthProj_mul_eq_zero_of_mem Omega W_h (f1 - L_op u_h) f1 hf1_mem, mul_zero]
  have hosgs_u : IsOSGSPrimalSolution V_h k a s f1
      (Finset.univ : Finset Unit) (fun _ ↦ Omega) (fun _ ↦ τ₀) W_h L_op L_op u_h := by
    refine ⟨hu_h_mem, fun v_h hv_h ↦ ?_⟩
    rw [hstab_zero v_h, add_zero]
    exact hu_h_gal v_h hv_h
  have hosgs_z : IsOSGSDualSolution V_h k a s f1
      (Finset.univ : Finset Unit) (fun _ ↦ Omega) (fun _ ↦ τ₀) W_h L_op L_op u_h := by
    refine ⟨hu_h_mem, fun v_h hv_h ↦ ?_⟩
    rcases hspan u_h hu_h_mem with ⟨d, hd⟩
    rcases hspan v_h hv_h with ⟨c, hc⟩
    rw [hstab_zero v_h, add_zero, ← hd, ← hc, ← cdrDualFormL_apply k s ha_meas ha_bound]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, cdrDualFormL_apply]
    rw [hdual_tent, cdrQoI_def]
    have hgal_v := hu_h_gal v_h hv_h
    rw [← hd, ← hc, ← cdrPrimalFormL_apply k s ha_meas ha_bound] at hgal_v
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      cdrPrimalFormL_apply] at hgal_v
    exact hgal_v
  exact ⟨L_op, L_op, hosgs_u, hosgs_z⟩

/-- Conforming `P_1` subspace `V_h = \mathrm{span}\{\phi_1\} \le H^1_0((0, 1))` equipped with
the inner-product module structure on `TauCeti.W1p0 volume unitIntervalOpen 2`. -/
def unitP1OSGSSubspace : Submodule ℝ (TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2) where
  carrier := {v | v ∈ unitP1FESubspace}
  add_mem' ha hb := unitP1FESubspace.add_mem ha hb
  zero_mem' := unitP1FESubspace.zero_mem
  smul_mem' c _ hv := unitP1FESubspace.smul_mem c hv

end OSGSInnerProductSection

private structure UnitP1OSGSData (k s a₀ τ₀ : ℝ) where
  L_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 →L[ℝ]
    Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)
  L_h_star : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 →L[ℝ]
    Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)
  u_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2
  z_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2
  huh_ne : u_h ≠ 0
  hzh_ne : z_h ≠ 0
  hosgs_u :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    IsOSGSPrimalSolution unitP1OSGSSubspace k (unitConstField a₀) s
      unitConstOneL2 (Finset.univ : Finset Unit) (fun _ ↦ unitIntervalOpen) (fun _ ↦ τ₀)
      unitConstSubspaceL2 L_h L_h_star u_h
  hosgs_z :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    IsOSGSDualSolution unitP1OSGSSubspace k (unitConstField a₀) s
      unitConstOneL2 (Finset.univ : Finset Unit) (fun _ ↦ unitIntervalOpen) (fun _ ↦ τ₀)
      unitConstSubspaceL2 L_h_star L_h z_h

private noncomputable def unitP1OSGSData {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s) (τ₀ : ℝ) :
    UnitP1OSGSData k s a₀ τ₀ :=
  have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
  let hgal := unitP1_galerkin_solution_exists (a₀ := a₀) hk hs
  let u_h := hgal.choose
  have huh_gal : IsGalerkinPrimalCDR unitP1FESubspace k (unitConstField a₀) s unitConstOneL2 u_h :=
    hgal.choose_spec.1
  have huh_val :
      ‖TauCeti.W1p.value (u_h : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2)‖ ≠ 0 :=
    hgal.choose_spec.2
  have huh_ne : u_h ≠ 0 := by
    intro h0; apply huh_val
    have h0v : (u_h : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := by rw [h0]; rfl
    rw [h0v, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero]
  have ha_meas : AEStronglyMeasurable (unitConstField a₀)
      ((volume : Measure E1).restrict unitIntervalOpen) :=
    aestronglyMeasurable_const
  let hosgs := unitP1_osgs_abstract (ι := Fin 1) (mu := (volume : Measure E1))
    unitIntervalOpen (k := k) (s := s) (a := unitConstField a₀)
    τ₀ ha_meas (fun x _ ↦ norm_unitConstField_le a₀ x) unitP1OSGSSubspace unitConstSubspaceL2
    unitP1TentW1p0 u_h unitConstOneL2 unitConstOneL2_mem_unitConstSubspaceL2
    (fun _ hv ↦ exists_smul_tent_of_mem_unitP1FESubspace hv)
    (unitP1_cdrDualForm_eq_primal unitP1TentW1p0) huh_gal.1 huh_gal.2
  { L_h := hosgs.choose
    L_h_star := hosgs.choose_spec.choose
    u_h := u_h
    z_h := u_h
    huh_ne := huh_ne
    hzh_ne := huh_ne
    hosgs_u := hosgs.choose_spec.choose_spec.1
    hosgs_z := hosgs.choose_spec.choose_spec.2 }

/-- Abstract predicate satisfiability witness (non-vacuity) for the joint weak primal, weak dual,
OSGS primal, OSGS dual, and goal-oriented error estimation predicates on `(0, 1)` with conforming
`P_1` subspace `unitP1OSGSSubspace` and constant `L^2` space `unitConstSubspaceL2`: for any
`k > 0`, `s \ge 0`, constant divergence-free convection `a`, and uniform `\tau_0 \in \mathbb{R}`,
there exist nontrivial weak solutions `u \neq 0, z \neq 0`, nontrivial elements `u_h \neq 0, z_h
\neq 0` in `unitP1OSGSSubspace`, and continuous linear operators `L_h, L_h_star` (witnessed by a
rank-1 operator in `unitP1_osgs_abstract` with `z_h = u_h`, rather than an elementwise 1D CDR
differential operator) satisfying `IsWeakPrimalCDR`, `IsWeakDualCDR`, `IsOSGSPrimalSolution`,
and `IsOSGSDualSolution`. -/
theorem exists_nontrivial_osgsGoalError_unitP1 {k s a₀ : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (τ₀ : ℝ) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    ∃ (L_h L_h_star : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2 →L[ℝ]
        Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen))
      (u z u_h z_h : TauCeti.W1p0 (volume : Measure E1) unitIntervalOpen 2),
      u ≠ 0 ∧ z ≠ 0 ∧ u_h ≠ 0 ∧ z_h ≠ 0 ∧
      IsWeakPrimalCDR k (unitConstField a₀) s unitConstOneL2 u ∧
      IsWeakDualCDR k (unitConstField a₀) s unitConstOneL2 z ∧
      IsOSGSPrimalSolution unitP1OSGSSubspace k (unitConstField a₀) s
        unitConstOneL2 (Finset.univ : Finset Unit) (fun _ ↦ unitIntervalOpen) (fun _ ↦ τ₀)
        unitConstSubspaceL2 L_h L_h_star u_h ∧
      IsOSGSDualSolution unitP1OSGSSubspace k (unitConstField a₀) s
        unitConstOneL2 (Finset.univ : Finset Unit) (fun _ ↦ unitIntervalOpen) (fun _ ↦ τ₀)
        unitConstSubspaceL2 L_h_star L_h z_h := by
  intro _
  let wd := unitP1WeakData (a₀ := a₀) hk hs
  let od := unitP1OSGSData (a₀ := a₀) hk hs τ₀
  have hu_ne : wd.u ≠ 0 := by
    intro h0; apply wd.hu_val
    have h0v : (wd.u : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := by rw [h0]; rfl
    rw [h0v, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero]
  have hz_ne : wd.z ≠ 0 := by
    intro h0; apply wd.hz_val
    have h0v : (wd.z : TauCeti.W1p (volume : Measure E1) unitIntervalOpen 2) = 0 := by rw [h0]; rfl
    rw [h0v, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero]
  exact ⟨od.L_h, od.L_h_star, wd.u, wd.z, od.u_h, od.z_h, hu_ne, hz_ne, od.huh_ne, od.hzh_ne,
    wd.hu, wd.hz, od.hosgs_u, od.hosgs_z⟩

end UnitIntervalW1pInstances

/-! ### 3. Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- **Counterexample to the printed `\|v\|_{B_2}` denominator in Section 4.4 (`arXiv:2505.02946v1`,
display after line 543)**: when the convective quotient `\langle a \cdot \nabla v, w \rangle /
\|v\|_{B_2}` uses `\|v\|_{B_2}` instead of `\|w\|_{B_2}` in the denominator, the set of quotients
over `w \in H^1_0(\Omega)` is unbounded above whenever `\|v\|_{B_2} > 0` and
`\int_\Omega (a \cdot \nabla v) w_0 d\mu \neq 0` for some `w_0 \in H^1_0(\Omega)`. -/
theorem not_bddAbove_printed_verfurthConvectiveQuotients {ι : Type*} [Fintype ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ ι)} {k s : ℝ}
    {a : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {v w₀ : TauCeti.W1p0 mu Omega 2}
    (hv_pos : 0 < verfurthB2Norm mu Omega k s v)
    (hw₀ : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
      TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2) x ∂mu ≠ 0) :
    ¬ BddAbove {r : ℝ | ∃ w : TauCeti.W1p0 mu Omega 2,
      r = (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
        TauCeti.W1p.value (w : TauCeti.W1p mu Omega 2) x ∂mu) /
        verfurthB2Norm mu Omega k s v} := by
  rintro ⟨M, hM⟩
  set D := ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
    TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2) x ∂mu
  let c : ℝ := (|M| + 1) * verfurthB2Norm mu Omega k s v / D
  have hc_val : TauCeti.W1p.value ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
      c • TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2) := by
    have hsm : ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) =
        c • (w₀ : TauCeti.W1p mu Omega 2) := rfl
    rw [hsm, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply]
  have hint_c : (∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
      TauCeti.W1p.value ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu) /
      verfurthB2Norm mu Omega k s v = |M| + 1 := by
    have hcongr : ∫ x in Omega, ⟪a x, TauCeti.W1p.gradient (v : TauCeti.W1p mu Omega 2) x⟫_ℝ *
          TauCeti.W1p.value ((c • w₀ : TauCeti.W1p0 mu Omega 2) : TauCeti.W1p mu Omega 2) x ∂mu =
        c * D := by
      rw [hc_val, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul c (TauCeti.W1p.value (w₀ : TauCeti.W1p mu Omega 2))] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hcongr]
    dsimp [c]
    field_simp [hv_pos.ne', hw₀]
  have hle := hM ⟨c • w₀, hint_c.symm⟩
  linarith [le_abs_self M]

/-- Two-cell partition `(0, 1/2) ∪ (1/2, 1)` of `(0, 1)` up to the midpoint null set. -/
def unitTwoCell : Fin 2 → Set E1
  | 0 => {x : E1 | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
  | 1 => {x : E1 | x 0 ∈ Ioo (1 / 2 : ℝ) 1}

/-- `unitTwoCell` is an `IsMeasurablePartition` of `unitIntervalOpen`. -/
theorem isMeasurablePartition_unitTwoCell :
    IsMeasurablePartition (volume : Measure E1) unitIntervalOpen Finset.univ unitTwoCell := by
  refine ⟨fun i _ ↦ ?_, fun i _ ↦ ?_, fun i _ j _ hij ↦ ?_, ?_⟩
  · fin_cases i <;>
      exact isOpen_Ioo.measurableSet.preimage (PiLp.continuous_apply 2 _ (0 : Fin 1)).measurable
  · fin_cases i
    · intro x hx
      change 0 < x 0 ∧ x 0 < 1 / 2 at hx
      exact ⟨hx.1, by linarith [hx.2]⟩
    · intro x hx
      change 1 / 2 < x 0 ∧ x 0 < 1 at hx
      exact ⟨by linarith [hx.1], hx.2⟩
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hx0 hx1 ↦ ?_)
      change 0 < x 0 ∧ x 0 < 1 / 2 at hx0
      change 1 / 2 < x 0 ∧ x 0 < 1 at hx1
      linarith
    · refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hx1 hx0 ↦ ?_)
      change 1 / 2 < x 0 ∧ x 0 < 1 at hx1
      change 0 < x 0 ∧ x 0 < 1 / 2 at hx0
      linarith
    · exact absurd rfl hij
  · have hunion : (⋃ K ∈ (Finset.univ : Finset (Fin 2)), unitTwoCell K) =
        unitTwoCell 0 ∪ unitTwoCell 1 := by
      ext x; simp [Fin.exists_fin_two]
    rw [hunion, MeasureTheory.ae_eq_set]
    have hnull : (volume : Measure E1) {x : E1 | x 0 = 1 / 2} = 0 := by
      let e := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have he_mp : MeasurePreserving e (volume : Measure E1) (volume : Measure ℝ) :=
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
      have hpre : e ⁻¹' {1 / 2} = {x : E1 | x 0 = 1 / 2} := by ext x; rfl
      rw [← hpre, he_mp.measure_preimage (measurableSet_singleton _).nullMeasurableSet,
        Real.volume_singleton]
    refine ⟨measure_mono_null (fun x hx ↦ ?_) hnull, measure_mono_null (fun x hx ↦ ?_) hnull⟩
    · exfalso
      apply hx.2
      rcases hx.1 with h0 | h1
      · exact ⟨h0.1, by linarith [h0.2]⟩
      · exact ⟨by linarith [h1.1], h1.2⟩
    · have hxO := (mem_unitIntervalOpen_iff x).mp hx.1
      have hnot := hx.2
      rw [mem_union, not_or] at hnot
      rcases hnot with ⟨hn0, hn1⟩
      have hge : 1 / 2 ≤ x 0 := by
        by_contra hlt; push Not at hlt; exact hn0 ⟨hxO.1, hlt⟩
      have hle : x 0 ≤ 1 / 2 := by
        by_contra hgt; push Not at hgt; exact hn1 ⟨hgt, hxO.2⟩
      exact le_antisymm hle hge

/-- **Counterexample to global `\eta_2 = \eta_1` under element-dependent `\tau_K` (Section 4.3,
`main.tex` lines 502–512 and Eq. (39), `arXiv:2505.02946v1`)**: on `(0, 1)` partitioned into
`(0, 1/2)` and `(1/2, 1)` with constant subspace `W_h = \mathrm{span}\{1\}`, `q = 1`,
`L^* z_h = 0`, and `r(x) = 2x - 1`, `\eta_2 - \eta_1 = (\tau_1 - \tau_0) / 4 \neq 0` whenever
`\tau_0 \neq \tau_1`. -/
theorem eta2GlobalLp_ne_eta1GlobalLp_of_nonuniform_tau {τ₀ τ₁ : ℝ} (hτ : τ₀ ≠ τ₁) :
    have _ : CompleteSpace unitConstSubspaceL2 := completeSpace_unitConstSubspaceL2
    let r : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen) :=
      TauCeti.W1p.value affineMidW1p
    let τ : Fin 2 → ℝ := ![τ₀, τ₁]
    eta2GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ unitConstSubspaceL2
        (unitConstOneL2 - 0) r 0 ≠
      eta1GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ unitConstSubspaceL2
        unitConstOneL2 r := by
  intro _ r τ
  have hq_orth : osgsOrthProj unitConstSubspaceL2 unitConstOneL2 = 0 :=
    osgsOrthProj_of_mem unitConstSubspaceL2 (Submodule.subset_span (Set.mem_singleton _))
  have hr_inner_one : ⟪unitConstOneL2, r⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have _ := isFiniteMeasure_unitIntervalOpen
    have hcongr : ∫ x in unitIntervalOpen, ⟪unitConstOneL2 x, r x⟫_ℝ ∂(volume : Measure E1) =
        ∫ x in unitIntervalOpen, (2 * x 0 - 1) ∂(volume : Measure E1) := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen) (1 : ℝ),
        value_affineMidW1p_ae] with x h1 hr
      rw [RCLike.inner_apply, conj_trivial]
      change r x * (MeasureTheory.Lp.const 2 ((volume : Measure E1).restrict unitIntervalOpen)
        (1 : ℝ)) x = _
      rw [h1, Function.const_apply, mul_one, hr]
    rw [hcongr, setIntegral_unitIntervalOpen_eq]
    simp only [pt1_apply]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t - 1) t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).sub (hasDerivAt_id' t) using 1
      ring
    have hcont : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    norm_num
  have hr_orth_mem : r ∈ unitConstSubspaceL2ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [unitConstSubspaceL2, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [inner_smul_left, starRingEnd_apply, star_trivial, hr_inner_one, mul_zero]
  have hr_orth : osgsOrthProj unitConstSubspaceL2 r = r :=
    osgsOrthProj_of_mem_orthogonal unitConstSubspaceL2 hr_orth_mem
  have heta2 : eta2GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ unitConstSubspaceL2
      (unitConstOneL2 - 0) r 0 = 0 := by
    rw [eta2GlobalLp_def, sub_zero]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    rw [eta2ElemLp_def, hq_orth]
    have hsubK : unitTwoCell K ⊆ (unitIntervalOpen : Set E1) :=
      isMeasurablePartition_unitTwoCell.subset_domain K (Finset.mem_univ K)
    have h0_left : elemInner (volume : Measure E1) (unitTwoCell K)
        (0 : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen)) r = 0 := by
      rw [elemInner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(Lp.coeFn_zero ℝ 2
        ((volume : Measure E1).restrict unitIntervalOpen)).filter_mono
        (ae_mono (Measure.restrict_mono hsubK le_rfl))] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    have h0_left2 : elemInner (volume : Measure E1) (unitTwoCell K)
        (0 : Lp ℝ 2 ((volume : Measure E1).restrict unitIntervalOpen))
        (osgsOrthProj unitConstSubspaceL2 r) = 0 := by
      rw [elemInner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(Lp.coeFn_zero ℝ 2
        ((volume : Measure E1).restrict unitIntervalOpen)).filter_mono
        (ae_mono (Measure.restrict_mono hsubK le_rfl))] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    rw [h0_left, h0_left2, mul_zero, add_zero]
  have helem0 : elemInner (volume : Measure E1) (unitTwoCell 0) unitConstOneL2 r = -(1 / 4) := by
    rw [elemInner_def]
    have _ := isFiniteMeasure_unitIntervalOpen
    have hcongr : ∫ x in unitTwoCell 0, unitConstOneL2 x * r x ∂(volume : Measure E1) =
        ∫ x in {x : E1 | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}, (2 * x 0 - 1) ∂(volume : Measure E1) := by
      refine integral_congr_ae ?_
      have hsub0 : unitTwoCell 0 ⊆ (unitIntervalOpen : Set E1) :=
        isMeasurablePartition_unitTwoCell.subset_domain 0 (Finset.mem_univ 0)
      filter_upwards [(Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen)
          (1 : ℝ)).filter_mono (ae_mono (Measure.restrict_mono hsub0 le_rfl)),
        value_affineMidW1p_ae.filter_mono (ae_mono (Measure.restrict_mono hsub0 le_rfl))]
        with x h1 hr
      change (MeasureTheory.Lp.const 2 ((volume : Measure E1).restrict unitIntervalOpen)
        (1 : ℝ)) x * r x = _
      rw [h1, Function.const_apply, one_mul, hr]
    rw [hcongr, setIntegral_Ioo_e1_eq (by norm_num)]
    simp only [pt1_apply]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t - 1) t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).sub (hasDerivAt_id' t) using 1
      ring
    have hcont : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (1 / 2))]
    norm_num
  have helem1 : elemInner (volume : Measure E1) (unitTwoCell 1) unitConstOneL2 r = 1 / 4 := by
    rw [elemInner_def]
    have _ := isFiniteMeasure_unitIntervalOpen
    have hcongr : ∫ x in unitTwoCell 1, unitConstOneL2 x * r x ∂(volume : Measure E1) =
        ∫ x in {x : E1 | x 0 ∈ Ioo (1 / 2 : ℝ) 1}, (2 * x 0 - 1) ∂(volume : Measure E1) := by
      refine integral_congr_ae ?_
      have hsub1 : unitTwoCell 1 ⊆ (unitIntervalOpen : Set E1) :=
        isMeasurablePartition_unitTwoCell.subset_domain 1 (Finset.mem_univ 1)
      filter_upwards [(Lp.coeFn_const 2 ((volume : Measure E1).restrict unitIntervalOpen)
          (1 : ℝ)).filter_mono (ae_mono (Measure.restrict_mono hsub1 le_rfl)),
        value_affineMidW1p_ae.filter_mono (ae_mono (Measure.restrict_mono hsub1 le_rfl))]
        with x h1 hr
      change (MeasureTheory.Lp.const 2 ((volume : Measure E1).restrict unitIntervalOpen)
        (1 : ℝ)) x * r x = _
      rw [h1, Function.const_apply, one_mul, hr]
    rw [hcongr, setIntegral_Ioo_e1_eq (by norm_num)]
    simp only [pt1_apply]
    have hderiv : ∀ t ∈ uIcc (1 / 2 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 2 - s) (2 * t - 1) t := fun t _ ↦ by
      convert (hasDerivAt_pow 2 t).sub (hasDerivAt_id' t) using 1
      ring
    have hcont : Continuous (fun t : ℝ ↦ 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable (1 / 2) 1)]
    norm_num
  have heta1 : eta1GlobalLp (volume : Measure E1) Finset.univ unitTwoCell τ
      unitConstSubspaceL2 unitConstOneL2 r = (τ₁ - τ₀) / 4 := by
    rw [eta1GlobalLp_eq_sum, Fin.sum_univ_two, eta1ElemLp_def, eta1ElemLp_def, hr_orth,
      helem0, helem1]
    dsimp [τ]
    ring
  rw [heta2, heta1]
  intro heq
  apply hτ
  linarith

/-- **Counterexample to the printed analytical solution formula in Section 5.1
(`arXiv:2505.02946v1`, lines 587–594)**: for `k = 1`, `a = 1000`, `s = 0.1`, and `f = 0`, the
printed profile `u(x) = (1 - e^{-1000(1 - x)}) / (1 - e^{-1000})` satisfies
`-u''(x) + 1000 u'(x) = 0`, so its strong CDR residual `-u''(x) + 1000 u'(x) + 0.1 u(x)` equals
`0.1 u(x) \neq 0` for every `x < 1` (in particular, on `(0, 1)`). -/
theorem section5_1_printed_formula_nonzero_reaction_residual {x : ℝ} (hx1 : x < 1) :
    let u : ℝ → ℝ := fun t ↦ (1 - Real.exp (-1000 * (1 - t))) / (1 - Real.exp (-1000))
    let u' : ℝ → ℝ := fun t ↦ (-1000 * Real.exp (-1000 * (1 - t))) / (1 - Real.exp (-1000))
    let u'' : ℝ → ℝ := fun t ↦ (-(1000 ^ 2) * Real.exp (-1000 * (1 - t))) / (1 - Real.exp (-1000))
    HasDerivAt u (u' x) x ∧ HasDerivAt u' (u'' x) x ∧
      -u'' x + 1000 * u' x + (1 / 10 : ℝ) * u x ≠ 0 := by
  intro u u' u''
  have hden : 1 - Real.exp (-1000) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num)))
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-1000 * (1 - s)))
      (1000 * Real.exp (-1000 * (1 - t))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ -1000 * (1 - s)) 1000 t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).const_mul (-1000 : ℝ)
        using 1
      ring
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-1000 * (1 - t))).comp t hlin
  have hu_deriv : HasDerivAt u (u' x) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hexp_deriv x)).div_const (1 - Real.exp (-1000)))
      using 1
    dsimp [u']
    ring
  have hu'_deriv : HasDerivAt u' (u'' x) x := by
    convert (((hexp_deriv x).const_mul (-1000 : ℝ)).div_const (1 - Real.exp (-1000))) using 1
    dsimp [u'']
    ring
  refine ⟨hu_deriv, hu'_deriv, ?_⟩
  have hdiff : -u'' x + 1000 * u' x = 0 := by
    dsimp [u', u'']
    ring
  rw [hdiff, zero_add]
  have hnum_pos : 0 < 1 - Real.exp (-1000 * (1 - x)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hden_pos : 0 < 1 - Real.exp (-1000) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hu_pos : 0 < u x := div_pos hnum_pos hden_pos
  linarith

end ErrataCounterexamples

end Papers.arxiv_2505_02946

end

end
