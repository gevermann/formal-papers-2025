module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06353.MPCC
public import Papers.arxiv_2501_06353.SigVaR
public import Papers.arxiv_2501_06353.ChanceApprox
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# 2D Heated Plate PDE Control, Spatial Event Reformulations, and Spatial ISE

Formalization of the 2D steady-state heated-plate PDE optimal control study, uniform spatial
density over `[-1, 1]²`, coordinate Laplacian identity, heaters-off subharmonicity maximum
principle, exact biquadratic nonlinear PDE family separating hard bounds from spatial event
constraints, continuous reformulations (Big-`M`, smooth-max MPCC, CVaR, SigVaR), and spatial
integrated square error (`ISE`) functionals from Ovalle, Mazzadi, Laird, Grossmann, and Pulsipher,
*Event Constrained Programming* (`arXiv:2501.06353v1` / `arXiv:2501.06353`), proved under standard
Lean axioms.

## Source correspondence (`arXiv:2501.06353`, `arXiv:2501.06353v1`)
- `main.tex:1254--1292` (`\label{sec:pde_case}`, `\eqref{eq:2D_diffusion_ODE}`,
  `\eqref{eq:2D_diffusion_objective}`, `\eqref{eq:2D_diffusion_constraint}`,
  `\eqref{eq:2D_diffusion_event}`): `plateDomain`, `plateInterior`, `plateBoundary`,
  `plateDensity`, `IsHeatedPlatePDE`, `laplacian_eq_add_second_partials`,
  `heaters_off_nonpos_on_plateDomain`, `plateObjective`, `IsPlateEventFeasible`,
  `biquadraticTemp`, `biquadraticHeater`, `heatedPlate_event_strictly_relaxes_hard`.
- `main.tex:1294--1509` (`\eqref{eq:2D_diffusion_bigM}`, `\eqref{eq:2D_diffusion_mpcc}`,
  `\eqref{eq:diffusion_cvar}`, `\eqref{eq:diffusion_sigvar}`): `IsPlateBigMFeasible`,
  `IsPlateMPCCFeasible`, `IsPrintedPlateCVaR`, `IsRepairedPlateCVaR`,
  `printedPlateCVaR_biquadratic_counterexample`, `IsPlateSigVaRFeasible`.
- `appendix.tex:267--391` (`\label{app:diffusion}`, `\eqref{eq:diffusion_ISE_indicator}`,
  `\eqref{eq:diffusion_ISE_i(t)}`): `plateTempISE`, `plateIndicatorISE`.

## Formalization Notes
- **Sign of `\lambda (1 - \alpha)` in `\eqref{eq:diffusion_cvar}` (`main.tex:1388--1390`,
  `arXiv:2501.06353v1`)**: `\eqref{eq:diffusion_cvar}` writes `\mathbb{E}_x[\phi(x)] \leq
  +\lambda(1-\alpha)` with `\phi(x) \geq T(x) - T_{max} - \lambda` (contrast `-\lambda(1-\alpha)`
  in `\eqref{eq:infinite_cvar}`, `main.tex:739`). Under `+\lambda(1-\alpha)`, `(biquadraticTemp 2,
  biquadraticHeater 2)` satisfies `IsPrintedPlateCVaR` at `\lambda = 1`, `\phi = 0`, `\alpha =
  9/10`, while violating `T(x) \leq 1.1` on `[-1/2, 1/2]^2` (`1/4 > 1/10`;
  `printedPlateCVaR_biquadratic_counterexample`); `IsRepairedPlateCVaR` uses `-\lambda(1-\alpha)`.
-/

public section
open Filter MeasureTheory Set WithLp
open scoped ENNReal Laplacian Topology

namespace Papers.arxiv_2501_06353

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Spatial Domain, Uniform Plate Density, and 2D Heated-Plate PDE -/

/-- Closed square spatial domain `[-1, 1] × [-1, 1] ⊆ ℝ²` of the heated plate. -/
def plateDomain : Set ℝ² := {x | x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1}
lemma plateDomain_def : plateDomain = {x | x 0 ∈ Icc (-1) 1 ∧ x 1 ∈ Icc (-1) 1} := by rfl
@[simp, grind =] theorem mem_plateDomain_iff {x : ℝ²} :
    x ∈ plateDomain ↔ x 0 ∈ Icc (-1 : ℝ) 1 ∧ x 1 ∈ Icc (-1 : ℝ) 1 := by exact Iff.rfl
/-- Open interior `(-1, 1) × (-1, 1) ⊆ ℝ²` of the heated plate. -/
def plateInterior : Set ℝ² := {x | x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1}
lemma plateInterior_def : plateInterior = {x | x 0 ∈ Ioo (-1) 1 ∧ x 1 ∈ Ioo (-1) 1} := by rfl
@[simp, grind =] theorem mem_plateInterior_iff {x : ℝ²} :
    x ∈ plateInterior ↔ x 0 ∈ Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Ioo (-1 : ℝ) 1 := by exact Iff.rfl
/-- Boundary of `plateDomain` where at least one coordinate equals `-1` or `1`. -/
def plateBoundary : Set ℝ² := {x ∈ plateDomain | x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1}
lemma plateBoundary_def :
    plateBoundary = {x ∈ plateDomain | x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1} := by rfl
@[simp, grind =] theorem mem_plateBoundary_iff {x : ℝ²} :
    x ∈ plateBoundary ↔ x ∈ plateDomain ∧ (x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1) := by
  exact Iff.rfl
theorem plateInterior_subset_plateDomain : plateInterior ⊆ plateDomain :=
  fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
/-- Partition `plateDomain = plateInterior ∪ plateBoundary`. -/
theorem plateDomain_eq_union : plateDomain = plateInterior ∪ plateBoundary := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx.elim (plateInterior_subset_plateDomain ·) (·.1)⟩
  by_cases hb : x 0 = -1 ∨ x 0 = 1 ∨ x 1 = -1 ∨ x 1 = 1
  · exact Or.inr ⟨hx, hb⟩
  · push Not at hb
    exact Or.inl ⟨⟨lt_of_le_of_ne hx.1.1 hb.1.symm, lt_of_le_of_ne hx.1.2 hb.2.1⟩,
      ⟨lt_of_le_of_ne hx.2.1 hb.2.2.1.symm, lt_of_le_of_ne hx.2.2 hb.2.2.2⟩⟩
theorem disjoint_plateInterior_plateBoundary : Disjoint plateInterior plateBoundary := by
  rw [Set.disjoint_left]; intro x ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩ hbd
  rcases hbd.2 with h | h | h | h <;> linarith

private def plateSubSquare (r : ℝ) : Set ℝ² := {x | x 0 ∈ Icc (-r) r ∧ x 1 ∈ Icc (-r) r}
private lemma isClosed_plateSubSquare (r : ℝ) : IsClosed (plateSubSquare r) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
private lemma volume_plateSubSquare {r : ℝ} (hr : 0 ≤ r) :
    volume (plateSubSquare r) = ENNReal.ofReal (4 * r ^ 2) := by
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' Icc ![-r, -r] ![r, r] = plateSubSquare r := by
    ext x; simp only [mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, plateSubSquare, mem_ofPred_eq]; tauto
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ← ENNReal.ofReal_mul (by linarith : 0 ≤ r - -r)]; congr 1; ring

theorem zero_mem_plateDomain : (0 : ℝ²) ∈ plateDomain := by simp [mem_plateDomain_iff]
theorem isOpen_plateInterior : IsOpen plateInterior :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
theorem isClosed_plateDomain : IsClosed plateDomain := isClosed_plateSubSquare 1
theorem measurableSet_plateDomain : MeasurableSet plateDomain :=
  isClosed_plateDomain.measurableSet
theorem isCompact_plateDomain : IsCompact plateDomain := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall 0 2) isClosed_plateDomain
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]⟩

/-- Two-dimensional Lebesgue area `volume plateDomain = 4` and `volume.real plateDomain = 4`. -/
theorem volume_plateDomain : volume plateDomain = 4 := by
  rw [show plateDomain = plateSubSquare 1 by rfl, volume_plateSubSquare zero_le_one]; norm_num
@[simp, grind =] theorem volume_real_plateDomain : volume.real plateDomain = 4 := by
  simp [Measure.real, volume_plateDomain]
private lemma isFiniteMeasure_restrict_plateDomain :
    IsFiniteMeasure (volume.restrict plateDomain) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_plateDomain]; exact ENNReal.ofNat_lt_top⟩

private lemma integral_plateSubSquare {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ x in plateDomain, (plateSubSquare r).indicator (fun _ ↦ (1 : ℝ)) x = 4 * r ^ 2 := by
  have hm := (isClosed_plateSubSquare r).measurableSet
  have hsub : plateSubSquare r ⊆ plateDomain := fun _ ⟨⟨l0, u0⟩, ⟨l1, u1⟩⟩ ↦
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  change ∫ x in plateDomain, (plateSubSquare r).indicator 1 x = 4 * r ^ 2
  rw [integral_indicator_one hm, Measure.real, Measure.restrict_apply hm,
    inter_eq_self_of_subset_left hsub, volume_plateSubSquare hr0,
    ENNReal.toReal_ofReal (by positivity)]

/-- Uniform spatial weighting density `1 / 4` on `plateDomain` and `0` outside. -/
noncomputable def plateDensity : ℝ² → ℝ := plateDomain.indicator fun _ ↦ (1 / 4 : ℝ)
lemma plateDensity_def : plateDensity = plateDomain.indicator fun _ : ℝ² ↦ (1 / 4 : ℝ) := by rfl
@[simp, grind =] lemma plateDensity_apply (x : ℝ²) :
    plateDensity x = plateDomain.indicator (fun _ ↦ (1 / 4 : ℝ)) x := by rfl
theorem plateDensity_nonneg (x : ℝ²) : 0 ≤ plateDensity x :=
  Set.indicator_nonneg (fun _ _ ↦ by norm_num) x
theorem integrable_plateDensity : Integrable plateDensity volume :=
  (integrable_indicator_iff measurableSet_plateDomain).mpr
    (integrableOn_const (by rw [volume_plateDomain]; exact ENNReal.ofNat_ne_top))
theorem integral_plateDensity : ∫ x, plateDensity x ∂volume = 1 := by
  rw [plateDensity_def, integral_indicator measurableSet_plateDomain, integral_const, smul_eq_mul,
    Measure.real, Measure.restrict_apply_univ, volume_plateDomain]; norm_num

theorem withDensity_plateDensity_eq :
    volume.withDensity (fun x ↦ ENNReal.ofReal (plateDensity x)) =
      ENNReal.ofReal (1 / 4 : ℝ) • volume.restrict plateDomain := by
  have hfun : (fun x ↦ ENNReal.ofReal (plateDensity x)) =
      plateDomain.indicator fun _ ↦ ENNReal.ofReal (1 / 4 : ℝ) := by
    ext x; by_cases hx : x ∈ plateDomain <;> simp [plateDensity_apply, hx]
  rw [hfun, withDensity_indicator measurableSet_plateDomain, withDensity_const]

/-- Probability-measure property for `volume.withDensity (ofReal ∘ plateDensity)`. -/
theorem isProbabilityMeasure_plateDensity :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (plateDensity x))) := by
  refine ⟨?_⟩; rw [withDensity_plateDensity_eq, smul_apply, Measure.restrict_apply_univ,
    volume_plateDomain, smul_eq_mul, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- Benchmark thermal diffusion coefficient `1 / 20`. -/
noncomputable def plateDiffCoeff : ℝ := 1 / 20
@[simp, grind =] lemma plateDiffCoeff_def : plateDiffCoeff = 1 / 20 := by rfl
/-- Benchmark unit heat-loss rate `1 / 10`. -/
noncomputable def plateQLoss : ℝ := 1 / 10
@[simp, grind =] lemma plateQLoss_def : plateQLoss = 1 / 10 := by rfl
/-- Benchmark constant setpoint temperature `1`. -/
def plateTsp : ℝ := 1
@[simp, grind =] lemma plateTsp_def : plateTsp = 1 := by rfl
/-- Benchmark maximum allowable temperature `11 / 10`. -/
noncomputable def plateTmax : ℝ := 11 / 10
@[simp, grind =] lemma plateTmax_def : plateTmax = 11 / 10 := by rfl
/-- Benchmark heater input upper bound `2500`. -/
def plateUMax : ℝ := 2500
@[simp, grind =] lemma plateUMax_def : plateUMax = 2500 := by rfl

/-- Steady-state 2D heated-plate PDE with homogeneous Dirichlet boundary conditions and bounded
heater inputs `0 ≤ u(x) ≤ 2500`. -/
def IsHeatedPlatePDE (diffCoeff qLoss : ℝ) (T u : ℝ² → ℝ) : Prop :=
  ContDiff ℝ 2 T ∧
    (∀ x ∈ plateDomain, 0 ≤ u x ∧ u x ≤ 2500 ∧ diffCoeff * (Δ T x) + Real.sqrt (u x) = qLoss) ∧
    (∀ x ∈ plateBoundary, T x = 0)
lemma isHeatedPlatePDE_def (diffCoeff qLoss : ℝ) (T u : ℝ² → ℝ) :
    IsHeatedPlatePDE diffCoeff qLoss T u = (ContDiff ℝ 2 T ∧
      (∀ x ∈ plateDomain, 0 ≤ u x ∧ u x ≤ 2500 ∧ diffCoeff * (Δ T x) + Real.sqrt (u x) = qLoss) ∧
      (∀ x ∈ plateBoundary, T x = 0)) := by rfl
@[simp, grind =] theorem isHeatedPlatePDE_iff {diffCoeff qLoss : ℝ} {T u : ℝ² → ℝ} :
    IsHeatedPlatePDE diffCoeff qLoss T u ↔ ContDiff ℝ 2 T ∧
      (∀ x ∈ plateDomain, 0 ≤ u x ∧ u x ≤ 2500 ∧ diffCoeff * (Δ T x) + Real.sqrt (u x) = qLoss) ∧
      (∀ x ∈ plateBoundary, T x = 0) := by exact Iff.rfl

private lemma slice_fst_eq (x : ℝ²) (r : ℝ) :
    WithLp.toLp 2 ![r, x 1] = x + (r - x 0) • EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
private lemma slice_snd_eq (x : ℝ²) (r : ℝ) :
    WithLp.toLp 2 ![x 0, r] = x + (r - x 1) • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]

private lemma deriv_deriv_affine_line {T : ℝ² → ℝ} (hT : ContDiff ℝ 2 T) (x v : ℝ²) (a : ℝ) :
    deriv (fun s ↦ deriv (fun r ↦ T (x + (r - a) • v)) s) a =
      fderiv ℝ (fun y ↦ fderiv ℝ T y v) x v := by
  have hline : ∀ s, HasDerivAt (fun r : ℝ ↦ x + (r - a) • v) v s := fun s ↦ by
    simpa using (((hasDerivAt_id s).sub_const a).smul_const v).const_add x
  have hdiffT : Differentiable ℝ T := hT.differentiable (by norm_num)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ T) x :=
    ((hT.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  have hd1 : (fun s ↦ deriv (fun r ↦ T (x + (r - a) • v)) s) =
      fun s ↦ fderiv ℝ T (x + (s - a) • v) v :=
    funext fun s ↦ ((hdiffT _).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hg : DifferentiableAt ℝ (fun y ↦ fderiv ℝ T y v) (x + (a - a) • v) := by
    simpa using hfderiv.clm_apply (differentiableAt_const v)
  have h2 := hg.hasFDerivAt.comp_hasDerivAt a (hline a)
  rw [sub_self, zero_smul, add_zero] at h2; rw [hd1]; exact h2.deriv

/-- Coordinate second-partial representation of the 2D Laplacian `Δ T x` for `C²` fields `T`. -/
theorem laplacian_eq_add_second_partials {T : ℝ² → ℝ} (hT : ContDiff ℝ 2 T) (x : ℝ²) :
    Δ T x = deriv (fun s ↦ deriv (fun r ↦ T (WithLp.toLp 2 ![r, x 1])) s) (x 0) +
      deriv (fun s ↦ deriv (fun r ↦ T (WithLp.toLp 2 ![x 0, r])) s) (x 1) := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ T) x :=
    ((hT.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfderiv,
    Fin.sum_univ_two]
  simp_rw [slice_fst_eq x, slice_snd_eq x, deriv_deriv_affine_line hT]

private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ} {a : ℝ} (hg : ContDiff ℝ 2 g)
    (hmax : IsLocalMax g a) : deriv (deriv g) a ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hg1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hg2 : DifferentiableAt ℝ (deriv g) a :=
    ((((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) a).clm_apply
      (differentiableAt_const 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by simp [fderiv_eq_smul_deriv])
  obtain ⟨δ₁, hδ₁, hsl⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hg2.hasDerivAt.tendsto_slope.eventually (lt_mem_nhds hpos)))
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
  set δ := min δ₁ δ₂ / 2; have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hb_le : g (a + δ) ≤ g a := hloc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
  obtain ⟨c, ⟨hac, hcb⟩, hc_eq⟩ := exists_deriv_eq_slope g (lt_add_of_pos_right a hδ)
    hg1.continuous.continuousOn hg1.differentiableOn
  have hc_pos : 0 < (c - a)⁻¹ * (deriv g c - deriv g a) := hsl (by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hac)]
    exact (sub_lt_iff_lt_add'.mpr hcb).trans
      ((half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_left _ _))) (ne_of_gt hac)
  rw [hmax.deriv_eq_zero, sub_zero] at hc_pos
  have hder_pos : 0 < deriv g c := by
    have := mul_pos (sub_pos.mpr hac) hc_pos
    rwa [mul_inv_cancel_left₀ (sub_pos.mpr hac).ne'] at this
  linarith [hc_eq.trans_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb_le) (by linarith))]

theorem laplacian_eq_two_of_heaters_off {T : ℝ² → ℝ}
    (hpde : IsHeatedPlatePDE plateDiffCoeff plateQLoss T (fun _ ↦ 0))
    {x : ℝ²} (hx : x ∈ plateDomain) : Δ T x = 2 := by
  have heq := (hpde.2.1 x hx).2.2
  rw [plateDiffCoeff_def, plateQLoss_def, Real.sqrt_zero, add_zero] at heq; linarith

theorem not_isLocalMax_of_heaters_off {T : ℝ² → ℝ}
    (hpde : IsHeatedPlatePDE plateDiffCoeff plateQLoss T (fun _ ↦ 0))
    {x : ℝ²} (hx : x ∈ plateInterior) : ¬ IsLocalMax T x := by
  intro hmax
  have hΔ2 := laplacian_eq_two_of_heaters_off hpde (plateInterior_subset_plateDomain hx)
  have hmax_ev : ∀ᶠ y in 𝓝 x, T y ≤ T x := hmax
  have hslice : ∀ (v : ℝ²) (a : ℝ),
      deriv (deriv (fun r ↦ T (x + (r - a) • v))) a ≤ 0 := fun v a ↦ by
    have hc : ContDiff ℝ 2 (fun r : ℝ ↦ x + (r - a) • v) :=
      contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
    have hloc : ∀ᶠ y in 𝓝 (x + (a - a) • v), T y ≤ T (x + (a - a) • v) := by
      simpa [sub_self] using hmax_ev
    exact deriv_deriv_nonpos_of_isLocalMax (hpde.1.comp hc)
      (hc.continuous.continuousAt.eventually hloc)
  have hsum := laplacian_eq_add_second_partials hpde.1 x
  simp_rw [slice_fst_eq x, slice_snd_eq x] at hsum
  linarith [hslice (EuclideanSpace.basisFun (Fin 2) ℝ 0) (x 0),
    hslice (EuclideanSpace.basisFun (Fin 2) ℝ 1) (x 1)]
/-- Subharmonicity maximum principle for the unheated plate (`u = 0`): `T x ≤ 0 < plateTmax`. -/
theorem heaters_off_nonpos_on_plateDomain {T : ℝ² → ℝ}
    (hpde : IsHeatedPlatePDE plateDiffCoeff plateQLoss T (fun _ ↦ 0)) :
    ∀ x ∈ plateDomain, T x ≤ 0 ∧ T x < plateTmax := by
  obtain ⟨x_max, hx_dom, hmax_on⟩ := isCompact_plateDomain.exists_isMaxOn
    ⟨0, zero_mem_plateDomain⟩ hpde.1.continuous.continuousOn
  have hbd : x_max ∈ plateBoundary := (plateDomain_eq_union ▸ hx_dom).resolve_left fun hin ↦
    not_isLocalMax_of_heaters_off hpde hin (Filter.eventually_of_mem
      (isOpen_plateInterior.mem_nhds hin) fun _ hy ↦
        hmax_on (plateInterior_subset_plateDomain hy))
  intro x hx; have hle0 := (hmax_on hx).trans_eq (hpde.2.2 x_max hbd)
  exact ⟨hle0, by linarith [plateTmax_def]⟩

/-! ### 2. Spatial Event Feasibility and Biquadratic Nonlinear PDE Family -/

/-- Squared `L²` setpoint-tracking objective `∫_{plateDomain} (T(x) - Tsp)² dx`. -/
noncomputable def plateObjective (Tsp : ℝ) (T : ℝ² → ℝ) : ℝ := ∫ x in plateDomain, (T x - Tsp) ^ 2
lemma plateObjective_def (Tsp : ℝ) :
    plateObjective Tsp = fun T : ℝ² → ℝ ↦ ∫ x in plateDomain, (T x - Tsp) ^ 2 := by rfl
@[simp, grind =] lemma plateObjective_apply (Tsp : ℝ) (T : ℝ² → ℝ) :
    plateObjective Tsp T = ∫ x in plateDomain, (T x - Tsp) ^ 2 := by rfl
theorem plateObjective_nonneg (Tsp : ℝ) (T : ℝ² → ℝ) : 0 ≤ plateObjective Tsp T :=
  setIntegral_nonneg measurableSet_plateDomain fun _ _ ↦ sq_nonneg _

/-- Spatial temperature event-constraint feasibility under `plateDensity`. -/
def IsPlateEventFeasible (Tmax α : ℝ) (T : ℝ² → ℝ) : Prop :=
  IsDensityEventFeasible volume plateDensity logicAll ![fun x ↦ T x - Tmax] α
lemma isPlateEventFeasible_def (Tmax α : ℝ) (T : ℝ² → ℝ) : IsPlateEventFeasible Tmax α T =
    IsDensityEventFeasible volume plateDensity logicAll ![fun x ↦ T x - Tmax] α := by rfl
@[simp, grind =] theorem isPlateEventFeasible_iff {Tmax α : ℝ} {T : ℝ² → ℝ} :
    IsPlateEventFeasible Tmax α T ↔
      IsDensityEventFeasible volume plateDensity logicAll ![fun x ↦ T x - Tmax] α := by
  exact Iff.rfl
theorem IsPlateEventFeasible.mono_alpha {Tmax α₁ α₂ : ℝ} {T : ℝ² → ℝ} (hα : α₁ ≤ α₂)
    (hfeas : IsPlateEventFeasible Tmax α₂ T) : IsPlateEventFeasible Tmax α₁ T :=
  IsDensityEventFeasible.mono_alpha hα hfeas

private lemma integrableOn_plate_ite_pred (P : ℝ² → Prop) [DecidablePred P]
    (hP : MeasurableSet {x | P x}) :
    IntegrableOn (fun x ↦ if P x then (1 : ℝ) else 0) plateDomain volume := by
  have := isFiniteMeasure_restrict_plateDomain
  have heq : (fun x ↦ if P x then (1 : ℝ) else 0) = ({x | P x} : Set ℝ²).indicator 1 := by
    ext x; by_cases hx : P x <;> simp [hx]
  rw [IntegrableOn, heq]; exact (integrable_const (1 : ℝ)).indicator hP
private lemma integrableOn_plate_le (Tmax : ℝ) {T : ℝ² → ℝ} (hT : Measurable T) :
    IntegrableOn (fun x ↦ if T x ≤ Tmax then (1 : ℝ) else 0) plateDomain volume :=
  integrableOn_plate_ite_pred _ (measurableSet_le hT measurable_const)
private lemma integrableOn_plate_gt (Tmax : ℝ) {T : ℝ² → ℝ} (hT : Measurable T) :
    IntegrableOn (fun x ↦ if Tmax < T x then (1 : ℝ) else 0) plateDomain volume :=
  integrableOn_plate_ite_pred _ (measurableSet_lt measurable_const hT)

/-- Integral indicator characterization of `IsPlateEventFeasible`. -/
theorem isPlateEventFeasible_iff_integral {Tmax α : ℝ} {T : ℝ² → ℝ} (hT : Measurable T) :
    IsPlateEventFeasible Tmax α T ↔
      α ≤ (1 / 4) * ∫ x in plateDomain, (if T x ≤ Tmax then (1 : ℝ) else 0) := by
  have hev : eventSatisfiedSet logicAll (![fun x ↦ T x - Tmax] : Fin 1 → ℝ² → ℝ) =
      {x | T x ≤ Tmax} := by ext x; simp
  have hm : MeasurableSet (eventSatisfiedSet logicAll (![fun x ↦ T x - Tmax] : Fin 1 → ℝ² → ℝ)) :=
    hev ▸ measurableSet_le hT measurable_const
  rw [isPlateEventFeasible_iff, isDensityEventFeasible_iff_integral volume plateDensity _ _ α
    plateDensity_nonneg integrable_plateDensity hm, hev]
  have hfun : (fun x ↦ ({x | T x ≤ Tmax} : Set ℝ²).indicator 1 x * plateDensity x) =
      plateDomain.indicator fun x ↦ (1 / 4 : ℝ) * (if T x ≤ Tmax then (1 : ℝ) else 0) := by
    ext x; by_cases hx : x ∈ plateDomain <;> by_cases hTx : T x ≤ Tmax <;>
      simp [plateDensity_apply, hx, hTx, mul_comm]
  rw [hfun, integral_indicator measurableSet_plateDomain, integral_const_mul]

private lemma isPlateEventFeasible_iff_gt_integral {Tmax α : ℝ} {T : ℝ² → ℝ} (hT : Measurable T) :
    IsPlateEventFeasible Tmax α T ↔
      ∫ x in plateDomain, (if Tmax < T x then (1 : ℝ) else 0) ≤ 4 * (1 - α) := by
  have hsum : (∫ x in plateDomain, (if T x ≤ Tmax then (1 : ℝ) else 0)) +
      (∫ x in plateDomain, (if Tmax < T x then (1 : ℝ) else 0)) = 4 := by
    rw [← integral_add (integrableOn_plate_le Tmax hT) (integrableOn_plate_gt Tmax hT),
      show (fun x : ℝ² ↦ (if T x ≤ Tmax then (1 : ℝ) else 0) +
        (if Tmax < T x then 1 else 0)) = fun _ ↦ 1 by
          ext x; by_cases h : T x ≤ Tmax <;> simp [h, not_lt.mpr, not_le.mp],
      integral_const, Measure.real, Measure.restrict_apply_univ, volume_plateDomain]; norm_num
  rw [isPlateEventFeasible_iff_integral hT]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- Smooth biquadratic temperature field `c * (1 - x₀²) * (1 - x₁²)` vanishing on
`plateBoundary`. -/
def biquadraticTemp (c : ℝ) (x : ℝ²) : ℝ := c * (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2)
lemma biquadraticTemp_def (c : ℝ) :
    biquadraticTemp c = fun x : ℝ² ↦ c * (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2) := by rfl
@[simp, grind =] lemma biquadraticTemp_apply (c : ℝ) (x : ℝ²) :
    biquadraticTemp c x = c * (1 - (x 0) ^ 2) * (1 - (x 1) ^ 2) := by rfl
/-- Exact nonlinear heater input `(1 / 10 + (1 / 10) * c * (2 - x₀² - x₁²))²`. -/
noncomputable def biquadraticHeater (c : ℝ) (x : ℝ²) : ℝ :=
  (1 / 10 + (1 / 10) * c * (2 - (x 0) ^ 2 - (x 1) ^ 2)) ^ 2
lemma biquadraticHeater_def (c : ℝ) : biquadraticHeater c =
    fun x : ℝ² ↦ (1 / 10 + (1 / 10) * c * (2 - (x 0) ^ 2 - (x 1) ^ 2)) ^ 2 := by rfl
@[simp, grind =] lemma biquadraticHeater_apply (c : ℝ) (x : ℝ²) :
    biquadraticHeater c x = (1 / 10 + (1 / 10) * c * (2 - (x 0) ^ 2 - (x 1) ^ 2)) ^ 2 := by rfl
theorem contDiff_biquadraticTemp (c : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (biquadraticTemp c) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ n (fun x : ℝ² ↦ x i) := fun i ↦
    ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap).contDiff
  rw [biquadraticTemp_def]
  exact (contDiff_const.mul (contDiff_const.sub ((hp 0).pow 2))).mul
    (contDiff_const.sub ((hp 1).pow 2))
/-- Exact Laplacian formula `Δ (biquadraticTemp c) x = -2 * c * (2 - x₀² - x₁²)`. -/
theorem laplacian_biquadraticTemp (c : ℝ) (x : ℝ²) :
    Δ (biquadraticTemp c) x = -2 * c * (2 - (x 0) ^ 2 - (x 1) ^ 2) := by
  rw [laplacian_eq_add_second_partials (contDiff_biquadraticTemp c 2) x]
  have h1 : ∀ a s : ℝ, HasDerivAt (fun r : ℝ ↦ c * (1 - r ^ 2) * a) (-2 * c * a * s) s :=
    fun a s ↦ ((((hasDerivAt_const s (1 : ℝ)).sub
      ((hasDerivAt_id s).pow 2)).const_mul c).mul_const a).congr_deriv (by simp; ring)
  have h01 : (fun s ↦ deriv (fun r ↦ biquadraticTemp c (WithLp.toLp 2 ![r, x 1])) s) =
      fun s ↦ -2 * c * (1 - (x 1) ^ 2) * s := funext fun s ↦ (h1 (1 - (x 1) ^ 2) s).deriv
  have h11 : (fun s ↦ deriv (fun r ↦ biquadraticTemp c (WithLp.toLp 2 ![x 0, r])) s) =
      fun s ↦ -2 * c * (1 - (x 0) ^ 2) * s := funext fun s ↦ by
    have heq : (fun r ↦ biquadraticTemp c (WithLp.toLp 2 ![x 0, r])) =
        fun r ↦ c * (1 - r ^ 2) * (1 - (x 0) ^ 2) := by ext r; simp [biquadraticTemp_apply]; ring
    rw [heq]; exact (h1 (1 - (x 0) ^ 2) s).deriv
  have h2 : ∀ k t : ℝ, deriv (fun s : ℝ ↦ k * s) t = k := fun _ _ ↦ by simp
  rw [h01, h11, h2 (-2 * c * (1 - (x 1) ^ 2)) (x 0), h2 (-2 * c * (1 - (x 0) ^ 2)) (x 1)]; ring
theorem biquadraticTemp_symmetries (c : ℝ) (x : ℝ²) :
    biquadraticTemp c (WithLp.toLp 2 ![x 1, x 0]) = biquadraticTemp c x ∧
      biquadraticTemp c (-x) = biquadraticTemp c x ∧
      biquadraticTemp c (WithLp.toLp 2 ![-x 0, x 1]) = biquadraticTemp c x ∧
      biquadraticTemp c (WithLp.toLp 2 ![x 0, -x 1]) = biquadraticTemp c x :=
  ⟨by simp [biquadraticTemp_apply]; ring, by simp [biquadraticTemp_apply]⟩
/-- For every `c ∈ [0, 100]`, `(biquadraticTemp c, biquadraticHeater c)` solves
`IsHeatedPlatePDE`. -/
theorem isHeatedPlatePDE_biquadratic {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 100) :
    IsHeatedPlatePDE plateDiffCoeff plateQLoss (biquadraticTemp c) (biquadraticHeater c) := by
  refine ⟨contDiff_biquadraticTemp c 2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hw_nn : 0 ≤ 2 - (x 0) ^ 2 - (x 1) ^ 2 := by nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    have hw_le : 2 - (x 0) ^ 2 - (x 1) ^ 2 ≤ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hs_nn : 0 ≤ 1 / 10 + (1 / 10) * c * (2 - (x 0) ^ 2 - (x 1) ^ 2) := by nlinarith [hc.1]
    have hs_le : 1 / 10 + (1 / 10) * c * (2 - (x 0) ^ 2 - (x 1) ^ 2) ≤ 50 := by nlinarith [hc.2]
    refine ⟨by rw [biquadraticHeater_apply]; positivity,
      by rw [biquadraticHeater_apply]; nlinarith, ?_⟩
    rw [plateDiffCoeff_def, plateQLoss_def, laplacian_biquadraticTemp, biquadraticHeater_apply,
      Real.sqrt_sq hs_nn]; ring
  · rcases hx.2 with h | h | h | h <;> simp [biquadraticTemp_apply, h]

private lemma sq_sub_bounds {x : ℝ²} (hx : x ∈ plateDomain) :
    (0 ≤ 1 - (x 0) ^ 2 ∧ 1 - (x 0) ^ 2 ≤ 1) ∧ (0 ≤ 1 - (x 1) ^ 2 ∧ 1 - (x 1) ^ 2 ≤ 1) :=
  ⟨⟨by nlinarith [hx.1.1, hx.1.2], by nlinarith [sq_nonneg (x 0)]⟩,
    ⟨by nlinarith [hx.2.1, hx.2.2], by nlinarith [sq_nonneg (x 1)]⟩⟩

/-- At `c = 1`, `biquadraticTemp 1` satisfies the hard bound `T(x) ≤ 1 ≤ plateTmax` everywhere. -/
theorem biquadraticTemp_one_hard_and_event :
    IsHeatedPlatePDE plateDiffCoeff plateQLoss (biquadraticTemp 1) (biquadraticHeater 1) ∧
      (∀ x ∈ plateDomain, biquadraticTemp 1 x ≤ 1 ∧ biquadraticTemp 1 x ≤ plateTmax) ∧
      IsPlateEventFeasible plateTmax 1 (biquadraticTemp 1) := by
  have hhard : ∀ x ∈ plateDomain, biquadraticTemp 1 x ≤ 1 ∧ biquadraticTemp 1 x ≤ plateTmax := by
    intro x hx; rcases sq_sub_bounds hx with ⟨h0, h1⟩
    have hle1 : biquadraticTemp 1 x ≤ 1 := by simp [biquadraticTemp_apply]; nlinarith
    exact ⟨hle1, hle1.trans (by norm_num [plateTmax_def])⟩
  refine ⟨isHeatedPlatePDE_biquadratic ⟨by norm_num, by norm_num⟩, hhard, ?_⟩
  rw [isPlateEventFeasible_iff_gt_integral (contDiff_biquadraticTemp 1 0).continuous.measurable,
    setIntegral_congr_fun measurableSet_plateDomain (g := fun _ ↦ (0 : ℝ)) fun x hx ↦
      ite_eq_right_iff.mpr fun hgt ↦ absurd (hhard x hx).2 (not_le.mpr hgt)]; simp

/-- Strict separation on exact nonlinear PDE solutions: at `c = 23 / 20`, `(biquadraticTemp c,
biquadraticHeater c)` solves the PDE and satisfies `IsPlateEventFeasible` at `α = 15 / 16` and
`α = 9 / 10`, while strictly violating `T(x) ≤ plateTmax` at `0`. -/
theorem heatedPlate_event_strictly_relaxes_hard :
    IsHeatedPlatePDE plateDiffCoeff plateQLoss
        (biquadraticTemp (23 / 20)) (biquadraticHeater (23 / 20)) ∧
      plateTmax < biquadraticTemp (23 / 20) 0 ∧
      ¬ (∀ x ∈ plateDomain, biquadraticTemp (23 / 20) x ≤ plateTmax) ∧
      IsPlateEventFeasible plateTmax (15 / 16) (biquadraticTemp (23 / 20)) ∧
      IsPlateEventFeasible plateTmax (9 / 10) (biquadraticTemp (23 / 20)) := by
  have := isFiniteMeasure_restrict_plateDomain
  have hgt0 : plateTmax < biquadraticTemp (23 / 20) 0 := by
    simp [biquadraticTemp_apply, plateTmax_def]; norm_num
  have h15 : IsPlateEventFeasible plateTmax (15 / 16) (biquadraticTemp (23 / 20)) := by
    have hmT := (contDiff_biquadraticTemp (23 / 20) 0).continuous.measurable
    rw [isPlateEventFeasible_iff_gt_integral hmT]
    have hle := setIntegral_mono_on (integrableOn_plate_gt plateTmax hmT)
      ((integrable_const (1 : ℝ)).indicator (isClosed_plateSubSquare (1 / 4)).measurableSet)
      measurableSet_plateDomain fun x hx ↦ by
        split_ifs with hgt
        · rw [biquadraticTemp_apply, plateTmax_def] at hgt
          rcases sq_sub_bounds hx with ⟨h0, h1⟩
          have hsq0 := abs_le.mp ((abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)) ▸
            sq_le_sq.mp (show (x 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 by nlinarith))
          have hsq1 := abs_le.mp ((abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)) ▸
            sq_le_sq.mp (show (x 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 by nlinarith))
          exact (Set.indicator_of_mem (show x ∈ plateSubSquare (1 / 4) from ⟨hsq0, hsq1⟩)
            (fun _ ↦ (1 : ℝ))).ge
        · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
    have hQ := integral_plateSubSquare (r := 1 / 4) (by norm_num) (by norm_num)
    norm_num at hQ; linarith
  exact ⟨isHeatedPlatePDE_biquadratic ⟨by norm_num, by norm_num⟩, hgt0,
    fun h ↦ not_lt_of_ge (h 0 zero_mem_plateDomain) hgt0, h15, h15.mono_alpha (by norm_num)⟩

/-! ### 3. Spatial Big-M, Smooth-Max MPCC, CVaR, SigVaR, and Spatial ISE -/

/-- Spatial Big-`M` reformulation of `IsPlateEventFeasible` over `plateDomain`. -/
def IsPlateBigMFeasible (Tmax M α : ℝ) (T y : ℝ² → ℝ) : Prop :=
  (∀ x ∈ plateDomain, Optimization.IsBinary (y x)) ∧ IntegrableOn y plateDomain volume ∧
    (∀ x ∈ plateDomain, T x - Tmax ≤ M * (1 - y x)) ∧ α ≤ (1 / 4) * ∫ x in plateDomain, y x
lemma isPlateBigMFeasible_def (Tmax M α : ℝ) (T y : ℝ² → ℝ) : IsPlateBigMFeasible Tmax M α T y =
    ((∀ x ∈ plateDomain, Optimization.IsBinary (y x)) ∧ IntegrableOn y plateDomain volume ∧
      (∀ x ∈ plateDomain, T x - Tmax ≤ M * (1 - y x)) ∧
      α ≤ (1 / 4) * ∫ x in plateDomain, y x) := by rfl
@[simp, grind =] theorem isPlateBigMFeasible_iff {Tmax M α : ℝ} {T y : ℝ² → ℝ} :
    IsPlateBigMFeasible Tmax M α T y ↔
      (∀ x ∈ plateDomain, Optimization.IsBinary (y x)) ∧ IntegrableOn y plateDomain volume ∧
        (∀ x ∈ plateDomain, T x - Tmax ≤ M * (1 - y x)) ∧
        α ≤ (1 / 4) * ∫ x in plateDomain, y x := by exact Iff.rfl
theorem IsPlateBigMFeasible.isPlateEventFeasible {Tmax M α : ℝ} {T y : ℝ² → ℝ} (hT : Measurable T)
    (hbm : IsPlateBigMFeasible Tmax M α T y) : IsPlateEventFeasible Tmax α T := by
  rcases hbm with ⟨hbin, hy_int, hM, hα⟩; rw [isPlateEventFeasible_iff_integral hT]
  refine hα.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_on hy_int
    (integrableOn_plate_le Tmax hT) measurableSet_plateDomain fun x hx ↦ ?_) (by norm_num))
  rcases (Optimization.isBinary_iff (y x)).mp (hbin x hx) with hy0 | hy1
  · rw [hy0]; split_ifs <;> norm_num
  · have hle : T x ≤ Tmax := by have h := hM x hx; rw [hy1, sub_self, mul_zero] at h; linarith
    simp [hy1, hle]

/-- Exactness of `IsPlateBigMFeasible` whenever `∀ x ∈ plateDomain, T x - Tmax ≤ M`. -/
theorem exists_isPlateBigMFeasible_iff {Tmax M α : ℝ} {T : ℝ² → ℝ} (hT : Measurable T)
    (hM : ∀ x ∈ plateDomain, T x - Tmax ≤ M) :
    (∃ y, IsPlateBigMFeasible Tmax M α T y) ↔ IsPlateEventFeasible Tmax α T := by
  refine ⟨fun ⟨y, hy⟩ ↦ hy.isPlateEventFeasible hT, fun hfeas ↦ ?_⟩
  refine ⟨fun x ↦ if T x ≤ Tmax then (1 : ℝ) else 0, fun x _ ↦ Optimization.isBinary_ite _,
    integrableOn_plate_le Tmax hT, fun x hx ↦ ?_, (isPlateEventFeasible_iff_integral hT).mp hfeas⟩
  by_cases hTx : T x ≤ Tmax
  · simp only [hTx, ↓reduceIte, sub_self, mul_zero]; linarith
  · simpa [hTx] using hM x hx

/-- Spatial smooth-max MPCC relaxation of `IsPlateBigMFeasible` over `plateDomain`. -/
def IsPlateMPCCFeasible (Tmax M δ ε α : ℝ) (T y₀ y₁ : ℝ² → ℝ) : Prop :=
  (∀ x ∈ plateDomain, IsPointwiseMPCCBigM (T x - Tmax) M δ ε (y₀ x) (y₁ x)) ∧
    IntegrableOn y₁ plateDomain volume ∧ α ≤ (1 / 4) * ∫ x in plateDomain, y₁ x
lemma isPlateMPCCFeasible_def (Tmax M δ ε α : ℝ) (T y₀ y₁ : ℝ² → ℝ) :
    IsPlateMPCCFeasible Tmax M δ ε α T y₀ y₁ =
      ((∀ x ∈ plateDomain, IsPointwiseMPCCBigM (T x - Tmax) M δ ε (y₀ x) (y₁ x)) ∧
        IntegrableOn y₁ plateDomain volume ∧ α ≤ (1 / 4) * ∫ x in plateDomain, y₁ x) := by rfl
@[simp, grind =] theorem isPlateMPCCFeasible_iff {Tmax M δ ε α : ℝ} {T y₀ y₁ : ℝ² → ℝ} :
    IsPlateMPCCFeasible Tmax M δ ε α T y₀ y₁ ↔
      (∀ x ∈ plateDomain, IsPointwiseMPCCBigM (T x - Tmax) M δ ε (y₀ x) (y₁ x)) ∧
        IntegrableOn y₁ plateDomain volume ∧ α ≤ (1 / 4) * ∫ x in plateDomain, y₁ x := by
  exact Iff.rfl
/-- Exactness of `IsPlateMPCCFeasible` at `(δ, ε) = (0, 0)` when `T x - Tmax ≤ M` on
`plateDomain`. -/
theorem exists_isPlateMPCCFeasible_zero_iff {Tmax M α : ℝ} {T : ℝ² → ℝ} (hT : Measurable T)
    (hM : ∀ x ∈ plateDomain, T x - Tmax ≤ M) :
    (∃ y₀ y₁, IsPlateMPCCFeasible Tmax M 0 0 α T y₀ y₁) ↔ IsPlateEventFeasible Tmax α T := by
  rw [← exists_isPlateBigMFeasible_iff hT hM]
  refine ⟨fun ⟨y₀, y₁, hpt, hy₁_int, hα⟩ ↦ ⟨y₁, fun x hx ↦
      (isPointwiseMPCCBigM_zero_iff.mp (hpt x hx)).1, hy₁_int,
      fun x hx ↦ (isPointwiseMPCCBigM_zero_iff.mp (hpt x hx)).2.1, hα⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  exact ⟨fun x ↦ 1 - y x, y, fun x hx ↦ isPointwiseMPCCBigM_zero_iff.mpr
    ⟨hy.1 x hx, hy.2.2.1 x hx, rfl⟩, hy.2.1, hy.2.2.2⟩
theorem IsPlateMPCCFeasible.pointwise_tolerance_bound {Tmax M δ ε α : ℝ} {T y₀ y₁ : ℝ² → ℝ}
    (hmpcc : IsPlateMPCCFeasible Tmax M δ ε α T y₀ y₁) (hM : 0 ≤ M) {x : ℝ²}
    (hx : x ∈ plateDomain) : y₁ x ≤ ε + |δ| / 2 ∨ T x ≤ Tmax + M * (2 * ε + |δ| / 2) :=
  ((hmpcc.1 x hx).le_or_le_mul_tolerance hM).imp id fun h ↦ by linarith

/-- Global spatial event guarantee for smooth-max MPCC at `(δ, ε)` when `0 ≤ M`. -/
theorem IsPlateMPCCFeasible.isPlateEventFeasible_relaxed {Tmax M δ ε α : ℝ} {T y₀ y₁ : ℝ² → ℝ}
    (hT : Measurable T) (hM : 0 ≤ M) (hmpcc : IsPlateMPCCFeasible Tmax M δ ε α T y₀ y₁) :
    IsPlateEventFeasible (Tmax + M * (2 * ε + |δ| / 2)) (α - (ε + |δ| / 2)) T := by
  have := isFiniteMeasure_restrict_plateDomain
  set Ttol := Tmax + M * (2 * ε + |δ| / 2)
  have hconst_int : IntegrableOn (fun _ : ℝ² ↦ ε + |δ| / 2) plateDomain volume :=
    integrable_const (ε + |δ| / 2)
  have hmono := setIntegral_mono_on hmpcc.2.1 (hconst_int.add (integrableOn_plate_le Ttol hT))
    measurableSet_plateDomain fun x hx ↦ by
      simp only [Pi.add_apply]
      have hsm := ((isPointwiseMPCCBigM_iff _ _ _ _ _ _).mp (hmpcc.1 x hx)).2
      have hy₁1 : y₁ x ≤ 1 := ((isSmoothMaxMPCC_iff δ ε (y₀ x) (y₁ x)).mp hsm).2.2.2.2.2.2.2
      have htol_nn : 0 ≤ ε + |δ| / 2 := add_nonneg hsm.eps_nonneg (by positivity)
      by_cases hTx : T x ≤ Ttol
      · simp only [hTx, ↓reduceIte]; linarith
      · simp only [hTx, ↓reduceIte, add_zero]
        exact (hmpcc.pointwise_tolerance_bound hM hx).resolve_right hTx
  simp only [Pi.add_apply] at hmono
  rw [integral_add hconst_int (integrableOn_plate_le Ttol hT), integral_const, Measure.real,
    Measure.restrict_apply_univ, volume_plateDomain, smul_eq_mul] at hmono
  norm_num at hmono; rw [isPlateEventFeasible_iff_integral hT]; linarith [hmpcc.2.2]

/-- Printed spatial CVaR constraint system with `+lam * (1 - α)` on the expectation bound. -/
def IsPrintedPlateCVaR (Tmax α : ℝ) (T φ : ℝ² → ℝ) (lam : ℝ) : Prop :=
  (∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, T x - Tmax - lam ≤ φ x) ∧
    IntegrableOn φ plateDomain volume ∧ (1 / 4) * ∫ x in plateDomain, φ x ≤ lam * (1 - α)
lemma isPrintedPlateCVaR_def (Tmax α : ℝ) (T φ : ℝ² → ℝ) (lam : ℝ) :
    IsPrintedPlateCVaR Tmax α T φ lam =
      ((∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, T x - Tmax - lam ≤ φ x) ∧
        IntegrableOn φ plateDomain volume ∧
        (1 / 4) * ∫ x in plateDomain, φ x ≤ lam * (1 - α)) := by rfl
@[simp, grind =] theorem isPrintedPlateCVaR_iff {Tmax α : ℝ} {T φ : ℝ² → ℝ} {lam : ℝ} :
    IsPrintedPlateCVaR Tmax α T φ lam ↔
      (∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, T x - Tmax - lam ≤ φ x) ∧
        IntegrableOn φ plateDomain volume ∧
        (1 / 4) * ∫ x in plateDomain, φ x ≤ lam * (1 - α) := by exact Iff.rfl
/-- Repaired spatial CVaR constraint system with `-lam * (1 - α)` on the expectation bound. -/
def IsRepairedPlateCVaR (Tmax α : ℝ) (T φ : ℝ² → ℝ) (lam : ℝ) : Prop :=
  (∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, T x - Tmax - lam ≤ φ x) ∧
    IntegrableOn φ plateDomain volume ∧ (1 / 4) * ∫ x in plateDomain, φ x ≤ -lam * (1 - α)
lemma isRepairedPlateCVaR_def (Tmax α : ℝ) (T φ : ℝ² → ℝ) (lam : ℝ) :
    IsRepairedPlateCVaR Tmax α T φ lam =
      ((∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, T x - Tmax - lam ≤ φ x) ∧
        IntegrableOn φ plateDomain volume ∧
        (1 / 4) * ∫ x in plateDomain, φ x ≤ -lam * (1 - α)) := by rfl
@[simp, grind =] theorem isRepairedPlateCVaR_iff {Tmax α : ℝ} {T φ : ℝ² → ℝ} {lam : ℝ} :
    IsRepairedPlateCVaR Tmax α T φ lam ↔
      (∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, T x - Tmax - lam ≤ φ x) ∧
        IntegrableOn φ plateDomain volume ∧
        (1 / 4) * ∫ x in plateDomain, φ x ≤ -lam * (1 - α) := by exact Iff.rfl

/-- Genuine PDE-solution counterexample refuting conservativeness of `IsPrintedPlateCVaR` at
`α = 9 / 10` using `(biquadraticTemp 2, biquadraticHeater 2)`. -/
theorem printedPlateCVaR_biquadratic_counterexample :
    IsHeatedPlatePDE plateDiffCoeff plateQLoss (biquadraticTemp 2) (biquadraticHeater 2) ∧
      IsPrintedPlateCVaR plateTmax (9 / 10) (biquadraticTemp 2) (fun _ ↦ 0) 1 ∧
      ¬ IsPlateEventFeasible plateTmax (9 / 10) (biquadraticTemp 2) := by
  have := isFiniteMeasure_restrict_plateDomain
  refine ⟨isHeatedPlatePDE_biquadratic ⟨by norm_num, by norm_num⟩,
    ⟨fun _ _ ↦ le_rfl, fun x hx ↦ ?_, integrableOn_zero, by simp; norm_num⟩, ?_⟩
  · rcases sq_sub_bounds hx with ⟨h0, h1⟩
    rw [biquadraticTemp_apply, plateTmax_def]; nlinarith
  · have hmT := (contDiff_biquadraticTemp 2 0).continuous.measurable
    rw [isPlateEventFeasible_iff_gt_integral hmT]
    have hge := setIntegral_mono_on
      ((integrable_const (1 : ℝ)).indicator (isClosed_plateSubSquare (1 / 2)).measurableSet)
      (integrableOn_plate_gt plateTmax hmT) measurableSet_plateDomain fun x _ ↦ by
        by_cases hxS : x ∈ plateSubSquare (1 / 2)
        · rw [Set.indicator_of_mem hxS]
          rcases hxS with ⟨⟨l0, u0⟩, ⟨l1, u1⟩⟩
          have hgt : plateTmax < biquadraticTemp 2 x := by
            rw [biquadraticTemp_apply, plateTmax_def]
            nlinarith [show 3 / 4 ≤ 1 - (x 0) ^ 2 by nlinarith,
              show 3 / 4 ≤ 1 - (x 1) ^ 2 by nlinarith]
          exact (ite_eq_left_iff.mpr fun h ↦ absurd hgt h).ge
        · rw [Set.indicator_of_notMem hxS]; split_ifs <;> norm_num
    have hS1 := integral_plateSubSquare (r := 1 / 2) (by norm_num) (by norm_num)
    norm_num at hS1; rw [hS1] at hge; linarith

/-- Conservative soundness of `IsRepairedPlateCVaR` for `α < 1`. -/
theorem IsRepairedPlateCVaR.isPlateEventFeasible {Tmax α : ℝ} {T φ : ℝ² → ℝ} {lam : ℝ}
    (hT : Measurable T) (hα : α < 1) (hcvar : IsRepairedPlateCVaR Tmax α T φ lam) :
    IsPlateEventFeasible Tmax α T := by
  rcases hcvar with ⟨hφ0, hhinge, hφ_int, hbound⟩
  have hint_nn : 0 ≤ ∫ x in plateDomain, φ x := setIntegral_nonneg measurableSet_plateDomain hφ0
  have hlam_np : lam ≤ 0 := by nlinarith [sub_pos.mpr hα]
  rw [isPlateEventFeasible_iff_gt_integral hT]
  rcases hlam_np.lt_or_eq with hlam_neg | rfl
  · set μ := -lam; have hμ : 0 < μ := neg_pos.mpr hlam_neg
    have hle := setIntegral_mono_on ((integrableOn_plate_gt Tmax hT).const_mul μ) hφ_int
      measurableSet_plateDomain fun x hx ↦ by
        split_ifs with hgt
        · have hh := hhinge x hx; dsimp [μ]; linarith
        · simp [hφ0 x hx]
    rw [integral_const_mul] at hle
    exact le_of_mul_le_mul_left (by dsimp [μ] at hle ⊢; linarith) hμ
  · have hae0 : ∀ᵐ x ∂(volume.restrict plateDomain), φ x = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_plateDomain hφ0)
        hφ_int).mp (le_antisymm (by linarith) hint_nn)
    have hgt0 : ∫ x in plateDomain, (if Tmax < T x then (1 : ℝ) else 0) = 0 :=
      integral_eq_zero_of_ae ((ae_restrict_iff' measurableSet_plateDomain).mpr
        ((ae_restrict_iff' measurableSet_plateDomain).mp hae0 |>.mono fun x h0 hx ↦ by
          dsimp only; split_ifs with hgt <;> [linarith [hhinge x hx, h0 hx]; rfl]))
    rw [hgt0]; positivity

theorem IsRepairedInfiniteSigVaR.isPlateEventFeasible {Tmax β γ α : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    {T φ : ℝ² → ℝ} (hT : Measurable T) (hsig : IsRepairedInfiniteSigVaR
      (volume.withDensity (fun x ↦ ENNReal.ofReal (plateDensity x)))
      β γ α (fun x ↦ T x - Tmax) φ) : IsPlateEventFeasible Tmax α T := by
  have := isProbabilityMeasure_plateDensity
  rw [isPlateEventFeasible_iff, isDensityEventFeasible_iff_isMeasureEventFeasible]
  exact hsig.isMeasureEventFeasible hβ hγ (hT.sub measurable_const)
/-- Spatial epigraph SigVaR relaxation of `IsPlateEventFeasible` over `plateDomain`. -/
def IsPlateSigVaRFeasible (Tmax β γ α : ℝ) (T φ : ℝ² → ℝ) : Prop :=
  (∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, rawSigmoid β γ (T x - Tmax) ≤ φ x) ∧
    IntegrableOn φ plateDomain volume ∧ (1 / 4) * ∫ x in plateDomain, φ x ≤ 1 - α
lemma isPlateSigVaRFeasible_def (Tmax β γ α : ℝ) (T φ : ℝ² → ℝ) :
    IsPlateSigVaRFeasible Tmax β γ α T φ =
      ((∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, rawSigmoid β γ (T x - Tmax) ≤ φ x) ∧
        IntegrableOn φ plateDomain volume ∧ (1 / 4) * ∫ x in plateDomain, φ x ≤ 1 - α) := by rfl
@[simp, grind =] theorem isPlateSigVaRFeasible_iff {Tmax β γ α : ℝ} {T φ : ℝ² → ℝ} :
    IsPlateSigVaRFeasible Tmax β γ α T φ ↔
      (∀ x ∈ plateDomain, 0 ≤ φ x) ∧ (∀ x ∈ plateDomain, rawSigmoid β γ (T x - Tmax) ≤ φ x) ∧
        IntegrableOn φ plateDomain volume ∧
        (1 / 4) * ∫ x in plateDomain, φ x ≤ 1 - α := by exact Iff.rfl
/-- Conservative soundness of `IsPlateSigVaRFeasible` for `0 < β` and `0 ≤ γ`. -/
theorem IsPlateSigVaRFeasible.isPlateEventFeasible {Tmax β γ α : ℝ} (hβ : 0 < β) (hγ : 0 ≤ γ)
    {T φ : ℝ² → ℝ} (hT : Measurable T) (hsig : IsPlateSigVaRFeasible Tmax β γ α T φ) :
    IsPlateEventFeasible Tmax α T := by
  rcases hsig with ⟨hφ0, hraw, hφ_int, hbound⟩
  have := isFiniteMeasure_restrict_plateDomain
  let P := volume.withDensity (fun x ↦ ENNReal.ofReal (plateDensity x))
  have : IsProbabilityMeasure P := isProbabilityMeasure_plateDensity
  have hle_int : ∫ x, phiSig β γ (T x - Tmax) ∂P ≤ 1 - α := by
    rw [show P = ENNReal.ofReal (1 / 4 : ℝ) • volume.restrict plateDomain from
      withDensity_plateDensity_eq, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul]
    refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (integrable_phiSig_comp hβ γ (hT.sub measurable_const).aemeasurable) hφ_int
      measurableSet_plateDomain fun x hx ↦ ?_) (by norm_num)).trans hbound
    rw [phiSig_apply]; exact max_le (hφ0 x hx) (hraw x hx)
  rw [isPlateEventFeasible_iff, isDensityEventFeasible_iff_isMeasureEventFeasible]
  exact isMeasureEventFeasible_of_integral_phiSig_le hβ hγ (hT.sub measurable_const) hle_int
/-- Spatial integrated square error `∫_{plateDomain} (T₁(x) - T₂(x))² dx`. -/
noncomputable def plateTempISE (T₁ T₂ : ℝ² → ℝ) : ℝ := ∫ x in plateDomain, (T₁ x - T₂ x) ^ 2
lemma plateTempISE_def :
    plateTempISE = fun T₁ T₂ : ℝ² → ℝ ↦ ∫ x in plateDomain, (T₁ x - T₂ x) ^ 2 := by rfl
@[simp, grind =] lemma plateTempISE_apply (T₁ T₂ : ℝ² → ℝ) :
    plateTempISE T₁ T₂ = ∫ x in plateDomain, (T₁ x - T₂ x) ^ 2 := by rfl
theorem plateTempISE_nonneg (T₁ T₂ : ℝ² → ℝ) : 0 ≤ plateTempISE T₁ T₂ :=
  setIntegral_nonneg measurableSet_plateDomain fun _ _ ↦ sq_nonneg _
theorem plateTempISE_comm (T₁ T₂ : ℝ² → ℝ) : plateTempISE T₁ T₂ = plateTempISE T₂ T₁ := by
  simp only [plateTempISE_apply]; congr 1; ext x; ring
theorem plateTempISE_self (T : ℝ² → ℝ) : plateTempISE T T = 0 := by simp [plateTempISE_apply]

/-- Spatial indicator integrated square error across `plateDomain`. -/
noncomputable def plateIndicatorISE (Tmax : ℝ) (T₁ T₂ : ℝ² → ℝ) : ℝ := ∫ x in plateDomain,
  ((if T₁ x ≤ Tmax then (1 : ℝ) else 0) - (if T₂ x ≤ Tmax then (1 : ℝ) else 0)) ^ 2
lemma plateIndicatorISE_def (Tmax : ℝ) : plateIndicatorISE Tmax = fun T₁ T₂ ↦ ∫ x in plateDomain,
    ((if T₁ x ≤ Tmax then (1 : ℝ) else 0) - (if T₂ x ≤ Tmax then (1 : ℝ) else 0)) ^ 2 := by rfl
@[simp, grind =] lemma plateIndicatorISE_apply (Tmax : ℝ) (T₁ T₂ : ℝ² → ℝ) :
    plateIndicatorISE Tmax T₁ T₂ = ∫ x in plateDomain,
      ((if T₁ x ≤ Tmax then (1 : ℝ) else 0) - (if T₂ x ≤ Tmax then (1 : ℝ) else 0)) ^ 2 := by rfl
theorem plateIndicatorISE_nonneg (Tmax : ℝ) (T₁ T₂ : ℝ² → ℝ) : 0 ≤ plateIndicatorISE Tmax T₁ T₂ :=
  setIntegral_nonneg measurableSet_plateDomain fun _ _ ↦ sq_nonneg _
theorem plateIndicatorISE_comm (Tmax : ℝ) (T₁ T₂ : ℝ² → ℝ) :
    plateIndicatorISE Tmax T₁ T₂ = plateIndicatorISE Tmax T₂ T₁ := by
  simp only [plateIndicatorISE_apply]; congr 1; ext x; ring
theorem plateIndicatorISE_self (Tmax : ℝ) (T : ℝ² → ℝ) :
    plateIndicatorISE Tmax T T = 0 := by simp [plateIndicatorISE_apply]
/-- Restricted symmetric-difference measure identity for `plateIndicatorISE`. -/
theorem plateIndicatorISE_eq_symmDiff_measureReal (Tmax : ℝ) {T₁ T₂ : ℝ² → ℝ}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) : plateIndicatorISE Tmax T₁ T₂ =
      (volume.restrict plateDomain).real (symmDiff {x | T₁ x ≤ Tmax} {x | T₂ x ≤ Tmax}) := by
  set A := {x : ℝ² | T₁ x ≤ Tmax}; set B := {x : ℝ² | T₂ x ≤ Tmax}
  have hmSD : MeasurableSet (symmDiff A B) :=
    ((measurableSet_le hT₁ measurable_const).diff (measurableSet_le hT₂ measurable_const)).union
      ((measurableSet_le hT₂ measurable_const).diff (measurableSet_le hT₁ measurable_const))
  have hpt : (fun x : ℝ² ↦
      ((if T₁ x ≤ Tmax then (1 : ℝ) else 0) - (if T₂ x ≤ Tmax then (1 : ℝ) else 0)) ^ 2) =
      (symmDiff A B).indicator 1 := by
    ext x; dsimp [A, B]
    by_cases h1 : T₁ x ≤ Tmax <;> by_cases h2 : T₂ x ≤ Tmax <;> simp [Set.mem_symmDiff, h1, h2]
  rw [plateIndicatorISE_apply, hpt, integral_indicator_one hmSD]
/-- Triangle inequality for `plateIndicatorISE` across measurable temperature fields. -/
theorem plateIndicatorISE_triangle (Tmax : ℝ) {T₁ T₂ T₃ : ℝ² → ℝ} (hT₁ : Measurable T₁)
    (hT₂ : Measurable T₂) (hT₃ : Measurable T₃) : plateIndicatorISE Tmax T₁ T₃ ≤
      plateIndicatorISE Tmax T₁ T₂ + plateIndicatorISE Tmax T₂ T₃ := by
  have := isFiniteMeasure_restrict_plateDomain
  rw [plateIndicatorISE_eq_symmDiff_measureReal Tmax hT₁ hT₃,
    plateIndicatorISE_eq_symmDiff_measureReal Tmax hT₁ hT₂,
    plateIndicatorISE_eq_symmDiff_measureReal Tmax hT₂ hT₃]
  exact measureReal_symmDiff_le {x | T₃ x ≤ Tmax}

end Papers.arxiv_2501_06353
