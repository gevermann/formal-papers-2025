module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan B. Hill, "Symmetrization for high
   dimensional dependent random variables", arXiv:2506.00547v1, https://arxiv.org/abs/2506.00547v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2506_00547.BoundedSymmetrization
public import Papers.arxiv_2506_00547.Concentration
public import Papers.arxiv_2506_00547.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Unbounded Dependent Symmetrization

Convex truncation decomposition, Hölder and Minkowski tail bounds, two-sided symmetrization
inequalities for unbounded dependent random vectors (`\label{prop:symm_dep_convex_unbound}`),
moment/exponential integrability equivalences (`\label{rm:exp_xbar}`), and sub-exponential
optimal truncation level selection (`\label{sec:dep_ub}`) (`arXiv:2506.00547v1`).

## Main declarations

- `integral_loss_le_trunc_add_tail`, `integral_loss_max_le_trunc_add_tail`: convex truncation
  decomposition (`\label{EE}`).
- `trunc_main_term_le`, `trunc_indicator_main_term_le`: truncated main-term bound via the
  rescaled loss $\psi_2(u) = \psi(2u)$.
- `trunc_tail_le_holder`, `lpNormReal_loss_sampleMean_le_sup`, `trunc_tail_term_le`:
  Hölder and Minkowski bounds on the truncation tail remainder $\mathcal{R}_{n,2}'$
  (`\label{En2}`, `\label{Rn2}`).
- `symmetrization_unbounded_upper`, `symmetrization_unbounded_lower`, `symmetrization_unbounded`:
  two-sided symmetrization inequalities for unbounded dependent vectors
  (`\label{prop:symm_dep_convex_unbound}`).
- `lpNormReal_rpow_loss_eq`, `integrable_rpow_loss_rpow_iff`, `integrable_exp_loss_rpow_iff`:
  power and exponential loss moment equivalences (`\label{rm:exp_xbar}`).
- `subexp_combined_remainder_le`, `optimalTruncationLevel`, `optimalTruncationLevel_value`,
  `optimalTruncationLevel_minimizes`: sub-exponential remainder specialization and optimal
  truncation level $\mathcal{U}_n^*$ (`\label{R12}`, `\label{sube}`).

## Source correspondence

`symm_convex_dep_v12.tex`: Section 2.2 (`\label{sec:dep_ub}`),
equations `\eqref{EE}`–`\eqref{Rn2}`, Proposition `\label{prop:symm_dep_convex_unbound}`,
Remarks `\label{rm:exp_xbar}` and `\label{R12}`–`\eqref{sube}`, and the sub-exponential
truncation optimization example.

## Formalization notes

See `Papers/arxiv_2506_00547/Errata.lean` and `README.md#formalization-notes` for the
symmetrized tail remainder $\tilde{\mathcal{R}}_{n,2}'$ in the lower bound and the factor of $2$
on $\mathcal{R}_{n,1}'$ arising from $\frac{1}{2}\mathbb{E}[\psi(2\min(Z, \mathcal{U}_n))]$.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2506_00547

/-! ### 1. Convex Truncation Decomposition -/

section ConvexTruncation

/-- Pointwise factoring of $\psi(2 Z \mathbf{1}_{\{U < Z\}})$ using $\psi(0) = 0$. -/
lemma trunc_loss_indicator_eq {Ω : Type*} {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    (Z : Ω → ℝ) (U : ℝ) (ω : Ω) :
    ψ (2 * {ω' | U < Z ω'}.indicator Z ω) =
      {ω' | U < Z ω'}.indicator (fun ω' ↦ ψ (2 * Z ω')) ω := by
  by_cases h : U < Z ω
  · simp [h]
  · simp [h, hψ.zero_eq]

/-- General convex truncation decomposition (`\label{EE}`): for any non-negative random variable
$Z$, $\mathbb{E}[\psi(Z)] \le \frac{1}{2}\mathbb{E}[\psi(2 Z \mathbf{1}_{\{Z \le \mathcal{U}\}})]
+ \frac{1}{2}\mathbb{E}[\psi(2 Z \mathbf{1}_{\{Z > \mathcal{U}\}})]$. -/
theorem integral_loss_le_trunc_add_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : ℝ} {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {Z : Ω → ℝ} (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hint : Integrable (fun ω ↦ ψ (Z ω)) μ)
    (hint_trunc : Integrable (fun ω ↦ ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω)) μ)
    (hint_tail : Integrable (fun ω ↦ ψ (2 * {ω' | U < Z ω'}.indicator Z ω)) μ) :
    ∫ ω, ψ (Z ω) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω) ∂μ +
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | U < Z ω'}.indicator Z ω) ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint_trunc.const_mul _) (hint_tail.const_mul _)]
  refine integral_mono_ae hint ((hint_trunc.const_mul _).add (hint_tail.const_mul _)) ?_
  filter_upwards [hZ_nonneg] with ω hω
  have hω0 : (0 : ℝ) ≤ Z ω := hω
  have hsplit : Z ω =
      {ω' | Z ω' ≤ U}.indicator Z ω + {ω' | U < Z ω'}.indicator Z ω := by
    by_cases hle : Z ω ≤ U
    · simp [hle, not_lt.mpr hle]
    · have hgt : U < Z ω := lt_of_not_ge hle
      simp [hle, hgt]
  have h1 : 0 ≤ {ω' | Z ω' ≤ U}.indicator Z ω :=
    indicator_nonneg (fun _ _ ↦ hω0) ω
  have h2 : 0 ≤ {ω' | U < Z ω'}.indicator Z ω :=
    indicator_nonneg (fun _ _ ↦ hω0) ω
  calc ψ (Z ω)
      = ψ ({ω' | Z ω' ≤ U}.indicator Z ω + {ω' | U < Z ω'}.indicator Z ω) := by
        rw [← hsplit]
    _ ≤ (1 / 2 : ℝ) * ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω) +
          (1 / 2 : ℝ) * ψ (2 * {ω' | U < Z ω'}.indicator Z ω) :=
        hψ.add_le_half_two h1 h2

/-- Convex truncation decomposition (`\label{EE}`) for $\max_{1 \le i \le p} |\bar{x}_{i,n}|$. -/
theorem integral_loss_max_le_trunc_add_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} [NeZero p] {U : ℝ} {ψ : ℝ → ℝ}
    (hψ : IsConvexLoss ψ) (x : Fin p → Fin n → Ω → ℝ)
    (hint : Integrable (fun ω ↦ ψ (coordMaxAbs (fun i ↦ sampleMean x i ω))) μ)
    (hint_trunc : Integrable (fun ω ↦
      ψ (2 * {ω' | coordMaxAbs (fun i ↦ sampleMean x i ω') ≤ U}.indicator
        (fun ω' ↦ coordMaxAbs (fun i ↦ sampleMean x i ω')) ω)) μ)
    (hint_tail : Integrable (fun ω ↦
      ψ (2 * {ω' | U < coordMaxAbs (fun i ↦ sampleMean x i ω')}.indicator
        (fun ω' ↦ coordMaxAbs (fun i ↦ sampleMean x i ω')) ω)) μ) :
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | coordMaxAbs (fun i ↦ sampleMean x i ω') ≤ U}.indicator
        (fun ω' ↦ coordMaxAbs (fun i ↦ sampleMean x i ω')) ω) ∂μ +
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | U < coordMaxAbs (fun i ↦ sampleMean x i ω')}.indicator
        (fun ω' ↦ coordMaxAbs (fun i ↦ sampleMean x i ω')) ω) ∂μ :=
  integral_loss_le_trunc_add_tail hψ
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint hint_trunc hint_tail

end ConvexTruncation

/-! ### 2. Measurability Helpers and Truncated Main Term Bound -/

section TruncatedMainTerm

private lemma aemeasurable_coordMaxAbs_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} [NeZero p] {X : Fin p → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω ↦ coordMaxAbs (fun i ↦ X i ω)) μ := by
  have hmeas : Measurable (fun v : Fin p → ℝ ↦ coordMaxAbs v) := by
    convert Finset.measurable_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin p)).Nonempty)
      fun i _ ↦ measurable_norm.comp (measurable_pi_apply (X := fun _ : Fin p ↦ ℝ) i) using 1
    ext v
    simp [coordMaxAbs_def, Finset.sup'_apply]
  exact hmeas.comp_aemeasurable
    ((aemeasurable_pi_iff (X := fun _ : Fin p ↦ ℝ) (g := fun ω i ↦ X i ω)).mpr hX)

private lemma aemeasurable_sampleMean_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} {x : Fin p → Fin n → Ω → ℝ} (hx : ∀ i t, AEMeasurable (x i t) μ) (i : Fin p) :
    AEMeasurable (sampleMean x i) μ := by
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin n)) fun t _ ↦ hx i t).const_mul
    ((n : ℝ)⁻¹)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [sampleMean_apply]

private lemma aemeasurable_symmSampleMean_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε : ∀ l, AEMeasurable (ε l) μ) (i : Fin p) :
    AEMeasurable (symmSampleMean x ε i) μ := by
  have hblk : ∀ l : Fin N, AEMeasurable (blockSum x l i) μ := fun l ↦
    (Finset.aemeasurable_sum (Finset.univ : Finset (Fin b)) fun k _ ↦
      hx i (blockIndex l k)).congr (Filter.Eventually.of_forall fun ω ↦ by simp [blockSum_apply])
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin N)) fun l _ ↦
    (hε l).mul (hblk l)).const_mul (((N * b : ℕ) : ℝ)⁻¹)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [symmSampleMean_apply]

private lemma aemeasurable_normPartialSum_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} {x : Fin p → Fin n → Ω → ℝ} (hx : ∀ i t, AEMeasurable (x i t) μ) (i : Fin p) :
    AEMeasurable (normPartialSum x i) μ := by
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin n)) fun t _ ↦ hx i t).const_mul
    ((Real.sqrt n)⁻¹)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [normPartialSum_apply]

private lemma aemeasurable_normBlockPartialSum_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε : ∀ l, AEMeasurable (ε l) μ) (i : Fin p) :
    AEMeasurable (normBlockPartialSum x ε i) μ := by
  have hblk : ∀ l : Fin N, AEMeasurable (blockSum x l i) μ := fun l ↦
    (Finset.aemeasurable_sum (Finset.univ : Finset (Fin b)) fun k _ ↦
      hx i (blockIndex l k)).congr (Filter.Eventually.of_forall fun ω ↦ by simp [blockSum_apply])
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin N)) fun l _ ↦
    (hε l).mul (hblk l)).const_mul ((Real.sqrt (N * b : ℕ))⁻¹)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [normBlockPartialSum_apply]

private lemma aemeasurable_blockMultiplier_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε : ∀ l, AEMeasurable (ε l) μ) (i : Fin p) (t : Fin (N * b)) :
    AEMeasurable (fun ω ↦ blockMultiplier ε t ω * x i t ω) μ := by
  have hmul : (fun ω ↦ blockMultiplier ε t ω * x i t ω) =
      fun ω ↦ ε ⟨t.1 / b, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, t.2])⟩ ω * x i t ω := by
    ext ω; simp [blockMultiplier_apply]
  rw [hmul]
  exact (hε _).mul (hx i t)

private lemma aemeasurable_convexLoss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z) :
    AEMeasurable (fun ω ↦ ψ (Z ω)) μ := by
  have hmono : Monotone (fun r : ℝ ↦ ψ (max 0 r)) :=
    fun _ _ h ↦ hψ.mono_on (le_max_left 0 _) (le_max_left 0 _) (max_le_max_left 0 h)
  refine (hmono.measurable.comp_aemeasurable hZ_meas).congr ?_
  filter_upwards [hZ_nonneg] with ω hω
  have hω0 : (0 : ℝ) ≤ Z ω := hω
  dsimp only [Function.comp_def]
  rw [max_eq_right hω0]

private lemma integrable_convexLoss_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : ℝ} (hU : 0 ≤ U) {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hZU : ∀ᵐ ω ∂μ, Z ω ≤ U) :
    Integrable (fun ω ↦ ψ (Z ω)) μ := by
  refine Integrable.of_bound
    (aemeasurable_convexLoss hψ hZ_meas hZ_nonneg).aestronglyMeasurable (ψ U) ?_
  filter_upwards [hZ_nonneg, hZU] with ω hω hωU
  have hω0 : (0 : ℝ) ≤ Z ω := hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg hω0)]
  exact hψ.mono_on hω0 hU hωU

private lemma hasLossDeriv_comp_two_mul {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') :
    HasLossDeriv (fun u : ℝ ↦ ψ (2 * u)) (fun u : ℝ ↦ 2 * ψ' (2 * u)) where
  zero_eq := by simp [hψ.zero_eq]
  mono_on _ hx _ hy hxy :=
    hψ.mono_on (mul_nonneg zero_le_two hx) (mul_nonneg zero_le_two hy) (by linarith)
  convex_on := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h2x : 0 ≤ 2 * x := mul_nonneg zero_le_two hx
    have h2y : 0 ≤ 2 * y := mul_nonneg zero_le_two hy
    have hlin : 2 * (a • x + b • y) = a • (2 * x) + b • (2 * y) := by
      simp only [smul_eq_mul]; ring
    dsimp only
    rw [hlin]
    simpa [smul_eq_mul] using hψ.convex_on.2 h2x h2y ha hb hab
  hasDerivAt_nonneg x hx := by
    have h2x : 0 ≤ 2 * x := mul_nonneg zero_le_two hx
    have hinner : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hcomp := (hψ.hasDerivAt_nonneg (2 * x) h2x).comp x hinner
    simpa [Function.comp_def, mul_comm] using hcomp
  continuousOn_deriv :=
    continuousOn_const.mul
      (hψ.continuousOn_deriv.comp (continuous_const.mul continuous_id).continuousOn
        (fun _ hx ↦ mul_nonneg zero_le_two hx))

private lemma sqrt_mul_coordMaxAbs_sampleMean_ub {Ω : Type*} {p n : ℕ} [NeZero p]
    (x : Fin p → Fin n → Ω → ℝ) (ω : Ω) :
    Real.sqrt n * coordMaxAbs (fun i ↦ sampleMean x i ω) =
      coordMaxAbs (fun i ↦ normPartialSum x i ω) := by
  have hfun : (fun i ↦ normPartialSum x i ω) =
      fun i ↦ Real.sqrt n * sampleMean x i ω := by
    ext i; exact normPartialSum_eq_sqrt_mul_sampleMean x i ω
  rw [hfun, coordMaxAbs_const_mul, abs_of_nonneg (Real.sqrt_nonneg n)]

private lemma sqrt_mul_coordMaxAbs_symmSampleMean_ub {Ω : Type*} {p N b : ℕ} [NeZero p]
    (x : Fin p → Fin (N * b) → Ω → ℝ) (ε : Fin N → Ω → ℝ) (ω : Ω) :
    Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) =
      coordMaxAbs (fun i ↦ normBlockPartialSum x ε i ω) := by
  have hfun : (fun i ↦ normBlockPartialSum x ε i ω) =
      fun i ↦ Real.sqrt (N * b : ℕ) * symmSampleMean x ε i ω := by
    ext i; exact normBlockPartialSum_eq_sqrt_mul_symmSampleMean x ε i ω
  rw [hfun, coordMaxAbs_const_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma trunc_min_bound_of_dist_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {Z₁ Z₂ : Ω → ℝ} (hZ₁_meas : AEMeasurable Z₁ μ) (hZ₁_nonneg : 0 ≤ᵐ[μ] Z₁)
    (hZ₂_meas : AEMeasurable Z₂ μ) (hZ₂_nonneg : 0 ≤ᵐ[μ] Z₂)
    (hint_Z₂ : Integrable (fun ω ↦ ψ (2 * Z₂ ω)) μ)
    {D : ℝ} (hD : ∀ v : ℝ, 0 ≤ v →
      μ.real {ω | v < Real.sqrt n * Z₁ ω} - μ.real {ω | v < Real.sqrt n * Z₂ ω} ≤ D) :
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * min (Z₁ ω) U) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * Z₂ ω) ∂μ +
        2 * truncationBlockingRemainder D 0 U n ψ' := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsqU : 0 ≤ Real.sqrt n * U := mul_nonneg hsq_pos.le hU
  have hψ₂ : HasLossDeriv (fun u ↦ ψ (2 * u)) (fun u ↦ 2 * ψ' (2 * u)) :=
    hasLossDeriv_comp_two_mul hψ
  have h_eq₁ := integral_loss_min_eq_integral_deriv hn hU hψ₂ hZ₁_meas hZ₁_nonneg
  have h_le₂ := integral_deriv_le_integral_loss hn hU hψ₂ hZ₂_meas hZ₂_nonneg hint_Z₂
  have hint_deriv :
      IntervalIntegrable (fun v ↦ 2 * ψ' (2 * (v / Real.sqrt n))) volume 0 (Real.sqrt n * U) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsqU]
    exact hψ₂.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
      (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
  have hint_aux : ∀ {W : Ω → ℝ}, AEMeasurable W μ →
      IntervalIntegrable
        (fun v ↦ (2 * ψ' (2 * (v / Real.sqrt n))) * μ.real {ω | v < Real.sqrt n * W ω})
        volume 0 (Real.sqrt n * U) := by
    intro W hW
    have hcont : ContinuousOn (fun v : ℝ ↦ 2 * ψ' (2 * (v / Real.sqrt n)))
        (Set.Icc 0 (Real.sqrt n * U)) :=
      hψ₂.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
        (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsqU]
    have hae_meas : AEStronglyMeasurable
        (fun v ↦ (2 * ψ' (2 * (v / Real.sqrt n))) * μ.real {ω | v < Real.sqrt n * W ω})
        (volume.restrict (Set.Ioc 0 (Real.sqrt n * U))) := by
      have h1 : AEStronglyMeasurable (fun v : ℝ ↦ 2 * ψ' (2 * (v / Real.sqrt n)))
          (volume.restrict (Set.Ioc 0 (Real.sqrt n * U))) :=
        (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      have hmono : Antitone (fun v : ℝ ↦ μ.real {ω | v < Real.sqrt n * W ω}) := by
        intro a b hab
        exact measureReal_mono (fun ω (h : b < Real.sqrt n * W ω) ↦ lt_of_le_of_lt hab h)
          (measure_ne_top μ _)
      exact h1.mul hmono.measurable.aemeasurable.aestronglyMeasurable
    refine Integrable.of_bound hae_meas (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hm_le : μ.real {ω | v < Real.sqrt n * W ω} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
    calc |2 * ψ' (2 * (v / Real.sqrt n))| * μ.real {ω | v < Real.sqrt n * W ω}
        ≤ |2 * ψ' (2 * (v / Real.sqrt n))| * 1 :=
          mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)
      _ = |2 * ψ' (2 * (v / Real.sqrt n))| := mul_one _
      _ ≤ C := hC v (Set.Ioc_subset_Icc_self hv)
      _ ≤ max C 0 := le_max_left C 0
  have hint1 := hint_aux hZ₁_meas
  have hint2 := hint_aux hZ₂_meas
  have hmono_int :
      ∫ v in (0 : ℝ)..(Real.sqrt n * U),
        (2 * ψ' (2 * (v / Real.sqrt n))) * μ.real {ω | v < Real.sqrt n * Z₁ ω} ≤
      ∫ v in (0 : ℝ)..(Real.sqrt n * U),
        ((2 * ψ' (2 * (v / Real.sqrt n))) * μ.real {ω | v < Real.sqrt n * Z₂ ω} +
          D * (2 * ψ' (2 * (v / Real.sqrt n)))) := by
    refine intervalIntegral.integral_mono_on hsqU hint1 (hint2.add (hint_deriv.const_mul D)) ?_
    intro v hv
    have hd_nonneg : 0 ≤ 2 * ψ' (2 * (v / Real.sqrt n)) :=
      hψ₂.deriv_nonneg (div_nonneg hv.1 hsq_pos.le)
    have hcdf : μ.real {ω | v < Real.sqrt n * Z₁ ω} ≤
        μ.real {ω | v < Real.sqrt n * Z₂ ω} + D := by
      linarith [hD v hv.1]
    calc (2 * ψ' (2 * (v / Real.sqrt n))) * μ.real {ω | v < Real.sqrt n * Z₁ ω}
        ≤ (2 * ψ' (2 * (v / Real.sqrt n))) * (μ.real {ω | v < Real.sqrt n * Z₂ ω} + D) :=
          mul_le_mul_of_nonneg_left hcdf hd_nonneg
      _ = (2 * ψ' (2 * (v / Real.sqrt n))) * μ.real {ω | v < Real.sqrt n * Z₂ ω} +
            D * (2 * ψ' (2 * (v / Real.sqrt n))) := by ring
  rw [intervalIntegral.integral_add hint2 (hint_deriv.const_mul D),
    intervalIntegral.integral_const_mul] at hmono_int
  have hstep : ∫ ω, ψ (2 * min (Z₁ ω) U) ∂μ ≤
      ∫ ω, ψ (2 * Z₂ ω) ∂μ +
        (Real.sqrt n)⁻¹ * (D * ∫ v in (0 : ℝ)..(Real.sqrt n * U),
          2 * ψ' (2 * (v / Real.sqrt n))) := by
    rw [h_eq₁]
    have hmul := mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr hsq_pos.le)
    rw [mul_add] at hmul
    exact hmul.trans (add_le_add_left h_le₂ _)
  have hrem_eq :
      (1 / 2 : ℝ) * ((Real.sqrt n)⁻¹ * (D * ∫ v in (0 : ℝ)..(Real.sqrt n * U),
        2 * ψ' (2 * (v / Real.sqrt n)))) =
      2 * truncationBlockingRemainder D 0 U n ψ' := by
    have hfun : (fun v : ℝ ↦ 2 * ψ' (2 * (v / Real.sqrt n))) =
        fun v : ℝ ↦ 2 * ψ' (2 * v / Real.sqrt n) := by
      ext v; rw [mul_div_assoc]
    rw [hfun, intervalIntegral.integral_const_mul, truncationBlockingRemainder_def]
    ring
  calc (1 / 2 : ℝ) * ∫ ω, ψ (2 * min (Z₁ ω) U) ∂μ
      ≤ (1 / 2 : ℝ) * (∫ ω, ψ (2 * Z₂ ω) ∂μ +
          (Real.sqrt n)⁻¹ * (D * ∫ v in (0 : ℝ)..(Real.sqrt n * U),
            2 * ψ' (2 * (v / Real.sqrt n)))) :=
        mul_le_mul_of_nonneg_left hstep (by norm_num)
    _ = (1 / 2 : ℝ) * ∫ ω, ψ (2 * Z₂ ω) ∂μ +
          2 * truncationBlockingRemainder D 0 U n ψ' := by
        rw [mul_add, hrem_eq]

private lemma tail_prob_sub_le_kolmogorovMaxDist_ub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p n : ℕ} [NeZero p]
    {X Y : Fin p → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    {Z_X Z_Y : Ω → ℝ}
    (hZX_eq : ∀ ω, Real.sqrt n * Z_X ω = coordMaxAbs (fun i ↦ X i ω))
    (hZY_eq : ∀ ω, Real.sqrt n * Z_Y ω = coordMaxAbs (fun i ↦ Y i ω))
    {v : ℝ} (hv : 0 ≤ v) :
    μ.real {ω | v < Real.sqrt n * Z_X ω} - μ.real {ω | v < Real.sqrt n * Z_Y ω} ≤
      kolmogorovMaxDist μ X Y := by
  have hsetX : {ω | v < Real.sqrt n * Z_X ω} =
      {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, hZX_eq ω]
  have hsetY : {ω | v < Real.sqrt n * Z_Y ω} =
      {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, hZY_eq ω]
  have hnullX : NullMeasurableSet {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v} μ :=
    nullMeasurableSet_le (aemeasurable_coordMaxAbs_ub hX) aemeasurable_const
  have hnullY : NullMeasurableSet {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v} μ :=
    nullMeasurableSet_le (aemeasurable_coordMaxAbs_ub hY) aemeasurable_const
  rw [hsetX, hsetY, probReal_compl_eq_one_sub₀ hnullX, probReal_compl_eq_one_sub₀ hnullY]
  have hsub :
      (1 - μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v}) -
      (1 - μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v}) =
      μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v} -
      μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v} := by ring
  rw [hsub]
  calc μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v} -
        μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v}
      ≤ |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v} -
          μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v}| := by
        rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ kolmogorovMaxDist μ X Y := abs_probReal_le_sub_le_kolmogorovMaxDist X Y hv

/-- Truncated main term bound via the rescaled loss $\psi_2(u) = \psi(2u)$:
$\frac{1}{2}\mathbb{E}[\psi(2\min(\max_i |\bar{x}_{i,n}|, \mathcal{U}_n))] \le
\frac{1}{2}\mathbb{E}[\psi(2\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l
\mathcal{S}_{n,l}(i)|)] + 2\mathcal{R}_{n,1}'$. -/
theorem trunc_main_term_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_symm : Integrable (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * min (coordMaxAbs (fun i ↦ sampleMean x i ω)) U) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' := by
  intro ρ ρStar
  have hn : 1 ≤ N * b := Nat.mul_pos (NeZero.pos N) (NeZero.pos b)
  have hZX_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas)
  have hZY_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas)
  have hdist : kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε) ≤ ρ + ρStar := by
    calc kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε)
        ≤ kolmogorovMaxDist μ (normPartialSum x) XGauss +
            kolmogorovMaxDist μ XGauss (normBlockPartialSum x ε) :=
          kolmogorovMaxDist_triangle (normPartialSum x) XGauss (normBlockPartialSum x ε)
      _ = ρ + ρStar := by
          rw [kolmogorovMaxDist_symm μ XGauss (normBlockPartialSum x ε)]
  have hD : ∀ v : ℝ, 0 ≤ v →
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ sampleMean x i ω)} -
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)} ≤
        ρ + ρStar := fun _ hv ↦
    (tail_prob_sub_le_kolmogorovMaxDist_ub (aemeasurable_normPartialSum_ub hx_meas)
      (aemeasurable_normBlockPartialSum_ub hx_meas hε_meas)
      (sqrt_mul_coordMaxAbs_sampleMean_ub x)
      (sqrt_mul_coordMaxAbs_symmSampleMean_ub x ε) hv).trans hdist
  have hrem_eq : truncationBlockingRemainder (ρ + ρStar) 0 U (N * b) ψ' =
      truncationBlockingRemainder ρ ρStar U (N * b) ψ' := by
    simp [truncationBlockingRemainder_def]
  rw [← hrem_eq]
  exact trunc_min_bound_of_dist_le hn hU hψ hZX_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _)
    hZY_meas (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_symm hD

private lemma integral_loss_indicator_le_min {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℝ} (hU : 0 ≤ U) {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : ∀ ω, 0 ≤ Z ω) :
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * min (Z ω) U) ∂μ := by
  have hs_null : NullMeasurableSet {ω | Z ω ≤ U} μ :=
    nullMeasurableSet_le hZ_meas aemeasurable_const
  have hind_meas : AEMeasurable (fun ω ↦ 2 * {ω' | Z ω' ≤ U}.indicator Z ω) μ :=
    (hZ_meas.indicator₀ hs_null).const_mul 2
  have hmin_meas : AEMeasurable (fun ω ↦ 2 * min (Z ω) U) μ :=
    (hZ_meas.min aemeasurable_const).const_mul 2
  have hind_le : ∀ ω, 2 * {ω' | Z ω' ≤ U}.indicator Z ω ≤ 2 * U := by
    intro ω
    by_cases hω : Z ω ≤ U
    · simp [hω]
    · simp [hω]; linarith
  have hint_ind : Integrable (fun ω ↦ ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω)) μ :=
    integrable_convexLoss_of_le (mul_nonneg zero_le_two hU) hψ hind_meas
      (Filter.Eventually.of_forall fun ω ↦
        mul_nonneg zero_le_two (indicator_nonneg (fun _ _ ↦ hZ_nonneg ω) ω))
      (Filter.Eventually.of_forall hind_le)
  have hint_min : Integrable (fun ω ↦ ψ (2 * min (Z ω) U)) μ :=
    integrable_convexLoss_of_le (mul_nonneg zero_le_two hU) hψ hmin_meas
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg zero_le_two (le_min (hZ_nonneg ω) hU))
      (Filter.Eventually.of_forall fun ω ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
  refine mul_le_mul_of_nonneg_left (integral_mono hint_ind hint_min fun ω ↦ ?_) (by norm_num)
  have h1 : 0 ≤ 2 * {ω' | Z ω' ≤ U}.indicator Z ω :=
    mul_nonneg zero_le_two (indicator_nonneg (fun _ _ ↦ hZ_nonneg ω) ω)
  have h2 : 0 ≤ 2 * min (Z ω) U := mul_nonneg zero_le_two (le_min (hZ_nonneg ω) hU)
  have hle : {ω' | Z ω' ≤ U}.indicator Z ω ≤ min (Z ω) U := by
    by_cases hω : Z ω ≤ U
    · simp [hω]
    · simp [hω, hU, hZ_nonneg ω]
  exact hψ.mono_on h1 h2 (mul_le_mul_of_nonneg_left hle zero_le_two)

/-- Indicator form of the truncated main-term bound (`\label{EE}`): since
$Z \mathbf{1}_{\{Z \le \mathcal{U}\}} \le \min(Z, \mathcal{U})$,
$\frac{1}{2}\mathbb{E}[\psi(2 Z \mathbf{1}_{\{Z \le \mathcal{U}\}})] \le
\frac{1}{2}\mathbb{E}[\psi(2\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l
\mathcal{S}_{n,l}(i)|)] + 2\mathcal{R}_{n,1}'$. -/
theorem trunc_indicator_main_term_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_symm : Integrable (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | coordMaxAbs (fun i ↦ sampleMean x i ω') ≤ U}.indicator
      (fun ω' ↦ coordMaxAbs (fun i ↦ sampleMean x i ω')) ω) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' := by
  intro ρ ρStar
  have hZX_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas)
  exact (integral_loss_indicator_le_min hU hψ.toIsConvexLoss hZX_meas
    (fun _ ↦ coordMaxAbs_nonneg _)).trans
    (trunc_main_term_le hU hψ hx_meas hε_meas hint_symm XGauss)

end TruncatedMainTerm

/-! ### 3. Truncation Tail Bound via Hölder and Minkowski -/

section TruncationTail

private lemma lpNormReal_eq_lpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 1 ≤ r) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    lpNormReal μ r f = lpNorm f (ENNReal.ofReal r) μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hp0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hptop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  rw [lpNormReal_def, lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hf,
    ENNReal.toReal_ofReal hr_pos.le, one_div]
  simp [Real.norm_eq_abs]

private lemma memLp_ofReal_iff_integrable_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : ℝ} (hr : 0 < r) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f (ENNReal.ofReal r) μ ↔ Integrable (fun ω ↦ |f ω| ^ r) μ := by
  have hq0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hqtop : ENNReal.ofReal r ≠ ∞ := ENNReal.ofReal_ne_top
  have hdiv : ENNReal.ofReal r / ENNReal.ofReal r = 1 := ENNReal.div_self hq0 hqtop
  have hiff := memLp_norm_rpow_iff (p := ENNReal.ofReal r) (q := ENNReal.ofReal r) hf hq0 hqtop
  rw [hdiv, ENNReal.toReal_ofReal hr.le, memLp_one_iff_integrable] at hiff
  simpa [Real.norm_eq_abs] using hiff.symm

/-- Hölder bound on the truncation tail expectation (`\label{En2}`): for $r > 1$,
$\frac{1}{2}\mathbb{E}[\psi(2 Z \mathbf{1}_{\{Z > \mathcal{U}\}})] \le
\frac{1}{2}\mathbb{P}(Z \ge \mathcal{U})^{(r-1)/r} \|\psi(2Z)\|_r$. -/
theorem trunc_tail_le_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (U : ℝ) {r : ℝ} (hr : 1 < r)
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hint_r : Integrable (fun ω ↦ (ψ (2 * Z ω)) ^ r) μ) :
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | U < Z ω'}.indicator Z ω) ∂μ ≤
      (1 / 2 : ℝ) * (μ.real {ω | U ≤ Z ω}) ^ ((r - 1) / r) *
        lpNormReal μ r (fun ω ↦ ψ (2 * Z ω)) := by
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1_pos : 0 < r - 1 := sub_pos.mpr hr
  let s : ℝ := r / (r - 1)
  have hs_pos : 0 < s := div_pos hr_pos hr1_pos
  have hs_conj : s.HolderConjugate r := by
    refine ⟨?_, hs_pos, hr_pos⟩
    dsimp [s]
    rw [inv_div, inv_one]
    field_simp [hr_pos.ne']
    ring
  let g : Ω → ℝ := fun ω ↦ ψ (2 * Z ω)
  have hg_nonneg : 0 ≤ᵐ[μ] g := by
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    exact hψ.nonneg (mul_nonneg zero_le_two hω0)
  have hg_meas : AEMeasurable g μ :=
    aemeasurable_convexLoss hψ (hZ_meas.const_mul 2)
      (by filter_upwards [hZ_nonneg] with ω hω; exact mul_nonneg zero_le_two hω)
  have hint_abs_r : Integrable (fun ω ↦ |g ω| ^ r) μ := by
    refine hint_r.congr ?_
    filter_upwards [hg_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ g ω := hω
    rw [abs_of_nonneg hω0]
  have hg_memLp : MemLp g (ENNReal.ofReal r) μ :=
    (memLp_ofReal_iff_integrable_rpow hr_pos hg_meas.aestronglyMeasurable).mpr hint_abs_r
  have hg_int : Integrable g μ :=
    memLp_one_iff_integrable.mp
      (hg_memLp.mono_exponent (ENNReal.one_le_ofReal.mpr hr.le))
  let S_ge : Set Ω := {ω | U ≤ Z ω}
  let S_gt : Set Ω := {ω | U < Z ω}
  have hS_ge_null : NullMeasurableSet S_ge μ :=
    nullMeasurableSet_le aemeasurable_const hZ_meas
  have hS_gt_null : NullMeasurableSet S_gt μ :=
    nullMeasurableSet_lt aemeasurable_const hZ_meas
  let f : Ω → ℝ := S_ge.indicator (fun _ : Ω ↦ (1 : ℝ))
  have hf_nonneg : 0 ≤ᵐ[μ] f :=
    Filter.Eventually.of_forall fun ω ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hf_meas : AEStronglyMeasurable f μ :=
    (aestronglyMeasurable_const.indicator₀ hS_ge_null)
  have hf_memLp : MemLp f (ENNReal.ofReal s) μ := by
    refine MemLp.of_bound hf_meas 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp [f]
    by_cases hω : ω ∈ S_ge <;> simp [hω]
  have hint_gt : Integrable (S_gt.indicator g) μ := hg_int.indicator₀ hS_gt_null
  have hint_ge : Integrable (S_ge.indicator g) μ := hg_int.indicator₀ hS_ge_null
  have h_eq_ind : (fun ω ↦ ψ (2 * {ω' | U < Z ω'}.indicator Z ω)) = S_gt.indicator g := by
    ext ω; exact trunc_loss_indicator_eq hψ Z U ω
  have h_le_ge : ∫ ω, S_gt.indicator g ω ∂μ ≤ ∫ ω, S_ge.indicator g ω ∂μ := by
    refine integral_mono_ae hint_gt hint_ge ?_
    filter_upwards [hg_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ g ω := hω
    by_cases hgt : ω ∈ S_gt
    · have hge : ω ∈ S_ge := le_of_lt (show U < Z ω from hgt)
      simp [hgt, hge]
    · by_cases hge : ω ∈ S_ge
      · simp [hgt, hge, hω0]
      · simp [hgt, hge]
  have h_prod : (fun ω ↦ f ω * g ω) = S_ge.indicator g := by
    ext ω
    dsimp [f]
    by_cases hω : ω ∈ S_ge <;> simp [hω]
  have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    hs_conj hf_nonneg hg_nonneg hf_memLp hg_memLp
  rw [h_prod] at h_holder
  have hf_rpow : (fun ω ↦ f ω ^ s) = f := by
    ext ω
    dsimp [f]
    by_cases hω : ω ∈ S_ge
    · simp [hω]
    · simp [hω, Real.zero_rpow hs_pos.ne']
  have hf_int : ∫ ω, f ω ^ s ∂μ = μ.real S_ge := by
    rw [hf_rpow]
    let t : Set Ω := toMeasurable μ S_ge
    have ht : MeasurableSet t := measurableSet_toMeasurable μ S_ge
    have hst : t =ᵐ[μ] S_ge := hS_ge_null.toMeasurable_ae_eq
    have hae : f =ᵐ[μ] t.indicator (fun _ : Ω ↦ (1 : ℝ)) := by
      filter_upwards [hst] with ω hω
      by_cases hmem : ω ∈ t
      · have hmem' : ω ∈ S_ge := hω.mp hmem
        simp [f, hmem, hmem']
      · have hmem' : ω ∉ S_ge := fun h ↦ hmem (hω.mpr h)
        simp [f, hmem, hmem']
    rw [integral_congr_ae hae, integral_indicator_const (1 : ℝ) ht, smul_eq_mul, mul_one,
      measureReal_def, measure_toMeasurable]
    rfl
  have h_one_div_s : 1 / s = (r - 1) / r := by
    dsimp [s]; exact one_div_div r (r - 1)
  have hg_norm : (∫ ω, g ω ^ r ∂μ) ^ (1 / r) = lpNormReal μ r g := by
    rw [lpNormReal_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hg_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ g ω := hω
    rw [abs_of_nonneg hω0]
  rw [hf_int, h_one_div_s, hg_norm] at h_holder
  calc (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | U < Z ω'}.indicator Z ω) ∂μ
      = (1 / 2 : ℝ) * ∫ ω, S_gt.indicator g ω ∂μ := by rw [h_eq_ind]
    _ ≤ (1 / 2 : ℝ) * ∫ ω, S_ge.indicator g ω ∂μ :=
        mul_le_mul_of_nonneg_left h_le_ge (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((μ.real S_ge) ^ ((r - 1) / r) * lpNormReal μ r g) :=
        mul_le_mul_of_nonneg_left h_holder (by norm_num)
    _ = (1 / 2 : ℝ) * (μ.real {ω | U ≤ Z ω}) ^ ((r - 1) / r) *
          lpNormReal μ r (fun ω ↦ ψ (2 * Z ω)) := by
        ring

private lemma lpNormReal_convex_avg_le_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} [NeZero m] {r : ℝ} (hr : 1 ≤ r) {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : ∀ ω, 0 ≤ Z ω)
    {Y : Fin m → Ω → ℝ} (hY_meas : ∀ t, AEMeasurable (Y t) μ) (hY_nonneg : ∀ t ω, 0 ≤ Y t ω)
    (hZY : ∀ ω, Z ω ≤ ((m : ℝ)⁻¹) * ∑ t : Fin m, Y t ω)
    (hint_Y : ∀ t : Fin m, Integrable (fun ω ↦ (ψ (2 * Y t ω)) ^ r) μ) :
    MemLp (fun ω ↦ ψ (2 * Z ω)) (ENNReal.ofReal r) μ ∧
      lpNormReal μ r (fun ω ↦ ψ (2 * Z ω)) ≤
        Finset.sup' Finset.univ Finset.univ_nonempty
          (fun t : Fin m ↦ lpNormReal μ r (fun ω ↦ ψ (2 * Y t ω))) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let gZ : Ω → ℝ := fun ω ↦ ψ (2 * Z ω)
  let gY : Fin m → Ω → ℝ := fun t ω ↦ ψ (2 * Y t ω)
  have hgZ_meas : AEMeasurable gZ μ :=
    aemeasurable_convexLoss hψ (hZ_meas.const_mul 2)
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg zero_le_two (hZ_nonneg ω))
  have hgY_meas : ∀ t, AEMeasurable (gY t) μ := fun t ↦
    aemeasurable_convexLoss hψ ((hY_meas t).const_mul 2)
      (Filter.Eventually.of_forall fun ω ↦ mul_nonneg zero_le_two (hY_nonneg t ω))
  have hgY_memLp : ∀ t, MemLp (gY t) (ENNReal.ofReal r) μ := by
    intro t
    refine (memLp_ofReal_iff_integrable_rpow hr_pos (hgY_meas t).aestronglyMeasurable).mpr ?_
    refine (hint_Y t).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [gY]
    rw [abs_of_nonneg (hψ.nonneg (mul_nonneg zero_le_two (hY_nonneg t ω)))]
  have hpoint : ∀ ω, ‖gZ ω‖ ≤ ∑ t : Fin m, ((m : ℝ)⁻¹) * gY t ω := by
    intro ω
    have h0 : 0 ≤ gZ ω := hψ.nonneg (mul_nonneg zero_le_two (hZ_nonneg ω))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have h2Z : 2 * Z ω ≤ ∑ t : Fin m, ((m : ℝ)⁻¹) * (2 * Y t ω) := by
      calc 2 * Z ω ≤ 2 * (((m : ℝ)⁻¹) * ∑ t : Fin m, Y t ω) :=
            mul_le_mul_of_nonneg_left (hZY ω) zero_le_two
        _ = ∑ t : Fin m, ((m : ℝ)⁻¹) * (2 * Y t ω) := by
            rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
    have hsum_nonneg : 0 ≤ ∑ t : Fin m, ((m : ℝ)⁻¹) * (2 * Y t ω) :=
      Finset.sum_nonneg fun t _ ↦
        mul_nonneg (inv_nonneg.mpr hm_pos.le) (mul_nonneg zero_le_two (hY_nonneg t ω))
    have hconv := hψ.convex_on.map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m ↦ (m : ℝ)⁻¹)
      (p := fun t : Fin m ↦ 2 * Y t ω)
      (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      (by simp [hm_pos.ne'])
      (fun t _ ↦ mul_nonneg zero_le_two (hY_nonneg t ω))
    simp only [smul_eq_mul] at hconv
    exact (hψ.mono_on (mul_nonneg zero_le_two (hZ_nonneg ω)) hsum_nonneg h2Z).trans hconv
  let S : Ω → ℝ := fun ω ↦ ∑ t : Fin m, ((m : ℝ)⁻¹) * gY t ω
  have hS_memLp : MemLp S (ENNReal.ofReal r) μ :=
    memLp_finsetSum Finset.univ fun t _ ↦ (hgY_memLp t).const_mul ((m : ℝ)⁻¹)
  have hpoint_norm : ∀ ω, ‖gZ ω‖ ≤ ‖S ω‖ :=
    fun ω ↦ (hpoint ω).trans (Real.le_norm_self _)
  have hgZ_memLp : MemLp gZ (ENNReal.ofReal r) μ :=
    hS_memLp.of_le hgZ_meas.aestronglyMeasurable (Filter.Eventually.of_forall hpoint_norm)
  refine ⟨hgZ_memLp, ?_⟩
  have hp_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.mpr hr
  let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun t : Fin m ↦ lpNormReal μ r (gY t))
  have hS_eq : S = ∑ t : Fin m, fun ω ↦ ((m : ℝ)⁻¹) * gY t ω := by
    ext ω; simp [S]
  calc lpNormReal μ r gZ
      = lpNorm gZ (ENNReal.ofReal r) μ :=
        lpNormReal_eq_lpNorm hr hgZ_meas.aestronglyMeasurable
    _ ≤ lpNorm S (ENNReal.ofReal r) μ :=
        lpNorm_mono_real hS_memLp hpoint
    _ ≤ ∑ t : Fin m, lpNorm (fun ω ↦ ((m : ℝ)⁻¹) * gY t ω) (ENNReal.ofReal r) μ := by
        rw [hS_eq]
        exact lpNorm_sum_le (fun t _ ↦ (hgY_memLp t).const_mul ((m : ℝ)⁻¹)) hp_one
    _ = ∑ t : Fin m, ((m : ℝ)⁻¹) * lpNormReal μ r (gY t) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hsmul : (fun ω ↦ ((m : ℝ)⁻¹) * gY t ω) = ((m : ℝ)⁻¹) • gY t := rfl
        rw [hsmul, lpNorm_const_smul, Real.nnNorm_of_nonneg (inv_nonneg.mpr hm_pos.le),
          NNReal.coe_mk, lpNormReal_eq_lpNorm hr (hgY_meas t).aestronglyMeasurable]
    _ ≤ ∑ _t : Fin m, ((m : ℝ)⁻¹) * M := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun s : Fin m ↦ lpNormReal μ r (gY s)) (Finset.mem_univ t))
          (inv_nonneg.mpr hm_pos.le)
    _ = M := by
        simp [hm_pos.ne']

/-- Minkowski and convexity bound on the $\mathcal{L}_r$-norm of the sample-mean loss
(`\label{Rn2}`):
$\|\psi(2\max_i |\bar{x}_{i,n}|)\|_r \le \max_{1 \le t \le n} \|\psi(2\max_i |x_{i,t}|)\|_r$. -/
theorem lpNormReal_loss_sampleMean_le_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} [NeZero p] [NeZero n] {r : ℝ} (hr : 1 ≤ r)
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {x : Fin p → Fin n → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hint_x : ∀ t : Fin n, Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω))) ^ r) μ) :
    lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω))) ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun t : Fin n ↦ lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ x i t ω)))) :=
  (lpNormReal_convex_avg_le_sup hr hψ
    (aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas))
    (fun _ ↦ coordMaxAbs_nonneg _)
    (fun t ↦ aemeasurable_coordMaxAbs_ub fun i ↦ hx_meas i t)
    (fun _ _ ↦ coordMaxAbs_nonneg _)
    (fun ω ↦ coordMaxAbs_sampleMean_le x ω)
    hint_x).2

private lemma integrable_loss_sampleMean_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} [NeZero p] [NeZero n] {r : ℝ} (hr : 1 ≤ r)
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {x : Fin p → Fin n → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hint_x : ∀ t : Fin n, Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω))) ^ r) μ) :
    Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω))) ^ r) μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hmemLp := (lpNormReal_convex_avg_le_sup hr hψ
    (aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas))
    (fun _ ↦ coordMaxAbs_nonneg _)
    (fun t ↦ aemeasurable_coordMaxAbs_ub fun i ↦ hx_meas i t)
    (fun _ _ ↦ coordMaxAbs_nonneg _)
    (fun ω ↦ coordMaxAbs_sampleMean_le x ω)
    hint_x).1
  have hg_meas : AEMeasurable (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω))) μ :=
    aemeasurable_convexLoss hψ
      ((aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas)).const_mul 2)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (coordMaxAbs_nonneg _))
  have hint_abs :=
    (memLp_ofReal_iff_integrable_rpow hr_pos hg_meas.aestronglyMeasurable).mp hmemLp
  refine hint_abs.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (hψ.nonneg (mul_nonneg zero_le_two (coordMaxAbs_nonneg _)))]

/-- Truncation tail remainder bound (`\label{Rn2}`):
$\frac{1}{2}\mathbb{E}[\psi(2\max_i |\bar{x}_{i,n}|
\mathbf{1}_{\{\max_i |\bar{x}_{i,n}| > \mathcal{U}_n\}})] \le \mathcal{R}_{n,2}'$. -/
theorem trunc_tail_term_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p n : ℕ} [NeZero p] [NeZero n] (U : ℝ) {r : ℝ} (hr : 1 < r)
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {x : Fin p → Fin n → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hint_x : ∀ t : Fin n, Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω))) ^ r) μ) :
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | U < coordMaxAbs (fun i ↦ sampleMean x i ω')}.indicator
      (fun ω' ↦ coordMaxAbs (fun i ↦ sampleMean x i ω')) ω) ∂μ ≤
      truncationTailRemainder μ x ψ U r := by
  have hZX_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas)
  have hint_Z := integrable_loss_sampleMean_rpow hr.le hψ hx_meas hint_x
  have hholder := trunc_tail_le_holder U hr hψ hZX_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Z
  have hmink := lpNormReal_loss_sampleMean_le_sup hr.le hψ hx_meas hint_x
  have hprob_nonneg :
      0 ≤ (1 / 2 : ℝ) * (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}) ^ ((r - 1) / r) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg measureReal_nonneg _)
  rw [truncationTailRemainder_def]
  exact hholder.trans (mul_le_mul_of_nonneg_left hmink hprob_nonneg)

private lemma coordMaxAbs_symmSampleMean_le {Ω : Type*} {p N b : ℕ} [NeZero p] [NeZero b]
    (x : Fin p → Fin (N * b) → Ω → ℝ) (ε : Fin N → Ω → ℝ) (ω : Ω) :
    coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) ≤
      (((N * b : ℕ) : ℝ)⁻¹) * ∑ t : Fin (N * b),
        coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω) := by
  have hb : 0 < b := NeZero.pos b
  have hfun : (fun i ↦ symmSampleMean x ε i ω) =
      fun i ↦ (((N * b : ℕ) : ℝ)⁻¹) * ∑ t : Fin (N * b), blockMultiplier ε t ω * x i t ω := by
    ext i
    rw [symmSampleMean_apply, sum_blockMultiplier_mul_eq_sum_blockSum hb]
  rw [hfun, coordMaxAbs_const_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left
    (coordMaxAbs_sum_le Finset.univ (fun t i ↦ blockMultiplier ε t ω * x i t ω))
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Symmetrized Minkowski and convexity bound on the block-symmetrized sample-mean loss. -/
theorem lpNormReal_loss_symmSampleMean_le_sup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} [NeZero p] [NeZero N] [NeZero b] {r : ℝ} (hr : 1 ≤ r)
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_εx : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω))) ^ r) μ) :
    lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) ≤
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun t : Fin (N * b) ↦
          lpNormReal μ r (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω)))) :=
  (lpNormReal_convex_avg_le_sup hr hψ
    (aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas))
    (fun _ ↦ coordMaxAbs_nonneg _)
    (fun t ↦
      aemeasurable_coordMaxAbs_ub fun i ↦ aemeasurable_blockMultiplier_mul hx_meas hε_meas i t)
    (fun _ _ ↦ coordMaxAbs_nonneg _)
    (fun ω ↦ coordMaxAbs_symmSampleMean_le x ε ω)
    hint_εx).2

private lemma integrable_loss_symmSampleMean_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} [NeZero p] [NeZero N] [NeZero b] {r : ℝ} (hr : 1 ≤ r)
    {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ) {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_εx : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω))) ^ r) μ) :
    Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) ^ r) μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hmemLp := (lpNormReal_convex_avg_le_sup hr hψ
    (aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas))
    (fun _ ↦ coordMaxAbs_nonneg _)
    (fun t ↦
      aemeasurable_coordMaxAbs_ub fun i ↦ aemeasurable_blockMultiplier_mul hx_meas hε_meas i t)
    (fun _ _ ↦ coordMaxAbs_nonneg _)
    (fun ω ↦ coordMaxAbs_symmSampleMean_le x ε ω)
    hint_εx).1
  have hg_meas : AEMeasurable (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ :=
    aemeasurable_convexLoss hψ
      ((aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas)).const_mul 2)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (coordMaxAbs_nonneg _))
  have hint_abs :=
    (memLp_ofReal_iff_integrable_rpow hr_pos hg_meas.aestronglyMeasurable).mp hmemLp
  refine hint_abs.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [abs_of_nonneg (hψ.nonneg (mul_nonneg zero_le_two (coordMaxAbs_nonneg _)))]

/-- Symmetrized truncation tail remainder bound with $\tilde{\mathcal{R}}_{n,2}'$. -/
theorem symm_trunc_tail_term_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p N b : ℕ} [NeZero p] [NeZero N] [NeZero b]
    (U : ℝ) {r : ℝ} (hr : 1 < r) {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_εx : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω))) ^ r) μ) :
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * {ω' | U < coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')}.indicator
      (fun ω' ↦ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')) ω) ∂μ ≤
      symmTruncationTailRemainder μ x ε ψ U r := by
  have hZY_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas)
  have hint_Z := integrable_loss_symmSampleMean_rpow hr.le hψ hx_meas hε_meas hint_εx
  have hholder := trunc_tail_le_holder U hr hψ hZY_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Z
  have hmink := lpNormReal_loss_symmSampleMean_le_sup hr.le hψ hx_meas hε_meas hint_εx
  have hprob_nonneg : 0 ≤ (1 / 2 : ℝ) *
      (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)}) ^ ((r - 1) / r) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg measureReal_nonneg _)
  rw [symmTruncationTailRemainder_def]
  exact hholder.trans (mul_le_mul_of_nonneg_left hmink hprob_nonneg)

end TruncationTail

/-! ### 4. Unbounded Dependent Symmetrization (`\label{prop:symm_dep_convex_unbound}`) -/

section UnboundedSymmetrization

private lemma integrable_loss_of_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 1 ≤ r) {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hint_r : Integrable (fun ω ↦ (ψ (2 * Z ω)) ^ r) μ) :
    Integrable (fun ω ↦ ψ (2 * Z ω)) μ ∧ Integrable (fun ω ↦ ψ (Z ω)) μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hg2_meas : AEMeasurable (fun ω ↦ ψ (2 * Z ω)) μ :=
    aemeasurable_convexLoss hψ (hZ_meas.const_mul 2)
      (by filter_upwards [hZ_nonneg] with ω hω; exact mul_nonneg zero_le_two hω)
  have hint_abs : Integrable (fun ω ↦ |ψ (2 * Z ω)| ^ r) μ := by
    refine hint_r.congr ?_
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    rw [abs_of_nonneg (hψ.nonneg (mul_nonneg zero_le_two hω0))]
  have hmemLp : MemLp (fun ω ↦ ψ (2 * Z ω)) (ENNReal.ofReal r) μ :=
    (memLp_ofReal_iff_integrable_rpow hr_pos hg2_meas.aestronglyMeasurable).mpr hint_abs
  have hint2 : Integrable (fun ω ↦ ψ (2 * Z ω)) μ :=
    memLp_one_iff_integrable.mp (hmemLp.mono_exponent (ENNReal.one_le_ofReal.mpr hr))
  have hg1_meas : AEMeasurable (fun ω ↦ ψ (Z ω)) μ :=
    aemeasurable_convexLoss hψ hZ_meas hZ_nonneg
  have hint1 : Integrable (fun ω ↦ ψ (Z ω)) μ := by
    refine hint2.mono' hg1_meas.aestronglyMeasurable ?_
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    rw [Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg hω0)]
    exact hψ.mono_on hω0 (mul_nonneg zero_le_two hω0) (by linarith)
  exact ⟨hint2, hint1⟩

private lemma integrable_trunc_and_tail_indicators {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {U : ℝ} (hU : 0 ≤ U) {ψ : ℝ → ℝ} (hψ : IsConvexLoss ψ)
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hint2 : Integrable (fun ω ↦ ψ (2 * Z ω)) μ) :
    Integrable (fun ω ↦ ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω)) μ ∧
      Integrable (fun ω ↦ ψ (2 * {ω' | U < Z ω'}.indicator Z ω)) μ := by
  have hs_le : NullMeasurableSet {ω | Z ω ≤ U} μ :=
    nullMeasurableSet_le hZ_meas aemeasurable_const
  have hs_gt : NullMeasurableSet {ω | U < Z ω} μ :=
    nullMeasurableSet_lt aemeasurable_const hZ_meas
  have hind_le_meas : AEMeasurable (fun ω ↦ 2 * {ω' | Z ω' ≤ U}.indicator Z ω) μ :=
    (hZ_meas.indicator₀ hs_le).const_mul 2
  have hind_le_nonneg : 0 ≤ᵐ[μ] fun ω ↦ 2 * {ω' | Z ω' ≤ U}.indicator Z ω := by
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    exact mul_nonneg zero_le_two (indicator_nonneg (fun _ _ ↦ hω0) ω)
  have hind_le_bound : ∀ ω, 2 * {ω' | Z ω' ≤ U}.indicator Z ω ≤ 2 * U := by
    intro ω
    by_cases hω : Z ω ≤ U
    · simp [hω]
    · simp [hω]; linarith
  have hint_trunc : Integrable (fun ω ↦ ψ (2 * {ω' | Z ω' ≤ U}.indicator Z ω)) μ :=
    integrable_convexLoss_of_le (mul_nonneg zero_le_two hU) hψ hind_le_meas
      hind_le_nonneg (Filter.Eventually.of_forall hind_le_bound)
  have h_eq_tail : (fun ω ↦ ψ (2 * {ω' | U < Z ω'}.indicator Z ω)) =
      {ω' | U < Z ω'}.indicator (fun ω' ↦ ψ (2 * Z ω')) := by
    ext ω; exact trunc_loss_indicator_eq hψ Z U ω
  have hint_tail : Integrable (fun ω ↦ ψ (2 * {ω' | U < Z ω'}.indicator Z ω)) μ := by
    rw [h_eq_tail]
    exact hint2.indicator₀ hs_gt
  exact ⟨hint_trunc, hint_tail⟩

/-- Upper bound for unbounded dependent symmetrization (`\label{prop:symm_dep_convex_unbound}`):
for $r > 1$, $\mathcal{U}_n \ge 0$, and $\|\psi(2\max_i |x_{i,t}|)\|_r < \infty$,
$\mathbb{E}\psi(\max_i |\bar{x}_{i,n}|) \le
\frac{1}{2}\mathbb{E}\psi(2\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l
\mathcal{S}_{n,l}(i)|) + 2\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}'$. -/
theorem symmetrization_unbounded_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {U r : ℝ} (hU : 0 ≤ U) (hr : 1 < r) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_x : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω))) ^ r) μ)
    (hint_symm : Integrable (fun ω ↦ ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ x ψ U r := by
  intro ρ ρStar
  have hZX_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas)
  have hint_Zr := integrable_loss_sampleMean_rpow hr.le hψ.toIsConvexLoss hx_meas hint_x
  obtain ⟨hint_Z2, hint_Z1⟩ := integrable_loss_of_rpow hr.le hψ.toIsConvexLoss hZX_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Zr
  obtain ⟨hint_trunc, hint_tail⟩ := integrable_trunc_and_tail_indicators hU hψ.toIsConvexLoss
    hZX_meas (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Z2
  have hsplit :=
    integral_loss_max_le_trunc_add_tail hψ.toIsConvexLoss x hint_Z1 hint_trunc hint_tail
  have hmain := trunc_indicator_main_term_le hU hψ hx_meas hε_meas hint_symm XGauss
  have htail := trunc_tail_term_le U hr hψ.toIsConvexLoss hx_meas hint_x
  linarith

/-- Lower (desymmetrization) bound for unbounded dependent symmetrization
(`\label{prop:symm_dep_convex_unbound}`):
$\frac{1}{2}\mathbb{E}\psi(2\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n}\varepsilon_l
\mathcal{S}_{n,l}(i)|) + 2\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}' \le
\frac{1}{2}\mathbb{E}\psi(2\max_i |\bar{x}_{i,n}|) + 4\mathcal{R}_{n,1}' +
\mathcal{R}_{n,2}' + \tilde{\mathcal{R}}_{n,2}'$. -/
theorem symmetrization_unbounded_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {U r : ℝ} (hU : 0 ≤ U) (hr : 1 < r) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_x : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω))) ^ r) μ)
    (hint_εx : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω))) ^ r) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ x ψ U r ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        4 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ x ψ U r +
        symmTruncationTailRemainder μ x ε ψ U r := by
  intro ρ ρStar
  have hn : 1 ≤ N * b := Nat.mul_pos (NeZero.pos N) (NeZero.pos b)
  have hZX_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_sampleMean_ub hx_meas)
  have hZY_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas)
  have hint_Zr := integrable_loss_sampleMean_rpow hr.le hψ.toIsConvexLoss hx_meas hint_x
  have hint_Wr :=
    integrable_loss_symmSampleMean_rpow hr.le hψ.toIsConvexLoss hx_meas hε_meas hint_εx
  obtain ⟨hint_Z2, _⟩ := integrable_loss_of_rpow hr.le hψ.toIsConvexLoss hZX_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Zr
  obtain ⟨hint_W2, _⟩ := integrable_loss_of_rpow hr.le hψ.toIsConvexLoss hZY_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Wr
  obtain ⟨hint_W_trunc, hint_W_tail⟩ := integrable_trunc_and_tail_indicators hU hψ.toIsConvexLoss
    hZY_meas (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_W2
  have h_disjoint :
      ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ =
      ∫ ω, ψ (2 * {ω' | coordMaxAbs (fun i ↦ symmSampleMean x ε i ω') ≤ U}.indicator
        (fun ω' ↦ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')) ω) ∂μ +
      ∫ ω, ψ (2 * {ω' | U < coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')}.indicator
        (fun ω' ↦ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')) ω) ∂μ := by
    rw [← integral_add hint_W_trunc hint_W_tail]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    by_cases hω : coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) ≤ U
    · have hmem : ω ∈ {ω' | coordMaxAbs (fun i ↦ symmSampleMean x ε i ω') ≤ U} := hω
      have hnmem : ω ∉ {ω' | U < coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')} := not_lt.mpr hω
      rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnmem, mul_zero,
        hψ.zero_eq, add_zero]
    · have hgt : U < coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) := lt_of_not_ge hω
      have hnmem : ω ∉ {ω' | coordMaxAbs (fun i ↦ symmSampleMean x ε i ω') ≤ U} := hω
      have hmem : ω ∈ {ω' | U < coordMaxAbs (fun i ↦ symmSampleMean x ε i ω')} := hgt
      rw [Set.indicator_of_notMem hnmem, Set.indicator_of_mem hmem, mul_zero,
        hψ.zero_eq, zero_add]
  have h_trunc_le_min :=
    integral_loss_indicator_le_min hU hψ.toIsConvexLoss hZY_meas (fun _ ↦ coordMaxAbs_nonneg _)
  have hdist_swap :
      kolmogorovMaxDist μ (normBlockPartialSum x ε) (normPartialSum x) ≤ ρ + ρStar := by
    calc kolmogorovMaxDist μ (normBlockPartialSum x ε) (normPartialSum x)
        ≤ kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss +
            kolmogorovMaxDist μ XGauss (normPartialSum x) :=
          kolmogorovMaxDist_triangle (normBlockPartialSum x ε) XGauss (normPartialSum x)
      _ = ρ + ρStar := by
          rw [kolmogorovMaxDist_symm μ XGauss (normPartialSum x), add_comm]
  have hD_swap : ∀ v : ℝ, 0 ≤ v →
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)} -
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
        ρ + ρStar := fun _ hv ↦
    (tail_prob_sub_le_kolmogorovMaxDist_ub (aemeasurable_normBlockPartialSum_ub hx_meas hε_meas)
      (aemeasurable_normPartialSum_ub hx_meas)
      (sqrt_mul_coordMaxAbs_symmSampleMean_ub x ε)
      (sqrt_mul_coordMaxAbs_sampleMean_ub x) hv).trans hdist_swap
  have hrem_eq : truncationBlockingRemainder (ρ + ρStar) 0 U (N * b) ψ' =
      truncationBlockingRemainder ρ ρStar U (N * b) ψ' := by
    simp [truncationBlockingRemainder_def]
  have h_min_swap :
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * min (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) U) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' := by
    rw [← hrem_eq]
    exact trunc_min_bound_of_dist_le hn hU hψ hZY_meas
      (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _)
      hZX_meas (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Z2 hD_swap
  have h_tail_swap := symm_trunc_tail_term_le U hr hψ.toIsConvexLoss hx_meas hε_meas hint_εx
  have h_half_W :
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        symmTruncationTailRemainder μ x ε ψ U r := by
    rw [h_disjoint, mul_add]
    linarith [h_trunc_le_min, h_min_swap, h_tail_swap]
  linarith

/-- Two-sided symmetrization inequality for unbounded dependent random vectors
(`\label{prop:symm_dep_convex_unbound}`). -/
theorem symmetrization_unbounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {U r : ℝ} (hU : 0 ≤ U) (hr : 1 < r) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_x : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω))) ^ r) μ)
    (hint_εx : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ blockMultiplier ε t ω * x i t ω))) ^ r) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ x ψ U r ∧
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ x ψ U r ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        4 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ x ψ U r +
        symmTruncationTailRemainder μ x ε ψ U r := by
  have hint_Wr :=
    integrable_loss_symmSampleMean_rpow hr.le hψ.toIsConvexLoss hx_meas hε_meas hint_εx
  have hZY_meas := aemeasurable_coordMaxAbs_ub (aemeasurable_symmSampleMean_ub hx_meas hε_meas)
  obtain ⟨hint_symm, _⟩ := integrable_loss_of_rpow hr.le hψ.toIsConvexLoss hZY_meas
    (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _) hint_Wr
  exact ⟨symmetrization_unbounded_upper hU hr hψ hx_meas hε_meas hint_x hint_symm XGauss,
    symmetrization_unbounded_lower hU hr hψ hx_meas hε_meas hint_x hint_εx XGauss⟩

end UnboundedSymmetrization

/-! ### 5. Power and Exponential Moment Equivalences (`\label{rm:exp_xbar}`) -/

section MomentEquivalences

/-- For power loss $\psi(x) = x^q$ ($q > 0$) and $r > 0$,
$\|(2Z)^q\|_r = 2^q \|Z\|_{qr}^q$ (`\label{rm:exp_xbar}`). -/
theorem lpNormReal_rpow_loss_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {q r : ℝ} (hq : 0 < q) (hr : 0 < r) {Z : Ω → ℝ} (hZ : 0 ≤ᵐ[μ] Z) :
    lpNormReal μ r (fun ω ↦ (2 * Z ω) ^ q) = 2 ^ q * (lpNormReal μ (q * r) Z) ^ q := by
  have hqr : 0 < q * r := mul_pos hq hr
  have hint_eq : ∫ ω, |(2 * Z ω) ^ q| ^ r ∂μ = 2 ^ (q * r) * ∫ ω, |Z ω| ^ (q * r) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hZ] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hω0) q),
      abs_of_nonneg hω0, Real.mul_rpow zero_le_two hω0,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two q) (Real.rpow_nonneg hω0 q),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hω0]
  rw [lpNormReal_def, lpNormReal_def, hint_eq,
    Real.mul_rpow (Real.rpow_nonneg zero_le_two (q * r))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) (q * r)),
    ← Real.rpow_mul zero_le_two,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) (q * r))]
  have hexp1 : (q * r) * (1 / r) = q := by field_simp [hr.ne']
  have hexp2 : (1 / (q * r)) * q = 1 / r := by field_simp [hqr.ne']
  rw [hexp1, hexp2]

/-- Integrability equivalence for power loss (`\label{rm:exp_xbar}`): for $q, r > 0$ and $Z \ge 0$
a.e., $\mathbb{E}[((2Z)^q)^r] < \infty \iff \mathbb{E}[Z^{qr}] < \infty$. -/
theorem integrable_rpow_loss_rpow_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (q r : ℝ) {Z : Ω → ℝ} (hZ : 0 ≤ᵐ[μ] Z) :
    Integrable (fun ω ↦ ((2 * Z ω) ^ q) ^ r) μ ↔ Integrable (fun ω ↦ Z ω ^ (q * r)) μ := by
  have hae : (fun ω ↦ ((2 * Z ω) ^ q) ^ r) =ᵐ[μ] fun ω ↦ 2 ^ (q * r) * Z ω ^ (q * r) := by
    filter_upwards [hZ] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    rw [Real.mul_rpow zero_le_two hω0,
      Real.mul_rpow (Real.rpow_nonneg zero_le_two q) (Real.rpow_nonneg hω0 q),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hω0]
  rw [integrable_congr hae]
  have hpos : (2 : ℝ) ^ (q * r) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos) (fun ω ↦ Z ω ^ (q * r))

/-- Integrability equivalence for exponential loss (`\label{rm:exp_xbar}`): for $a > 0$,
$b \in \mathbb{R}$, $r > 1$, and measurable $Z \ge 0$ a.e.,
$\mathbb{E}[(\exp(a Z^b) - 1)^r] < \infty \iff \mathbb{E}[\exp(r a Z^b)] < \infty$. -/
theorem integrable_exp_loss_rpow_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {a r : ℝ} (b : ℝ) (ha : 0 < a) (hr : 1 < r)
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ : 0 ≤ᵐ[μ] Z) :
    Integrable (fun ω ↦ (Real.exp (a * Z ω ^ b) - 1) ^ r) μ ↔
      Integrable (fun ω ↦ Real.exp (r * a * Z ω ^ b)) μ := by
  have harg_meas : AEMeasurable (fun ω ↦ a * Z ω ^ b) μ :=
    (hZ_meas.pow_const b).const_mul a
  have hloss_meas : AEStronglyMeasurable (fun ω ↦ (Real.exp (a * Z ω ^ b) - 1) ^ r) μ :=
    (((Real.continuous_exp.measurable.comp_aemeasurable harg_meas).sub
      aemeasurable_const).pow_const r).aestronglyMeasurable
  have hexp_meas : AEStronglyMeasurable (fun ω ↦ Real.exp (r * a * Z ω ^ b)) μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((hZ_meas.pow_const b).const_mul (r * a))).aestronglyMeasurable
  constructor
  · intro hint
    have hdom : Integrable
        (fun ω ↦ 2 ^ (r - 1) * (Real.exp (a * Z ω ^ b) - 1) ^ r + 2 ^ (r - 1)) μ :=
      (hint.const_mul (2 ^ (r - 1))).add (integrable_const _)
    refine hdom.mono' hexp_meas ?_
    filter_upwards [hZ] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    have harg0 : 0 ≤ a * Z ω ^ b := mul_nonneg ha.le (Real.rpow_nonneg hω0 b)
    have hy1 : 1 ≤ Real.exp (a * Z ω ^ b) := Real.one_le_exp harg0
    set y : ℝ := Real.exp (a * Z ω ^ b)
    have hconv := (convexOn_rpow hr.le).2 (mem_Ici.mpr (sub_nonneg.mpr hy1))
      (mem_Ici.mpr zero_le_one)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hconv
    have hmid : (1 / 2 : ℝ) * (y - 1) + (1 / 2 : ℝ) = (1 / 2 : ℝ) * y := by ring
    rw [hmid, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (zero_le_one.trans hy1)] at hconv
    have hyr_eq : Real.exp (r * a * Z ω ^ b) = y ^ r := by
      dsimp [y]
      rw [← Real.exp_mul, mul_comm (a * Z ω ^ b) r, mul_assoc]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, hyr_eq]
    have hpow2 : (2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r * y ^ r) = y ^ r := by
      rw [← mul_assoc, ← Real.mul_rpow zero_le_two (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    have hpow2_sub : (2 : ℝ) ^ r * ((1 / 2 : ℝ) * (y - 1) ^ r + (1 / 2 : ℝ)) =
        2 ^ (r - 1) * (y - 1) ^ r + 2 ^ (r - 1) := by
      have h2r : (2 : ℝ) ^ r = 2 ^ (r - 1) * 2 := by
        calc (2 : ℝ) ^ r = 2 ^ ((r - 1) + 1) := by ring_nf
          _ = 2 ^ (r - 1) * 2 ^ (1 : ℝ) := Real.rpow_add zero_lt_two _ _
          _ = 2 ^ (r - 1) * 2 := by simp
      rw [h2r]; ring
    calc y ^ r
        = (2 : ℝ) ^ r * ((1 / 2 : ℝ) ^ r * y ^ r) := hpow2.symm
      _ ≤ (2 : ℝ) ^ r * ((1 / 2 : ℝ) * (y - 1) ^ r + (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg zero_le_two r)
      _ = 2 ^ (r - 1) * (y - 1) ^ r + 2 ^ (r - 1) := hpow2_sub
  · intro hint
    refine hint.mono' hloss_meas ?_
    filter_upwards [hZ] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    have harg0 : 0 ≤ a * Z ω ^ b := mul_nonneg ha.le (Real.rpow_nonneg hω0 b)
    have hy1 : 1 ≤ Real.exp (a * Z ω ^ b) := Real.one_le_exp harg0
    have hyr_eq : Real.exp (r * a * Z ω ^ b) = (Real.exp (a * Z ω ^ b)) ^ r := by
      rw [← Real.exp_mul, mul_comm (a * Z ω ^ b) r, mul_assoc]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hy1) r), hyr_eq]
    exact Real.rpow_le_rpow (sub_nonneg.mpr hy1) (by linarith) (zero_le_one.trans hr.le)

end MomentEquivalences

/-! ### 6. Sub-Exponential Remainder Specialization and Optimal Truncation (`\label{R12}`) -/

section SubExponentialOptimization

/-- Sub-exponential combined remainder bound (`\label{R12}`, `\label{sube}`): for $\psi(x) = x^q$
($q \ge 1$), $r > 1$, and a sub-exponential tail bound
$\mathbb{P}(\max_i |\bar{x}_{i,n}| \ge \mathcal{U}_n) \le
(1 + a) \ln(p) / (n^\phi \mathcal{U}_n^\phi \ln(\ln p))$,
$2\mathcal{R}_{n,1}' + \mathcal{R}_{n,2}' \le
2^{q-1}(\rho_n + \rho_n^*)\mathcal{U}_n^q +
2^{q-1}(1 + a)^{(r-1)/r}
\left(\frac{\ln(p)}{n^\phi \mathcal{U}_n^\phi \ln(\ln p)}\right)^{(r-1)/r} \mathcal{M}_n^q$. -/
theorem subexp_combined_remainder_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {ρ ρStar U q r a φ : ℝ} (hU : 0 < U) (hq : 1 ≤ q) (hr : 1 < r)
    (ha : 0 ≤ a) (hp : Real.exp 1 < (p : ℝ))
    (x : Fin p → Fin (N * b) → Ω → ℝ)
    (hPtail : μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      (1 + a) * (Real.log p /
        (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p)))) :
    let M := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun t : Fin (N * b) ↦ lpNormReal μ (q * r) (fun ω ↦ coordMaxAbs (fun i ↦ x i t ω)))
    2 * truncationBlockingRemainder ρ ρStar U (N * b) (fun u ↦ q * u ^ (q - 1)) +
        truncationTailRemainder μ x (fun u ↦ u ^ q) U r ≤
      2 ^ (q - 1) * (ρ + ρStar) * U ^ q +
        2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
          (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) *
          M ^ q := by
  intro M
  have hn : 1 ≤ N * b := Nat.mul_pos (NeZero.pos N) (NeZero.pos b)
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hexp_pos : 0 < (r - 1) / r := div_pos (sub_pos.mpr hr) hr_pos
  have h2q : (2 : ℝ) ^ q = 2 * 2 ^ (q - 1) := by
    calc (2 : ℝ) ^ q = 2 ^ (1 + (q - 1)) := by ring_nf
      _ = 2 ^ (1 : ℝ) * 2 ^ (q - 1) := Real.rpow_add zero_lt_two _ _
      _ = 2 * 2 ^ (q - 1) := by simp
  have h_block :
      2 * truncationBlockingRemainder ρ ρStar U (N * b) (fun u ↦ q * u ^ (q - 1)) =
        2 ^ (q - 1) * (ρ + ρStar) * U ^ q := by
    rw [truncationBlockingRemainder_eq hn hU.le (hasLossDeriv_rpow hq),
      Real.mul_rpow zero_le_two hU.le, h2q]
    ring
  have hlogp_gt_one : 1 < Real.log p := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log p := Real.log_lt_log (Real.exp_pos 1) hp
  have hlogp_pos : 0 < Real.log p := zero_lt_one.trans hlogp_gt_one
  have hloglogp_pos : 0 < Real.log (Real.log p) := Real.log_pos hlogp_gt_one
  have hn_pos : (0 : ℝ) < ((N * b : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hdenom_pos : 0 < ((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hn_pos φ) (Real.rpow_pos_of_pos hU φ)) hloglogp_pos
  have hfrac_nonneg :
      0 ≤ Real.log p / (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p)) :=
    div_nonneg hlogp_pos.le hdenom_pos.le
  have hP_rpow :
      (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}) ^ ((r - 1) / r) ≤
      (1 + a) ^ ((r - 1) / r) *
        (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) := by
    calc (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}) ^ ((r - 1) / r)
        ≤ ((1 + a) * (Real.log p /
            (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p)))) ^ ((r - 1) / r) :=
          Real.rpow_le_rpow measureReal_nonneg hPtail hexp_pos.le
      _ = (1 + a) ^ ((r - 1) / r) *
            (Real.log p /
              (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) :=
          Real.mul_rpow (by linarith) hfrac_nonneg
  let fM : Fin (N * b) → ℝ :=
    fun t ↦ lpNormReal μ (q * r) (fun ω ↦ coordMaxAbs (fun i ↦ x i t ω))
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨t₀, ht₀⟩ := Finset.univ_nonempty (α := Fin (N * b))
    exact (lpNormReal_nonneg _ _ _).trans (Finset.le_sup' fM ht₀)
  have hsup_eq :
      Finset.sup' Finset.univ Finset.univ_nonempty
        (fun t : Fin (N * b) ↦ lpNormReal μ r (fun ω ↦ (2 * coordMaxAbs (fun i ↦ x i t ω)) ^ q)) ≤
      2 ^ q * M ^ q := by
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    rw [lpNormReal_rpow_loss_eq μ hq_pos hr_pos
      (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
    exact Real.rpow_le_rpow (lpNormReal_nonneg _ _ _)
      (Finset.le_sup' fM (Finset.mem_univ t)) hq_pos.le
  have h_tail :
      truncationTailRemainder μ x (fun u ↦ u ^ q) U r ≤
        2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
          (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) *
          M ^ q := by
    rw [truncationTailRemainder_def]
    calc (1 / 2 : ℝ) *
          (μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)}) ^ ((r - 1) / r) *
          Finset.sup' Finset.univ Finset.univ_nonempty
            (fun t : Fin (N * b) ↦
              lpNormReal μ r (fun ω ↦ (2 * coordMaxAbs (fun i ↦ x i t ω)) ^ q))
        ≤ (1 / 2 : ℝ) *
            ((1 + a) ^ ((r - 1) / r) *
              (Real.log p /
                (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r)) *
            (2 ^ q * M ^ q) := by
          refine mul_le_mul ?_ hsup_eq ?_ ?_
          · exact mul_le_mul_of_nonneg_left hP_rpow (by norm_num)
          · exact Finset.le_sup'_of_le _ (Finset.mem_univ ⟨0, hn⟩) (lpNormReal_nonneg _ _ _)
          · exact mul_nonneg (by norm_num)
              (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg hfrac_nonneg _))
      _ = 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
            (Real.log p /
              (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) *
            M ^ q := by
          rw [h2q]; ring
  linarith

/-- Optimal truncation level $\mathcal{U}_n^* = ((\alpha B)/(q A))^{1/(q + \alpha)}$ minimizing
$U \mapsto A U^q + B U^{-\alpha}$ on $(0, \infty)$ (`\label{R12}`). -/
@[expose] def optimalTruncationLevel (A B q α : ℝ) : ℝ :=
  ((α * B) / (q * A)) ^ (1 / (q + α))

/-- Definitional unfolding of `optimalTruncationLevel`. -/
lemma optimalTruncationLevel_def (A B q α : ℝ) :
    optimalTruncationLevel A B q α = ((α * B) / (q * A)) ^ (1 / (q + α)) := rfl

/-- Positivity of `optimalTruncationLevel` for positive parameters. -/
lemma optimalTruncationLevel_pos {A B q α : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hq : 0 < q) (hα : 0 < α) :
    0 < optimalTruncationLevel A B q α :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hα hB) (mul_pos hq hA)) _

/-- Exact value of $A U^q + B U^{-\alpha}$ at $U = \mathcal{U}_n^*$ (`\label{R12}`):
$A (\mathcal{U}_n^*)^q + B (\mathcal{U}_n^*)^{-\alpha} =
(1 + \alpha / q) (q A / \alpha)^{\alpha / (q + \alpha)} B^{q / (q + \alpha)}$. -/
theorem optimalTruncationLevel_value {A B q α : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hq : 0 < q) (hα : 0 < α) :
    A * (optimalTruncationLevel A B q α) ^ q +
        B * (optimalTruncationLevel A B q α) ^ (-α) =
      (1 + α / q) * ((q * A / α) ^ (α / (q + α)) * B ^ (q / (q + α))) := by
  have hqa : 0 < q + α := add_pos hq hα
  let C : ℝ := (α * B) / (q * A)
  have hC : 0 < C := div_pos (mul_pos hα hB) (mul_pos hq hA)
  have hUq : (optimalTruncationLevel A B q α) ^ q = C ^ (q / (q + α)) := by
    rw [optimalTruncationLevel_def, ← Real.rpow_mul hC.le]
    congr 1; field_simp [hqa.ne']
  have hUα : (optimalTruncationLevel A B q α) ^ (-α) = C ^ (q / (q + α)) * C⁻¹ := by
    rw [optimalTruncationLevel_def, ← Real.rpow_mul hC.le]
    have hexp : 1 / (q + α) * -α = q / (q + α) - 1 := by
      field_simp [hqa.ne']; ring
    rw [hexp, Real.rpow_sub hC, Real.rpow_one, div_eq_mul_inv]
  have hcomb : A + B * C⁻¹ = (1 + α / q) * (q * A / α) := by
    dsimp [C]
    field_simp [hA.ne', hB.ne', hq.ne', hα.ne']
    ring
  have hC_inv : C = (q * A / α)⁻¹ * B := by
    dsimp [C]
    field_simp [hA.ne', hq.ne', hα.ne']
  have hqAα : 0 < q * A / α := div_pos (mul_pos hq hA) hα
  have hC_rpow : C ^ (q / (q + α)) = (q * A / α) ^ (-(q / (q + α))) * B ^ (q / (q + α)) := by
    rw [hC_inv, Real.mul_rpow (inv_nonneg.mpr hqAα.le) hB.le,
      Real.inv_rpow hqAα.le, Real.rpow_neg hqAα.le]
  have hpow : (q * A / α) * (q * A / α) ^ (-(q / (q + α))) =
      (q * A / α) ^ (α / (q + α)) := by
    calc (q * A / α) * (q * A / α) ^ (-(q / (q + α)))
        = (q * A / α) ^ (1 : ℝ) * (q * A / α) ^ (-(q / (q + α))) := by
          rw [Real.rpow_one]
      _ = (q * A / α) ^ (1 + -(q / (q + α))) := by
          rw [← Real.rpow_add hqAα]
      _ = (q * A / α) ^ (α / (q + α)) := by
          congr 1; field_simp [hqa.ne']; ring
  calc A * (optimalTruncationLevel A B q α) ^ q +
          B * (optimalTruncationLevel A B q α) ^ (-α)
      = (A + B * C⁻¹) * C ^ (q / (q + α)) := by
        rw [hUq, hUα]; ring
    _ = ((1 + α / q) * (q * A / α)) *
          ((q * A / α) ^ (-(q / (q + α))) * B ^ (q / (q + α))) := by
        rw [hcomb, hC_rpow]
    _ = (1 + α / q) *
          (((q * A / α) * (q * A / α) ^ (-(q / (q + α)))) * B ^ (q / (q + α))) := by
        ring
    _ = (1 + α / q) * ((q * A / α) ^ (α / (q + α)) * B ^ (q / (q + α))) := by
        rw [hpow]

/-- Global optimality of $\mathcal{U}_n^*$ on $(0, \infty)$ (`\label{R12}`): for all $U > 0$,
$A (\mathcal{U}_n^*)^q + B (\mathcal{U}_n^*)^{-\alpha} \le A U^q + B U^{-\alpha}$. -/
theorem optimalTruncationLevel_minimizes {A B q α U : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hq : 0 < q) (hα : 0 < α) (hU : 0 < U) :
    A * (optimalTruncationLevel A B q α) ^ q +
        B * (optimalTruncationLevel A B q α) ^ (-α) ≤
      A * U ^ q + B * U ^ (-α) := by
  have hqa : 0 < q + α := add_pos hq hα
  let w₁ : ℝ := α / (q + α)
  let w₂ : ℝ := q / (q + α)
  have hw₁ : 0 < w₁ := div_pos hα hqa
  have hw₂ : 0 < w₂ := div_pos hq hqa
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]; field_simp [hqa.ne']; ring
  let p₁ : ℝ := (A / w₁) * U ^ q
  let p₂ : ℝ := (B / w₂) * U ^ (-α)
  have hp₁ : 0 < p₁ := mul_pos (div_pos hA hw₁) (Real.rpow_pos_of_pos hU q)
  have hp₂ : 0 < p₂ := mul_pos (div_pos hB hw₂) (Real.rpow_pos_of_pos hU (-α))
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le hp₁.le hp₂.le hw
  have hrhs : w₁ * p₁ + w₂ * p₂ = A * U ^ q + B * U ^ (-α) := by
    dsimp [p₁, p₂]
    rw [← mul_assoc, mul_div_cancel₀ _ hw₁.ne', ← mul_assoc, mul_div_cancel₀ _ hw₂.ne']
  have hlhs_U : (U ^ q) ^ w₁ * (U ^ (-α)) ^ w₂ = 1 := by
    rw [← Real.rpow_mul hU.le, ← Real.rpow_mul hU.le, ← Real.rpow_add hU]
    have hzero : q * w₁ + (-α) * w₂ = 0 := by
      dsimp [w₁, w₂]; field_simp [hqa.ne']; ring
    rw [hzero, Real.rpow_zero]
  have hlhs : p₁ ^ w₁ * p₂ ^ w₂ =
      A * (optimalTruncationLevel A B q α) ^ q +
        B * (optimalTruncationLevel A B q α) ^ (-α) := by
    rw [optimalTruncationLevel_value hA hB hq hα]
    dsimp [p₁, p₂]
    rw [Real.mul_rpow (div_pos hA hw₁).le (Real.rpow_nonneg hU.le q),
      Real.mul_rpow (div_pos hB hw₂).le (Real.rpow_nonneg hU.le (-α))]
    have hrearr :
        ((A / w₁) ^ w₁ * (U ^ q) ^ w₁) * ((B / w₂) ^ w₂ * (U ^ (-α)) ^ w₂) =
        ((A / w₁) ^ w₁ * (B / w₂) ^ w₂) * ((U ^ q) ^ w₁ * (U ^ (-α)) ^ w₂) := by ring
    rw [hrearr, hlhs_U, mul_one]
    have hAw : A / w₁ = (1 + α / q) * (q * A / α) := by
      dsimp [w₁]; field_simp [hq.ne', hα.ne']
    have hBw : B / w₂ = (1 + α / q) * B := by
      dsimp [w₂]; field_simp [hq.ne', hα.ne']
    have h1αq : 0 < 1 + α / q := add_pos zero_lt_one (div_pos hα hq)
    have hqAα : 0 < q * A / α := div_pos (mul_pos hq hA) hα
    rw [hAw, hBw, Real.mul_rpow h1αq.le hqAα.le, Real.mul_rpow h1αq.le hB.le]
    calc ((1 + α / q) ^ w₁ * (q * A / α) ^ w₁) * ((1 + α / q) ^ w₂ * B ^ w₂)
        = ((1 + α / q) ^ w₁ * (1 + α / q) ^ w₂) * ((q * A / α) ^ w₁ * B ^ w₂) := by ring
      _ = (1 + α / q) ^ (w₁ + w₂) * ((q * A / α) ^ w₁ * B ^ w₂) := by
          rw [← Real.rpow_add h1αq]
      _ = (1 + α / q) * ((q * A / α) ^ (α / (q + α)) * B ^ (q / (q + α))) := by
          rw [hw, Real.rpow_one]
  linarith

end SubExponentialOptimization

end Papers.arxiv_2506_00547
