module

/-
Source paper attribution (adapted work):
- Title: "The Mean-Field Ott-Antonsen Manifold is an Unstable Manifold in the Continuum Limit"
- Authors / Creators: Christian Kuehn, Giacomo Landi
- Source: arXiv:2511.03833v1 (https://arxiv.org/abs/2511.03833)
- Copyright: Copyright © 2025 Christian Kuehn, Giacomo Landi (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties of any kind per Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source
  preprint; any statement discrepancies are documented in `README.md#formalization-notes`.
- Non-endorsement: Nothing herein implies endorsement by the original authors or licensors.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Empirical Measures, Continuum Limit, and Quantile Transport

This module formalizes the microscopic exchangeable particle system, the distributional mean-field
continuity equation for finite and continuous empirical measures, the continuum-limit
integro-differential equation and its Lipschitz uniqueness, the non-exchangeable mean-field
transport equation, and the one-dimensional quantile pushforward and rearrangement theory from
Sections 1 and 2 of Christian Kuehn and Giacomo Landi, *"The Mean-Field Ott-Antonsen Manifold is
an Unstable Manifold in the Continuum Limit"* (`arXiv:2511.03833v1`). All declarations live in
`namespace Papers.«arxiv-2511.03833»`.

## Main declarations

* `IsExchangeableParticleSolution`, `empiricalMeasure`, `isContinuityEquation_empiricalMeasure`:
  exchangeable $N$-particle ODE system and proof that $\mu_t^N$ solves
  `TauCeti.IsContinuityEquation`, instantiated on `twoParticleConsensusTraj`.
* `unitLabelMeasure`, `IsContinuumLimitSolution`, `IsWeakContinuumLimitSolution`,
  `IsClassicalContinuumLimitSolution`: label measure on $[0, 1]$ and almost-everywhere,
  distributional, and classical solution notions.
* `contEmpiricalMeasure`, `isContinuityEquation_contEmpiricalMeasure`: continuous empirical measure
  solving the mean-field continuity equation, instantiated on `continuumConsensusProfile`.
* `eqOn_of_isWeakContinuumLimitSolution`, `eqOn_of_isClassicalContinuumLimitSolution`: uniqueness
  of continuous-in-time bounded weak and classical continuum-limit solutions for Lipschitz $\phi$.
* `IsNonExchContinuumLimitSolution`, `nonExchEmpiricalMeasure`,
  `isContinuityEquation_nonExchEmpiricalMeasure`: joint label-state empirical measure solving the
  non-exchangeable mean-field continuity equation on $\mathbb{R} \times E$.
* `map_quantile_unitLabelMeasure`, `strictMono_cdf_and_quantile_inv_of_ae_pos_density`: quantile
  pushforward representation and exact two-sided CDF invertibility for almost-everywhere strictly
  positive densities.
* `interactionPotential`, `exists_gradient_potential_of_continuous_diff`: antiderivative potential
  realizing continuous difference kernels $\phi(x, y) = g(x - y)$.
* `twoAtomExampleMeasure`, `twoAtomAltRearrangement`,
  `map_twoAtomAltRearrangement_unitLabelMeasure`, `unitLabelShift`,
  `map_comp_unitLabelShift_unitLabelMeasure`: explicit two-atom and periodic-shift rearrangements
  witnessing non-uniqueness of preimages under `contEmpiricalMeasure`.

## Source correspondence

* `\eqref{DS}`, $\mu_t^N$, and `\eqref{MFL}` (`introd.tex`, lines 6–29):
  `IsExchangeableParticleSolution`, `empiricalMeasure`, `isContinuityEquation_empiricalMeasure`.
* `\eqref{CL}` and `\eqref{transf2}` (`introd.tex`, lines 33–40; `main_result.tex`, lines 7–10):
  `unitLabelMeasure`, `IsContinuumLimitSolution`, `IsWeakContinuumLimitSolution`,
  `IsClassicalContinuumLimitSolution`, `contEmpiricalMeasure`,
  `isContinuityEquation_contEmpiricalMeasure`.
* Lipschitz uniqueness for `\eqref{CL}` (`main_result.tex`, line 113):
  `eqOn_of_isWeakContinuumLimitSolution`, `eqOn_of_isClassicalContinuumLimitSolution`.
* Non-exchangeable `\eqref{NMFL}` (`main_result.tex`, lines 126–135):
  `IsNonExchContinuumLimitSolution`, `nonExchEmpiricalMeasure`,
  `isContinuityEquation_nonExchEmpiricalMeasure`.
* Quantile inversion `\eqref{transf}` and positive densities (`main_result.tex`, lines 11–16,
  24–25): `map_quantile_unitLabelMeasure`, `strictMono_cdf_and_quantile_inv_of_ae_pos_density`.
* Gradient potentials on $\mathbb{R}$ (`main_result.tex`, lines 45–47):
  `interactionPotential`, `exists_gradient_potential_of_continuous_diff`.
* Non-uniqueness rearrangements (`main_result.tex`, lines 75–86): `twoAtomExampleMeasure`,
  `twoAtomExampleMeasure_quantile_neg_one`, `twoAtomExampleMeasure_quantile_one`,
  `twoAtomAltRearrangement`, `map_twoAtomAltRearrangement_unitLabelMeasure`,
  `twoAtomAltRearrangement_one_sixth_ne_quantile`, `unitLabelShift`,
  `map_comp_unitLabelShift_unitLabelMeasure`.
-/

public section

namespace Papers.arxiv_2511_03833

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

private lemma absolutelyContinuousOnInterval_of_Ioo_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : ℝ} (hT : 0 < T) {g g' : ℝ → F} (hg : Continuous g)
    (hg' : ContinuousOn g' (Icc 0 T)) (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (g' t) t) :
    AbsolutelyContinuousOnInterval g 0 T := by
  refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (f' := g') (s := ∅) hg.continuousOn countable_empty ?_
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2
      (hg'.integrableOn_compact isCompact_Icc))
  intro t ht
  rw [min_eq_left hT.le, max_eq_right hT.le, sdiff_empty] at ht
  exact hd t ht

/-! ### Microscopic exchangeable particle system and empirical measure -/

section ExchangeableDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Trajectory $x : \mathbb{R} \to (\mathrm{Fin}\,N \to E)$ solving the exchangeable $N$-particle
ODE system $\dot{x}_i^N(t) = \frac{1}{N}\sum_{j=1}^N \phi(x_i^N(t), x_j^N(t))$ on $(0, T)$. -/
def IsExchangeableParticleSolution (N : ℕ) (T : ℝ) (φ : E → E → E)
    (x₀ : Fin N → E) (x : ℝ → Fin N → E) : Prop :=
  0 < T ∧ (∀ i : Fin N, x 0 i = x₀ i) ∧ (∀ i : Fin N, Continuous (fun t ↦ x t i)) ∧
    ∀ i : Fin N, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ x s i) ((N : ℝ)⁻¹ • ∑ j : Fin N, φ (x t i) (x t j)) t

/-- Explicit characterization of `IsExchangeableParticleSolution`. -/
theorem isExchangeableParticleSolution_def (N : ℕ) (T : ℝ) (φ : E → E → E)
    (x₀ : Fin N → E) (x : ℝ → Fin N → E) :
    IsExchangeableParticleSolution N T φ x₀ x ↔
      0 < T ∧ (∀ i : Fin N, x 0 i = x₀ i) ∧ (∀ i : Fin N, Continuous (fun t ↦ x t i)) ∧
        ∀ i : Fin N, ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ x s i) ((N : ℝ)⁻¹ • ∑ j : Fin N, φ (x t i) (x t j)) t := by rfl

@[simp, grind =] theorem isExchangeableParticleSolution_iff {N : ℕ} {T : ℝ}
    {φ : E → E → E} {x₀ : Fin N → E} {x : ℝ → Fin N → E} :
    IsExchangeableParticleSolution N T φ x₀ x ↔
      0 < T ∧ (∀ i : Fin N, x 0 i = x₀ i) ∧ (∀ i : Fin N, Continuous (fun t ↦ x t i)) ∧
        ∀ i : Fin N, ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ x s i) ((N : ℝ)⁻¹ • ∑ j : Fin N, φ (x t i) (x t j)) t := by rfl

end ExchangeableDef

section EmpiricalMeasureBasic

variable {E : Type*} [MeasurableSpace E]

/-- Empirical measure $\mu_t^N = \frac{1}{N}\sum_{i=1}^N \delta_{x_i^N(t)}$ at time $t$. -/
noncomputable def empiricalMeasure (N : ℕ) (x : ℝ → Fin N → E) (t : ℝ) : Measure E :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x t i)

/-- Explicit sum-of-Diracs formula for `empiricalMeasure`. -/
theorem empiricalMeasure_def (N : ℕ) (x : ℝ → Fin N → E) (t : ℝ) :
    empiricalMeasure N x t = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (x t i) := by rfl

@[simp, grind =] theorem empiricalMeasure_zero (x : ℝ → Fin 0 → E) (t : ℝ) :
    empiricalMeasure 0 x t = 0 := by simp [empiricalMeasure_def]

/-- Pushforward realization of `empiricalMeasure N x t` from normalized `Measure.count`. -/
theorem empiricalMeasure_eq_map_count (N : ℕ) (x : ℝ → Fin N → E) (t : ℝ) :
    empiricalMeasure N x t = ((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))).map (x t) := by
  classical
  ext s hs
  rw [empiricalMeasure_def, Measure.map_apply (measurable_of_countable (x t)) hs, smul_apply,
    smul_apply, sum_apply]
  congr 1
  rw [Measure.count_apply_finite _ (x t ⁻¹' s).toFinite]
  have hfin : (x t ⁻¹' s).toFinite.toFinset = Finset.univ.filter (fun i : Fin N ↦ x t i ∈ s) := by
    ext i; simp
  rw [hfin, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Measure.dirac_apply' _ hs, Set.indicator_apply]

/-- For $N \ne 0$, `empiricalMeasure N x t` is a probability measure. -/
scoped instance isProbabilityMeasure_empiricalMeasure (N : ℕ) [NeZero N] (x : ℝ → Fin N → E)
    (t : ℝ) : IsProbabilityMeasure (empiricalMeasure N x t) := ⟨by
  rw [empiricalMeasure_def, smul_apply, sum_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N)⟩

/-- Integrating any Banach-valued observable against `empiricalMeasure N x t` yields the particle
average $\frac{1}{N}\sum_{j=1}^N g(x_j^N(t))$. -/
@[simp, grind =] theorem integral_empiricalMeasure [MeasurableSingletonClass E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (N : ℕ) (x : ℝ → Fin N → E)
    (t : ℝ) (g : E → F) :
    ∫ y, g y ∂empiricalMeasure N x t = (N : ℝ)⁻¹ • ∑ j : Fin N, g (x t j) := by
  rw [empiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun j _ ↦ integrable_dirac (by simp))]
  have hinv : ((N : ℝ≥0∞)⁻¹).toReal = (N : ℝ)⁻¹ := by
    rcases eq_or_ne N 0 with rfl | _ <;> simp [ENNReal.toReal_inv]
  rw [hinv]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ integral_dirac g (x t j))

end EmpiricalMeasureBasic

private lemma continuous_finset_sum_apply {X M : Type*} [TopologicalSpace X]
    [NormedAddCommGroup M] {ι : Type*} (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih => simp_rw [Finset.sum_insert hj]; exact (hf j).add ih

section ExchangeableMFL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private noncomputable def finUniformMeasure (N : ℕ) : Measure (Fin N) :=
  (N : ℝ≥0∞)⁻¹ • Measure.count

private instance instIsFiniteMeasureFinUniformMeasure (N : ℕ) [NeZero N] :
    IsFiniteMeasure (finUniformMeasure N) := ⟨by
  rw [finUniformMeasure, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (Nat.cast_pos.2 (NeZero.pos N)))
    (measure_lt_top _ _)⟩

private lemma isContinuityEquation_of_eq {μ₁ μ₂ : ℝ → Measure E} {v : ℝ → E → E} {a b : ℝ}
    (h : TauCeti.IsContinuityEquation μ₁ v a b) (hμ : μ₁ = μ₂) :
    TauCeti.IsContinuityEquation μ₂ v a b := by subst hμ; exact h

/-- For continuous $\phi : E \times E \to E$, the empirical measure $\mu_t^N$ of any solution of the
exchangeable $N$-particle ODE system solves the mean-field continuity equation in the sense of
distributions on $(0, T)$. -/
theorem isContinuityEquation_empiricalMeasure {N : ℕ} [NeZero N] {T : ℝ} {φ : E → E → E}
    {x₀ : Fin N → E} {x : ℝ → Fin N → E} (hφ : Continuous (uncurry φ))
    (hsol : IsExchangeableParticleSolution N T φ x₀ x) :
    TauCeti.IsContinuityEquation (empiricalMeasure N x)
      (fun t y ↦ ∫ z, φ y z ∂empiricalMeasure N x t) 0 T := by
  obtain ⟨hT, -, hx_cont, hx_deriv⟩ := hsol
  let vRaw : ℝ → E → E := fun t y ↦ (N : ℝ)⁻¹ • ∑ j : Fin N, φ y (x t j)
  have hv_eq : (fun t y ↦ ∫ z, φ y z ∂empiricalMeasure N x t) = vRaw :=
    funext fun t ↦ funext fun y ↦ integral_empiricalMeasure N x t (φ y)
  have hγ_cont : Continuous (uncurry fun i t ↦ x t i) := continuous_prod_of_discrete_left.2 hx_cont
  have hvRaw_cont : Continuous (uncurry vRaw) :=
    continuous_const.smul <| continuous_finset_sum_apply Finset.univ fun j ↦
      hφ.comp (continuous_snd.prodMk ((hx_cont j).comp continuous_fst))
  have hv_cont : Continuous (uncurry fun t y ↦ ∫ z, φ y z ∂empiricalMeasure N x t) :=
    hv_eq ▸ hvRaw_cont
  have hV_cont : ∀ i : Fin N, Continuous (fun t ↦ vRaw t (x t i)) := fun i ↦
    hvRaw_cont.comp (continuous_id.prodMk (hx_cont i))
  have hac : ∀ i : Fin N, AbsolutelyContinuousOnInterval (fun t ↦ x t i) 0 T := fun i ↦
    absolutelyContinuousOnInterval_of_Ioo_deriv hT (hx_cont i) (hV_cont i).continuousOn
      (hx_deriv i)
  have hint : ∫⁻ i, (∫⁻ t in Ioo 0 T, ‖∫ z, φ (x t i) z ∂empiricalMeasure N x t‖ₑ)
      ∂finUniformMeasure N < ∞ := by
    rw [lintegral_fintype]
    refine ENNReal.sum_lt_top.2 fun i _ ↦ ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV_cont i).continuousOn
    have hlt : ∫⁻ _ in Ioo 0 T, ENNReal.ofReal C < ∞ := by
      rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
    refine (setLIntegral_mono measurable_const fun t ht ↦ ?_).trans_lt hlt
    rw [← ofReal_norm, integral_empiricalMeasure]
    exact ENNReal.ofReal_le_ofReal (hC t (Ioo_subset_Icc_self ht))
  refine isContinuityEquation_of_eq (TauCeti.isContinuityEquation_map (finUniformMeasure N)
    hγ_cont.measurable hv_cont.measurable (.of_forall hac)
    (.of_forall fun i ↦ .of_forall fun t ht ↦ by
      rw [integral_empiricalMeasure]; exact hx_deriv i t ht) hint) ?_
  exact funext fun t ↦ (empiricalMeasure_eq_map_count N x t).symm

end ExchangeableMFL

/-- Explicit two-particle attractive consensus trajectory $x(t, 0) = e^{-t}$, $x(t, 1) = -e^{-t}$
on $\mathbb{R}$. -/
noncomputable def twoParticleConsensusTraj (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.exp (-t) else -Real.exp (-t)

/-- Explicit conditional formula for `twoParticleConsensusTraj`. -/
theorem twoParticleConsensusTraj_def (t : ℝ) (i : Fin 2) :
    twoParticleConsensusTraj t i = if i = 0 then Real.exp (-t) else -Real.exp (-t) := by rfl

@[simp, grind =]
theorem twoParticleConsensusTraj_zero_idx (t : ℝ) :
    twoParticleConsensusTraj t 0 = Real.exp (-t) := by simp [twoParticleConsensusTraj_def]

@[simp, grind =]
theorem twoParticleConsensusTraj_one_idx (t : ℝ) :
    twoParticleConsensusTraj t 1 = -Real.exp (-t) := by simp [twoParticleConsensusTraj_def]

/-- `twoParticleConsensusTraj` solves the two-particle exchangeable ODE system on $\mathbb{R}$ with
linear attraction $\phi(x, y) = y - x$, and its empirical measure solves the mean-field continuity
equation on $(0, T)$. -/
theorem isExchangeableParticleSolution_twoParticleConsensus {T : ℝ} (hT : 0 < T) :
    IsExchangeableParticleSolution 2 T (fun x y ↦ y - x) ![1, -1] twoParticleConsensusTraj ∧
    TauCeti.IsContinuityEquation (empiricalMeasure 2 twoParticleConsensusTraj)
      (fun t y ↦ ∫ z, (z - y) ∂empiricalMeasure 2 twoParticleConsensusTraj t) 0 T := by
  have hsol : IsExchangeableParticleSolution 2 T (fun x y ↦ y - x) ![1, -1]
      twoParticleConsensusTraj := by
    refine ⟨hT, fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_, fun i t _ ↦ ?_⟩
    · simp only [twoParticleConsensusTraj_def]; split_ifs <;> fun_prop
    · rw [Fin.sum_univ_two]; fin_cases i
      · simp only [Fin.zero_eta, twoParticleConsensusTraj_zero_idx, Fin.isValue,
          twoParticleConsensusTraj_one_idx, sub_self, zero_add, smul_eq_mul]
        exact ((hasDerivAt_neg t).exp).congr_deriv (by ring)
      · simp only [Fin.mk_one, Fin.isValue, twoParticleConsensusTraj_zero_idx,
          twoParticleConsensusTraj_one_idx, sub_self, add_zero, smul_eq_mul]
        exact (((hasDerivAt_neg t).exp).const_mul (-1)).congr_of_eventuallyEq
          (.of_forall fun s ↦ by ring) |>.congr_deriv (by ring)
  exact ⟨hsol, isContinuityEquation_empiricalMeasure (continuous_snd.sub continuous_fst) hsol⟩

/-! ### Continuum limit, continuous empirical measure, uniqueness, and non-exchangeable PDE -/

/-- Lebesgue measure restricted to the unit label interval $I = [0, 1]$. -/
noncomputable def unitLabelMeasure : Measure ℝ := volume.restrict (Icc 0 1)

/-- Explicit restriction formula for `unitLabelMeasure`. -/
theorem unitLabelMeasure_def : unitLabelMeasure = volume.restrict (Icc 0 1) := by rfl

/-- `unitLabelMeasure` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureUnitLabelMeasure :
    IsProbabilityMeasure unitLabelMeasure :=
  ⟨by rw [unitLabelMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

/-- Bochner integration against `unitLabelMeasure` coincides with set integration over $[0, 1]$. -/
theorem integral_unitLabelMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) : ∫ ξ, g ξ ∂unitLabelMeasure = ∫ ξ in Icc 0 1, g ξ := by rfl

/-- Bochner integration against `unitLabelMeasure` coincides with the interval integral over
$0..1$. -/
theorem integral_unitLabelMeasure_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ ξ, g ξ ∂unitLabelMeasure = ∫ ξ in (0 : ℝ)..1, g ξ := by
  rw [integral_unitLabelMeasure, intervalIntegral.integral_of_le zero_le_one,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

section ContinuumLimitDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Almost-everywhere-in-time solution of the continuum-limit PDE on $[0, T]$ with initial profile
$x_0$ on $[0, 1]$. -/
def IsContinuumLimitSolution (T : ℝ) (φ : E → E → E) (x₀ : ℝ → E) (x : ℝ → ℝ → E) : Prop :=
  0 < T ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧ ∀ ξ ∈ Icc 0 1, ∀ᵐ t ∂volume.restrict (Icc 0 T),
    HasDerivAt (fun s ↦ x s ξ) (∫ z in Icc 0 1, φ (x t ξ) (x t z)) t

/-- Explicit characterization of `IsContinuumLimitSolution`. -/
theorem isContinuumLimitSolution_def (T : ℝ) (φ : E → E → E) (x₀ : ℝ → E) (x : ℝ → ℝ → E) :
    IsContinuumLimitSolution T φ x₀ x ↔
      0 < T ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧ ∀ ξ ∈ Icc 0 1, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ x s ξ) (∫ z in Icc 0 1, φ (x t ξ) (x t z)) t := by rfl

@[simp, grind =] theorem isContinuumLimitSolution_iff {T : ℝ} {φ : E → E → E} {x₀ : ℝ → E}
    {x : ℝ → ℝ → E} : IsContinuumLimitSolution T φ x₀ x ↔
      0 < T ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧ ∀ ξ ∈ Icc 0 1, ∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (fun s ↦ x s ξ) (∫ z in Icc 0 1, φ (x t ξ) (x t z)) t := by rfl

/-- Scalar distributional solution on $(0, T)$ of the continuum-limit PDE for all $\xi \in [0, 1]$
via `TauCeti.HasWeakLineDerivOn`. -/
def IsWeakContinuumLimitSolution (T : ℝ) (φ : E → E → E) (x : ℝ → ℝ → E) : Prop :=
  0 < T ∧ ∀ ξ ∈ Icc 0 1, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ x t ξ)
    (fun t ↦ ∫ z in Icc 0 1, φ (x t ξ) (x t z)) 1

/-- Explicit characterization of `IsWeakContinuumLimitSolution`. -/
theorem isWeakContinuumLimitSolution_def (T : ℝ) (φ : E → E → E) (x : ℝ → ℝ → E) :
    IsWeakContinuumLimitSolution T φ x ↔ 0 < T ∧ ∀ ξ ∈ Icc 0 1,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ x t ξ)
        (fun t ↦ ∫ z in Icc 0 1, φ (x t ξ) (x t z)) 1 := by rfl

@[simp, grind =] theorem isWeakContinuumLimitSolution_iff {T : ℝ} {φ : E → E → E}
    {x : ℝ → ℝ → E} : IsWeakContinuumLimitSolution T φ x ↔ 0 < T ∧ ∀ ξ ∈ Icc 0 1,
      TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ x t ξ)
        (fun t ↦ ∫ z in Icc 0 1, φ (x t ξ) (x t z)) 1 := by rfl

/-- Jointly measurable classical solution of the continuum-limit PDE on $(0, T)$, continuous in
time for each $\xi \in [0, 1]$ with initial profile $x_0$. -/
def IsClassicalContinuumLimitSolution [MeasurableSpace E] (T : ℝ) (φ : E → E → E)
    (x₀ : ℝ → E) (x : ℝ → ℝ → E) : Prop :=
  0 < T ∧ Measurable (uncurry x) ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧
    (∀ ξ ∈ Icc 0 1, Continuous (fun t ↦ x t ξ)) ∧ ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ x s ξ) (∫ z in Icc 0 1, φ (x t ξ) (x t z)) t

/-- Explicit characterization of `IsClassicalContinuumLimitSolution`. -/
theorem isClassicalContinuumLimitSolution_def [MeasurableSpace E] (T : ℝ) (φ : E → E → E)
    (x₀ : ℝ → E) (x : ℝ → ℝ → E) : IsClassicalContinuumLimitSolution T φ x₀ x ↔
      0 < T ∧ Measurable (uncurry x) ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧
        (∀ ξ ∈ Icc 0 1, Continuous (fun t ↦ x t ξ)) ∧ ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ x s ξ) (∫ z in Icc 0 1, φ (x t ξ) (x t z)) t := by rfl

@[simp, grind =] theorem isClassicalContinuumLimitSolution_iff [MeasurableSpace E] {T : ℝ}
    {φ : E → E → E} {x₀ : ℝ → E} {x : ℝ → ℝ → E} :
    IsClassicalContinuumLimitSolution T φ x₀ x ↔
      0 < T ∧ Measurable (uncurry x) ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧
        (∀ ξ ∈ Icc 0 1, Continuous (fun t ↦ x t ξ)) ∧ ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ x s ξ) (∫ z in Icc 0 1, φ (x t ξ) (x t z)) t := by rfl

/-- Every classical continuum-limit solution is an almost-everywhere solution on $[0, T]$. -/
theorem IsClassicalContinuumLimitSolution.isContinuumLimitSolution [MeasurableSpace E]
    {T : ℝ} {φ : E → E → E} {x₀ : ℝ → E} {x : ℝ → ℝ → E}
    (hsol : IsClassicalContinuumLimitSolution T φ x₀ x) : IsContinuumLimitSolution T φ x₀ x := by
  obtain ⟨hT, -, hx₀, -, hderiv⟩ := hsol; refine ⟨hT, hx₀, fun ξ hξ ↦ ?_⟩
  rw [← restrict_Ioo_eq_restrict_Icc (a := 0) (b := T), ae_restrict_iff' measurableSet_Ioo]
  exact .of_forall (hderiv ξ hξ)

/-- Jointly measurable classical solution of the non-exchangeable continuum-limit equation on
$(0, T)$ with initial profile $x_0$. -/
def IsNonExchContinuumLimitSolution [MeasurableSpace E] (T : ℝ) (φ : ℝ → ℝ → E → E → E)
    (x₀ : ℝ → E) (x : ℝ → ℝ → E) : Prop :=
  0 < T ∧ Measurable (uncurry x) ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧
    (∀ ξ ∈ Icc 0 1, Continuous (fun t ↦ x t ξ)) ∧ ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T,
      HasDerivAt (fun s ↦ x s ξ) (∫ ζ in Icc 0 1, φ ξ ζ (x t ξ) (x t ζ)) t

/-- Explicit characterization of `IsNonExchContinuumLimitSolution`. -/
theorem isNonExchContinuumLimitSolution_def [MeasurableSpace E] (T : ℝ)
    (φ : ℝ → ℝ → E → E → E) (x₀ : ℝ → E) (x : ℝ → ℝ → E) :
    IsNonExchContinuumLimitSolution T φ x₀ x ↔
      0 < T ∧ Measurable (uncurry x) ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧
        (∀ ξ ∈ Icc 0 1, Continuous (fun t ↦ x t ξ)) ∧ ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ x s ξ) (∫ ζ in Icc 0 1, φ ξ ζ (x t ξ) (x t ζ)) t := by rfl

@[simp, grind =] theorem isNonExchContinuumLimitSolution_iff [MeasurableSpace E] {T : ℝ}
    {φ : ℝ → ℝ → E → E → E} {x₀ : ℝ → E} {x : ℝ → ℝ → E} :
    IsNonExchContinuumLimitSolution T φ x₀ x ↔
      0 < T ∧ Measurable (uncurry x) ∧ (∀ ξ ∈ Icc 0 1, x 0 ξ = x₀ ξ) ∧
        (∀ ξ ∈ Icc 0 1, Continuous (fun t ↦ x t ξ)) ∧ ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T,
          HasDerivAt (fun s ↦ x s ξ) (∫ ζ in Icc 0 1, φ ξ ζ (x t ξ) (x t ζ)) t := by rfl
end ContinuumLimitDefs

section ContEmpiricalBasic
variable {E : Type*} [MeasurableSpace E]

/-- Continuous empirical measure $\bar{\mu}_t = (x(t, \cdot))_\# (\mathcal{L}^1 \mathbin{\llcorner}
[0, 1])$ associated with $x : \mathbb{R} \to \mathbb{R} \to E$. -/
noncomputable def contEmpiricalMeasure (x : ℝ → ℝ → E) (t : ℝ) : Measure E :=
  unitLabelMeasure.map (x t)

/-- Explicit pushforward formula for `contEmpiricalMeasure`. -/
theorem contEmpiricalMeasure_def (x : ℝ → ℝ → E) (t : ℝ) :
    contEmpiricalMeasure x t = unitLabelMeasure.map (x t) := by rfl

/-- When $x(t, \cdot)$ is a.e. measurable on $[0, 1]$, `contEmpiricalMeasure x t` is a probability
measure. -/
theorem isProbabilityMeasure_contEmpiricalMeasure {x : ℝ → ℝ → E} {t : ℝ}
    (hxt : AEMeasurable (x t) unitLabelMeasure) : IsProbabilityMeasure (contEmpiricalMeasure x t) :=
  (Measure.isProbabilityMeasure_map_iff hxt).2 inferInstance

/-- Integration against `contEmpiricalMeasure x t` pulls back to integration over $[0, 1]$. -/
theorem integral_contEmpiricalMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℝ → ℝ → E} {t : ℝ} (hxt : AEMeasurable (x t) unitLabelMeasure) {g : E → F}
    (hg : AEStronglyMeasurable g (contEmpiricalMeasure x t)) :
    ∫ y, g y ∂contEmpiricalMeasure x t = ∫ ξ in Icc 0 1, g (x t ξ) := integral_map hxt hg

/-- Joint label-state empirical measure $\nu_t$ on $\mathbb{R} \times E$ associated with $x$. -/
noncomputable def nonExchEmpiricalMeasure (x : ℝ → ℝ → E) (t : ℝ) : Measure (ℝ × E) :=
  unitLabelMeasure.map (fun ζ ↦ (ζ, x t ζ))

/-- Explicit pushforward formula for `nonExchEmpiricalMeasure`. -/
theorem nonExchEmpiricalMeasure_def (x : ℝ → ℝ → E) (t : ℝ) :
    nonExchEmpiricalMeasure x t = unitLabelMeasure.map (fun ζ ↦ (ζ, x t ζ)) := by rfl

/-- When $x(t, \cdot)$ is measurable, `nonExchEmpiricalMeasure x t` is a probability measure. -/
theorem isProbabilityMeasure_nonExchEmpiricalMeasure {x : ℝ → ℝ → E} {t : ℝ}
    (hxt : Measurable (x t)) : IsProbabilityMeasure (nonExchEmpiricalMeasure x t) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk hxt).aemeasurable).2 inferInstance

/-- Integration against `nonExchEmpiricalMeasure x t` pulls back to integration over $[0, 1]$. -/
theorem integral_nonExchEmpiricalMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : ℝ → ℝ → E} {t : ℝ} (hxt : Measurable (x t)) {g : ℝ × E → F}
    (hg : AEStronglyMeasurable g (nonExchEmpiricalMeasure x t)) :
    ∫ q, g q ∂nonExchEmpiricalMeasure x t = ∫ ζ in Icc 0 1, g (ζ, x t ζ) :=
  integral_map (measurable_id.prodMk hxt).aemeasurable hg
end ContEmpiricalBasic

section ContinuumLimitMFL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma uniform_bound_and_continuousOn_interaction {T M : ℝ} {φ : ℝ → ℝ → E → E → E}
    {x : ℝ → ℝ → E} (hφ : Continuous fun p : ℝ × ℝ × E × E ↦ φ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hx_meas : Measurable (uncurry x)) (hx_cont : ∀ ζ ∈ Icc 0 1, Continuous (fun t ↦ x t ζ))
    (hbdd : ∀ t ∈ Icc 0 T, ∀ ζ ∈ Icc 0 1, ‖x t ζ‖ ≤ M) :
    ∃ C : ℝ, (0 ≤ C) ∧
      (∀ ξ ∈ Icc 0 1, ∀ t ∈ Icc 0 T, ∀ ζ ∈ Icc 0 1, ‖φ ξ ζ (x t ξ) (x t ζ)‖ ≤ C) ∧
      ∀ ξ ∈ Icc 0 1, ContinuousOn (fun t ↦ ∫ ζ in Icc 0 1, φ ξ ζ (x t ξ) (x t ζ)) (Icc 0 T) := by
  let Kset : Set (ℝ × ℝ × E × E) :=
    Icc 0 1 ×ˢ (Icc 0 1 ×ˢ (Metric.closedBall (0 : E) M ×ˢ Metric.closedBall (0 : E) M))
  have hK : IsCompact Kset := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall (0 : E) M).prod (isCompact_closedBall (0 : E) M)))
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  let C : ℝ := max C₀ 0
  have hC : ∀ ξ ∈ Icc 0 1, ∀ t ∈ Icc 0 T, ∀ ζ ∈ Icc 0 1, ‖φ ξ ζ (x t ξ) (x t ζ)‖ ≤ C :=
    fun ξ hξ t ht ζ hζ ↦ (hC₀ (ξ, ζ, x t ξ, x t ζ) ⟨hξ, hζ,
      by simpa [dist_zero_right] using hbdd t ht ξ hξ,
      by simpa [dist_zero_right] using hbdd t ht ζ hζ⟩).trans (le_max_left _ _)
  refine ⟨C, le_max_right _ _, hC, fun ξ hξ t₀ _ ↦
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C) ?_ ?_ (integrable_const C) ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact (hφ.measurable.comp (measurable_const.prodMk (measurable_id.prodMk
      (measurable_const.prodMk (hx_meas.comp measurable_prodMk_left))))).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun ζ hζ ↦ hC ξ hξ t ht ζ hζ)
  · rw [ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun ζ hζ ↦ (hφ.comp (continuous_const.prodMk (continuous_const.prodMk
      ((hx_cont ξ hξ).prodMk (hx_cont ζ hζ))))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma lintegral_unitLabelMeasure_Ioo_lt_top {F : Type*} [NormedAddCommGroup F]
    {T : ℝ} (C : ℝ) {w : ℝ → ℝ → F} (hbound : ∀ ξ ∈ Icc 0 1, ∀ t ∈ Ioo 0 T, ‖w ξ t‖ ≤ C) :
    ∫⁻ ξ, (∫⁻ t in Ioo 0 T, ‖w ξ t‖ₑ) ∂unitLabelMeasure < ∞ := by
  have hle : ∫⁻ ξ, (∫⁻ t in Ioo 0 T, ‖w ξ t‖ₑ) ∂unitLabelMeasure ≤
      ∫⁻ _, (∫⁻ _ in Ioo 0 T, ENNReal.ofReal C) ∂unitLabelMeasure := by
    rw [unitLabelMeasure_def]
    refine setLIntegral_mono' measurableSet_Icc fun ξ hξ ↦
      setLIntegral_mono measurable_const fun t ht ↦ ?_
    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound ξ hξ t ht)
  refine hle.trans_lt ?_
  rw [setLIntegral_const, lintegral_const]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top)
    (measure_lt_top _ _)

/-- Every bounded classical solution of the continuum-limit PDE with continuous interaction $\phi$
is also a scalar distributional (`IsWeakContinuumLimitSolution`) solution on $(0, T)$. -/
theorem IsClassicalContinuumLimitSolution.isWeakContinuumLimitSolution {T : ℝ} {φ : E → E → E}
    {x₀ : ℝ → E} {x : ℝ → ℝ → E} (hφ : Continuous (uncurry φ))
    (hsol : IsClassicalContinuumLimitSolution T φ x₀ x)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x t ξ‖ ≤ M) :
    IsWeakContinuumLimitSolution T φ x := by
  obtain ⟨hT, hx_meas, -, hx_cont, hx_deriv⟩ := hsol
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨-, -, -, hV_cont⟩ := uniform_bound_and_continuousOn_interaction
    (φ := fun _ _ y z ↦ φ y z) (hφ.comp (continuous_snd.comp continuous_snd)) hx_meas hx_cont hM
  refine ⟨hT, fun ξ hξ ↦ TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hx_cont ξ hξ).continuousOn.locallyIntegrableOn measurableSet_Ioo)
    (((hV_cont ξ hξ).mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    fun t ht ↦ ?_⟩
  simpa using (hx_deriv ξ hξ t ht).hasFDerivAt.hasLineDerivAt 1

/-- Given a bounded classical solution $x$ of the non-exchangeable continuum-limit equation with
continuous interaction $\phi$, $\nu_t$ solves the non-exchangeable mean-field continuity equation
on $(0, T)$. -/
theorem isContinuityEquation_nonExchEmpiricalMeasure {T : ℝ} {φ : ℝ → ℝ → E → E → E}
    {x₀ : ℝ → E} {x : ℝ → ℝ → E}
    (hφ : Continuous fun p : ℝ × ℝ × E × E ↦ φ p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hsol : IsNonExchContinuumLimitSolution T φ x₀ x)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x t ξ‖ ≤ M) :
    TauCeti.IsContinuityEquation (nonExchEmpiricalMeasure x)
      (fun t p ↦ (0, ∫ q, φ p.1 q.1 p.2 q.2 ∂nonExchEmpiricalMeasure x t)) 0 T := by
  obtain ⟨hT, hx_meas, -, hx_cont, hx_deriv⟩ := hsol; obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, -, hC, hV_cont⟩ := uniform_bound_and_continuousOn_interaction hφ hx_meas hx_cont hM
  let γ : ℝ → ℝ → ℝ × E := fun ζ t ↦ (ζ, x t ζ)
  let v : ℝ → ℝ × E → ℝ × E :=
    fun t p ↦ (0, ∫ q, φ p.1 q.1 p.2 q.2 ∂nonExchEmpiricalMeasure x t)
  have hv_pull : ∀ t (p : ℝ × E),
      v t p = (0, ∫ ζ, φ p.1 ζ p.2 (x t ζ) ∂unitLabelMeasure) := fun t p ↦ by
    dsimp [v]; congr 1
    exact integral_map (measurable_id.prodMk (hx_meas.comp measurable_prodMk_left)).aemeasurable
      (hφ.comp (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd)))).aestronglyMeasurable
  have hγ_meas : Measurable (uncurry γ) := measurable_fst.prodMk (hx_meas.comp measurable_swap)
  have hv_meas : Measurable (uncurry v) := by
    have hF : StronglyMeasurable (fun r : (ℝ × (ℝ × E)) × ℝ ↦
        φ r.1.2.1 r.2 r.1.2.2 (x r.1.1 r.2)) :=
      (hφ.measurable.comp (((measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_snd.prodMk (((measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk
          (hx_meas.comp ((measurable_fst.comp measurable_fst).prodMk
            measurable_snd)))))).stronglyMeasurable
    rw [show uncurry v = fun q : ℝ × (ℝ × E) ↦
        ((0 : ℝ), ∫ ζ, φ q.2.1 ζ q.2.2 (x q.1 ζ) ∂unitLabelMeasure) from
      funext fun ⟨t, p⟩ ↦ hv_pull t p]
    exact measurable_const.prodMk (hF.integral_prod_right' (ν := unitLabelMeasure)).measurable
  have hac : ∀ᵐ ζ ∂unitLabelMeasure, AbsolutelyContinuousOnInterval (γ ζ) 0 T := by
    rw [unitLabelMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun ζ hζ ↦
      ((LipschitzWith.const ζ).lipschitzOnWith.absolutelyContinuousOnInterval).prodMk
        (absolutelyContinuousOnInterval_of_Ioo_deriv hT (hx_cont ζ hζ) (hV_cont ζ hζ)
          (hx_deriv ζ hζ))
  have hderiv_ae : ∀ᵐ ζ ∂unitLabelMeasure,
      ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt (γ ζ) (v t (γ ζ t)) t := by
    rw [unitLabelMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun ζ hζ ↦ .of_forall fun t ht ↦ by
      rw [hv_pull]; exact (hasDerivAt_const t ζ).prodMk (hx_deriv ζ hζ t ht)
  have hint := lintegral_unitLabelMeasure_Ioo_lt_top (T := T) C (w := fun ζ t ↦ v t (γ ζ t))
    fun ζ hζ t ht ↦ by
      rw [hv_pull, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      simpa using norm_integral_le_of_norm_le_const (μ := unitLabelMeasure) (C := C)
        ((ae_restrict_iff' measurableSet_Icc).2
          (.of_forall fun η hη ↦ hC ζ hζ t (Ioo_subset_Icc_self ht) η hη))
  exact TauCeti.isContinuityEquation_map unitLabelMeasure hγ_meas hv_meas hac hderiv_ae hint

/-- Given a bounded classical solution $x$ of the continuum-limit PDE with continuous $\phi$,
`contEmpiricalMeasure x` solves the mean-field continuity equation on $(0, T)$. -/
theorem isContinuityEquation_contEmpiricalMeasure {T : ℝ} {φ : E → E → E} {x₀ : ℝ → E}
    {x : ℝ → ℝ → E} (hφ : Continuous (uncurry φ))
    (hsol : IsClassicalContinuumLimitSolution T φ x₀ x)
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x t ξ‖ ≤ M) :
    TauCeti.IsContinuityEquation (contEmpiricalMeasure x)
      (fun t y ↦ ∫ z, φ y z ∂contEmpiricalMeasure x t) 0 T := by
  obtain ⟨hT, hx_meas, -, hx_cont, hx_deriv⟩ := hsol; obtain ⟨M, hM⟩ := hbdd
  obtain ⟨C, -, hC, hV_cont⟩ := uniform_bound_and_continuousOn_interaction
    (φ := fun _ _ y z ↦ φ y z) (hφ.comp (continuous_snd.comp continuous_snd)) hx_meas hx_cont hM
  let γ : ℝ → ℝ → E := fun ξ t ↦ x t ξ
  let v : ℝ → E → E := fun t y ↦ ∫ z, φ y z ∂contEmpiricalMeasure x t
  have hγ_meas : Measurable (uncurry γ) := hx_meas.comp measurable_swap
  have hv_pull : ∀ t y, v t y = ∫ ζ, φ y (x t ζ) ∂unitLabelMeasure := fun t y ↦
    integral_map (hx_meas.comp measurable_prodMk_left).aemeasurable
      (hφ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hv_meas : Measurable (uncurry v) := by
    have hF : StronglyMeasurable (fun p : (ℝ × E) × ℝ ↦ φ p.1.2 (x p.1.1 p.2)) :=
      (hφ.measurable.comp ((measurable_snd.comp measurable_fst).prodMk
        (hx_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          measurable_snd)))).stronglyMeasurable
    rw [show uncurry v = fun q : ℝ × E ↦ ∫ ζ, φ q.2 (x q.1 ζ) ∂unitLabelMeasure from
      funext fun ⟨t, y⟩ ↦ hv_pull t y]
    exact (hF.integral_prod_right' (ν := unitLabelMeasure)).measurable
  have hac : ∀ᵐ ξ ∂unitLabelMeasure, AbsolutelyContinuousOnInterval (γ ξ) 0 T := by
    rw [unitLabelMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun ξ hξ ↦
      absolutelyContinuousOnInterval_of_Ioo_deriv hT (hx_cont ξ hξ) (hV_cont ξ hξ) (hx_deriv ξ hξ)
  have hderiv_ae : ∀ᵐ ξ ∂unitLabelMeasure,
      ∀ᵐ t, t ∈ Ioo 0 T → HasDerivAt (γ ξ) (v t (γ ξ t)) t := by
    rw [unitLabelMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun ξ hξ ↦ .of_forall fun t ht ↦ by
      simpa only [γ, hv_pull, unitLabelMeasure_def] using hx_deriv ξ hξ t ht
  have hint := lintegral_unitLabelMeasure_Ioo_lt_top (T := T) C (w := fun ξ t ↦ v t (γ ξ t))
    fun ξ hξ t ht ↦ by
      rw [hv_pull]
      simpa using norm_integral_le_of_norm_le_const (μ := unitLabelMeasure) (C := C)
        ((ae_restrict_iff' measurableSet_Icc).2
          (.of_forall fun ζ hζ ↦ hC ξ hξ t (Ioo_subset_Icc_self ht) ζ hζ))
  exact TauCeti.isContinuityEquation_map unitLabelMeasure hγ_meas hv_meas hac hderiv_ae hint

end ContinuumLimitMFL

/-- Zero-mean non-stationary continuum-limit consensus profile $x(t, \xi) = (2\xi - 1)e^{-t}$. -/
noncomputable def continuumConsensusProfile (t ξ : ℝ) : ℝ := (2 * ξ - 1) * Real.exp (-t)

/-- Explicit formula for `continuumConsensusProfile`. -/
theorem continuumConsensusProfile_def (t ξ : ℝ) :
    continuumConsensusProfile t ξ = (2 * ξ - 1) * Real.exp (-t) := by rfl

@[simp, grind =] theorem continuumConsensusProfile_zero (ξ : ℝ) :
    continuumConsensusProfile 0 ξ = 2 * ξ - 1 := by simp [continuumConsensusProfile_def]

/-- `continuumConsensusProfile` is a bounded classical solution of the continuum-limit PDE with
$\phi(x, y) = y - x$, and its continuous empirical measure solves the mean-field PDE on $(0, T)$. -/
theorem isClassicalContinuumLimitSolution_continuumConsensusProfile {T : ℝ} (hT : 0 < T) :
    IsClassicalContinuumLimitSolution T (fun x y ↦ y - x) (fun ξ ↦ 2 * ξ - 1)
      continuumConsensusProfile ∧
    TauCeti.IsContinuityEquation (contEmpiricalMeasure continuumConsensusProfile)
      (fun t y ↦ ∫ z, (z - y) ∂contEmpiricalMeasure continuumConsensusProfile t) 0 T := by
  have hsol : IsClassicalContinuumLimitSolution T (fun x y ↦ y - x) (fun ξ ↦ 2 * ξ - 1)
      continuumConsensusProfile := by
    refine ⟨hT, ?_, fun ξ _ ↦ continuumConsensusProfile_zero ξ, fun ξ _ ↦ ?_, fun ξ _ t _ ↦ ?_⟩
    · change Measurable (fun p : ℝ × ℝ ↦ (2 * p.2 - 1) * Real.exp (-p.1)); fun_prop
    · simp only [continuumConsensusProfile_def]; fun_prop
    · have hint_mean : ∫ z in Icc (0 : ℝ) 1,
          (continuumConsensusProfile t z - continuumConsensusProfile t ξ) =
          -continuumConsensusProfile t ξ := by
        rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
          ← intervalIntegral.integral_of_le zero_le_one]
        have hanti : ∀ z ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun u ↦ (u ^ 2 - u) * Real.exp (-t) - continuumConsensusProfile t ξ * u)
              (continuumConsensusProfile t z - continuumConsensusProfile t ξ) z := fun z _ ↦ by
          have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - u) (2 * z - 1) z :=
            ((hasDerivAt_pow 2 z).sub (hasDerivAt_id z)).congr_deriv (by ring)
          exact ((h1.mul_const (Real.exp (-t))).sub
            (((hasDerivAt_id z).const_mul (continuumConsensusProfile t ξ)).congr_deriv
              (by ring))).congr_deriv (by simp [continuumConsensusProfile_def])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
          (Continuous.intervalIntegrable (by unfold continuumConsensusProfile; fun_prop) 0 1)]
        ring
      rw [hint_mean]
      exact (((hasDerivAt_neg t).exp).const_mul (2 * ξ - 1)).congr_deriv
        (by simp [continuumConsensusProfile_def])
  refine ⟨hsol, isContinuityEquation_contEmpiricalMeasure (continuous_snd.sub continuous_fst) hsol
    ⟨Real.exp T, fun t ht ξ hξ ↦ ?_⟩⟩
  rw [continuumConsensusProfile_def, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  have h1 : |2 * ξ - 1| ≤ 1 := abs_le.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have h2 : Real.exp (-t) ≤ Real.exp T := Real.exp_le_exp.2 (by linarith [ht.1, hT])
  nlinarith [Real.exp_pos (-t)]

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak uniqueness for the continuum-limit PDE under Lipschitz interaction.** Any two
continuous-in-time bounded scalar distributional solutions $x_1, x_2$ on $[0, T]$ with Lipschitz
$\phi$ and identical initial values on $[0, 1]$ coincide everywhere on $[0, T] \times [0, 1]$. -/
theorem eqOn_of_isWeakContinuumLimitSolution {T : ℝ} {K : ℝ≥0} {φ : E → E → E}
    {x₁ x₂ : ℝ → ℝ → E} (hφ : LipschitzWith K (uncurry φ))
    (hsol₁ : IsWeakContinuumLimitSolution T φ x₁) (hsol₂ : IsWeakContinuumLimitSolution T φ x₂)
    (hmeas₁ : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (x₁ t) unitLabelMeasure)
    (hmeas₂ : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (x₂ t) unitLabelMeasure)
    (hcont₁ : ∀ ξ ∈ Icc 0 1, ContinuousOn (fun t ↦ x₁ t ξ) (Icc 0 T))
    (hcont₂ : ∀ ξ ∈ Icc 0 1, ContinuousOn (fun t ↦ x₂ t ξ) (Icc 0 T))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x₁ t ξ‖ ≤ M ∧ ‖x₂ t ξ‖ ≤ M)
    (hinit : ∀ ξ ∈ Icc 0 1, x₁ 0 ξ = x₂ 0 ξ) :
    ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, x₁ t ξ = x₂ t ξ := by
  obtain ⟨hT, hw₁⟩ := hsol₁; obtain ⟨-, hw₂⟩ := hsol₂; obtain ⟨M, hM⟩ := hbdd
  have : CompleteSpace E := (hw₁ 0 ⟨le_rfl, zero_le_one⟩).completeSpace
  let Bφ : ℝ := ‖φ 0 0‖ + (K : ℝ) * M
  have hφ_bound : ∀ y z : E, ‖y‖ ≤ M → ‖z‖ ≤ M → ‖φ y z‖ ≤ Bφ := fun y z hy hz ↦ by
    have hlip := hφ.dist_le_mul (y, z) (0, 0)
    rw [dist_eq_norm, Prod.dist_eq, dist_zero_right, dist_zero_right] at hlip
    dsimp only [uncurry] at hlip
    have hmax : max ‖y‖ ‖z‖ ≤ M := max_le hy hz
    calc ‖φ y z‖ ≤ ‖φ 0 0‖ + ‖φ y z - φ 0 0‖ := norm_le_insert' _ _
      _ ≤ ‖φ 0 0‖ + (K : ℝ) * max ‖y‖ ‖z‖ := by linarith
      _ ≤ Bφ := by dsimp [Bφ]; gcongr
  have hint_deriv : ∀ x : ℝ → ℝ → E,
      (∀ ξ ∈ Icc 0 1, TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩ (fun t ↦ x t ξ)
        (fun t ↦ ∫ z in Icc 0 1, φ (x t ξ) (x t z)) 1) →
      (∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x t ξ‖ ≤ M) →
      ∀ ξ ∈ Icc 0 1, IntegrableOn (fun t ↦ ∫ z in Icc 0 1, φ (x t ξ) (x t z)) (Ioo 0 T) := by
    intro x hw hxM ξ hξ
    refine (integrableOn_const (C := Bφ) measure_Ioo_lt_top.ne).mono'
      (hw ξ hξ).locallyIntegrableOn_deriv.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]; refine .of_forall fun t ht ↦ ?_
    simpa [unitLabelMeasure_def] using norm_integral_le_of_norm_le_const (μ := unitLabelMeasure)
      (C := Bφ) ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun z hz ↦
        hφ_bound _ _ (hxM t (Ioo_subset_Icc_self ht) ξ hξ) (hxM t (Ioo_subset_Icc_self ht) z hz)))
  have hu₁_int := hint_deriv x₁ hw₁ (fun t ht ξ hξ ↦ (hM t ht ξ hξ).1)
  have hu₂_int := hint_deriv x₂ hw₂ (fun t ht ξ hξ ↦ (hM t ht ξ hξ).2)
  have hslice_int : ∀ (x : ℝ → ℝ → E) (r : ℝ), AEStronglyMeasurable (x r) unitLabelMeasure →
      (∀ ζ ∈ Icc 0 1, ‖x r ζ‖ ≤ M) → ∀ ξ ∈ Icc 0 1,
      Integrable (fun z ↦ φ (x r ξ) (x r z)) unitLabelMeasure := fun x r hm hxM ξ hξ ↦ by
    refine (integrable_const Bφ).mono'
      (hφ.continuous.comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk hm)) ?_
    rw [unitLabelMeasure_def, ae_restrict_iff' measurableSet_Icc]
    exact .of_forall fun z hz ↦ hφ_bound _ _ (hxM ξ hξ) (hxM z hz)
  have hiter : ∀ (n : ℕ), ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1,
      ‖x₁ t ξ - x₂ t ξ‖ ≤ 2 * M * (((K : ℝ) * t) ^ n / (Nat.factorial n : ℝ)) := by
    intro n; induction n with
    | zero =>
        intro t ht ξ hξ; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
        exact (norm_sub_le _ _).trans (by linarith [(hM t ht ξ hξ).1, (hM t ht ξ hξ).2])
    | succ n ih =>
        intro t ht ξ hξ
        let u₁' : ℝ → E := fun r ↦ ∫ z in Icc 0 1, φ (x₁ r ξ) (x₁ r z)
        let u₂' : ℝ → E := fun r ↦ ∫ z in Icc 0 1, φ (x₂ r ξ) (x₂ r z)
        have hftc₁ := (hw₁ ξ hξ).integral_eq_sub (hu₁_int ξ hξ) (hcont₁ ξ hξ) EventuallyEq.rfl
          ⟨le_rfl, hT.le⟩ ht
        have hftc₂ := (hw₂ ξ hξ).integral_eq_sub (hu₂_int ξ hξ) (hcont₂ ξ hξ) EventuallyEq.rfl
          ⟨le_rfl, hT.le⟩ ht
        have hi : ∀ u' : ℝ → E, IntegrableOn u' (Ioo 0 T) → IntervalIntegrable u' volume 0 t :=
          fun u' hu' ↦ ((intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hu').mono_set
            (uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hT.le ▸ ht))
        have hsub_eq : x₁ t ξ - x₂ t ξ = ∫ r in (0 : ℝ)..t, (u₁' r - u₂' r) := by
          rw [intervalIntegral.integral_sub (hi u₁' (hu₁_int ξ hξ)) (hi u₂' (hu₂_int ξ hξ)),
            hftc₁, hftc₂, hinit ξ hξ]; abel
        have hpt_r : ∀ r ∈ Icc 0 t, ‖u₁' r - u₂' r‖ ≤
            (K : ℝ) * (2 * M * (((K : ℝ) * r) ^ n / (Nat.factorial n : ℝ))) := fun r hr ↦ by
          have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
          have hdiff : u₁' r - u₂' r =
              ∫ z, (φ (x₁ r ξ) (x₁ r z) - φ (x₂ r ξ) (x₂ r z)) ∂unitLabelMeasure :=
            (integral_sub (hslice_int x₁ r (hmeas₁ r hrT) (fun ζ hζ ↦ (hM r hrT ζ hζ).1) ξ hξ)
              (hslice_int x₂ r (hmeas₂ r hrT) (fun ζ hζ ↦ (hM r hrT ζ hζ).2) ξ hξ)).symm
          rw [hdiff]
          have hb := norm_integral_le_of_norm_le_const (μ := unitLabelMeasure)
            (f := fun z ↦ φ (x₁ r ξ) (x₁ r z) - φ (x₂ r ξ) (x₂ r z))
            (C := (K : ℝ) * (2 * M * (((K : ℝ) * r) ^ n / (Nat.factorial n : ℝ))))
            ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall fun z hz ↦ ?_))
          · simpa using hb
          · have hlip := hφ.dist_le_mul (x₁ r ξ, x₁ r z) (x₂ r ξ, x₂ r z)
            rw [dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hlip
            exact hlip.trans (mul_le_mul_of_nonneg_left
              (max_le (ih r hrT ξ hξ) (ih r hrT z hz)) (NNReal.coe_nonneg K))
        have hanti : ∀ r ∈ uIcc (0 : ℝ) t,
            HasDerivAt (fun s ↦ 2 * M * (((K : ℝ) * s) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)))
              ((K : ℝ) * (2 * M * (((K : ℝ) * r) ^ n / (Nat.factorial n : ℝ)))) r := fun r _ ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ (K : ℝ) * s) (K : ℝ) r := by
            simpa using (hasDerivAt_id r).const_mul (K : ℝ)
          refine (((hlin.pow (n + 1)).div_const (Nat.factorial (n + 1) : ℝ)).const_mul
            (2 * M)).congr_deriv ?_
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          simp only [Nat.add_sub_cancel]; have hnpos : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hnpos]
        calc ‖x₁ t ξ - x₂ t ξ‖
            ≤ ∫ r in (0 : ℝ)..t, ‖u₁' r - u₂' r‖ := by
              rw [hsub_eq]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
          _ ≤ ∫ r in (0 : ℝ)..t,
                (K : ℝ) * (2 * M * (((K : ℝ) * r) ^ n / (Nat.factorial n : ℝ))) :=
              intervalIntegral.integral_mono_on ht.1
                ((hi u₁' (hu₁_int ξ hξ)).sub (hi u₂' (hu₂_int ξ hξ))).norm
                (Continuous.intervalIntegrable (by fun_prop) 0 t) hpt_r
          _ = 2 * M * (((K : ℝ) * t) ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) := by
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
                (Continuous.intervalIntegrable (by fun_prop) 0 t)]
              simp [zero_pow (Nat.succ_ne_zero n)]
  intro t ht ξ hξ
  have hlim : Tendsto (fun n : ℕ ↦ 2 * M * (((K : ℝ) * t) ^ n / (Nat.factorial n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop ((K : ℝ) * t)).const_mul (2 * M)
  exact sub_eq_zero.1 (norm_le_zero_iff.1
    (ge_of_tendsto hlim (.of_forall fun n ↦ hiter n t ht ξ hξ)))

end Uniqueness

section ClassicalUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Classical uniqueness for the continuum-limit PDE under Lipschitz interaction.** -/
theorem eqOn_of_isClassicalContinuumLimitSolution {T : ℝ} {K : ℝ≥0} {φ : E → E → E}
    {x₀ : ℝ → E} {x₁ x₂ : ℝ → ℝ → E} (hφ : LipschitzWith K (uncurry φ))
    (hsol₁ : IsClassicalContinuumLimitSolution T φ x₀ x₁)
    (hsol₂ : IsClassicalContinuumLimitSolution T φ x₀ x₂)
    (hbdd₁ : ∃ M₁ : ℝ, ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x₁ t ξ‖ ≤ M₁)
    (hbdd₂ : ∃ M₂ : ℝ, ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, ‖x₂ t ξ‖ ≤ M₂) :
    ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 1, x₁ t ξ = x₂ t ξ := by
  obtain ⟨M₁, hM₁⟩ := hbdd₁; obtain ⟨M₂, hM₂⟩ := hbdd₂
  exact eqOn_of_isWeakContinuumLimitSolution hφ
    (hsol₁.isWeakContinuumLimitSolution hφ.continuous ⟨M₁, hM₁⟩)
    (hsol₂.isWeakContinuumLimitSolution hφ.continuous ⟨M₂, hM₂⟩)
    (fun t _ ↦ (hsol₁.2.1.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun t _ ↦ (hsol₂.2.1.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun ξ hξ ↦ (hsol₁.2.2.2.1 ξ hξ).continuousOn)
    (fun ξ hξ ↦ (hsol₂.2.2.2.1 ξ hξ).continuousOn)
    ⟨max M₁ M₂, fun t ht ξ hξ ↦ ⟨(hM₁ t ht ξ hξ).trans (le_max_left _ _),
      (hM₂ t ht ξ hξ).trans (le_max_right _ _)⟩⟩
    (fun ξ hξ ↦ (hsol₁.2.2.1 ξ hξ).trans (hsol₂.2.2.1 ξ hξ).symm)

end ClassicalUniqueness

/-! ### Quantile inversion, strictly positive densities, gradient potentials, and rearrangements -/

/-- Pushing `unitLabelMeasure` ($\mathcal{L}^1 \mathbin{\llcorner} [0, 1]$) forward along the
quantile pseudo-inverse $\xi \mapsto \inf\{x \in \mathbb{R} \mid F_\mu(x) \ge \xi\}$ recovers any
Borel probability measure $\mu$ on $\mathbb{R}$. -/
@[simp, grind =]
theorem map_quantile_unitLabelMeasure (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    unitLabelMeasure.map μ.quantile = μ := by
  rw [unitLabelMeasure_def, ← restrict_Ioo_eq_restrict_Icc]
  exact Measure.map_quantile_volume_Ioo μ

/-- Integrating any $\mu$-a.e. strongly measurable observable along $\mu.\mathrm{quantile}$ on
$[0, 1]$ equals its integral against $\mu$ on $\mathbb{R}$. -/
theorem integral_quantile_unitLabelMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → F} (hg : AEStronglyMeasurable g μ) :
    ∫ ξ in Icc 0 1, g (μ.quantile ξ) = ∫ x, g x ∂μ := by
  rw [← integral_unitLabelMeasure,
    ← integral_map (Measure.measurable_quantile μ).aemeasurable
      (by rwa [map_quantile_unitLabelMeasure]), map_quantile_unitLabelMeasure]

/-- If $f : \mathbb{R} \to \mathbb{R}$ is Lebesgue integrable, nonnegative almost everywhere, and
normalized to $\int_{\mathbb{R}} f(x)\,\mathrm{d}x = 1$, then
$\mu = \mathcal{L}^1.\mathrm{withDensity}(\mathrm{ofReal} \circ f)$ is a probability measure. -/
theorem isProbabilityMeasure_withDensity_of_integral_eq_one {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_nn : 0 ≤ᵐ[volume] f) (hf_norm : ∫ x, f x = 1) :
    IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := ⟨by
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, hf_norm, ENNReal.ofReal_one]⟩

/-- When a probability density $f : \mathbb{R} \to \mathbb{R}$ satisfies $f(x) > 0$ for Lebesgue
almost every $x \in \mathbb{R}$, the induced measure $\mu = f\,\mathcal{L}^1$ is a probability
measure whose CDF $F_\mu$ is continuous and strictly monotone with range $(0, 1)$, so the quantile
pseudo-inverse coincides with the true two-sided inverse of $F_\mu$ between $\mathbb{R}$ and
$(0, 1)$. -/
theorem strictMono_cdf_and_quantile_inv_of_ae_pos_density {f : ℝ → ℝ}
    (hf_int : Integrable f volume) (hf_pos : ∀ᵐ x ∂volume, 0 < f x) (hf_norm : ∫ x, f x = 1) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    IsProbabilityMeasure μ ∧ Continuous (cdf μ) ∧ StrictMono (cdf μ) ∧
      Set.range (cdf μ) = Ioo 0 1 ∧
      (∀ ξ ∈ Ioo 0 1, cdf μ (μ.quantile ξ) = ξ) ∧
      ∀ x : ℝ, μ.quantile (cdf μ x) = x := by
  intro μ
  have hf_nn : 0 ≤ᵐ[volume] f := hf_pos.mono fun _ hx ↦ hx.le
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_withDensity_of_integral_eq_one hf_int hf_nn hf_norm
  have hnoAtoms : NullSingletonClass μ :=
    ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  have hstrict : StrictMono (cdf μ) := fun a b hab ↦ by
    rw [← sub_pos,
      TauCeti.Probability.cdf_sub_cdf_eq_integral_of_eq_withDensity rfl hf_int.aemeasurable hf_nn,
      intervalIntegral.integral_of_le hab.le,
      setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_ae hf_nn) hf_int.integrableOn]
    have hvol : volume (Function.support f ∩ Ioc a b) = volume (Ioc a b) :=
      measure_congr (hf_pos.mono fun x hx ↦ by simp [Function.mem_support, hx.ne'])
    rw [hvol, Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.2 hab
  have hmem_Ioo : ∀ x : ℝ, cdf μ x ∈ Ioo 0 1 := fun x ↦
    ⟨(cdf_nonneg μ (x - 1)).trans_lt (hstrict (by linarith)),
      (hstrict (by linarith : x < x + 1)).trans_le (cdf_le_one μ (x + 1))⟩
  have hcdf_q : ∀ ξ ∈ Ioo 0 1, cdf μ (μ.quantile ξ) = ξ := fun ξ hξ ↦
    Measure.cdf_quantile μ hcont hξ.1 hξ.2
  exact ⟨hprob, hcont, hstrict,
    Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hmem_Ioo x)
      (fun ξ hξ ↦ ⟨μ.quantile ξ, hcdf_q ξ hξ⟩),
    hcdf_q, fun x ↦ Measure.quantile_cdf μ (hstrict.strictMonoOn _) (hmem_Ioo x)⟩

/-- Antiderivative potential $\Phi(z) = \int_0^z g(u)\,\mathrm{d}u$ of $g : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def interactionPotential (g : ℝ → ℝ) (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, g u

/-- Explicit interval-integral formula for `interactionPotential`. -/
theorem interactionPotential_def (g : ℝ → ℝ) (z : ℝ) :
    interactionPotential g z = ∫ u in (0 : ℝ)..z, g u := by rfl

@[simp, grind =]
theorem interactionPotential_zero (g : ℝ → ℝ) : interactionPotential g 0 = 0 := by
  simp [interactionPotential_def]

/-- Classical derivative of `interactionPotential g` for continuous $g$. -/
theorem hasDerivAt_interactionPotential {g : ℝ → ℝ} (hg : Continuous g) (z : ℝ) :
    HasDerivAt (interactionPotential g) (g z) z :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable 0 z)
    (hg.stronglyMeasurableAtFilter volume (𝓝 z)) hg.continuousAt).hasDerivAt

/-- Every continuous difference kernel $\phi(x, y) = g(x - y)$ on $\mathbb{R}$ is the derivative of
`interactionPotential g`. -/
theorem exists_gradient_potential_of_continuous_diff {g : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hg : Continuous g) (hφ : ∀ x y : ℝ, φ x y = g (x - y)) :
    (∀ z : ℝ, HasDerivAt (interactionPotential g) (g z) z) ∧
      ∀ x y : ℝ, φ x y = deriv (interactionPotential g) (x - y) :=
  ⟨hasDerivAt_interactionPotential hg, fun x y ↦ by
    rw [hφ x y, (hasDerivAt_interactionPotential hg (x - y)).deriv]⟩

/-- Two-atom probability measure $\mu = \frac{1}{3}\delta_{-1} + \frac{2}{3}\delta_1$. -/
noncomputable def twoAtomExampleMeasure : Measure ℝ :=
  (1 / 3 : ℝ≥0∞) • Measure.dirac (-1) + (2 / 3 : ℝ≥0∞) • Measure.dirac 1

/-- Explicit formula for `twoAtomExampleMeasure`. -/
theorem twoAtomExampleMeasure_def :
    twoAtomExampleMeasure =
      (1 / 3 : ℝ≥0∞) • Measure.dirac (-1) + (2 / 3 : ℝ≥0∞) • Measure.dirac 1 := by rfl

private lemma ennreal_one_third_add_two_thirds : (1 / 3 : ℝ≥0∞) + (2 / 3 : ℝ≥0∞) = 1 := by
  have h0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (3 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num, ENNReal.div_self h0 htop]

/-- `twoAtomExampleMeasure` is a Borel probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureTwoAtomExampleMeasure :
    IsProbabilityMeasure twoAtomExampleMeasure := ⟨by
  rw [twoAtomExampleMeasure_def, add_apply, smul_apply, smul_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ennreal_one_third_add_two_thirds⟩

/-- Piecewise CDF formula for `twoAtomExampleMeasure`. -/
theorem cdf_twoAtomExampleMeasure (x : ℝ) :
    cdf twoAtomExampleMeasure x = if x < -1 then 0 else if x < 1 then 1 / 3 else 1 := by
  have hmass : twoAtomExampleMeasure (Iic x) =
      if x < -1 then 0 else if x < 1 then (1 / 3 : ℝ≥0∞) else 1 := by
    rw [twoAtomExampleMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
    rcases lt_or_ge x (-1) with hx1 | hx1
    · rw [ite_eq_left hx1, indicator_of_notMem (not_le_of_gt hx1),
        indicator_of_notMem (fun h ↦ by linarith [mem_Iic.1 h])]; simp
    · rcases lt_or_ge x 1 with hx2 | hx2
      · rw [ite_eq_right (not_lt_of_ge hx1), ite_eq_left hx2,
          indicator_of_mem (mem_Iic.2 hx1), indicator_of_notMem (not_le_of_gt hx2)]; simp
      · rw [ite_eq_right (not_lt_of_ge hx1), ite_eq_right (not_lt_of_ge hx2),
          indicator_of_mem (mem_Iic.2 hx1), indicator_of_mem (mem_Iic.2 hx2)]
        simpa using ennreal_one_third_add_two_thirds
  rw [cdf_eq_real, measureReal_def, hmass]
  split_ifs
  · simp
  · rw [ENNReal.toReal_div]; norm_num
  · simp

/-- On $\xi \in (0, \frac{1}{3}]$, `twoAtomExampleMeasure.quantile ξ = -1`. -/
theorem twoAtomExampleMeasure_quantile_neg_one {ξ : ℝ} (hξ : ξ ∈ Ioc 0 (1 / 3)) :
    twoAtomExampleMeasure.quantile ξ = -1 := by
  have hset : {x : ℝ | ξ ≤ cdf twoAtomExampleMeasure x} = Ici (-1 : ℝ) := by
    ext x; simp only [mem_ofPred_eq, cdf_twoAtomExampleMeasure, mem_Ici]
    split_ifs with h1 h2
    · exact ⟨fun hle ↦ absurd (hξ.1.trans_le hle) (lt_irrefl 0),
        fun hge ↦ absurd h1 (not_lt_of_ge hge)⟩
    · exact ⟨fun _ ↦ not_lt.1 h1, fun _ ↦ hξ.2⟩
    · exact ⟨fun _ ↦ by linarith [not_lt.1 h2], fun _ ↦ hξ.2.trans (by norm_num)⟩
  rw [Measure.quantile_def, hset, csInf_Ici]

/-- On $\xi \in (\frac{1}{3}, 1]$, `twoAtomExampleMeasure.quantile ξ = 1`. -/
theorem twoAtomExampleMeasure_quantile_one {ξ : ℝ} (hξ : ξ ∈ Ioc (1 / 3) 1) :
    twoAtomExampleMeasure.quantile ξ = 1 := by
  have hset : {x : ℝ | ξ ≤ cdf twoAtomExampleMeasure x} = Ici (1 : ℝ) := by
    ext x; simp only [mem_ofPred_eq, cdf_twoAtomExampleMeasure, mem_Ici]
    split_ifs with h1 h2
    · exact ⟨fun hle ↦ by linarith [hξ.1], fun hge ↦ by linarith⟩
    · exact ⟨fun hle ↦ absurd (hξ.1.trans_le hle) (lt_irrefl _),
        fun hge ↦ absurd h2 (not_lt_of_ge hge)⟩
    · exact ⟨fun _ ↦ not_lt.1 h2, fun _ ↦ hξ.2⟩
  rw [Measure.quantile_def, hset, csInf_Ici]

/-- Non-monotone measure-preserving rearrangement $\tilde{x}(\xi) = -1$ on
$(\frac{1}{3}, \frac{2}{3}]$ and $1$ elsewhere. -/
noncomputable def twoAtomAltRearrangement (ξ : ℝ) : ℝ :=
  if ξ ∈ Ioc (1 / 3) (2 / 3) then -1 else 1

/-- Explicit conditional formula for `twoAtomAltRearrangement`. -/
theorem twoAtomAltRearrangement_def (ξ : ℝ) :
    twoAtomAltRearrangement ξ = if ξ ∈ Ioc (1 / 3) (2 / 3) then -1 else 1 := by rfl

/-- Evaluation of `twoAtomAltRearrangement` on $(\frac{1}{3}, \frac{2}{3}]$. -/
@[grind =]
theorem twoAtomAltRearrangement_of_mem {ξ : ℝ} (hξ : ξ ∈ Ioc (1 / 3) (2 / 3)) :
    twoAtomAltRearrangement ξ = -1 := by rw [twoAtomAltRearrangement_def, ite_eq_left hξ]

/-- Evaluation of `twoAtomAltRearrangement` outside $(\frac{1}{3}, \frac{2}{3}]$. -/
@[grind =]
theorem twoAtomAltRearrangement_of_notMem {ξ : ℝ} (hξ : ξ ∉ Ioc (1 / 3) (2 / 3)) :
    twoAtomAltRearrangement ξ = 1 := by rw [twoAtomAltRearrangement_def, ite_eq_right hξ]

/-- `twoAtomAltRearrangement` pushes `unitLabelMeasure` forward to `twoAtomExampleMeasure`. -/
@[simp, grind =]
theorem map_twoAtomAltRearrangement_unitLabelMeasure :
    unitLabelMeasure.map twoAtomAltRearrangement = twoAtomExampleMeasure := by
  have hm : Measurable twoAtomAltRearrangement :=
    Measurable.ite measurableSet_Ioc measurable_const measurable_const
  ext s hs
  rw [Measure.map_apply hm hs, unitLabelMeasure_def, Measure.restrict_apply (hm hs),
    twoAtomExampleMeasure_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  let A : Set ℝ := Ioc (1 / 3) (2 / 3)
  let B : Set ℝ := Icc 0 1 \ A
  have hAB_sub : A ⊆ Icc (0 : ℝ) 1 := fun ξ hξ ↦ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hvolA : volume A = (1 / 3 : ℝ≥0∞) := by
    rw [Real.volume_Ioc, show (2 / 3 : ℝ) - 1 / 3 = 1 / 3 by ring,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have h13_ne : (1 / 3 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hvolB : volume B = (2 / 3 : ℝ≥0∞) := by
    rw [measure_sdiff hAB_sub measurableSet_Ioc.nullMeasurableSet (hvolA ▸ h13_ne),
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, hvolA,
      congrArg (· - (1 / 3 : ℝ≥0∞)) ennreal_one_third_add_two_thirds.symm,
      ENNReal.add_sub_cancel_left h13_ne]
  have hsplit : twoAtomAltRearrangement ⁻¹' s ∩ Icc 0 1 =
      (twoAtomAltRearrangement ⁻¹' s ∩ A) ∪ (twoAtomAltRearrangement ⁻¹' s ∩ B) := by
    ext ξ; simp only [mem_inter_iff, mem_union, B, Set.mem_sdiff]
    exact ⟨fun ⟨hξs, hξI⟩ ↦ if hA : ξ ∈ A then Or.inl ⟨hξs, hA⟩ else Or.inr ⟨hξs, hξI, hA⟩,
      fun h ↦ h.elim (fun ⟨hξs, hA⟩ ↦ ⟨hξs, hAB_sub hA⟩) (fun ⟨hξs, hξI, _⟩ ↦ ⟨hξs, hξI⟩)⟩
  have hdisj : Disjoint (twoAtomAltRearrangement ⁻¹' s ∩ A)
      (twoAtomAltRearrangement ⁻¹' s ∩ B) := disjoint_left.2 fun _ h1 h2 ↦ h2.2.2 h1.2
  rw [hsplit, measure_union hdisj ((hm hs).inter (measurableSet_Icc.diff measurableSet_Ioc))]
  have hpartA : volume (twoAtomAltRearrangement ⁻¹' s ∩ A) =
      (1 / 3 : ℝ≥0∞) • s.indicator 1 (-1) := by
    by_cases hneg : (-1 : ℝ) ∈ s
    · rw [inter_eq_right.2 fun ξ hξ ↦ by simpa [twoAtomAltRearrangement_of_mem hξ] using hneg]
      simp [hvolA, hneg]
    · have heq : twoAtomAltRearrangement ⁻¹' s ∩ A = ∅ := eq_empty_iff_forall_notMem.2
        fun ξ ⟨hξs, hξA⟩ ↦ hneg (by simpa [twoAtomAltRearrangement_of_mem hξA] using hξs)
      simp [heq, hneg]
  have hpartB : volume (twoAtomAltRearrangement ⁻¹' s ∩ B) =
      (2 / 3 : ℝ≥0∞) • s.indicator 1 1 := by
    by_cases hpos : (1 : ℝ) ∈ s
    · rw [inter_eq_right.2 fun ξ hξ ↦ by simpa [twoAtomAltRearrangement_of_notMem hξ.2] using hpos]
      simp [hvolB, hpos]
    · have heq : twoAtomAltRearrangement ⁻¹' s ∩ B = ∅ := eq_empty_iff_forall_notMem.2
        fun ξ ⟨hξs, _, hξA⟩ ↦ hpos (by simpa [twoAtomAltRearrangement_of_notMem hξA] using hξs)
      simp [heq, hpos]
  rw [hpartA, hpartB]

/-- Pointwise non-uniqueness: `twoAtomAltRearrangement` and `twoAtomExampleMeasure.quantile` share
the same law under `unitLabelMeasure` yet disagree at $\xi = \frac{1}{6}$. -/
theorem twoAtomAltRearrangement_one_sixth_ne_quantile :
    twoAtomAltRearrangement (1 / 6) ≠ twoAtomExampleMeasure.quantile (1 / 6) := by
  have hnot : (1 / 6 : ℝ) ∉ Ioc (1 / 3) (2 / 3) := fun h ↦ by linarith [h.1]
  have hmem : (1 / 6 : ℝ) ∈ Ioc 0 (1 / 3) := ⟨by norm_num, by norm_num⟩
  rw [twoAtomAltRearrangement_of_notMem hnot, twoAtomExampleMeasure_quantile_neg_one hmem]
  norm_num

/-- `twoAtomAltRearrangement` and `twoAtomExampleMeasure.quantile` are not a.e. equal under
`unitLabelMeasure`. -/
theorem not_ae_eq_twoAtomAltRearrangement_quantile :
    ¬ (twoAtomAltRearrangement =ᵐ[unitLabelMeasure] twoAtomExampleMeasure.quantile) := by
  intro hae
  have hsub : Ioc (0 : ℝ) (1 / 3) ⊆
      {ξ : ℝ | twoAtomAltRearrangement ξ ≠ twoAtomExampleMeasure.quantile ξ} := fun ξ hξ ↦ by
    have hnot : ξ ∉ Ioc (1 / 3) (2 / 3) := fun h ↦ by linarith [hξ.2, h.1]
    rw [mem_ofPred_eq, twoAtomAltRearrangement_of_notMem hnot,
      twoAtomExampleMeasure_quantile_neg_one hξ]; norm_num
  have hvol0 : unitLabelMeasure (Ioc (0 : ℝ) (1 / 3)) = 0 := measure_mono_null hsub (ae_iff.1 hae)
  have hinter : Ioc (0 : ℝ) (1 / 3) ∩ Icc 0 1 = Ioc 0 (1 / 3) :=
    inter_eq_left.2 fun ξ hξ ↦ ⟨hξ.1.le, hξ.2.trans (by norm_num)⟩
  rw [unitLabelMeasure_def, Measure.restrict_apply measurableSet_Ioc, hinter,
    Real.volume_Ioc] at hvol0
  norm_num at hvol0

/-- Periodic label translation $\xi \mapsto \mathrm{fract}(\xi + c)$ on $[0, 1]$ modulo $1$. -/
noncomputable def unitLabelShift (c ξ : ℝ) : ℝ := Int.fract (ξ + c)

/-- Explicit fractional-part formula for `unitLabelShift`. -/
theorem unitLabelShift_def (c ξ : ℝ) : unitLabelShift c ξ = Int.fract (ξ + c) := by rfl

/-- `unitLabelShift c ξ` always lies in $[0, 1)$. -/
theorem unitLabelShift_mem_Ico (c ξ : ℝ) : unitLabelShift c ξ ∈ Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- `unitLabelShift c ξ` always lies in $[0, 1]$. -/
theorem unitLabelShift_mem_Icc (c ξ : ℝ) : unitLabelShift c ξ ∈ Icc 0 1 :=
  Ico_subset_Icc_self (unitLabelShift_mem_Ico c ξ)

@[simp, grind =]
theorem unitLabelShift_add_int_left (c : ℝ) (k : ℤ) (ξ : ℝ) :
    unitLabelShift (c + k) ξ = unitLabelShift c ξ := by
  rw [unitLabelShift_def, unitLabelShift_def, ← add_assoc, Int.fract_add_intCast]

@[simp, grind =]
theorem unitLabelShift_add_int_right (c ξ : ℝ) (k : ℤ) :
    unitLabelShift c (ξ + k) = unitLabelShift c ξ := by
  rw [unitLabelShift_def, unitLabelShift_def, add_right_comm, Int.fract_add_intCast]

/-- Measurability of `unitLabelShift c`. -/
@[fun_prop]
theorem measurable_unitLabelShift (c : ℝ) : Measurable (unitLabelShift c) :=
  (measurable_id.add_const c).fract

/-- Periodic shift `unitLabelShift c` preserves `unitLabelMeasure` for every $c \in \mathbb{R}$. -/
@[simp, grind =]
theorem map_unitLabelShift_unitLabelMeasure (c : ℝ) :
    unitLabelMeasure.map (unitLabelShift c) = unitLabelMeasure := by
  let r : ℝ := Int.fract c
  have hr0 : 0 ≤ r := Int.fract_nonneg c
  have hr1 : r < 1 := Int.fract_lt_one c
  have hshift_eq : ∀ ξ : ℝ, unitLabelShift c ξ = Int.fract (ξ + r) := fun ξ ↦ by
    rw [← Int.fract_add_floor c, unitLabelShift_add_int_left, unitLabelShift_def]
  have hf1 : ∀ ξ ∈ Ico (0 : ℝ) (1 - r), unitLabelShift c ξ = ξ + r := fun ξ hξ ↦ by
    rw [hshift_eq, Int.fract_eq_iff]; exact ⟨by linarith [hξ.1], by linarith [hξ.2], 0, by simp⟩
  have hf2 : ∀ ξ ∈ Ico (1 - r) 1, unitLabelShift c ξ = ξ + (r - 1) := fun ξ hξ ↦ by
    rw [hshift_eq, Int.fract_eq_iff]
    exact ⟨by linarith [hξ.1], by linarith [hξ.2], 1, by push_cast; ring⟩
  have hmeas : Measurable (unitLabelShift c) := measurable_unitLabelShift c
  have hIco : unitLabelMeasure = volume.restrict (Ico (0 : ℝ) 1) := by
    rw [unitLabelMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]
  ext s hs
  rw [Measure.map_apply hmeas hs, hIco, Measure.restrict_apply (hmeas hs),
    Measure.restrict_apply hs]
  have hdom_split : unitLabelShift c ⁻¹' s ∩ Ico 0 1 =
      (unitLabelShift c ⁻¹' s ∩ Ico 0 (1 - r)) ∪ (unitLabelShift c ⁻¹' s ∩ Ico (1 - r) 1) := by
    rw [← inter_union_distrib_left, Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
  have hdisj_dom : Disjoint (unitLabelShift c ⁻¹' s ∩ Ico 0 (1 - r))
      (unitLabelShift c ⁻¹' s ∩ Ico (1 - r) 1) :=
    disjoint_left.2 fun _ h1 h2 ↦ (not_le.2 h1.2.2) h2.2.1
  have hset1 : unitLabelShift c ⁻¹' s ∩ Ico 0 (1 - r) = (fun ξ ↦ ξ + r) ⁻¹' (s ∩ Ico r 1) := by
    ext ξ; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨hξs, h0, h1⟩ ↦ ⟨hf1 ξ ⟨h0, h1⟩ ▸ hξs, by linarith, by linarith⟩,
      fun ⟨hξs, h0, h1⟩ ↦ ⟨(hf1 ξ ⟨by linarith, by linarith⟩).symm ▸ hξs, by linarith, by linarith⟩⟩
  have hset2 :
      unitLabelShift c ⁻¹' s ∩ Ico (1 - r) 1 = (fun ξ ↦ ξ + (r - 1)) ⁻¹' (s ∩ Ico 0 r) := by
    ext ξ; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨hξs, h0, h1⟩ ↦ ⟨hf2 ξ ⟨h0, h1⟩ ▸ hξs, by linarith, by linarith⟩,
      fun ⟨hξs, h0, h1⟩ ↦ ⟨(hf2 ξ ⟨by linarith, by linarith⟩).symm ▸ hξs, by linarith, by linarith⟩⟩
  have hcod_split : s ∩ Ico (0 : ℝ) 1 = (s ∩ Ico r 1) ∪ (s ∩ Ico 0 r) := by
    rw [← inter_union_distrib_left, union_comm, Ico_union_Ico_eq_Ico hr0 hr1.le]
  have hdisj_cod : Disjoint (s ∩ Ico r 1) (s ∩ Ico 0 r) :=
    disjoint_left.2 fun _ h1 h2 ↦ (not_lt.2 h1.2.1) h2.2.2
  rw [hdom_split, measure_union hdisj_dom ((hmeas hs).inter measurableSet_Ico), hset1, hset2,
    measure_preimage_add_right, measure_preimage_add_right, hcod_split,
    measure_union hdisj_cod (hs.inter measurableSet_Ico)]

/-- Precomposing any measurable profile $x : \mathbb{R} \to \alpha$ with `unitLabelShift c` leaves
its pushforward law under `unitLabelMeasure` unchanged. -/
theorem map_comp_unitLabelShift_unitLabelMeasure {α : Type*} [MeasurableSpace α] {x : ℝ → α}
    (hx : Measurable x) (c : ℝ) :
    unitLabelMeasure.map (fun ξ ↦ x (unitLabelShift c ξ)) = unitLabelMeasure.map x := by
  rw [show (fun ξ ↦ x (unitLabelShift c ξ)) = x ∘ unitLabelShift c from rfl,
    ← Measure.map_map hx (measurable_unitLabelShift c), map_unitLabelShift_unitLabelMeasure]

end Papers.arxiv_2511_03833

end
