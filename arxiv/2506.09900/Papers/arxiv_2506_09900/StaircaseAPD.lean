module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankitha E Bangera, "Corrections to Friis
   noise factor formulas for cascade networks", arXiv:2506.09900 (v1),
   https://arxiv.org/abs/2506.09900v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic Staircase Avalanche Photodiode Excess Noise Factor

This module formalizes the stochastic random-process model of a multistep staircase avalanche
photodiode (APD) operated in the staircase ionization regime (`Section 3.3`, `Table 1` of
`arXiv:2506.09900v1`). In each step `x`, impact ionization occurs with probability `p x ∈ [0, 1]`
yielding stepwise gain `2`, and does not occur with probability `1 - p x` yielding stepwise
gain `1`.

## Main declarations

- `staircaseStepMeasure`: Single-step staircase APD gain distribution `Ber(2, 1, p)` on `ℝ`.
- `integral_id_staircaseStepMeasure`: First moment `⟨M_x⟩ = 1 + p_x`.
- `integral_sq_staircaseStepMeasure`: Second moment `⟨M_x^2⟩ = 1 + 3 p_x`.
- `variance_id_staircaseStepMeasure`: Stepwise gain variance `var(M_x) = p_x (1 - p_x)`.
- `staircaseStepExcessNoiseFactor`: Stepwise excess noise factor `F_x^{S-APD} = ⟨M_x^2⟩ / ⟨M_x⟩^2`.
- `staircaseStepExcessNoiseFactor_eq_closed`: Closed form `(1 + 3 p_x) / (1 + p_x)^2`.
- `staircaseStepExcessNoiseFactor_eq_one_add_prob`: Excess form `1 + p_x (1 - p_x) / (1 + p_x)^2`.
- `staircaseStepExcessNoiseFactor_eq_one_add_variance`: Variance form `1 + var(M_x) / ⟨M_x⟩^2`.
- `staircaseStepExcessNoiseFactor_eq_hasLaw_ratio`: Moment ratio `⟨M^2⟩ / ⟨M⟩^2 = F_x^{S-APD}`
  for any random variable `M` with law `staircaseStepMeasure p`.
- `staircaseStepExcessNoiseFactor_eq_one_add_hasLaw_variance`: Variance identity
  `1 + var(M) / ⟨M⟩^2 = F_x^{S-APD}` for any random variable `M` distributed as
  `staircaseStepMeasure p`.
- `one_le_staircaseStepExcessNoiseFactor`: Lower bound `1 ≤ F_x^{S-APD}`.
- `staircaseTotalExcessNoiseFactor`: Total excess noise factor `⟨M^2⟩ / ⟨M⟩^2` for `M = ∏_x M_x`.
- `staircaseTotalExcessNoiseFactor_eq_prod`: Factorization of total excess noise factor as the
  product of stepwise excess noise factors across independent steps.
- `staircaseTotalExcessNoiseFactor_eq_prod_moments`: Factorization as
  `∏_x ⟨M_x^2⟩ / ⟨M_x⟩^2`.
- `staircaseProdMeasure`: Canonical product probability measure `Measure.pi` on `Fin n → ℝ`.
- `staircaseTotalExcessNoiseFactor_pi`: Non-vacuous canonical instantiation on `Fin n → ℝ`.
- `nondegenerateTwoStage_staircase_example`: Concrete 2-step staircase APD witness with
  `p = (1/2, 1/2)`, giving stepwise factor `10 / 9` and total factor `100 / 81 > 1`.

## Source correspondence

- `Section 3.3`: `staircaseStepMeasure`, `staircaseStepExcessNoiseFactor`,
  `staircaseTotalExcessNoiseFactor`, `staircaseProdMeasure`.
- `Table 1`, basic definition `F = ⟨M^2⟩ / ⟨M⟩^2`:
  `staircaseStepExcessNoiseFactor`, `staircaseTotalExcessNoiseFactor`.
- `Table 1`, `Result 1`: `staircaseTotalExcessNoiseFactor_eq_prod`,
  `staircaseTotalExcessNoiseFactor_eq_prod_closed`,
  `staircaseTotalExcessNoiseFactor_eq_prod_moments`, `staircaseTotalExcessNoiseFactor_pi`.
- `Table 1`, `Result 2`: `staircaseStepExcessNoiseFactor_eq_closed`,
  `staircaseStepExcessNoiseFactor_eq_one_add_prob`,
  `staircaseStepExcessNoiseFactor_eq_one_add_variance`,
  `staircaseStepExcessNoiseFactor_eq_hasLaw_ratio`,
  `staircaseStepExcessNoiseFactor_eq_one_add_hasLaw_variance`,
  `one_le_staircaseStepExcessNoiseFactor`, `nondegenerateTwoStage_staircase_example`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for a boundary-condition
discrepancy in `Section 3.1`.
-/

public section

namespace Papers.arxiv_2506_09900

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-! ### Single-step staircase APD gain distribution and moments -/

/-- Single-step staircase APD random gain distribution on `ℝ` with impact ionization probability
`p ∈ [0, 1]`, assigning probability `p` to gain `2` and probability `1 - p` to gain `1`. -/
noncomputable def staircaseStepMeasure (p : unitInterval) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (2 : ℝ) (1 : ℝ) p

theorem staircaseStepMeasure_def (p : unitInterval) :
    staircaseStepMeasure p = ProbabilityTheory.bernoulliMeasure (2 : ℝ) (1 : ℝ) p := by
  simp [staircaseStepMeasure]

instance instIsProbabilityMeasureStaircaseStepMeasure (p : unitInterval) :
    IsProbabilityMeasure (staircaseStepMeasure p) := by
  rw [staircaseStepMeasure_def]
  infer_instance

@[simp]
theorem staircaseStepMeasure_zero : staircaseStepMeasure 0 = Measure.dirac 1 := by
  rw [staircaseStepMeasure_def, bernoulliMeasure_zero]

@[simp]
theorem staircaseStepMeasure_one : staircaseStepMeasure 1 = Measure.dirac 2 := by
  rw [staircaseStepMeasure_def, bernoulliMeasure_one]

/-- First moment (expected stepwise gain) `⟨M_x⟩ = 1 + p` of a single staircase APD step. -/
theorem integral_id_staircaseStepMeasure (p : unitInterval) :
    ∫ x, x ∂staircaseStepMeasure p = 1 + (p : ℝ) := by
  rw [staircaseStepMeasure_def, integral_bernoulliMeasure]
  ring

/-- Second moment `⟨M_x^2⟩ = 1 + 3 p` of a single staircase APD step. -/
theorem integral_sq_staircaseStepMeasure (p : unitInterval) :
    ∫ x, x ^ 2 ∂staircaseStepMeasure p = 1 + 3 * (p : ℝ) := by
  rw [staircaseStepMeasure_def, integral_bernoulliMeasure]
  ring

/-- Square-integrability (`L^2`) of the identity gain observable under `staircaseStepMeasure p`. -/
theorem memLp_id_staircaseStepMeasure (p : unitInterval) :
    MemLp id 2 (staircaseStepMeasure p) := by
  rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, staircaseStepMeasure_def]
  exact integrable_bernoulliMeasure (2 : ℝ) (1 : ℝ) p (fun x : ℝ ↦ x ^ 2)

/-- Variance `var(M_x) = p (1 - p)` of a single staircase APD step gain. -/
theorem variance_id_staircaseStepMeasure (p : unitInterval) :
    variance id (staircaseStepMeasure p) = (p : ℝ) * (1 - (p : ℝ)) := by
  rw [variance_eq_sub (memLp_id_staircaseStepMeasure p)]
  simp only [Pi.pow_apply, id_eq, integral_sq_staircaseStepMeasure,
    integral_id_staircaseStepMeasure]
  ring

/-! ### Stepwise staircase APD excess noise factor -/

/-- Stepwise excess noise factor `F_x^{S-APD} = ⟨M_x^2⟩ / ⟨M_x⟩^2` of a staircase APD step with
ionization probability `p ∈ [0, 1]`. -/
noncomputable def staircaseStepExcessNoiseFactor (p : unitInterval) : ℝ :=
  (∫ x, x ^ 2 ∂staircaseStepMeasure p) / (∫ x, x ∂staircaseStepMeasure p) ^ 2

theorem staircaseStepExcessNoiseFactor_def (p : unitInterval) :
    staircaseStepExcessNoiseFactor p =
      (∫ x, x ^ 2 ∂staircaseStepMeasure p) / (∫ x, x ∂staircaseStepMeasure p) ^ 2 := by
  simp [staircaseStepExcessNoiseFactor]

/-- Closed-form expression `F_x^{S-APD} = (1 + 3 p) / (1 + p)^2` for the stepwise excess noise
factor. -/
theorem staircaseStepExcessNoiseFactor_eq_closed (p : unitInterval) :
    staircaseStepExcessNoiseFactor p = (1 + 3 * (p : ℝ)) / (1 + (p : ℝ)) ^ 2 := by
  rw [staircaseStepExcessNoiseFactor_def, integral_sq_staircaseStepMeasure,
    integral_id_staircaseStepMeasure]

/-- Decomposition `F_x^{S-APD} = 1 + p (1 - p) / (1 + p)^2` of the stepwise excess noise factor. -/
theorem staircaseStepExcessNoiseFactor_eq_one_add_prob (p : unitInterval) :
    staircaseStepExcessNoiseFactor p = 1 + (p : ℝ) * (1 - (p : ℝ)) / (1 + (p : ℝ)) ^ 2 := by
  have hp : 1 + (p : ℝ) ≠ 0 := by linarith [p.2.1]
  rw [staircaseStepExcessNoiseFactor_eq_closed]
  field_simp
  ring

/-- Variance representation `F_x^{S-APD} = 1 + var(M_x) / ⟨M_x⟩^2` of the stepwise excess noise
factor. -/
theorem staircaseStepExcessNoiseFactor_eq_one_add_variance (p : unitInterval) :
    staircaseStepExcessNoiseFactor p =
      1 + variance id (staircaseStepMeasure p) / (∫ x, x ∂staircaseStepMeasure p) ^ 2 := by
  rw [staircaseStepExcessNoiseFactor_eq_one_add_prob, variance_id_staircaseStepMeasure,
    integral_id_staircaseStepMeasure]

/-- The stepwise excess noise factor of a staircase APD is always at least `1`. -/
theorem one_le_staircaseStepExcessNoiseFactor (p : unitInterval) :
    1 ≤ staircaseStepExcessNoiseFactor p := by
  rw [staircaseStepExcessNoiseFactor_eq_one_add_prob]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hp0 hp1) (sq_nonneg _))

@[simp]
theorem staircaseStepExcessNoiseFactor_zero : staircaseStepExcessNoiseFactor 0 = 1 := by
  simp [staircaseStepExcessNoiseFactor_eq_closed]

@[simp]
theorem staircaseStepExcessNoiseFactor_one : staircaseStepExcessNoiseFactor 1 = 1 := by
  rw [staircaseStepExcessNoiseFactor_eq_closed]
  norm_num

/-- Stepwise excess noise factor `⟨M^2⟩ / ⟨M⟩^2 = F_x^{S-APD}` for any random gain `M`
distributed according to `staircaseStepMeasure p`. -/
theorem staircaseStepExcessNoiseFactor_eq_hasLaw_ratio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : unitInterval} {M : Ω → ℝ}
    (hLaw : HasLaw M (staircaseStepMeasure p) P) :
    (∫ ω, M ω ^ 2 ∂P) / (∫ ω, M ω ∂P) ^ 2 = staircaseStepExcessNoiseFactor p := by
  have hComp : P[(fun z : ℝ ↦ z ^ 2) ∘ M] = ∫ z, z ^ 2 ∂staircaseStepMeasure p :=
    hLaw.integral_comp (by fun_prop)
  have h2 : ∫ ω, M ω ^ 2 ∂P = ∫ x, x ^ 2 ∂staircaseStepMeasure p := by
    simpa [Function.comp_def] using hComp
  have h1 : ∫ ω, M ω ∂P = ∫ x, x ∂staircaseStepMeasure p := hLaw.integral_eq
  rw [h2, h1, staircaseStepExcessNoiseFactor_def]

/-- Variance representation `1 + var(M) / ⟨M⟩^2 = F_x^{S-APD}` for any random gain `M`
distributed according to `staircaseStepMeasure p`. -/
theorem staircaseStepExcessNoiseFactor_eq_one_add_hasLaw_variance {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {p : unitInterval} {M : Ω → ℝ}
    (hLaw : HasLaw M (staircaseStepMeasure p) P) :
    1 + variance M P / (∫ ω, M ω ∂P) ^ 2 = staircaseStepExcessNoiseFactor p := by
  rw [hLaw.variance_eq, hLaw.integral_eq]
  exact (staircaseStepExcessNoiseFactor_eq_one_add_variance p).symm

/-! ### Multistep total excess noise factor and product factorization -/

/-- Total excess noise factor `F_{T_n}^{S-APD} = ⟨M^2⟩ / ⟨M⟩^2` of an `n`-step staircase APD
whose total random gain is the product `M(ω) = ∏_{x : Fin n} M_x(ω)` of stepwise gains. -/
noncomputable def staircaseTotalExcessNoiseFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (M : Fin n → Ω → ℝ) : ℝ :=
  (∫ ω, (∏ x : Fin n, M x ω) ^ 2 ∂P) / (∫ ω, ∏ x : Fin n, M x ω ∂P) ^ 2

theorem staircaseTotalExcessNoiseFactor_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (n : ℕ) (M : Fin n → Ω → ℝ) :
    staircaseTotalExcessNoiseFactor P n M =
      (∫ ω, (∏ x : Fin n, M x ω) ^ 2 ∂P) / (∫ ω, ∏ x : Fin n, M x ω ∂P) ^ 2 := by
  simp [staircaseTotalExcessNoiseFactor]

@[simp]
theorem staircaseTotalExcessNoiseFactor_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (M : Fin 0 → Ω → ℝ) :
    staircaseTotalExcessNoiseFactor P 0 M = 1 := by
  simp [staircaseTotalExcessNoiseFactor_def]

/-- Expected total gain `⟨∏_{x : Fin n} M_x⟩ = ∏_{x : Fin n} (1 + p_x)` for independent
staircase APD stepwise gains. -/
theorem integral_prod_gain_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : Fin n → unitInterval} {M : Fin n → Ω → ℝ}
    (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    ∫ ω, ∏ x : Fin n, M x ω ∂P = ∏ x : Fin n, (1 + (p x : ℝ)) := by
  have hMeas : ∀ x : Fin n, AEStronglyMeasurable (M x) P :=
    fun x ↦ (hLaw x).aemeasurable.aestronglyMeasurable
  rw [hIndep.integral_fun_prod_eq_prod_integral hMeas]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [(hLaw x).integral_eq, integral_id_staircaseStepMeasure]

/-- Second moment `⟨(∏_{x : Fin n} M_x)^2⟩ = ∏_{x : Fin n} (1 + 3 p_x)` of the total gain for
independent staircase APD stepwise gains. -/
theorem integral_prod_gain_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : Fin n → unitInterval} {M : Fin n → Ω → ℝ}
    (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    ∫ ω, (∏ x : Fin n, M x ω) ^ 2 ∂P = ∏ x : Fin n, (1 + 3 * (p x : ℝ)) := by
  have hpow : (fun ω ↦ (∏ x : Fin n, M x ω) ^ 2) = fun ω ↦ ∏ x : Fin n, M x ω ^ 2 :=
    funext fun ω ↦ (Finset.prod_pow Finset.univ 2 (fun x ↦ M x ω)).symm
  rw [hpow]
  have hIndepSq : iIndepFun (fun x ω ↦ (M x ω) ^ 2) P :=
    hIndep.comp (fun _ z ↦ z ^ 2) (fun _ ↦ measurable_id.pow_const 2)
  have hMeasSq : ∀ x : Fin n, AEStronglyMeasurable (fun ω ↦ (M x ω) ^ 2) P :=
    fun x ↦ ((hLaw x).aemeasurable.pow_const 2).aestronglyMeasurable
  rw [hIndepSq.integral_fun_prod_eq_prod_integral hMeasSq]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have hComp : P[(fun z : ℝ ↦ z ^ 2) ∘ M x] = ∫ z, z ^ 2 ∂staircaseStepMeasure (p x) :=
    (hLaw x).integral_comp (by fun_prop)
  simpa [Function.comp_def, integral_sq_staircaseStepMeasure] using hComp

/-- Product factorization `F_{T_n}^{S-APD} = ∏_{x : Fin n} F_x^{S-APD}` of the total excess
noise factor of an `n`-step staircase APD with independent stepwise gains. -/
theorem staircaseTotalExcessNoiseFactor_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {p : Fin n → unitInterval} {M : Fin n → Ω → ℝ}
    (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    staircaseTotalExcessNoiseFactor P n M =
      ∏ x : Fin n, staircaseStepExcessNoiseFactor (p x) := by
  rw [staircaseTotalExcessNoiseFactor_def, integral_prod_gain_sq_eq hIndep hLaw,
    integral_prod_gain_eq hIndep hLaw, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun x _ ↦
    (staircaseStepExcessNoiseFactor_eq_closed (p x)).symm

/-- Closed-form product expression `F_{T_n}^{S-APD} = ∏_{x : Fin n} (1 + 3 p_x) / (1 + p_x)^2`
for an `n`-step staircase APD with independent stepwise gains. -/
theorem staircaseTotalExcessNoiseFactor_eq_prod_closed {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : Fin n → unitInterval}
    {M : Fin n → Ω → ℝ} (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    staircaseTotalExcessNoiseFactor P n M =
      ∏ x : Fin n, (1 + 3 * (p x : ℝ)) / (1 + (p x : ℝ)) ^ 2 := by
  rw [staircaseTotalExcessNoiseFactor_eq_prod hIndep hLaw]
  refine Finset.prod_congr rfl fun x _ ↦ staircaseStepExcessNoiseFactor_eq_closed (p x)

/-- Moment-ratio product expression
`F_{T_n}^{S-APD} = ∏_{x : Fin n} ⟨M_x^2⟩ / ⟨M_x⟩^2` for an `n`-step staircase APD with
independent stepwise gains. -/
theorem staircaseTotalExcessNoiseFactor_eq_prod_moments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : Fin n → unitInterval}
    {M : Fin n → Ω → ℝ} (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    staircaseTotalExcessNoiseFactor P n M =
      ∏ x : Fin n, (∫ ω, M x ω ^ 2 ∂P) / (∫ ω, M x ω ∂P) ^ 2 := by
  rw [staircaseTotalExcessNoiseFactor_eq_prod hIndep hLaw]
  refine Finset.prod_congr rfl fun x _ ↦
    (staircaseStepExcessNoiseFactor_eq_hasLaw_ratio (hLaw x)).symm

/-- The total excess noise factor of an `n`-step staircase APD with independent stepwise gains
is at least `1`. -/
theorem one_le_staircaseTotalExcessNoiseFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} {p : Fin n → unitInterval}
    {M : Fin n → Ω → ℝ} (hIndep : iIndepFun M P)
    (hLaw : ∀ x : Fin n, HasLaw (M x) (staircaseStepMeasure (p x)) P) :
    1 ≤ staircaseTotalExcessNoiseFactor P n M := by
  rw [staircaseTotalExcessNoiseFactor_eq_prod hIndep hLaw]
  exact Finset.one_le_prod₀ fun x _ ↦ one_le_staircaseStepExcessNoiseFactor (p x)

/-! ### Canonical product probability space instantiation -/

/-- Canonical product probability measure `∏_{x : Fin n} Ber(2, 1, p_x)` on `Fin n → ℝ`
modeling an `n`-step staircase APD with independent stepwise ionization probabilities `p`. -/
noncomputable def staircaseProdMeasure (n : ℕ) (p : Fin n → unitInterval) :
    Measure (Fin n → ℝ) :=
  Measure.pi (fun x ↦ staircaseStepMeasure (p x))

theorem staircaseProdMeasure_def (n : ℕ) (p : Fin n → unitInterval) :
    staircaseProdMeasure n p = Measure.pi (fun x ↦ staircaseStepMeasure (p x)) := by
  simp [staircaseProdMeasure]

instance instIsProbabilityMeasureStaircaseProdMeasure (n : ℕ) (p : Fin n → unitInterval) :
    IsProbabilityMeasure (staircaseProdMeasure n p) := by
  rw [staircaseProdMeasure_def]
  infer_instance

/-- Coordinate projections `ω ↦ ω x` are mutually independent under `staircaseProdMeasure n p`. -/
theorem iIndepFun_eval_staircaseProdMeasure (n : ℕ) (p : Fin n → unitInterval) :
    iIndepFun (fun (x : Fin n) (ω : Fin n → ℝ) ↦ ω x) (staircaseProdMeasure n p) := by
  rw [staircaseProdMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Each coordinate projection `ω ↦ ω x` has law `staircaseStepMeasure (p x)` under
`staircaseProdMeasure n p`. -/
theorem hasLaw_eval_staircaseProdMeasure (n : ℕ) (p : Fin n → unitInterval) (x : Fin n) :
    HasLaw (fun ω : Fin n → ℝ ↦ ω x) (staircaseStepMeasure (p x))
      (staircaseProdMeasure n p) := by
  rw [staircaseProdMeasure_def]
  exact (measurePreserving_eval (fun y ↦ staircaseStepMeasure (p y)) x).hasLaw

/-- Canonical product-space instantiation of the staircase APD excess noise factorization: for
every `n : ℕ` and `p : Fin n → unitInterval`, the coordinate gain family on
`(Fin n → ℝ, staircaseProdMeasure n p)` satisfies
`F_{T_n}^{S-APD} = ∏_{x : Fin n} F_x^{S-APD}`. -/
theorem staircaseTotalExcessNoiseFactor_pi (n : ℕ) (p : Fin n → unitInterval) :
    staircaseTotalExcessNoiseFactor (staircaseProdMeasure n p) n (fun x ω ↦ ω x) =
      ∏ x : Fin n, staircaseStepExcessNoiseFactor (p x) :=
  staircaseTotalExcessNoiseFactor_eq_prod
    (iIndepFun_eval_staircaseProdMeasure n p) (hasLaw_eval_staircaseProdMeasure n p)

/-- Closed-form product expression on the canonical product probability space `Fin n → ℝ`. -/
theorem staircaseTotalExcessNoiseFactor_pi_closed (n : ℕ) (p : Fin n → unitInterval) :
    staircaseTotalExcessNoiseFactor (staircaseProdMeasure n p) n (fun x ω ↦ ω x) =
      ∏ x : Fin n, (1 + 3 * (p x : ℝ)) / (1 + (p x : ℝ)) ^ 2 :=
  staircaseTotalExcessNoiseFactor_eq_prod_closed
    (iIndepFun_eval_staircaseProdMeasure n p) (hasLaw_eval_staircaseProdMeasure n p)

/-- Non-degenerate 2-step staircase APD witness on `Fin 2 → ℝ` with uniform ionization
probability `p = (1/2, 1/2)`, giving stepwise excess noise factor `10 / 9` and total excess
noise factor `100 / 81 > 1`. -/
theorem nondegenerateTwoStage_staircase_example :
    let p : Fin 2 → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩
    staircaseStepExcessNoiseFactor (p 0) = 10 / 9 ∧
      staircaseTotalExcessNoiseFactor (staircaseProdMeasure 2 p) 2 (fun x ω ↦ ω x) =
        100 / 81 ∧
      1 < staircaseTotalExcessNoiseFactor (staircaseProdMeasure 2 p) 2 (fun x ω ↦ ω x) := by
  intro p
  have hstep : staircaseStepExcessNoiseFactor (p 0) = 10 / 9 := by
    rw [staircaseStepExcessNoiseFactor_eq_closed]
    change (1 + 3 * ((1 : ℝ) / 2)) / (1 + (1 : ℝ) / 2) ^ 2 = 10 / 9
    norm_num
  have htot :
      staircaseTotalExcessNoiseFactor (staircaseProdMeasure 2 p) 2 (fun x ω ↦ ω x) =
        100 / 81 := by
    rw [staircaseTotalExcessNoiseFactor_pi_closed]
    simp only [Fin.prod_univ_two]
    change ((1 + 3 * ((1 : ℝ) / 2)) / (1 + (1 : ℝ) / 2) ^ 2) *
      ((1 + 3 * ((1 : ℝ) / 2)) / (1 + (1 : ℝ) / 2) ^ 2) = 100 / 81
    norm_num
  refine ⟨hstep, htot, ?_⟩
  rw [htot]
  norm_num

end Papers.arxiv_2506_09900
