module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen M. McGovern, "Adaptive Step
   Selection for a Filtered Implicit Method", arXiv:2504.00405,
   https://arxiv.org/abs/2504.00405, DOI: https://doi.org/10.1007/s10915-025-02861-w. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00405.AdaptivePostFilter
public import Papers.arxiv_2504_00405.Benchmarks

/-!
# Halving-and-Doubling Adaptive Controller and Error Estimator Fidelity

Formalization of Section 4 ("Algorithm", `arXiv:2504.00405`,
`ex_article.tex`, lines 300–343, Algorithm 1:
*Halving and Doubling Adaptive Time Step*) together with embedded error estimator theory from
Section 1 (lines 85–90) of S. M. McGovern, *Adaptive Step Selection for a Filtered Implicit Method*:
the three-branch halving-and-doubling step-size controller (`StepControlAction`,
`stepControlAction`, `halvedStep`), exact acceptance and branch characterizations, the
Filtered-IE23 trial-step curvature-difference estimator formula and `k → 0` asymptotics of
`adaptiveBeta ... k / k`, unconditional inner-loop finite-halving termination on arbitrary real
Banach spaces, `O((2 k_n + k_{n-1})⁴)` embedded error estimator fidelity, and joint intended-domain
benchmark verification on the four-dimensional quasi-periodic trajectory `quasiPeriodicCurve` in
`EuclideanSpace ℝ (Fin 4)`.

## Main declarations

All declarations live in the namespace `Papers.arxiv_2504_00405`:

* **Halving-and-doubling step-size controller**: `StepControlAction`,
  `StepControlAction.IsAccepted`, `StepControlAction.isAccepted_def`,
  `StepControlAction.instDecidableIsAccepted`, `StepControlAction.not_isAccepted_halve`,
  `StepControlAction.isAccepted_acceptDouble`, `StepControlAction.isAccepted_acceptKeep`,
  `StepControlAction.isAccepted_iff_ne_halve`, `StepControlAction.not_isAccepted_iff_eq_halve`,
  `StepControlAction.nextStep`, `StepControlAction.nextStep_def`,
  `StepControlAction.nextStep_halve`, `StepControlAction.nextStep_acceptDouble`,
  `StepControlAction.nextStep_acceptKeep`, `StepControlAction.nextStep_pos`,
  `StepControlAction.nextStep_nonneg`, `StepControlAction.half_le_nextStep`,
  `StepControlAction.nextStep_le_two_mul`, `stepControlAction`, `stepControlAction_def`,
  `stepControlAction_eq_halve_iff`, `isAccepted_stepControlAction_iff`,
  `stepControlAction_eq_acceptDouble_iff`, `stepControlAction_eq_acceptKeep_iff`,
  `exists_stepControlAction_eq_acceptKeep`, `stepControlAction_trichotomy_of_pos`, `halvedStep`,
  `halvedStep_def`, `halvedStep_zero`, `halvedStep_succ`, `nextStep_halve_halvedStep`,
  `halvedStep_pos`, `halvedStep_nonneg`, `halvedStep_le_self`, `halvedStep_mem_Ioc`,
  `halvedStep_strictAnti`, `tendsto_halvedStep_zero`.
* **Filtered-IE23 trial-step estimator & Banach-space inner-loop termination**:
  `errorEstimator_filteredIE23_eq`, `adaptiveBeta_div_self`,
  `continuous_adaptiveBetaDenom_right`, `eventually_adaptiveBetaDenom_pos_nhds_zero`,
  `tendsto_adaptiveBeta_div_zero`, `tendsto_adaptiveBeta_zero`,
  `eventually_halvedStep_accepted`, `exists_halvedStep_accepted`,
  `eventually_halvedStep_accepted_of_continuousOn`, `exists_halvedStep_accepted_of_continuousOn`,
  `exists_first_halvedStep_accepted`.
* **Embedded error estimator asymptotic fidelity**: `abs_norm_sub_errorEstimator_le`,
  `norm_sub_le_errorEstimator_add`, `errorEstimator_sub_le_norm_sub`,
  `norm_sub_le_tol_mul_add_norm_sub_of_isAccepted`,
  `abs_norm_sub_errorEstimator_filteredIE23_le`, `norm_sub_le_tol_mul_add_of_isAccepted`.
* **Joint intended-domain benchmark verification on `quasiPeriodicCurve`**:
  `quasiPeriodicLipschitzConst`, `quasiPeriodicLipschitzConst_def`,
  `coe_quasiPeriodicLipschitzConst`, `quasiPeriodicLipschitzConst_pos`,
  `lipschitzWith_quasiPeriodicVecField`, `contDiff_quasiPeriodicCurve`,
  `not_periodic_quasiPeriodicCurve`, `adaptiveAlpha_quasiPeriodic_alternating`,
  `adaptiveBeta_quasiPeriodic_alternating`, `exists_quasiPeriodic_small_step`,
  `quasiPeriodic_joint_intended_domain_witness`.

## Source correspondence

* `ex_article.tex`:
  - Section 1 (`\label{sec:intro}`, lines 85–90): embedded error estimator `EST = |y^{3rd}_{n+1} -
    y^{2nd}_{n+1}|` as an estimator of the Step 2 local error (`abs_norm_sub_errorEstimator_le`,
    `norm_sub_le_errorEstimator_add`, `abs_norm_sub_errorEstimator_filteredIE23_le`,
    `norm_sub_le_tol_mul_add_of_isAccepted`).
  - Section 4 (`\label{sec:alg}`, Algorithm 1 `\label{alg:halvingdoubling}`, lines 300–343):
    halving-and-doubling controller (`StepControlAction`, `stepControlAction`, `halvedStep`),
    trial-step Filtered-IE23 estimator (`errorEstimator_filteredIE23_eq`), step-acceptance
    threshold `EST ≤ TOL * k_n` (`isAccepted_stepControlAction_iff`), and finite-halving inner-loop
    termination (`eventually_halvedStep_accepted`, `exists_halvedStep_accepted`,
    `exists_halvedStep_accepted_of_continuousOn`, `exists_first_halvedStep_accepted`).
  - Section 5.2 (*Quasi-Periodic Oscillation ODE*, lines 413–428): global Lipschitz regularity and
    joint intended-domain verification on `quasiPeriodicCurve` in `EuclideanSpace ℝ (Fin 4)`
    (`lipschitzWith_quasiPeriodicVecField`, `quasiPeriodic_joint_intended_domain_witness`).

## Formalization Notes

* Minor typographical notes in Algorithm 1 pseudocode (`ex_article.tex`, lines 322, 331, 334):
  line 322 prints `f(t_{n+1} y_{n+1})` for `f(t_{n+1}, y_{n+1})` (cf. lines 78, 124, 218); line 331
  prints `k_n = k_2 \cdot 2` for `k_n = 2 k_n` in the doubling branch (`StepControlAction.nextStep`
  at `.acceptDouble`); and `Continue` on line 334 exits the inner loop while retaining `k_n`
  (`StepControlAction.acceptKeep`). Estimator fidelity at `O((2 k_n + k_{n-1})⁴)` uses the repaired
  `k_{n-2} = k_n` order-3 condition established in `AdaptivePostFilter.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2504_00405

/-! ### Halving-and-Doubling Step-Size Controller -/

section StepController

/-- Decision of the halving-and-doubling adaptive step-size controller on a trial step:
reject and halve (`halve`), accept and double (`acceptDouble`), or accept and retain the current
step size (`acceptKeep`). -/
inductive StepControlAction where
  /-- Reject the trial step and halve the candidate step size (`k_n / 2`). -/
  | halve
  /-- Accept the trial step and double the next step size (`2 * k_n`). -/
  | acceptDouble
  /-- Accept the trial step and retain the current step size (`k_n`). -/
  | acceptKeep
  deriving DecidableEq, Repr

/-- Predicate indicating whether a `StepControlAction` accepts the current trial step and exits
the inner halving loop. -/
def StepControlAction.IsAccepted : StepControlAction → Prop
  | .halve => False
  | .acceptDouble => True
  | .acceptKeep => True

/-- Definitional unfolding of `StepControlAction.IsAccepted`. -/
lemma StepControlAction.isAccepted_def (a : StepControlAction) :
    a.IsAccepted =
      match a with
      | .halve => False
      | .acceptDouble => True
      | .acceptKeep => True := by
  cases a <;> rfl

/-- Decidability of `StepControlAction.IsAccepted`. -/
instance StepControlAction.instDecidableIsAccepted (a : StepControlAction) :
    Decidable a.IsAccepted := by
  cases a
  · exact isFalse id
  · exact isTrue trivial
  · exact isTrue trivial

@[simp] lemma StepControlAction.not_isAccepted_halve : ¬ StepControlAction.halve.IsAccepted := id
@[simp] lemma StepControlAction.isAccepted_acceptDouble :
    StepControlAction.acceptDouble.IsAccepted := trivial
@[simp] lemma StepControlAction.isAccepted_acceptKeep :
    StepControlAction.acceptKeep.IsAccepted := trivial

/-- A controller action accepts the trial step if and only if it is not `.halve`. -/
@[grind =] theorem StepControlAction.isAccepted_iff_ne_halve {a : StepControlAction} :
    a.IsAccepted ↔ a ≠ .halve := by cases a <;> simp

/-- A controller action rejects the trial step if and only if it equals `.halve`. -/
@[grind =] theorem StepControlAction.not_isAccepted_iff_eq_halve {a : StepControlAction} :
    ¬ a.IsAccepted ↔ a = .halve := by cases a <;> simp

/-- Updated time-step size produced by a `StepControlAction` from current step size `k_n`. -/
noncomputable def StepControlAction.nextStep (a : StepControlAction) (k_n : ℝ) : ℝ :=
  match a with
  | .halve => k_n / 2
  | .acceptDouble => 2 * k_n
  | .acceptKeep => k_n

/-- Definitional unfolding of `StepControlAction.nextStep`. -/
lemma StepControlAction.nextStep_def (a : StepControlAction) (k_n : ℝ) :
    a.nextStep k_n =
      match a with | .halve => k_n / 2 | .acceptDouble => 2 * k_n | .acceptKeep => k_n := rfl

@[simp, grind =] lemma StepControlAction.nextStep_halve (k_n : ℝ) :
    StepControlAction.halve.nextStep k_n = k_n / 2 := rfl
@[simp, grind =] lemma StepControlAction.nextStep_acceptDouble (k_n : ℝ) :
    StepControlAction.acceptDouble.nextStep k_n = 2 * k_n := rfl
@[simp, grind =] lemma StepControlAction.nextStep_acceptKeep (k_n : ℝ) :
    StepControlAction.acceptKeep.nextStep k_n = k_n := rfl

/-- Strict positivity preservation of `StepControlAction.nextStep` for `0 < k_n`. -/
theorem StepControlAction.nextStep_pos (a : StepControlAction) {k_n : ℝ} (hk : 0 < k_n) :
    0 < a.nextStep k_n := by
  cases a <;> dsimp [StepControlAction.nextStep] <;> positivity

/-- Nonnegativity preservation of `StepControlAction.nextStep` for `0 ≤ k_n`. -/
theorem StepControlAction.nextStep_nonneg (a : StepControlAction) {k_n : ℝ} (hk : 0 ≤ k_n) :
    0 ≤ a.nextStep k_n := by
  cases a <;> dsimp [StepControlAction.nextStep] <;> positivity

/-- Lower bound `k_n / 2 ≤ a.nextStep k_n` for `0 ≤ k_n`. -/
theorem StepControlAction.half_le_nextStep (a : StepControlAction) {k_n : ℝ} (hk : 0 ≤ k_n) :
    k_n / 2 ≤ a.nextStep k_n := by
  cases a <;> dsimp [StepControlAction.nextStep] <;> linarith

/-- Upper bound `a.nextStep k_n ≤ 2 * k_n` for `0 ≤ k_n`. -/
theorem StepControlAction.nextStep_le_two_mul (a : StepControlAction) {k_n : ℝ} (hk : 0 ≤ k_n) :
    a.nextStep k_n ≤ 2 * k_n := by
  cases a <;> dsimp [StepControlAction.nextStep] <;> linarith

/-- Halving-and-doubling step-size controller comparing the embedded error estimate `est` against
the step-scaled tolerance thresholds `tol * k_n` and `tol * k_n / 2 ^ 5`. -/
noncomputable def stepControlAction (tol k_n est : ℝ) : StepControlAction :=
  if tol * k_n < est then .halve
  else if est < tol * k_n / (2 ^ 5 : ℝ) then .acceptDouble
  else .acceptKeep

/-- Definitional unfolding of `stepControlAction`. -/
lemma stepControlAction_def (tol k_n est : ℝ) :
    stepControlAction tol k_n est =
      if tol * k_n < est then .halve
      else if est < tol * k_n / (2 ^ 5 : ℝ) then .acceptDouble
      else .acceptKeep := rfl

/-- Characterization of step rejection: `stepControlAction tol k_n est = .halve` holds if and only
if `tol * k_n < est`. -/
@[simp, grind =] theorem stepControlAction_eq_halve_iff {tol k_n est : ℝ} :
    stepControlAction tol k_n est = .halve ↔ tol * k_n < est := by
  rw [stepControlAction_def]
  split_ifs with h1 h2 <;> simp [h1]

/-- Exact acceptance guarantee: `stepControlAction tol k_n est` accepts the trial step if and only
if `est ≤ tol * k_n`. -/
@[simp, grind =] theorem isAccepted_stepControlAction_iff {tol k_n est : ℝ} :
    (stepControlAction tol k_n est).IsAccepted ↔ est ≤ tol * k_n := by
  rw [StepControlAction.isAccepted_iff_ne_halve, ne_eq, stepControlAction_eq_halve_iff, not_lt]

/-- Characterization of step doubling for nonnegative `tol` and `k_n`:
`stepControlAction tol k_n est = .acceptDouble` holds if and only if `est < tol * k_n / 32`. -/
theorem stepControlAction_eq_acceptDouble_iff {tol k_n est : ℝ}
    (htol : 0 ≤ tol) (hk : 0 ≤ k_n) :
    stepControlAction tol k_n est = .acceptDouble ↔ est < tol * k_n / 32 := by
  have hprod : 0 ≤ tol * k_n := mul_nonneg htol hk
  rw [stepControlAction_def, show (2 ^ 5 : ℝ) = 32 by norm_num]
  split_ifs with h1 h2
  · simp only [false_iff, not_lt]; linarith
  · simp [h2]
  · simp [h2]

/-- Characterization of step retention: `stepControlAction tol k_n est = .acceptKeep` holds if and
only if `tol * k_n / 32 ≤ est` and `est ≤ tol * k_n`. -/
@[simp, grind =] theorem stepControlAction_eq_acceptKeep_iff {tol k_n est : ℝ} :
    stepControlAction tol k_n est = .acceptKeep ↔
      tol * k_n / 32 ≤ est ∧ est ≤ tol * k_n := by
  rw [stepControlAction_def, show (2 ^ 5 : ℝ) = 32 by norm_num]
  split_ifs with h1 h2
  · simp only [false_iff, not_and_or, not_le]; exact Or.inr h1
  · simp only [false_iff, not_and_or, not_le]; exact Or.inl h2
  · simp only [true_iff]; exact ⟨not_lt.mp h2, not_lt.mp h1⟩

/-- Nonemptiness of the `.acceptKeep` tolerance band whenever `0 ≤ tol` and `0 ≤ k_n`. -/
theorem exists_stepControlAction_eq_acceptKeep {tol k_n : ℝ}
    (htol : 0 ≤ tol) (hk : 0 ≤ k_n) :
    ∃ est : ℝ, stepControlAction tol k_n est = .acceptKeep := by
  have hprod : 0 ≤ tol * k_n := mul_nonneg htol hk
  refine ⟨tol * k_n, stepControlAction_eq_acceptKeep_iff.mpr ⟨by linarith, le_rfl⟩⟩

/-- Explicit three-regime separation for `stepControlAction` at positive step `0 < k_n` and
positive error estimate `0 < est` as a function of user tolerance `tol`. -/
theorem stepControlAction_trichotomy_of_pos {k_n est : ℝ} (hk : 0 < k_n) (hest : 0 < est) :
    (∀ tol : ℝ, tol < est / k_n → stepControlAction tol k_n est = .halve) ∧
      (∀ tol : ℝ, est / k_n ≤ tol → tol ≤ 32 * est / k_n →
        stepControlAction tol k_n est = .acceptKeep) ∧
      (∀ tol : ℝ, 32 * est / k_n < tol → stepControlAction tol k_n est = .acceptDouble) := by
  refine ⟨fun tol hlt ↦ ?_, fun tol hlo hhi ↦ ?_, fun tol hgt ↦ ?_⟩
  · exact stepControlAction_eq_halve_iff.mpr ((lt_div_iff₀ hk).mp hlt)
  · refine stepControlAction_eq_acceptKeep_iff.mpr ⟨?_, (div_le_iff₀ hk).mp hlo⟩
    have hmul : tol * k_n ≤ 32 * est := (le_div_iff₀ hk).mp hhi
    linarith
  · have hmul : 32 * est < tol * k_n := (div_lt_iff₀ hk).mp hgt
    have htol_pos : 0 < tol := by
      have hprod_pos : 0 < tol * k_n := by linarith
      exact pos_of_mul_pos_left hprod_pos hk.le
    exact (stepControlAction_eq_acceptDouble_iff htol_pos.le hk.le).mpr (by linarith)

/-- Candidate step size `k_init / 2 ^ m` produced after `m` consecutive halvings of an initial
trial step `k_init`. -/
noncomputable def halvedStep (k_init : ℝ) (m : ℕ) : ℝ := k_init / (2 : ℝ) ^ m

/-- Definitional unfolding of `halvedStep`. -/
lemma halvedStep_def (k_init : ℝ) (m : ℕ) : halvedStep k_init m = k_init / (2 : ℝ) ^ m := rfl

@[simp, grind =] lemma halvedStep_zero (k_init : ℝ) : halvedStep k_init 0 = k_init := by
  simp [halvedStep_def]

/-- One-step halving recurrence `halvedStep k_init (m + 1) = halvedStep k_init m / 2`. -/
theorem halvedStep_succ (k_init : ℝ) (m : ℕ) :
    halvedStep k_init (m + 1) = halvedStep k_init m / 2 := by
  rw [halvedStep_def, halvedStep_def, pow_succ, div_div]

/-- Applying `StepControlAction.halve.nextStep` to `halvedStep k_init m` produces
`halvedStep k_init (m + 1)`. -/
@[grind =] theorem nextStep_halve_halvedStep (k_init : ℝ) (m : ℕ) :
    StepControlAction.halve.nextStep (halvedStep k_init m) = halvedStep k_init (m + 1) :=
  (halvedStep_succ k_init m).symm

/-- Strict positivity of `halvedStep k_init m` for `0 < k_init`. -/
theorem halvedStep_pos {k_init : ℝ} (hk : 0 < k_init) (m : ℕ) : 0 < halvedStep k_init m := by
  rw [halvedStep_def]; positivity

/-- Nonnegativity of `halvedStep k_init m` for `0 ≤ k_init`. -/
theorem halvedStep_nonneg {k_init : ℝ} (hk : 0 ≤ k_init) (m : ℕ) : 0 ≤ halvedStep k_init m := by
  rw [halvedStep_def]; positivity

/-- Monotone upper bound `halvedStep k_init m ≤ k_init` for `0 ≤ k_init`. -/
theorem halvedStep_le_self {k_init : ℝ} (hk : 0 ≤ k_init) (m : ℕ) :
    halvedStep k_init m ≤ k_init := by
  rw [halvedStep_def]; exact div_le_self hk (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Membership `halvedStep k_init m ∈ Set.Ioc 0 k_init` for `0 < k_init` and all `m : ℕ`. -/
theorem halvedStep_mem_Ioc {k_init : ℝ} (hk : 0 < k_init) (m : ℕ) :
    halvedStep k_init m ∈ Set.Ioc 0 k_init :=
  ⟨halvedStep_pos hk m, halvedStep_le_self hk.le m⟩

/-- Strict antitone decrease of `halvedStep k_init` for `0 < k_init`. -/
theorem halvedStep_strictAnti {k_init : ℝ} (hk : 0 < k_init) : StrictAnti (halvedStep k_init) := by
  refine strictAnti_nat_of_succ_lt fun m ↦ ?_
  rw [halvedStep_succ]; linarith [halvedStep_pos hk m]

/-- Geometric convergence `halvedStep k_init m → 0` as `m → ∞`. -/
theorem tendsto_halvedStep_zero (k_init : ℝ) :
    Filter.Tendsto (halvedStep k_init) Filter.atTop (nhds 0) := by
  have heq : halvedStep k_init = fun m : ℕ ↦ k_init * ((1 / 2 : ℝ) ^ m) := by
    ext m; rw [halvedStep_def, one_div, inv_pow, div_eq_mul_inv]
  rw [heq, show (0 : ℝ) = k_init * 0 by ring]
  exact tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end StepController

/-! ### Trial-Step Estimator Formula and Banach-Space Inner-Loop Termination -/

section InnerLoopTermination

section NormedSpaceEstimator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Closed-form Filtered-IE23 trial-step error estimator identity:
`errorEstimator y_2nd (postFilter (adaptiveBeta ...) ... y_2nd) =
|adaptiveBeta ...| * ‖κ_n - κ_{n-1}‖`. -/
theorem errorEstimator_filteredIE23_eq (k_nm3 k_nm2 k_nm1 k_n : ℝ)
    (y_nm2 y_nm1 y_n y_2nd : E) :
    errorEstimator y_2nd
        (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
          y_nm2 y_nm1 y_n y_2nd) =
      |adaptiveBeta k_nm3 k_nm2 k_nm1 k_n| *
        ‖discreteCurvature k_nm1 k_n y_nm1 y_n y_2nd -
          discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n‖ :=
  errorEstimator_postFilter_eq (adaptiveBeta k_nm3 k_nm2 k_nm1 k_n) k_nm2 k_nm1 k_n
    y_nm2 y_nm1 y_n y_2nd

private lemma norm_discreteCurvature_le_of_pos {k_nm1 k : ℝ}
    (hk_nm1 : 0 < k_nm1) (hk : 0 < k) (y_nm1 y_n y_2nd : E) :
    ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd‖ ≤
      2 * ‖y_2nd - y_n‖ + 2 * ‖y_nm1 - y_n‖ := by
  have hsum_pos : 0 < k + k_nm1 := by positivity
  have hdiff : discreteCurvature k_nm1 k y_nm1 y_n y_2nd =
      ((2 * k_nm1) / (k + k_nm1)) • (y_2nd - y_n) +
        ((2 * k) / (k + k_nm1)) • (y_nm1 - y_n) := by
    have hc := discreteCurvature_const hsum_pos.ne' y_n
    have hsub := discreteCurvature_sub k_nm1 k y_nm1 y_n y_2nd y_n y_n y_n
    rw [hc, sub_zero, sub_self, discreteCurvature_def, smul_zero, sub_zero] at hsub
    exact hsub.symm
  have hc1_nonneg : 0 ≤ (2 * k_nm1) / (k + k_nm1) := by positivity
  have hc2_nonneg : 0 ≤ (2 * k) / (k + k_nm1) := by positivity
  have hc1_le : (2 * k_nm1) / (k + k_nm1) ≤ 2 := by
    rw [div_le_iff₀ hsum_pos]; linarith
  have hc2_le : (2 * k) / (k + k_nm1) ≤ 2 := by
    rw [div_le_iff₀ hsum_pos]; linarith
  calc ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd‖
      ≤ ‖((2 * k_nm1) / (k + k_nm1)) • (y_2nd - y_n)‖ +
          ‖((2 * k) / (k + k_nm1)) • (y_nm1 - y_n)‖ := by
          rw [hdiff]; exact norm_add_le _ _
    _ = ((2 * k_nm1) / (k + k_nm1)) * ‖y_2nd - y_n‖ +
          ((2 * k) / (k + k_nm1)) * ‖y_nm1 - y_n‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc1_nonneg,
            abs_of_nonneg hc2_nonneg]
    _ ≤ 2 * ‖y_2nd - y_n‖ + 2 * ‖y_nm1 - y_n‖ := by gcongr

end NormedSpaceEstimator

section BetaAsymptotics

/-- Singularity-free quotient identity for `adaptiveBeta k_nm3 k_nm2 k_nm1 k / k` valid for all
real `k` (including `k = 0`). -/
theorem adaptiveBeta_div_self (k_nm3 k_nm2 k_nm1 k : ℝ) :
    adaptiveBeta k_nm3 k_nm2 k_nm1 k / k =
      (-k * (k_nm1 + k) * (k_nm2 + 2 * (k_nm1 + k))) /
        adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [adaptiveBeta_def, adaptiveBetaNum_def, div_div, mul_comm _ k,
      show -k ^ 2 * (k_nm1 + k) * (k_nm2 + 2 * (k_nm1 + k)) =
        k * (-k * (k_nm1 + k) * (k_nm2 + 2 * (k_nm1 + k))) by ring,
      mul_div_mul_left _ _ hk]

/-- Continuity of `k ↦ adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k`. -/
theorem continuous_adaptiveBetaDenom_right (k_nm3 k_nm2 k_nm1 : ℝ) :
    Continuous (adaptiveBetaDenom k_nm3 k_nm2 k_nm1) := by
  have heq : adaptiveBetaDenom k_nm3 k_nm2 k_nm1 = fun k : ℝ ↦
      2 * k_nm1 * (2 * (k_nm1 + k) * k_nm2 ^ 2 +
        (k_nm1 ^ 2 - 5 * k * k_nm1 - 7 * k ^ 2) * k_nm2 +
        3 * k_nm3 * (k_nm2 - k) * (k_nm1 + k) - 2 * k_nm1 * k * (k_nm1 + k)) :=
    funext (adaptiveBetaDenom_def k_nm3 k_nm2 k_nm1)
  rw [heq]
  fun_prop

/-- For positive history steps `0 < k_nm3`, `0 < k_nm2`, `0 < k_nm1`, `adaptiveBetaDenom` is
strictly positive on a neighborhood of `k = 0`. -/
theorem eventually_adaptiveBetaDenom_pos_nhds_zero {k_nm3 k_nm2 k_nm1 : ℝ}
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) :
    ∀ᶠ k : ℝ in nhds 0, 0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k :=
  ((continuous_adaptiveBetaDenom_right k_nm3 k_nm2 k_nm1).tendsto 0).eventually
    (lt_mem_nhds (adaptiveBetaDenom_zero_right_pos hk_nm3 hk_nm2 hk_nm1))

/-- Superlinear `O(k ^ 2)` vanishing of `adaptiveBeta`: for positive history step sizes
`0 < k_nm3`, `0 < k_nm2`, `0 < k_nm1`, the ratio `adaptiveBeta k_nm3 k_nm2 k_nm1 k / k` tends to
`0` as `k → 0`. -/
theorem tendsto_adaptiveBeta_div_zero {k_nm3 k_nm2 k_nm1 : ℝ}
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) :
    Filter.Tendsto (fun k : ℝ ↦ adaptiveBeta k_nm3 k_nm2 k_nm1 k / k) (nhds 0) (nhds 0) := by
  have heq : (fun k : ℝ ↦ adaptiveBeta k_nm3 k_nm2 k_nm1 k / k) =
      fun k : ℝ ↦ (-k * (k_nm1 + k) * (k_nm2 + 2 * (k_nm1 + k))) /
        adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k :=
    funext (adaptiveBeta_div_self k_nm3 k_nm2 k_nm1)
  have hnum_cont : Continuous (fun k : ℝ ↦ -k * (k_nm1 + k) * (k_nm2 + 2 * (k_nm1 + k))) := by
    fun_prop
  have hden_ne : adaptiveBetaDenom k_nm3 k_nm2 k_nm1 0 ≠ 0 :=
    (adaptiveBetaDenom_zero_right_pos hk_nm3 hk_nm2 hk_nm1).ne'
  have hcont_at : ContinuousAt
      (fun k : ℝ ↦ (-k * (k_nm1 + k) * (k_nm2 + 2 * (k_nm1 + k))) /
        adaptiveBetaDenom k_nm3 k_nm2 k_nm1 k) 0 :=
    hnum_cont.continuousAt.div
      (continuous_adaptiveBetaDenom_right k_nm3 k_nm2 k_nm1).continuousAt hden_ne
  have hz : (-0 * (k_nm1 + 0) * (k_nm2 + 2 * (k_nm1 + 0))) /
      adaptiveBetaDenom k_nm3 k_nm2 k_nm1 0 = 0 := by ring
  have ht := hcont_at.tendsto
  rw [hz] at ht
  rwa [heq]

/-- Vanishing of `adaptiveBeta k_nm3 k_nm2 k_nm1 k` as `k → 0` for positive history steps. -/
theorem tendsto_adaptiveBeta_zero {k_nm3 k_nm2 k_nm1 : ℝ}
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) :
    Filter.Tendsto (adaptiveBeta k_nm3 k_nm2 k_nm1) (nhds 0) (nhds 0) := by
  have hmul := (tendsto_adaptiveBeta_div_zero hk_nm3 hk_nm2 hk_nm1).mul (continuous_id'.tendsto 0)
  rw [mul_zero] at hmul
  refine hmul.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · exact div_mul_cancel₀ _ hk

end BetaAsymptotics

section BanachTermination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sub_yn_of_trial_step
    {f : ℝ → E → E} {t_n k_init k_nm2 k_nm1 k M_f : ℝ} {L : NNReal} {y_nm2 y_nm1 y_n y_2nd : E}
    (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1) (hk_mem : k ∈ Set.Ioc 0 k_init)
    (hkL : k * (L : ℝ) < 1 / 2) (hf_lip : LipschitzWith L (f (t_n + k)))
    (hf_bound : ‖f (t_n + k) y_n‖ ≤ M_f)
    (hstep : IsImplicitEulerStep f (t_n + k) k
      (preFilter (adaptiveAlpha k_nm2 k_nm1 k) k_nm2 k_nm1 y_nm2 y_nm1 y_n) y_2nd) :
    ‖y_2nd - y_n‖ ≤
      adaptiveAlpha k_nm2 k_nm1 k_init *
        ‖discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n‖ + 2 * k_init * M_f := by
  have hk_pos : 0 < k := hk_mem.1
  have hk_le : k ≤ k_init := hk_mem.2
  have hk_abs : |k| * (L : ℝ) < 1 := by rw [abs_of_pos hk_pos]; linarith
  have hstab := norm_sub_of_isImplicitEulerStep hf_lip hk_abs hstep y_n
  rw [abs_of_pos hk_pos] at hstab
  have hinv_le : (1 - k * (L : ℝ))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hα_nonneg : 0 ≤ adaptiveAlpha k_nm2 k_nm1 k := adaptiveAlpha_nonneg hk_nm2.le hk_nm1.le
  have hα_le : adaptiveAlpha k_nm2 k_nm1 k ≤ adaptiveAlpha k_nm2 k_nm1 k_init := by
    rw [adaptiveAlpha_def, adaptiveAlpha_def]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hk_pos.le hk_le 2) (by positivity)
  let κ_prev : E := discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n
  have hyn_sub : y_n - preFilter (adaptiveAlpha k_nm2 k_nm1 k) k_nm2 k_nm1 y_nm2 y_nm1 y_n =
      (adaptiveAlpha k_nm2 k_nm1 k / 2) • κ_prev := by rw [preFilter_def, sub_sub_cancel]
  have hres_le :
      ‖y_n - preFilter (adaptiveAlpha k_nm2 k_nm1 k) k_nm2 k_nm1 y_nm2 y_nm1 y_n -
          k • f (t_n + k) y_n‖ ≤
        (adaptiveAlpha k_nm2 k_nm1 k_init / 2) * ‖κ_prev‖ + k_init * M_f := by
    calc ‖y_n - preFilter (adaptiveAlpha k_nm2 k_nm1 k) k_nm2 k_nm1 y_nm2 y_nm1 y_n -
            k • f (t_n + k) y_n‖
        ≤ ‖(adaptiveAlpha k_nm2 k_nm1 k / 2) • κ_prev‖ + ‖k • f (t_n + k) y_n‖ := by
            rw [hyn_sub]; exact norm_sub_le _ _
      _ = (adaptiveAlpha k_nm2 k_nm1 k / 2) * ‖κ_prev‖ + k * ‖f (t_n + k) y_n‖ := by
            simp only [norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (div_nonneg hα_nonneg zero_le_two), abs_of_pos hk_pos]
      _ ≤ (adaptiveAlpha k_nm2 k_nm1 k_init / 2) * ‖κ_prev‖ + k_init * M_f := by
            refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) ?_
            exact mul_le_mul hk_le hf_bound (norm_nonneg _) (hk_pos.le.trans hk_le)
  calc ‖y_2nd - y_n‖
      ≤ (1 - k * (L : ℝ))⁻¹ *
          ‖y_n - preFilter (adaptiveAlpha k_nm2 k_nm1 k) k_nm2 k_nm1 y_nm2 y_nm1 y_n -
            k • f (t_n + k) y_n‖ := hstab
    _ ≤ 2 * ((adaptiveAlpha k_nm2 k_nm1 k_init / 2) * ‖κ_prev‖ + k_init * M_f) :=
        mul_le_mul hinv_le hres_le (norm_nonneg _) (by norm_num)
    _ = adaptiveAlpha k_nm2 k_nm1 k_init * ‖κ_prev‖ + 2 * k_init * M_f := by ring

variable [CompleteSpace E]

/-- Unconditional Banach-space asymptotic acceptance theorem for the halving-and-doubling inner
loop: for any tolerance `0 < tol`, initial trial step `0 < k_init`, positive history steps
`0 < k_nm3`, `0 < k_nm2`, `0 < k_nm1`, arbitrary history vectors `y_nm2 y_nm1 y_n : E`, uniform
Lipschitz constant `L` on `(0, k_init]`, and local vector-field bound `‖f (t_n + k) y_n‖ ≤ M_f` on
`(0, k_init]`, all sufficiently large halving counts `m` yield a uniquely solvable, strictly
well-defined, accepted Filtered-IE23 trial step. -/
theorem eventually_halvedStep_accepted
    {f : ℝ → E → E} {tol k_init t_n k_nm3 k_nm2 k_nm1 M_f : ℝ} {L : NNReal}
    (y_nm2 y_nm1 y_n : E)
    (htol : 0 < tol) (hk_init : 0 < k_init)
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1)
    (hf_lip : ∀ k ∈ Set.Ioc 0 k_init, LipschitzWith L (f (t_n + k)))
    (hf_bound : ∀ k ∈ Set.Ioc 0 k_init, ‖f (t_n + k) y_n‖ ≤ M_f) :
    ∀ᶠ m : ℕ in Filter.atTop,
      halvedStep k_init m ∈ Set.Ioc 0 k_init ∧
      halvedStep k_init m * (L : ℝ) < 1 ∧
      0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 (halvedStep k_init m) ∧
      ∃! y_2nd : E,
        IsImplicitEulerStep f (t_n + halvedStep k_init m) (halvedStep k_init m)
          (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init m)) k_nm2 k_nm1
            y_nm2 y_nm1 y_n) y_2nd ∧
        (stepControlAction tol (halvedStep k_init m)
          (errorEstimator y_2nd
            (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init m))
              k_nm2 k_nm1 (halvedStep k_init m) y_nm2 y_nm1 y_n y_2nd))).IsAccepted := by
  have hM_nonneg : 0 ≤ M_f :=
    (norm_nonneg _).trans (hf_bound k_init ⟨hk_init, le_rfl⟩)
  let κ_prev : E := discreteCurvature k_nm2 k_nm1 y_nm2 y_nm1 y_n
  let C_y : ℝ := adaptiveAlpha k_nm2 k_nm1 k_init * ‖κ_prev‖ + 2 * k_init * M_f
  let M_curv : ℝ := 2 * C_y + 2 * ‖y_nm1 - y_n‖ + ‖κ_prev‖
  have htend_k := tendsto_halvedStep_zero k_init
  have hev_L : ∀ᶠ m : ℕ in Filter.atTop, halvedStep k_init m * (L : ℝ) < 1 / 2 := by
    have ht : Filter.Tendsto (fun m : ℕ ↦ halvedStep k_init m * (L : ℝ))
        Filter.atTop (nhds 0) := by
      simpa using htend_k.mul_const (L : ℝ)
    exact ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_denom : ∀ᶠ m : ℕ in Filter.atTop,
      0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 (halvedStep k_init m) :=
    htend_k.eventually (eventually_adaptiveBetaDenom_pos_nhds_zero hk_nm3 hk_nm2 hk_nm1)
  have hev_beta : ∀ᶠ m : ℕ in Filter.atTop,
      |adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init m) / halvedStep k_init m| *
        (M_curv + 1) < tol := by
    have ht_ratio :=
      ((tendsto_adaptiveBeta_div_zero hk_nm3 hk_nm2 hk_nm1).comp htend_k).abs.mul_const
        (M_curv + 1)
    simp only [Function.comp_def, abs_zero, zero_mul] at ht_ratio
    exact ht_ratio.eventually (gt_mem_nhds htol)
  filter_upwards [hev_L, hev_denom, hev_beta] with m hmL hmden hmbeta
  let k : ℝ := halvedStep k_init m
  have hk_mem : k ∈ Set.Ioc 0 k_init := halvedStep_mem_Ioc hk_init m
  have hk_pos : 0 < k := hk_mem.1
  have hkL1 : k * (L : ℝ) < 1 := by linarith
  have hk_abs : |k| * (L : ℝ) < 1 := by rwa [abs_of_pos hk_pos]
  refine ⟨hk_mem, hkL1, hmden, ?_⟩
  obtain ⟨y_2nd, hstep, huniq⟩ := existsUnique_isImplicitEulerStep (hf_lip k hk_mem) hk_abs
    (preFilter (adaptiveAlpha k_nm2 k_nm1 k) k_nm2 k_nm1 y_nm2 y_nm1 y_n)
  refine ⟨y_2nd, ⟨hstep, ?_⟩, fun z hz ↦ huniq z hz.1⟩
  rw [isAccepted_stepControlAction_iff, errorEstimator_filteredIE23_eq]
  have hy_diff : ‖y_2nd - y_n‖ ≤ C_y :=
    norm_sub_yn_of_trial_step hk_nm2 hk_nm1 hk_mem hmL (hf_lip k hk_mem)
      (hf_bound k hk_mem) hstep
  have hcurv_bound :
      ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd - κ_prev‖ ≤ M_curv := by
    calc ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd - κ_prev‖
        ≤ ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd‖ + ‖κ_prev‖ := norm_sub_le _ _
      _ ≤ (2 * ‖y_2nd - y_n‖ + 2 * ‖y_nm1 - y_n‖) + ‖κ_prev‖ := by
            gcongr; exact norm_discreteCurvature_le_of_pos hk_nm1 hk_pos y_nm1 y_n y_2nd
      _ ≤ (2 * C_y + 2 * ‖y_nm1 - y_n‖) + ‖κ_prev‖ := by gcongr
  have hcurv_le_succ :
      ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd - κ_prev‖ ≤ M_curv + 1 :=
    hcurv_bound.trans (by linarith)
  have hbeta_eq : |adaptiveBeta k_nm3 k_nm2 k_nm1 k| =
      |adaptiveBeta k_nm3 k_nm2 k_nm1 k / k| * k := by
    rw [abs_div, abs_of_pos hk_pos, div_mul_cancel₀ _ hk_pos.ne']
  calc |adaptiveBeta k_nm3 k_nm2 k_nm1 k| *
          ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd - κ_prev‖
      = (|adaptiveBeta k_nm3 k_nm2 k_nm1 k / k| *
          ‖discreteCurvature k_nm1 k y_nm1 y_n y_2nd - κ_prev‖) * k := by
          rw [hbeta_eq]; ring
    _ ≤ (|adaptiveBeta k_nm3 k_nm2 k_nm1 k / k| * (M_curv + 1)) * k := by gcongr
    _ ≤ tol * k := mul_le_mul_of_nonneg_right hmbeta.le hk_pos.le

/-- Finite-halving termination theorem for the Filtered-IE23 halving-and-doubling inner loop on
arbitrary real Banach spaces: under local Lipschitz and vector-field boundedness on `(0, k_init]`,
there exists a finite halving count `m : ℕ` at which the trial step is uniquely solvable, has
strictly positive post-filter denominator, and is accepted by `stepControlAction`. -/
theorem exists_halvedStep_accepted
    {f : ℝ → E → E} {tol k_init t_n k_nm3 k_nm2 k_nm1 M_f : ℝ} {L : NNReal} (y_nm2 y_nm1 y_n : E)
    (htol : 0 < tol) (hk_init : 0 < k_init)
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1)
    (hf_lip : ∀ k ∈ Set.Ioc 0 k_init, LipschitzWith L (f (t_n + k)))
    (hf_bound : ∀ k ∈ Set.Ioc 0 k_init, ‖f (t_n + k) y_n‖ ≤ M_f) :
    ∃ m : ℕ, halvedStep k_init m ∈ Set.Ioc 0 k_init ∧ halvedStep k_init m * (L : ℝ) < 1 ∧
      0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 (halvedStep k_init m) ∧
      ∃! y_2nd : E,
        IsImplicitEulerStep f (t_n + halvedStep k_init m) (halvedStep k_init m)
          (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init m)) k_nm2 k_nm1
            y_nm2 y_nm1 y_n) y_2nd ∧
        (stepControlAction tol (halvedStep k_init m)
          (errorEstimator y_2nd (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init m))
            k_nm2 k_nm1 (halvedStep k_init m) y_nm2 y_nm1 y_n y_2nd))).IsAccepted :=
  (eventually_halvedStep_accepted y_nm2 y_nm1 y_n htol hk_init hk_nm3 hk_nm2 hk_nm1
    hf_lip hf_bound).exists

/-- Continuity-based Banach-space asymptotic acceptance corollary: replacing an explicit bound
`M_f` by `ContinuousOn (fun s ↦ f s y_n) (Set.Icc t_n (t_n + k_init))` ensures eventual step
acceptance via compactness of `[t_n, t_n + k_init]`. -/
theorem eventually_halvedStep_accepted_of_continuousOn
    {f : ℝ → E → E} {tol k_init t_n k_nm3 k_nm2 k_nm1 : ℝ} {L : NNReal} (y_nm2 y_nm1 y_n : E)
    (htol : 0 < tol) (hk_init : 0 < k_init)
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1)
    (hf_lip : ∀ k ∈ Set.Ioc 0 k_init, LipschitzWith L (f (t_n + k)))
    (hf_cont : ContinuousOn (fun s ↦ f s y_n) (Set.Icc t_n (t_n + k_init))) :
    ∀ᶠ m : ℕ in Filter.atTop,
      halvedStep k_init m ∈ Set.Ioc 0 k_init ∧ halvedStep k_init m * (L : ℝ) < 1 ∧
      0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 (halvedStep k_init m) ∧
      ∃! y_2nd : E,
        IsImplicitEulerStep f (t_n + halvedStep k_init m) (halvedStep k_init m)
          (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init m)) k_nm2 k_nm1
            y_nm2 y_nm1 y_n) y_2nd ∧
        (stepControlAction tol (halvedStep k_init m)
          (errorEstimator y_2nd (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init m))
            k_nm2 k_nm1 (halvedStep k_init m) y_nm2 y_nm1 y_n y_2nd))).IsAccepted := by
  obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  refine eventually_halvedStep_accepted y_nm2 y_nm1 y_n htol hk_init hk_nm3 hk_nm2 hk_nm1
    hf_lip fun k hk ↦ hM_f (t_n + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩

/-- Continuity-based Banach-space finite-halving termination corollary assuming
`ContinuousOn (fun s ↦ f s y_n) (Set.Icc t_n (t_n + k_init))`. -/
theorem exists_halvedStep_accepted_of_continuousOn
    {f : ℝ → E → E} {tol k_init t_n k_nm3 k_nm2 k_nm1 : ℝ} {L : NNReal} (y_nm2 y_nm1 y_n : E)
    (htol : 0 < tol) (hk_init : 0 < k_init)
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1)
    (hf_lip : ∀ k ∈ Set.Ioc 0 k_init, LipschitzWith L (f (t_n + k)))
    (hf_cont : ContinuousOn (fun s ↦ f s y_n) (Set.Icc t_n (t_n + k_init))) :
    ∃ m : ℕ, halvedStep k_init m ∈ Set.Ioc 0 k_init ∧ halvedStep k_init m * (L : ℝ) < 1 ∧
      0 < adaptiveBetaDenom k_nm3 k_nm2 k_nm1 (halvedStep k_init m) ∧
      ∃! y_2nd : E,
        IsImplicitEulerStep f (t_n + halvedStep k_init m) (halvedStep k_init m)
          (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init m)) k_nm2 k_nm1
            y_nm2 y_nm1 y_n) y_2nd ∧
        (stepControlAction tol (halvedStep k_init m)
          (errorEstimator y_2nd (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init m))
            k_nm2 k_nm1 (halvedStep k_init m) y_nm2 y_nm1 y_n y_2nd))).IsAccepted :=
  (eventually_halvedStep_accepted_of_continuousOn y_nm2 y_nm1 y_n htol hk_init
    hk_nm3 hk_nm2 hk_nm1 hf_lip hf_cont).exists

/-- Exact inner-loop execution trace when `k_init * L < 1`: there exists a unique minimal halving
index `m : ℕ` at which the Filtered-IE23 trial step is accepted, while every earlier iteration
`j < m` triggers `.halve` and updates the step size from `halvedStep k_init j` to
`halvedStep k_init (j + 1)`. -/
theorem exists_first_halvedStep_accepted
    {f : ℝ → E → E} {tol k_init t_n k_nm3 k_nm2 k_nm1 M_f : ℝ} {L : NNReal} (y_nm2 y_nm1 y_n : E)
    (htol : 0 < tol) (hk_init : 0 < k_init) (hk_init_L : k_init * (L : ℝ) < 1)
    (hk_nm3 : 0 < k_nm3) (hk_nm2 : 0 < k_nm2) (hk_nm1 : 0 < k_nm1)
    (hf_lip : ∀ k ∈ Set.Ioc 0 k_init, LipschitzWith L (f (t_n + k)))
    (hf_bound : ∀ k ∈ Set.Ioc 0 k_init, ‖f (t_n + k) y_n‖ ≤ M_f) :
    ∃ m : ℕ,
      (∃! y_2nd : E,
        IsImplicitEulerStep f (t_n + halvedStep k_init m) (halvedStep k_init m)
          (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init m)) k_nm2 k_nm1
            y_nm2 y_nm1 y_n) y_2nd ∧
        (stepControlAction tol (halvedStep k_init m)
          (errorEstimator y_2nd (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init m))
            k_nm2 k_nm1 (halvedStep k_init m) y_nm2 y_nm1 y_n y_2nd))).IsAccepted) ∧
      ∀ j < m, ∀ y_j : E,
        IsImplicitEulerStep f (t_n + halvedStep k_init j) (halvedStep k_init j)
          (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init j)) k_nm2 k_nm1
            y_nm2 y_nm1 y_n) y_j →
        stepControlAction tol (halvedStep k_init j)
          (errorEstimator y_j (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init j))
            k_nm2 k_nm1 (halvedStep k_init j) y_nm2 y_nm1 y_n y_j)) = .halve ∧
        StepControlAction.halve.nextStep (halvedStep k_init j) = halvedStep k_init (j + 1) := by
  classical
  have hex : ∃ n : ℕ, ∃! y_2nd : E,
      IsImplicitEulerStep f (t_n + halvedStep k_init n) (halvedStep k_init n)
        (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init n)) k_nm2 k_nm1
          y_nm2 y_nm1 y_n) y_2nd ∧
      (stepControlAction tol (halvedStep k_init n)
        (errorEstimator y_2nd (postFilter (adaptiveBeta k_nm3 k_nm2 k_nm1 (halvedStep k_init n))
          k_nm2 k_nm1 (halvedStep k_init n) y_nm2 y_nm1 y_n y_2nd))).IsAccepted := by
    obtain ⟨n, _, _, _, hn⟩ := exists_halvedStep_accepted y_nm2 y_nm1 y_n htol hk_init
      hk_nm3 hk_nm2 hk_nm1 hf_lip hf_bound
    exact ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj y_j hy_j ↦ ⟨?_, nextStep_halve_halvedStep _ _⟩⟩
  rw [← StepControlAction.not_isAccepted_iff_eq_halve]
  intro hacc
  have hj_mem : halvedStep k_init j ∈ Set.Ioc 0 k_init := halvedStep_mem_Ioc hk_init j
  have hj_abs : |halvedStep k_init j| * (L : ℝ) < 1 := by
    rw [abs_of_pos hj_mem.1]
    exact (mul_le_mul_of_nonneg_right hj_mem.2 (NNReal.coe_nonneg L)).trans_lt hk_init_L
  obtain ⟨_, _, huniq⟩ := existsUnique_isImplicitEulerStep (hf_lip _ hj_mem) hj_abs
    (preFilter (adaptiveAlpha k_nm2 k_nm1 (halvedStep k_init j)) k_nm2 k_nm1 y_nm2 y_nm1 y_n)
  exact Nat.find_min hex hj
    ⟨y_j, ⟨hy_j, hacc⟩, fun z hz ↦ (huniq z hz.1).trans (huniq y_j hy_j).symm⟩

end BanachTermination

end InnerLoopTermination

/-! ### Embedded Error Estimator Asymptotic Fidelity -/

section EstimatorFidelity

section SeminormedBounds

variable {E : Type*} [SeminormedAddCommGroup E]

/-- General reverse-triangle fidelity bound for the embedded error estimator:
`|‖y_2nd - y_exact‖ - errorEstimator y_2nd y_3rd| ≤ ‖y_3rd - y_exact‖`. -/
theorem abs_norm_sub_errorEstimator_le (y_2nd y_3rd y_exact : E) :
    |‖y_2nd - y_exact‖ - errorEstimator y_2nd y_3rd| ≤ ‖y_3rd - y_exact‖ := by
  rw [errorEstimator_symm, errorEstimator_def]
  have h := abs_norm_sub_norm_le (y_2nd - y_exact) (y_2nd - y_3rd)
  rwa [sub_sub_sub_cancel_left] at h

/-- Upper bound on the Step 2 error `‖y_2nd - y_exact‖` in terms of `errorEstimator y_2nd y_3rd`
and the Step 3 error `‖y_3rd - y_exact‖`. -/
theorem norm_sub_le_errorEstimator_add (y_2nd y_3rd y_exact : E) :
    ‖y_2nd - y_exact‖ ≤ errorEstimator y_2nd y_3rd + ‖y_3rd - y_exact‖ := by
  linarith [le_abs_self (‖y_2nd - y_exact‖ - errorEstimator y_2nd y_3rd),
    abs_norm_sub_errorEstimator_le y_2nd y_3rd y_exact]

/-- Lower bound `errorEstimator y_2nd y_3rd - ‖y_3rd - y_exact‖ ≤ ‖y_2nd - y_exact‖` showing that
`errorEstimator` never overestimates the Step 2 error by more than `‖y_3rd - y_exact‖`. -/
theorem errorEstimator_sub_le_norm_sub (y_2nd y_3rd y_exact : E) :
    errorEstimator y_2nd y_3rd - ‖y_3rd - y_exact‖ ≤ ‖y_2nd - y_exact‖ := by
  linarith [neg_le_abs (‖y_2nd - y_exact‖ - errorEstimator y_2nd y_3rd),
    abs_norm_sub_errorEstimator_le y_2nd y_3rd y_exact]

/-- On any accepted step (`(stepControlAction tol k_n (errorEstimator y_2nd y_3rd)).IsAccepted`),
the true Step 2 error satisfies `‖y_2nd - y_exact‖ ≤ tol * k_n + ‖y_3rd - y_exact‖`. -/
theorem norm_sub_le_tol_mul_add_norm_sub_of_isAccepted {tol k_n : ℝ} {y_2nd y_3rd : E}
    (y_exact : E) (hacc : (stepControlAction tol k_n (errorEstimator y_2nd y_3rd)).IsAccepted) :
    ‖y_2nd - y_exact‖ ≤ tol * k_n + ‖y_3rd - y_exact‖ := by
  linarith [norm_sub_le_errorEstimator_add y_2nd y_3rd y_exact,
    isAccepted_stepControlAction_iff.mp hacc]

end SeminormedBounds

section BanachFidelity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Banach-space `O((2 * k_n + k_nm1) ^ 4)` embedded error estimator fidelity theorem for
Filtered-IE23 at `k_nm2 = k_n`: the discrepancy between the true Step 2 local error
`‖y_2nd - y t_np1‖` and `errorEstimator y_2nd y_3rd` is fourth-order in the step sizes. -/
theorem abs_norm_sub_errorEstimator_filteredIE23_le
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (4 : ℕ) y)
    {t_nm2 t_nm1 t_n t_np1 k_nm3 k_nm1 k_n M₃ M₄ A : ℝ} {L : NNReal} {y_2nd y_3rd : E}
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy3_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hy4_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hA : adaptiveAlpha k_n k_nm1 k_n ≤ A)
    (hstep : IsImplicitEulerStep f t_np1 k_n
      (preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (y t_nm2) (y t_nm1) (y t_n)) y_2nd)
    (hpost : y_3rd = postFilter (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
      (y t_nm2) (y t_nm1) (y t_n) y_2nd) :
    |‖y_2nd - y t_np1‖ - errorEstimator y_2nd y_3rd| ≤
      (((1 + 2 * A) / 24) * M₄ + (L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) *
        (2 * k_n + k_nm1) ^ 4 :=
  (abs_norm_sub_errorEstimator_le y_2nd y_3rd (y t_np1)).trans
    (norm_postFilter_isImplicitEulerStep_sub_le hy hn1 hn hnp1 hk_nm1 hk_n
      hy3_bound hy4_bound hderiv hf hkL hA hstep hpost)

/-- Accepted-step local error guarantee for Filtered-IE23 on a Banach space at `k_nm2 = k_n`:
whenever `stepControlAction` accepts the trial step, the true Step 2 local error `‖y_2nd - y t_np1‖`
is bounded by `tol * k_n` plus an explicit `O((2 * k_n + k_nm1) ^ 4)` remainder. -/
theorem norm_sub_le_tol_mul_add_of_isAccepted
    {f : ℝ → E → E} {y : ℝ → E} (hy : ContDiff ℝ (4 : ℕ) y)
    {tol t_nm2 t_nm1 t_n t_np1 k_nm3 k_nm1 k_n M₃ M₄ A : ℝ} {L : NNReal} {y_2nd y_3rd : E}
    (hn1 : t_nm1 = t_nm2 + k_n) (hn : t_n = t_nm1 + k_nm1) (hnp1 : t_np1 = t_n + k_n)
    (hk_nm1 : 0 < k_nm1) (hk_n : 0 < k_n)
    (hy3_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 3 y s‖ ≤ M₃)
    (hy4_bound : ∀ s ∈ Set.Icc t_nm2 t_np1, ‖iteratedDeriv 4 y s‖ ≤ M₄)
    (hderiv : HasDerivAt y (f t_np1 (y t_np1)) t_np1)
    (hf : LipschitzWith L (f t_np1)) (hkL : k_n * (L : ℝ) < 1)
    (hA : adaptiveAlpha k_n k_nm1 k_n ≤ A)
    (hstep : IsImplicitEulerStep f t_np1 k_n
      (preFilter (adaptiveAlpha k_n k_nm1 k_n) k_n k_nm1 (y t_nm2) (y t_nm1) (y t_n)) y_2nd)
    (hpost : y_3rd = postFilter (adaptiveBeta k_nm3 k_n k_nm1 k_n) k_n k_nm1 k_n
      (y t_nm2) (y t_nm1) (y t_n) y_2nd)
    (hacc : (stepControlAction tol k_n (errorEstimator y_2nd y_3rd)).IsAccepted) :
    ‖y_2nd - y t_np1‖ ≤
      tol * k_n + (((1 + 2 * A) / 24) * M₄ +
        (L : ℝ) * (1 - k_n * (L : ℝ))⁻¹ * ((1 + 2 * A) / 6) * M₃) * (2 * k_n + k_nm1) ^ 4 := by
  linarith [norm_sub_le_tol_mul_add_norm_sub_of_isAccepted (y t_np1) hacc,
    norm_postFilter_isImplicitEulerStep_sub_le hy hn1 hn hnp1 hk_nm1 hk_n
      hy3_bound hy4_bound hderiv hf hkL hA hstep hpost]

end BanachFidelity

end EstimatorFidelity

/-! ### Joint Intended-Domain Benchmark Verification on `quasiPeriodicCurve` -/

section QuasiPeriodicIntendedDomain

/-- Explicit global Euclidean Lipschitz constant `2 * (π ^ 2 + 1)` for `quasiPeriodicVecField` on
`EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def quasiPeriodicLipschitzConst : NNReal := ⟨2 * (Real.pi ^ 2 + 1), by positivity⟩

/-- Definitional unfolding of `quasiPeriodicLipschitzConst`. -/
lemma quasiPeriodicLipschitzConst_def :
    quasiPeriodicLipschitzConst = ⟨2 * (Real.pi ^ 2 + 1), by positivity⟩ := rfl

@[simp, grind =] lemma coe_quasiPeriodicLipschitzConst :
    (quasiPeriodicLipschitzConst : ℝ) = 2 * (Real.pi ^ 2 + 1) := rfl

/-- Strict positivity of `quasiPeriodicLipschitzConst`. -/
theorem quasiPeriodicLipschitzConst_pos : 0 < (quasiPeriodicLipschitzConst : ℝ) := by
  rw [coe_quasiPeriodicLipschitzConst]; positivity

/-- Global Euclidean Lipschitz continuity of `quasiPeriodicVecField` on
`EuclideanSpace ℝ (Fin 4)` with constant `quasiPeriodicLipschitzConst = 2 * (π ^ 2 + 1)`. -/
theorem lipschitzWith_quasiPeriodicVecField :
    LipschitzWith quasiPeriodicLipschitzConst quasiPeriodicVecField := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_quasiPeriodicLipschitzConst]
  have h_nonneg : 0 ≤ 2 * (Real.pi ^ 2 + 1) * ‖u - v‖ := by positivity
  rw [← sq_le_sq₀ (norm_nonneg _) h_nonneg, mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [PiLp.sub_apply, quasiPeriodicVecField_apply]
  dsimp
  let d₀ : ℝ := u 0 - v 0
  let d₁ : ℝ := u 1 - v 1
  let d₂ : ℝ := u 2 - v 2
  let d₃ : ℝ := u 3 - v 3
  change d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 +
      (-((Real.pi ^ 2 + 1) * u 2 + Real.pi ^ 2 * u 0) -
        -((Real.pi ^ 2 + 1) * v 2 + Real.pi ^ 2 * v 0)) ^ 2 ≤
    (2 * (Real.pi ^ 2 + 1)) ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2)
  have hlast : -((Real.pi ^ 2 + 1) * u 2 + Real.pi ^ 2 * u 0) -
      -((Real.pi ^ 2 + 1) * v 2 + Real.pi ^ 2 * v 0) =
      -((Real.pi ^ 2 + 1) * d₂ + Real.pi ^ 2 * d₀) := by
    dsimp [d₀, d₂]; ring
  rw [hlast]
  have hsos :
      (2 * (Real.pi ^ 2 + 1)) ^ 2 * (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) -
          (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2 + (-((Real.pi ^ 2 + 1) * d₂ + Real.pi ^ 2 * d₀)) ^ 2) =
        ((Real.pi ^ 2 + 1) * d₂ - Real.pi ^ 2 * d₀) ^ 2 +
          (2 * Real.pi ^ 4 + 8 * Real.pi ^ 2 + 4) * d₀ ^ 2 +
          (4 * Real.pi ^ 4 + 8 * Real.pi ^ 2 + 3) * d₁ ^ 2 +
          (2 * Real.pi ^ 4 + 4 * Real.pi ^ 2 + 1) * d₂ ^ 2 +
          (4 * Real.pi ^ 4 + 8 * Real.pi ^ 2 + 3) * d₃ ^ 2 := by ring
  have hpos_sos :
      0 ≤ ((Real.pi ^ 2 + 1) * d₂ - Real.pi ^ 2 * d₀) ^ 2 +
          (2 * Real.pi ^ 4 + 8 * Real.pi ^ 2 + 4) * d₀ ^ 2 +
          (4 * Real.pi ^ 4 + 8 * Real.pi ^ 2 + 3) * d₁ ^ 2 +
          (2 * Real.pi ^ 4 + 4 * Real.pi ^ 2 + 1) * d₂ ^ 2 +
          (4 * Real.pi ^ 4 + 8 * Real.pi ^ 2 + 3) * d₃ ^ 2 := by positivity
  linarith

/-- Smoothness (`C^∞`) of the lifted four-dimensional trajectory `quasiPeriodicCurve` in
`EuclideanSpace ℝ (Fin 4)`. -/
theorem contDiff_quasiPeriodicCurve : ContDiff ℝ ⊤ quasiPeriodicCurve := by
  let e : (Fin 4 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have heq : quasiPeriodicCurve = fun t ↦ e ![quasiPeriodicSol t, deriv quasiPeriodicSol t,
      iteratedDeriv 2 quasiPeriodicSol t, iteratedDeriv 3 quasiPeriodicSol t] :=
    quasiPeriodicCurve_def
  rw [heq]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i <;> dsimp
  · exact contDiff_quasiPeriodicSol
  · rw [deriv_quasiPeriodicSol]; fun_prop
  · rw [iteratedDeriv_two_quasiPeriodicSol]; fun_prop
  · rw [iteratedDeriv_three_quasiPeriodicSol]; fun_prop

/-- Non-periodicity of the lifted four-dimensional trajectory `quasiPeriodicCurve`: no nonzero
`T : ℝ` is a period of `quasiPeriodicCurve`. -/
theorem not_periodic_quasiPeriodicCurve {T : ℝ} (hT : T ≠ 0) :
    ¬ Function.Periodic quasiPeriodicCurve T := by
  intro hP
  refine not_periodic_quasiPeriodicSol hT fun t ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) (hP t)
  simpa [quasiPeriodicCurve_apply] using h0

/-- Non-constant-step value `adaptiveAlpha (5 * h) (3 * h) (5 * h) = 5 / 3` (`≠ 1`) on the
alternating positive step tuple `(2 * h, 5 * h, 3 * h, 5 * h)`. -/
theorem adaptiveAlpha_quasiPeriodic_alternating {h : ℝ} (hh : 0 < h) :
    adaptiveAlpha (5 * h) (3 * h) (5 * h) = 5 / 3 ∧
      adaptiveAlpha (5 * h) (3 * h) (5 * h) ≠ 1 := by
  have heq : adaptiveAlpha (5 * h) (3 * h) (5 * h) = 5 / 3 := by
    rw [show 5 * h = h * 5 by ring, show 3 * h = h * 3 by ring,
      adaptiveAlpha_mul_left hh.ne' 5 3 5, adaptiveAlpha_def]
    norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Non-constant-step value `adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h) = 140 / 209` (`≠ 5 / 11`)
on the alternating positive step tuple `(2 * h, 5 * h, 3 * h, 5 * h)`. -/
theorem adaptiveBeta_quasiPeriodic_alternating {h : ℝ} (hh : 0 < h) :
    adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h) = 140 / 209 ∧
      adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h) ≠ 5 / 11 := by
  have heq : adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h) = 140 / 209 := by
    rw [show 2 * h = h * 2 by ring, show 5 * h = h * 5 by ring, show 3 * h = h * 3 by ring,
      adaptiveBeta_mul_left hh.ne' 2 5 3 5, adaptiveBeta_def, adaptiveBetaNum_def,
      adaptiveBetaDenom_def]
    norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Existence of concrete positive step scales `0 < h` satisfying the contraction condition
`5 * h * quasiPeriodicLipschitzConst < 1` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_quasiPeriodic_small_step :
    ∃ h : ℝ, 0 < h ∧ (5 * h) * (quasiPeriodicLipschitzConst : ℝ) < 1 := by
  have hL : 0 < (quasiPeriodicLipschitzConst : ℝ) := quasiPeriodicLipschitzConst_pos
  refine ⟨1 / (10 * (quasiPeriodicLipschitzConst : ℝ)), by positivity, ?_⟩
  field_simp [hL.ne']; norm_num

/-- Joint intended-domain verification on the four-dimensional benchmark ODE
`u' = quasiPeriodicVecField u` in `EuclideanSpace ℝ (Fin 4)` along the smooth non-periodic exact
solution `quasiPeriodicCurve` for non-uniform alternating steps `(2 * h, 5 * h, 3 * h, 5 * h)`:
all hypotheses and conclusions of `existsUnique_isImplicitEulerStep_adaptiveAlpha`,
`existsUnique_filteredIE23_step_of_eq`, `exists_halvedStep_accepted`, and
`abs_norm_sub_errorEstimator_filteredIE23_le` hold simultaneously. -/
theorem quasiPeriodic_joint_intended_domain_witness
    {t_nm2 t_nm1 t_n t_np1 tol h : ℝ}
    (hn1 : t_nm1 = t_nm2 + 5 * h) (hn : t_n = t_nm1 + 3 * h) (hnp1 : t_np1 = t_n + 5 * h)
    (htol : 0 < tol) (hh : 0 < h)
    (hhL : (5 * h) * (quasiPeriodicLipschitzConst : ℝ) < 1) :
    (∀ T : ℝ, T ≠ 0 → ¬ Function.Periodic quasiPeriodicCurve T) ∧
    adaptiveAlpha (5 * h) (3 * h) (5 * h) ≠ 1 ∧
    adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h) ≠ 5 / 11 ∧
    ∃ M₃ M₄ : ℝ,
      (∃! y_2nd : EuclideanSpace ℝ (Fin 4),
        IsImplicitEulerStep (fun _ u ↦ quasiPeriodicVecField u) t_np1 (5 * h)
          (preFilter (adaptiveAlpha (5 * h) (3 * h) (5 * h)) (5 * h) (3 * h)
            (quasiPeriodicCurve t_nm2) (quasiPeriodicCurve t_nm1) (quasiPeriodicCurve t_n))
          y_2nd ∧
        ‖y_2nd - quasiPeriodicCurve t_np1‖ ≤
          (1 - (5 * h) * (quasiPeriodicLipschitzConst : ℝ))⁻¹ *
            (((1 + 2 * (5 / 3 : ℝ)) / 6) * M₃ * (5 * h + 3 * h + 5 * h) ^ 3) ∧
        ‖postFilter (adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h)) (5 * h) (3 * h) (5 * h)
            (quasiPeriodicCurve t_nm2) (quasiPeriodicCurve t_nm1) (quasiPeriodicCurve t_n)
            y_2nd - quasiPeriodicCurve t_np1‖ ≤
          (((1 + 2 * (5 / 3 : ℝ)) / 24) * M₄ +
            (quasiPeriodicLipschitzConst : ℝ) *
              (1 - (5 * h) * (quasiPeriodicLipschitzConst : ℝ))⁻¹ *
              ((1 + 2 * (5 / 3 : ℝ)) / 6) * M₃) *
            (2 * (5 * h) + 3 * h) ^ 4 ∧
        |‖y_2nd - quasiPeriodicCurve t_np1‖ -
            errorEstimator y_2nd
              (postFilter (adaptiveBeta (2 * h) (5 * h) (3 * h) (5 * h)) (5 * h) (3 * h) (5 * h)
                (quasiPeriodicCurve t_nm2) (quasiPeriodicCurve t_nm1) (quasiPeriodicCurve t_n)
                y_2nd)| ≤
          (((1 + 2 * (5 / 3 : ℝ)) / 24) * M₄ +
            (quasiPeriodicLipschitzConst : ℝ) *
              (1 - (5 * h) * (quasiPeriodicLipschitzConst : ℝ))⁻¹ *
              ((1 + 2 * (5 / 3 : ℝ)) / 6) * M₃) *
            (2 * (5 * h) + 3 * h) ^ 4) ∧
      ∃ m : ℕ,
        halvedStep (5 * h) m ∈ Set.Ioc 0 (5 * h) ∧
        halvedStep (5 * h) m * (quasiPeriodicLipschitzConst : ℝ) < 1 ∧
        0 < adaptiveBetaDenom (2 * h) (5 * h) (3 * h) (halvedStep (5 * h) m) ∧
        ∃! y_acc : EuclideanSpace ℝ (Fin 4),
          IsImplicitEulerStep (fun _ u ↦ quasiPeriodicVecField u)
            (t_n + halvedStep (5 * h) m) (halvedStep (5 * h) m)
            (preFilter (adaptiveAlpha (5 * h) (3 * h) (halvedStep (5 * h) m)) (5 * h) (3 * h)
              (quasiPeriodicCurve t_nm2) (quasiPeriodicCurve t_nm1) (quasiPeriodicCurve t_n))
            y_acc ∧
          (stepControlAction tol (halvedStep (5 * h) m)
            (errorEstimator y_acc
              (postFilter (adaptiveBeta (2 * h) (5 * h) (3 * h) (halvedStep (5 * h) m))
                (5 * h) (3 * h) (halvedStep (5 * h) m)
                (quasiPeriodicCurve t_nm2) (quasiPeriodicCurve t_nm1) (quasiPeriodicCurve t_n)
                y_acc))).IsAccepted := by
  have hk_nm3 : 0 < 2 * h := by positivity
  have hk_nm1 : 0 < 3 * h := by positivity
  have hk_n : 0 < 5 * h := by positivity
  have hy4 : ContDiff ℝ (4 : ℕ) quasiPeriodicCurve := contDiff_quasiPeriodicCurve.of_le le_top
  have hy3 : ContDiff ℝ (3 : ℕ) quasiPeriodicCurve := contDiff_quasiPeriodicCurve.of_le le_top
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_quasiPeriodicCurve.continuous_iteratedDeriv 3 (by simp)).continuousOn :
      ContinuousOn (iteratedDeriv 3 quasiPeriodicCurve) (Set.Icc t_nm2 t_np1))
  obtain ⟨M₄, hM₄⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_quasiPeriodicCurve.continuous_iteratedDeriv 4 (by simp)).continuousOn :
      ContinuousOn (iteratedDeriv 4 quasiPeriodicCurve) (Set.Icc t_nm2 t_np1))
  obtain ⟨hα_val, hα_ne⟩ := adaptiveAlpha_quasiPeriodic_alternating hh
  obtain ⟨_, hβ_ne⟩ := adaptiveBeta_quasiPeriodic_alternating hh
  have hA : adaptiveAlpha (5 * h) (3 * h) (5 * h) ≤ (5 / 3 : ℝ) := hα_val.le
  have hderiv := hasDerivAt_quasiPeriodicCurve t_np1
  refine ⟨fun T hT ↦ not_periodic_quasiPeriodicCurve hT, hα_ne, hβ_ne, M₃, M₄, ?_, ?_⟩
  · obtain ⟨y_2nd, ⟨hstep, herr2⟩, huniq⟩ :=
      existsUnique_isImplicitEulerStep_adaptiveAlpha
        (f := fun _ u ↦ quasiPeriodicVecField u) hy3 hn1 hn hnp1 hk_n hk_nm1 hk_n
        hM₃ hderiv lipschitzWith_quasiPeriodicVecField hhL hA
    have herr3 := norm_postFilter_isImplicitEulerStep_sub_le
      (f := fun _ u ↦ quasiPeriodicVecField u) hy4 (k_nm3 := 2 * h)
      hn1 hn hnp1 hk_nm1 hk_n hM₃ hM₄ hderiv lipschitzWith_quasiPeriodicVecField hhL hA hstep rfl
    have hfid := abs_norm_sub_errorEstimator_filteredIE23_le
      (f := fun _ u ↦ quasiPeriodicVecField u) hy4 (k_nm3 := 2 * h)
      hn1 hn hnp1 hk_nm1 hk_n hM₃ hM₄ hderiv lipschitzWith_quasiPeriodicVecField hhL hA hstep rfl
    exact ⟨y_2nd, ⟨hstep, herr2, herr3, hfid⟩, fun z hz ↦ huniq z ⟨hz.1, hz.2.1⟩⟩
  · exact exists_halvedStep_accepted
      (f := fun _ u ↦ quasiPeriodicVecField u)
      (M_f := ‖quasiPeriodicVecField (quasiPeriodicCurve t_n)‖)
      (quasiPeriodicCurve t_nm2) (quasiPeriodicCurve t_nm1) (quasiPeriodicCurve t_n)
      htol hk_n hk_nm3 hk_n hk_nm1
      (fun _ _ ↦ lipschitzWith_quasiPeriodicVecField) (fun _ _ ↦ le_rfl)

end QuasiPeriodicIntendedDomain

end Papers.arxiv_2504_00405
