module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Meterez, Depen Morwani, Jingfeng
   Wu, Costin-Andrei Oncescu, Cengiz Pehlevan, Sham Kakade, "Seesaw: Accelerating Training by
   Balancing Learning Rate and Batch Size Scheduling", arXiv:2510.14717 (v1),
   https://arxiv.org/abs/2510.14717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14717.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Seesaw Algorithm, Theoretical Cosine Speedup, Divergence Regime, and 1D NGD Cycle

This module formalizes:
1. Algorithm 1 (`alg:seesaw`, `arxiv.tex:177-197`): the Seesaw learning-rate and batch-size
   scheduler, its exact invariant `η_t √B_t = η_0 √B_0`, and closed-form exponential state.
2. Lemma `lem:max_speedup` (`arxiv.tex:215-219`) and Remark (`arxiv.tex:208-210`): continuous-time
   step count `∫_0^T (η(t) / η_0) dt = ∫_0^T cos(π t / (2 T)) dt = 2 T / π` and maximum
   theoretical serial runtime reduction `1 - 2 / π ∈ (0.363, 0.364)`.
3. Lemma `lem:divergence_conditions` (`arxiv.tex:744-751`): unconditional divergence of normalized
   SGD dynamics when `α < √β`, proved directly from the exact quadratic risk recursion without
   external convergence-threshold axioms.
4. The 1D normalized gradient descent (NGD) oscillation example (`sec:training_at_cbs`,
   `arxiv.tex:284-288`): for `L(x) = (1 / 2) h x^2` (`h > 0`) and fixed step size `η > 0`, NGD
   iterates enter a 2-cycle of amplitude `η h` and cannot converge to `0`.

## Main declarations

- `seesawStep`, `seesawSchedule`: Algorithm 1 step transition and trajectory.
- `seesawSchedule_closed_form`, `seesawSchedule_invariant`: exact exponential formula and
  invariant `η_t * √B_t = η_0 * √B_0`.
- `cosineSchedule`, `continuousStepCount`, `maxTheoreticalSpeedup`: continuous-time step count
  and relative runtime reduction under cosine decay.
- `cosine_continuousStepCount_eq`, `maxTheoreticalSpeedup_eq`, `maxTheoreticalSpeedup_approx`:
  exact value `2 T / π`, reduction `1 - 2 / π`, and numerical bounds `0.363 < 1 - 2 / π < 0.364`.
- `nsgd_divergence_of_alpha_lt_sqrt_beta`: unconditional risk divergence (`∀ M, ∃ k, ... ≥ M`)
  whenever `α < √β` and `P_k ≥ 1`.
- `ngd1DStep`, `ngd1DIterate`, `ngd1D_two_cycle`: 1D NGD 2-cycle oscillation on `L(x) = h x^2 / 2`.

## Source correspondence

- Section 2.1 (`alg:seesaw`, `arxiv.tex:177-197`): Seesaw algorithm.
- Section 2.2 (`lem:max_speedup`, `arxiv.tex:208-219`): Remark on `α = √β` and Lemma on
  maximum theoretical speedup under cosine decay.
- Section 2.3 (`sec:training_at_cbs`, `arxiv.tex:284-288`): 1D NGD cycle on `L(x) = (1/2) h x^2`.
- Appendix B.1 (`lem:divergence_conditions`, `arxiv.tex:744-751`): Divergence conditions.

## Formalization notes

- None in the statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_14717

open scoped BigOperators Interval

section SeesawAlgorithm

/-- Single step of Algorithm 1 (`alg:seesaw`, `arxiv.tex:189-194`): at step `t`, if `t ∈ S`,
multiply learning rate by `1 / √α` and batch size by `α`; otherwise keep `(η, B)` unchanged. -/
noncomputable def seesawStep (alpha : ℝ) (S : Finset ℕ) (t : ℕ) (state : ℝ × ℝ) : ℝ × ℝ :=
  if t ∈ S then (state.1 / Real.sqrt alpha, state.2 * alpha) else state

theorem seesawStep_def (alpha : ℝ) (S : Finset ℕ) (t : ℕ) (state : ℝ × ℝ) :
    seesawStep alpha S t state =
      if t ∈ S then (state.1 / Real.sqrt alpha, state.2 * alpha) else state := rfl

/-- State `(η_t, B_t)` of Algorithm 1 (`alg:seesaw`) after running steps `1, …, t` starting from
`(η_0, B_0)` with decay set `S` and step decay factor `α`. -/
noncomputable def seesawSchedule (eta0 B0 alpha : ℝ) (S : Finset ℕ) : ℕ → ℝ × ℝ
  | 0 => (eta0, B0)
  | t + 1 => seesawStep alpha S (t + 1) (seesawSchedule eta0 B0 alpha S t)

@[simp]
theorem seesawSchedule_zero (eta0 B0 alpha : ℝ) (S : Finset ℕ) :
    seesawSchedule eta0 B0 alpha S 0 = (eta0, B0) := rfl

@[simp]
theorem seesawSchedule_succ (eta0 B0 alpha : ℝ) (S : Finset ℕ) (t : ℕ) :
    seesawSchedule eta0 B0 alpha S (t + 1) =
      seesawStep alpha S (t + 1) (seesawSchedule eta0 B0 alpha S t) := rfl

/-- Number of decay events in `S` occurring during steps `1, …, t`. -/
def decayCount (S : Finset ℕ) (t : ℕ) : ℕ :=
  ((Finset.Icc 1 t).filter (· ∈ S)).card

theorem decayCount_zero (S : Finset ℕ) : decayCount S 0 = 0 := by
  simp [decayCount]

theorem decayCount_succ (S : Finset ℕ) (t : ℕ) :
    decayCount S (t + 1) = decayCount S t + if t + 1 ∈ S then 1 else 0 := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : t + 1 ∉ Finset.Icc 1 t := by
    simp only [Finset.mem_Icc]
    omega
  simp only [decayCount, hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hnotmem])]
  · rfl

/-- Closed-form expression for Algorithm 1 (`alg:seesaw`): after `t` steps with `c = decayCount S t`
decay events, `η_t = η_0 / (√α)^c` and `B_t = B_0 * α^c`. -/
theorem seesawSchedule_closed_form (eta0 B0 alpha : ℝ) (S : Finset ℕ) (t : ℕ) :
    seesawSchedule eta0 B0 alpha S t =
      (eta0 / Real.sqrt alpha ^ decayCount S t, B0 * alpha ^ decayCount S t) := by
  induction t with
  | zero =>
      simp [decayCount_zero]
  | succ t ih =>
      rw [seesawSchedule_succ, ih, seesawStep_def, decayCount_succ]
      split_ifs with h
      · ext <;> simp [pow_succ, div_div, mul_assoc]
      · simp

/-- Exact scaling invariant `η_t * √B_t = η_0 * √B_0` preserved at every step of Algorithm 1
(`alg:seesaw`) for `α > 0` and `B_0 ≥ 0`. -/
theorem seesawSchedule_invariant {eta0 B0 alpha : ℝ} (hB0 : 0 ≤ B0) (halpha : 0 < alpha)
    (S : Finset ℕ) (t : ℕ) :
    (seesawSchedule eta0 B0 alpha S t).1 * Real.sqrt (seesawSchedule eta0 B0 alpha S t).2 =
      eta0 * Real.sqrt B0 := by
  rw [seesawSchedule_closed_form]
  dsimp only
  set c := decayCount S t
  have hsqrt_pos : 0 < Real.sqrt alpha := Real.sqrt_pos.mpr halpha
  have hpow_ne : Real.sqrt alpha ^ c ≠ 0 := pow_ne_zero c (ne_of_gt hsqrt_pos)
  have hsqrt_pow : Real.sqrt (alpha ^ c) = Real.sqrt alpha ^ c := by
    induction c with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg halpha.le n), ih, pow_succ]
  rw [Real.sqrt_mul hB0, hsqrt_pow, div_mul_eq_mul_div, ← mul_assoc,
    mul_div_cancel_right₀ _ hpow_ne]

end SeesawAlgorithm

section CosineSpeedup

/-- Cosine learning-rate schedule `η(t) = η_0 cos(π t / (2 T))` (`lem:max_speedup`). -/
noncomputable def cosineSchedule (eta0 T t : ℝ) : ℝ :=
  eta0 * Real.cos (Real.pi * t / (2 * T))

theorem cosineSchedule_def (eta0 T t : ℝ) :
    cosineSchedule eta0 T t = eta0 * Real.cos (Real.pi * t / (2 * T)) := rfl

/-- Continuous-time serial step count `∫_0^T (η(t) / η_0) dt` under the maximal non-divergent
ramping law `α = √β` (`arxiv.tex:218`, footnote). -/
noncomputable def continuousStepCount (eta0 T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, cosineSchedule eta0 T t / eta0

theorem continuousStepCount_def (eta0 T : ℝ) :
    continuousStepCount eta0 T = ∫ t in (0 : ℝ)..T, cosineSchedule eta0 T t / eta0 := rfl

/-- Relative serial runtime reduction `(T - continuousStepCount) / T` (`lem:max_speedup`). -/
noncomputable def maxTheoreticalSpeedup (eta0 T : ℝ) : ℝ :=
  (T - continuousStepCount eta0 T) / T

theorem maxTheoreticalSpeedup_def (eta0 T : ℝ) :
    maxTheoreticalSpeedup eta0 T = (T - continuousStepCount eta0 T) / T := rfl

/-- Lemma `lem:max_speedup` (`arxiv.tex:215-219`, step count): under cosine learning-rate decay
`η(t) = η_0 cos(π t / (2 T))` with `η_0 ≠ 0` and `T ≠ 0`, the equivalent Seesaw process in the
continuous limit requires `2 T / π` serial steps. -/
theorem cosine_continuousStepCount_eq {eta0 T : ℝ} (heta0 : eta0 ≠ 0) (hT : T ≠ 0) :
    continuousStepCount eta0 T = 2 * T / Real.pi := by
  rw [continuousStepCount_def]
  have hintegrand : ∀ t : ℝ, cosineSchedule eta0 T t / eta0 = Real.cos (Real.pi * t / (2 * T)) := by
    intro t
    rw [cosineSchedule_def, mul_div_cancel_left₀ _ heta0]
  simp_rw [hintegrand]
  let F : ℝ → ℝ := fun t ↦ (2 * T / Real.pi) * Real.sin (Real.pi * t / (2 * T))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt F (Real.cos (Real.pi * t / (2 * T))) t := by
    intro t _
    have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / (2 * T)) (Real.pi / (2 * T)) t := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_id t).mul_const (Real.pi / (2 * T))
    have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / (2 * T)))
        (Real.cos (Real.pi * t / (2 * T)) * (Real.pi / (2 * T))) t :=
      hlin.sin
    have hmul := hsin.const_mul (2 * T / Real.pi)
    have hconst : (2 * T / Real.pi) * (Real.cos (Real.pi * t / (2 * T)) * (Real.pi / (2 * T))) =
        Real.cos (Real.pi * t / (2 * T)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT
      field_simp
    rwa [hconst] at hmul
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 T)]
  simp only [F, mul_zero, zero_div, Real.sin_zero, sub_zero]
  have harg : Real.pi * T / (2 * T) = Real.pi / 2 := by
    field_simp
  rw [harg, Real.sin_pi_div_two, mul_one]

/-- Lemma `lem:max_speedup` (`arxiv.tex:215-219`, speedup fraction): the maximum theoretical
serial runtime reduction under cosine decay is `1 - 2 / π`. -/
theorem maxTheoreticalSpeedup_eq {eta0 T : ℝ} (heta0 : eta0 ≠ 0) (hT : T ≠ 0) :
    maxTheoreticalSpeedup eta0 T = 1 - 2 / Real.pi := by
  rw [maxTheoreticalSpeedup_def, cosine_continuousStepCount_eq heta0 hT]
  field_simp

/-- Numerical verification `0.363 < 1 - 2 / π < 0.364` (i.e., `≈ 36.3%`). -/
theorem maxTheoreticalSpeedup_approx :
    (0.363 : ℝ) < 1 - 2 / Real.pi ∧ 1 - 2 / Real.pi < (0.364 : ℝ) := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · have h1 : (2 : ℝ) / Real.pi < 2 / 3.1415 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_gt
    linarith
  · have h2 : (2 : ℝ) / 3.1416 < 2 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) hpi_pos hpi_lt
    linarith

end CosineSpeedup

section DivergenceConditions

variable {ι : Type*} [Fintype ι]

/-- Single-step diagonal lower bound:
`sgdDiagStep lam sigmaSq eta_k B_k m i ≥ (1 - eta_k * lam i)^2 * m i +
  (eta_k^2 * sigmaSq / B_k) * lam i` whenever `0 ≤ lam`, `0 ≤ m`, and `0 < B_k`. -/
theorem sgdDiagStep_coord_lower {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hm : ∀ j, 0 ≤ m j)
    (sigmaSq eta_k : ℝ) {B_k : ℝ} (hB : 0 < B_k) (i : ι) :
    (1 - eta_k * lam i) ^ 2 * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i ≤
      sgdDiagStep lam sigmaSq eta_k B_k m i := by
  rw [sgdDiagStep_apply, sgdDiagOperator_apply]
  have hquad : 1 - 2 * eta_k * lam i + eta_k ^ 2 * (1 + 1 / B_k) * lam i ^ 2 =
      (1 - eta_k * lam i) ^ 2 + (eta_k ^ 2 / B_k) * lam i ^ 2 := by ring
  rw [hquad]
  have h1 : 0 ≤ ((eta_k ^ 2 / B_k) * lam i ^ 2) * m i :=
    mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hB.le) (sq_nonneg _)) (hm i)
  have h2 : 0 ≤ (eta_k ^ 2 / B_k) * (∑ j, lam j * m j) * lam i :=
    mul_nonneg
      (mul_nonneg (div_nonneg (sq_nonneg _) hB.le)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam j) (hm j)))
      (hlam i)
  linarith

/-- If `eta_k * lam i ≥ 3`, one step of `sgdDiagStep` multiplies coordinate `i` by at least `4`
and adds `(eta_k^2 * sigmaSq / B_k) * lam i`. -/
theorem sgdDiagStep_amplifies_of_large_lr {lam m : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    (hm : ∀ j, 0 ≤ m j) (sigmaSq eta_k : ℝ) {B_k : ℝ} (hB : 0 < B_k) {i : ι}
    (hlarge : 3 ≤ eta_k * lam i) :
    4 * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i ≤
      sgdDiagStep lam sigmaSq eta_k B_k m i := by
  have hbase := sgdDiagStep_coord_lower hlam hm sigmaSq eta_k hB i
  have hsq : (4 : ℝ) ≤ (1 - eta_k * lam i) ^ 2 := by nlinarith
  have hmul : 4 * m i ≤ (1 - eta_k * lam i) ^ 2 * m i :=
    mul_le_mul_of_nonneg_right hsq (hm i)
  linarith

/-- Iterating `sgdDiagStep` `s` times (`s ≥ 1`) when `eta_k * lam i ≥ 3` yields at least
`4 ^ s * m i + (eta_k^2 * sigmaSq / B_k) * lam i`. -/
theorem iter_sgdDiagStep_amplifies {lam : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j)
    {sigmaSq eta_k B_k : ℝ} (hsigma : 0 ≤ sigmaSq) (hB : 0 < B_k) {i : ι}
    (hlarge : 3 ≤ eta_k * lam i) :
    ∀ {s : ℕ}, 1 ≤ s → ∀ {m : ι → ℝ}, (∀ j, 0 ≤ m j) →
      4 ^ s * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i ≤
        ((sgdDiagStep lam sigmaSq eta_k B_k)^[s] m) i
  | 1, _, m, hm => by
      simpa using sgdDiagStep_amplifies_of_large_lr hlam hm sigmaSq eta_k hB hlarge
  | s + 2, _, m, hm => by
      have ih := iter_sgdDiagStep_amplifies hlam hsigma hB hlarge (Nat.le_add_left 1 s) hm
      have hnonneg : ∀ j, 0 ≤ ((sgdDiagStep lam sigmaSq eta_k B_k)^[s + 1] m) j := by
        induction s + 1 with
        | zero => exact hm
        | succ n ihn =>
            intro j
            rw [Function.iterate_succ_apply']
            exact sgdDiagStep_nonneg hlam ihn hsigma hB j
      rw [Function.iterate_succ_apply']
      have hstep := sgdDiagStep_amplifies_of_large_lr hlam hnonneg sigmaSq eta_k hB hlarge
      have hnoise_nonneg : 0 ≤ (eta_k ^ 2 * sigmaSq / B_k) * lam i :=
        mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hsigma) hB.le) (hlam i)
      have h4 : 4 * (4 ^ (s + 1) * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i) ≤
          4 * ((sgdDiagStep lam sigmaSq eta_k B_k)^[s + 1] m) i :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      calc
        4 ^ (s + 2) * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i
          ≤ 4 * (4 ^ (s + 1) * m i + (eta_k ^ 2 * sigmaSq / B_k) * lam i) +
              (eta_k ^ 2 * sigmaSq / B_k) * lam i := by
              rw [pow_succ']
              linarith
        _ ≤ 4 * ((sgdDiagStep lam sigmaSq eta_k B_k)^[s + 1] m) i +
              (eta_k ^ 2 * sigmaSq / B_k) * lam i := by linarith
        _ ≤ sgdDiagStep lam sigmaSq eta_k B_k
              ((sgdDiagStep lam sigmaSq eta_k B_k)^[s + 1] m) i := hstep

/-- Every iterate produced by `runPhases` has nonnegative coordinates whenever `lam ≥ 0`,
`m0 ≥ 0`, `sigmaSq ≥ 0`, `B > 0`, and `beta > 0`. -/
theorem runPhases_nonneg {lam m0 : ι → ℝ} (hlam : ∀ j, 0 ≤ lam j) (hm0 : ∀ j, 0 ≤ m0 j)
    {sigmaSq eta B alpha beta : ℝ} (hsigma : 0 ≤ sigmaSq) (hB : 0 < B) (hbeta : 0 < beta)
    (steps : ℕ → ℕ) (k : ℕ) (j : ι) :
    0 ≤ runPhases lam sigmaSq eta B alpha beta steps m0 k j := by
  have hsingle : ∀ (n : ℕ) (B_k eta_k : ℝ) (m : ι → ℝ),
      0 < B_k → (∀ l, 0 ≤ m l) → ∀ l, 0 ≤ ((sgdDiagStep lam sigmaSq eta_k B_k)^[n] m) l := by
    intro n B_k eta_k m hBk hm
    induction n with
    | zero => exact hm
    | succ n ih =>
        intro l
        rw [Function.iterate_succ_apply']
        exact sgdDiagStep_nonneg hlam ih hsigma hBk l
  have hall : ∀ r, ∀ l, 0 ≤ runPhases lam sigmaSq eta B alpha beta steps m0 r l := by
    intro r
    induction r with
    | zero =>
        rw [runPhases_zero, runSinglePhase_def]
        exact hsingle (steps 0) (phaseBatch B beta 0) (phaseLR eta alpha 0) m0
          (by simp [phaseBatch_def, hB]) hm0
    | succ r ih =>
        rw [runPhases_succ, runSinglePhase_def]
        exact hsingle (steps (r + 1)) (phaseBatch B beta (r + 1)) (phaseLR eta alpha (r + 1)) _
          (mul_pos hB (pow_pos hbeta (r + 1))) ih
  exact hall k j

/-- Lemma `lem:divergence_conditions` (`arxiv.tex:744-751`): in the variance-dominated normalized
SGD regime where the effective learning rate scales as `η̃_k = η̃_0 (√β / α)^k`, if `α < √β`
(with `α > 0`, `η̃_0 > 0`, `σ^2 > 0`, `B > 0`, `P_k ≥ 1`, and at least one positive eigenvalue
`λ_{i₀} > 0`), the excess risk diverges to `+∞` as `k → ∞`. -/
theorem nsgd_divergence_of_alpha_lt_sqrt_beta {lam m0 : ι → ℝ}
    (hlam : ∀ j, 0 ≤ lam j) (hm0 : ∀ j, 0 ≤ m0 j) {i₀ : ι} (hi₀ : 0 < lam i₀)
    {sigmaSq etaTilde B alpha beta : ℝ} (hsigma : 0 < sigmaSq) (heta : 0 < etaTilde)
    (hB : 0 < B) (halpha : 0 < alpha) (hbeta : 0 < beta)
    (haggressive : alpha < Real.sqrt beta) (steps : ℕ → ℕ) (hsteps : ∀ k, 1 ≤ steps k) :
    ∀ M : ℝ, ∃ k : ℕ, M ≤ excessRiskDiag lam
      (runPhases lam sigmaSq etaTilde B (alpha / Real.sqrt beta) beta steps m0 k) := by
  intro M
  set alphaEff := alpha / Real.sqrt beta
  have hsqrt_pos : 0 < Real.sqrt beta := Real.sqrt_pos.mpr hbeta
  have halphaEff_pos : 0 < alphaEff := div_pos halpha hsqrt_pos
  have halphaEff_lt_one : alphaEff < 1 := (div_lt_one hsqrt_pos).mpr haggressive
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < etaTilde * lam i₀ / 3 by positivity) halphaEff_lt_one
  have hlr_large : ∀ s : ℕ, K0 ≤ s → 3 ≤ phaseLR etaTilde alphaEff s * lam i₀ := by
    intro s hs
    rw [phaseLR_def]
    have hpow_le : alphaEff ^ s ≤ alphaEff ^ K0 :=
      pow_le_pow_of_le_one halphaEff_pos.le halphaEff_lt_one.le hs
    have hpow_pos : 0 < alphaEff ^ s := pow_pos halphaEff_pos s
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
    have hlt : 3 * alphaEff ^ K0 < etaTilde * lam i₀ := by
      have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hK0
      linarith
    nlinarith
  let c1 : ℝ := (phaseLR etaTilde alphaEff (K0 + 1) ^ 2 * sigmaSq /
      phaseBatch B beta (K0 + 1)) * lam i₀
  have hc1_pos : 0 < c1 := by
    have : 0 < phaseLR etaTilde alphaEff (K0 + 1) := div_pos heta (pow_pos halphaEff_pos _)
    have : 0 < phaseBatch B beta (K0 + 1) := mul_pos hB (pow_pos hbeta _)
    positivity
  let target : ℝ := max (2 * M / lam i₀) 1
  obtain ⟨K1, hK1⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < c1 / target by positivity) (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨K0 + K1 + 1, ?_⟩
  have hstage0 : c1 ≤
      runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + 1) i₀ := by
    rw [runPhases_succ, runSinglePhase_def]
    have hnonneg : ∀ j, 0 ≤ runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 K0 j :=
      runPhases_nonneg hlam hm0 hsigma.le hB hbeta steps K0
    have hB_pos : 0 < phaseBatch B beta (K0 + 1) := mul_pos hB (pow_pos hbeta (K0 + 1))
    have hamp := iter_sgdDiagStep_amplifies hlam hsigma.le hB_pos
      (hlr_large (K0 + 1) (Nat.le_succ K0)) (hsteps (K0 + 1)) hnonneg
    have hm_nonneg : 0 ≤ 4 ^ steps (K0 + 1) *
        runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 K0 i₀ :=
      mul_nonneg (pow_nonneg (by norm_num) _) (hnonneg i₀)
    dsimp only [c1]
    linarith
  have hgrow : ∀ r : ℕ, 4 ^ r * c1 ≤
      runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + r + 1) i₀ := by
    intro r
    induction r with
    | zero => simpa using hstage0
    | succ r ihr =>
        have hidx : K0 + (r + 1) + 1 = (K0 + r + 1) + 1 := by omega
        rw [hidx, runPhases_succ, runSinglePhase_def]
        have hnonneg : ∀ j,
            0 ≤ runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + r + 1) j :=
          runPhases_nonneg hlam hm0 hsigma.le hB hbeta steps (K0 + r + 1)
        have hB_pos : 0 < phaseBatch B beta ((K0 + r + 1) + 1) :=
          mul_pos hB (pow_pos hbeta ((K0 + r + 1) + 1))
        have hamp := iter_sgdDiagStep_amplifies hlam hsigma.le hB_pos
          (hlr_large ((K0 + r + 1) + 1) (by omega)) (hsteps ((K0 + r + 1) + 1)) hnonneg
        have hnoise_nonneg : 0 ≤ (phaseLR etaTilde alphaEff ((K0 + r + 1) + 1) ^ 2 * sigmaSq /
            phaseBatch B beta ((K0 + r + 1) + 1)) * lam i₀ := by
          have : 0 < phaseLR etaTilde alphaEff ((K0 + r + 1) + 1) :=
            div_pos heta (pow_pos halphaEff_pos _)
          positivity
        have h4_le : (4 : ℝ) ≤ 4 ^ steps ((K0 + r + 1) + 1) := by
          calc
            (4 : ℝ) = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ steps ((K0 + r + 1) + 1) :=
                  pow_le_pow_right₀ (by norm_num) (hsteps ((K0 + r + 1) + 1))
        calc
          4 ^ (r + 1) * c1 = 4 * (4 ^ r * c1) := by rw [pow_succ']; ring
          _ ≤ 4 ^ steps ((K0 + r + 1) + 1) *
                runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + r + 1) i₀ :=
                mul_le_mul h4_le ihr (by positivity) (pow_nonneg (by norm_num) _)
          _ ≤ ((sgdDiagStep lam sigmaSq (phaseLR etaTilde alphaEff ((K0 + r + 1) + 1))
                (phaseBatch B beta ((K0 + r + 1) + 1)))^[steps ((K0 + r + 1) + 1)]
                (runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + r + 1))) i₀ := by
                linarith
  have h4K1 : target ≤ 4 ^ K1 * c1 := by
    have hpow : (1 / 4 : ℝ) ^ K1 = (4 ^ K1)⁻¹ := by
      rw [one_div, inv_pow]
    rw [hpow, inv_lt_comm₀ (pow_pos (by norm_num) K1) (by positivity), inv_div] at hK1
    have hmul := (div_lt_iff₀ hc1_pos).mp hK1
    linarith
  have hm_ge : target ≤
      runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + K1 + 1) i₀ :=
    le_trans h4K1 (hgrow K1)
  have hsingle : lam i₀ *
      runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + K1 + 1) i₀ ≤
      ∑ j, lam j * runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + K1 + 1) j :=
    Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hlam j)
        (runPhases_nonneg hlam hm0 hsigma.le hB hbeta steps (K0 + K1 + 1) j))
      (Finset.mem_univ i₀)
  rw [excessRiskDiag_def]
  have htarget_ge : 2 * M / lam i₀ ≤ target := le_max_left _ _
  have hM_le : M ≤ (1 / 2 : ℝ) * (lam i₀ * target) := by
    have := (div_le_iff₀ hi₀).mp htarget_ge
    linarith
  calc
    M ≤ (1 / 2 : ℝ) * (lam i₀ * target) := hM_le
    _ ≤ (1 / 2 : ℝ) * (lam i₀ *
          runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + K1 + 1) i₀) := by
          gcongr
    _ ≤ (1 / 2 : ℝ) * ∑ j, lam j *
          runPhases lam sigmaSq etaTilde B alphaEff beta steps m0 (K0 + K1 + 1) j := by
          gcongr

end DivergenceConditions

section NGD1DCycle

/-- Scalar sign function `sign(x) ∈ {-1, 0, 1}`. -/
noncomputable def realSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- One step of 1D normalized gradient descent on `L(x) = (1/2) h x^2`:
`x_{t+1} = x_t - η h sign(x_t)`. -/
noncomputable def ngd1DStep (h eta x : ℝ) : ℝ :=
  x - eta * h * realSign x

theorem ngd1DStep_def (h eta x : ℝ) :
    ngd1DStep h eta x = x - eta * h * realSign x := rfl

/-- Trajectory of 1D NGD starting from `x_0`. -/
noncomputable def ngd1DIterate (h eta x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | t + 1 => ngd1DStep h eta (ngd1DIterate h eta x0 t)

@[simp]
theorem ngd1DIterate_zero (h eta x0 : ℝ) : ngd1DIterate h eta x0 0 = x0 := rfl

@[simp]
theorem ngd1DIterate_succ (h eta x0 : ℝ) (t : ℕ) :
    ngd1DIterate h eta x0 (t + 1) = ngd1DStep h eta (ngd1DIterate h eta x0 t) := rfl

/-- Exact 2-cycle oscillation of 1D NGD (`sec:training_at_cbs`, `arxiv.tex:284-288`):
for `h > 0`, `η > 0`, and `0 < x_0 < η h`, `x_{2n} = x_0` and `x_{2n+1} = x_0 - η h`, so the
distance to the minimizer `0` stays bounded away from `0` for all `t`. -/
theorem ngd1D_two_cycle {h eta x0 : ℝ} (hx_pos : 0 < x0) (hx_lt : x0 < eta * h) (n : ℕ) :
    ngd1DIterate h eta x0 (2 * n) = x0 ∧
      ngd1DIterate h eta x0 (2 * n + 1) = x0 - eta * h := by
  have hstep1 : ngd1DStep h eta x0 = x0 - eta * h := by
    simp [ngd1DStep_def, realSign, hx_pos]
  have hneg : x0 - eta * h < 0 := sub_neg.mpr hx_lt
  have hnotpos : ¬ 0 < x0 - eta * h := not_lt.mpr hneg.le
  have hstep2 : ngd1DStep h eta (x0 - eta * h) = x0 := by
    simp [ngd1DStep_def, realSign, hneg, hnotpos]
  induction n with
  | zero =>
      simp [hstep1]
  | succ n ih =>
      have heven : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have hodd : 2 * (n + 1) + 1 = (2 * (n + 1)) + 1 := by omega
      have h1 : ngd1DIterate h eta x0 (2 * (n + 1)) = x0 := by
        rw [heven, ngd1DIterate_succ, ih.2, hstep2]
      refine ⟨h1, ?_⟩
      rw [hodd, ngd1DIterate_succ, h1, hstep1]

end NGD1DCycle

end Papers.arxiv_2510_14717
