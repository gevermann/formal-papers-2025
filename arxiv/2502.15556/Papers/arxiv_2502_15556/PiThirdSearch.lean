module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15556.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# $\pi/3$ Fixed-Point Quantum Continuous Search Algorithm

This module formalizes Appendix A (`sec-pi3-search`, `main.tex:437-469`) of `arXiv:2502.15556`,
adapting Grover's $\pi/3$ fixed-point quantum search to continuous search problems and showing that
its query complexity is $\Theta(1/\lambda)$ (no quadratic quantum speedup).

## Main definitions

- `piThirdPhaseShift`: The selective $\pi/3$ phase-shift unitary
  $R_v = I - (1 - e^{i\pi/3}) |v\rangle\langle v|$ (`main.tex:451-452`).
- `piThirdUnitary`: Recursive unitary sequence $U_0 = U$,
  $U_{m+1} = U_m R_s U_m^\dagger R_t U_m$ (`main.tex:456`, Eq. `eq-pi3-u`).
- `piThirdQueryCount`: Number of oracle calls $q_m = (3^m - 1)/2$ satisfying $2 q_m + 1 = 3^m$
  (`main.tex:458`).

## Main results

- `two_mul_piThirdQueryCount_add_one`: $2 q_m + 1 = 3^m$.
- `piThirdSearch_successProb`: Eq. `eq-pi3-epsilon` (`main.tex:462`),
  $|\langle t | U_m | s \rangle|^2 = 1 - (1 - \lambda)^{3^m} = 1 - (1 - \lambda)^{2 q_m + 1}$.
- `piThirdSearch_tendsto_one`: Asymptotic convergence $|\langle t | U_m | s \rangle|^2 \to 1$ as
  $m \to \infty$ for $0 < \lambda \le 1$ (`main.tex:464`).
- `piThirdSearch_query_iff`, `piThirdSearch_query_suff`, `piThirdSearch_query_lower`: Exact query
  threshold $q_m \ge \frac{1}{2}\big(\frac{\ln\delta}{\ln(1-\lambda)} - 1\big)$, sufficient upper
  bound $\frac{1}{2}(-\frac{\ln\delta}{\lambda} - 1)$, and matching $\Omega(1/\lambda)$ lower bound
  confirming absence of quadratic speedup (`main.tex:464-468`).
- `piThirdSearch_csp_successProb`: Concrete $L^2(X, \mu; \mathbb{C})$ instantiation for a CSP
  with target region $Q$ and state preparation $|\varphi\rangle = U |s\rangle$.
-/

public section

namespace Papers.arxiv_2502_15556

open Complex Filter MeasureTheory
open scoped InnerProductSpace Topology

section PiThirdAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The selective $\pi/3$ phase-shift unitary $R_v = I - (1 - e^{i\pi/3}) |v\rangle\langle v|$
(`main.tex:451-452`). -/
noncomputable def piThirdPhaseShift {v : H} (hv : ‖v‖ = 1) : H ≃ₗᵢ[ℂ] H :=
  phaseInversionEquiv hv (Real.pi / 3)

/-- Recursive $\pi/3$ fixed-point search unitary sequence (`main.tex:456`, Eq. `eq-pi3-u`):
$U_0 = U$ and $U_{m+1} = U_m R_s U_m^\dagger R_t U_m$. -/
noncomputable def piThirdUnitary (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    ℕ → H ≃ₗᵢ[ℂ] H
  | 0 => U
  | m + 1 =>
    let Um := piThirdUnitary U hs ht m
    ((((Um.trans (piThirdPhaseShift ht)).trans Um.symm).trans (piThirdPhaseShift hs)).trans Um)

/-- Number of oracle queries $q_m$ used by `piThirdUnitary` at recursion depth $m$:
$q_0 = 0$ and $q_{m+1} = 3 q_m + 1$ (`main.tex:458`). -/
def piThirdQueryCount : ℕ → ℕ
  | 0 => 0
  | m + 1 => 3 * piThirdQueryCount m + 1

/-- Base case of `piThirdUnitary`. -/
@[simp]
theorem piThirdUnitary_zero (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    piThirdUnitary U hs ht 0 = U := by
  rfl

/-- Step equation for `piThirdUnitary`. -/
theorem piThirdUnitary_succ_apply (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (m : ℕ) (x : H) :
    piThirdUnitary U hs ht (m + 1) x =
      piThirdUnitary U hs ht m
        (piThirdPhaseShift hs
          ((piThirdUnitary U hs ht m).symm
            (piThirdPhaseShift ht (piThirdUnitary U hs ht m x)))) := by
  rfl

/-- Query count identity $2 q_m + 1 = 3^m$ (`main.tex:458`). -/
theorem two_mul_piThirdQueryCount_add_one (m : ℕ) :
    2 * piThirdQueryCount m + 1 = 3 ^ m := by
  induction m with
  | zero => simp [piThirdQueryCount]
  | succ m ih =>
    simp only [piThirdQueryCount]
    calc
      2 * (3 * piThirdQueryCount m + 1) + 1 = 3 * (2 * piThirdQueryCount m + 1) := by ring
      _ = 3 * 3 ^ m := by rw [ih]
      _ = 3 ^ (m + 1) := by ring

/-- Exact closed form for $1 - e^{i\pi/3} = \frac{1}{2} - i \frac{\sqrt{3}}{2}$. -/
private theorem one_sub_exp_pi_div_three :
    1 - Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  have hcos : Complex.cos ((Real.pi / 3 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    push_cast
    rfl
  have hsin : Complex.sin ((Real.pi / 3 : ℝ) : ℂ) = ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_three]
  rw [hcos, hsin]
  ring

/-- Single recursion step for the amplitude $\langle t | U_{m+1} | s \rangle$:
$\langle t | U_{m+1} | s \rangle = a (1 - 2\omega + \omega^2 |a|^2)$ where
$a = \langle t | U_m | s \rangle$ and $\omega = 1 - e^{i\pi/3}$. -/
private theorem piThird_step_inner (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    let ω : ℂ := 1 - Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
    let a : ℂ := ⟪t, U s⟫_ℂ
    ⟪t, U (piThirdPhaseShift hs (U.symm (piThirdPhaseShift ht (U s))))⟫_ℂ =
      a * (1 - 2 * ω + ω ^ 2 * ((‖a‖ ^ 2 : ℝ) : ℂ)) := by
  intro ω a
  have hss : ⟪s, s⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hs]; simp
  have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
  have hconj : ⟪U s, t⟫_ℂ = starRingEnd ℂ a := by
    simp [a]
  have hnorm_sq : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hR_t : piThirdPhaseShift ht (U s) = U s - (ω * a) • t := by
    simp [piThirdPhaseShift, phaseInversionEquiv_apply, phaseInversion_apply, ω, a]
  rw [hR_t, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply]
  have hR_s : piThirdPhaseShift hs (s - (ω * a) • U.symm t) =
      (s - (ω * a) • U.symm t) - (ω * (1 - ω * a * ⟪s, U.symm t⟫_ℂ)) • s := by
    rw [piThirdPhaseShift, phaseInversionEquiv_apply, phaseInversion_apply,
      inner_sub_right, inner_smul_right, hss]
  rw [hR_s, map_sub, map_sub, map_smul, map_smul, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, htt, mul_one]
  have hsUt : ⟪s, U.symm t⟫_ℂ = starRingEnd ℂ a := by
    rw [← U.inner_map_map s (U.symm t), LinearIsometryEquiv.apply_symm_apply, hconj]
  rw [hsUt]
  change a - ω * a - ω * (1 - ω * a * starRingEnd ℂ a) * a =
    a * (1 - 2 * ω + ω ^ 2 * ((‖a‖ ^ 2 : ℝ) : ℂ))
  rw [← hnorm_sq]
  ring

/-- Algebraic modulus identity for the $\pi/3$ step:
if $\omega = 1 - e^{i\pi/3}$ and $|a|^2 = 1 - \varepsilon$, then
$|a (1 - 2\omega + \omega^2 |a|^2)|^2 = 1 - \varepsilon^3$. -/
private theorem piThird_step_norm_sq (a : ℂ) :
    let ω : ℂ := 1 - Complex.exp (Complex.I * ((Real.pi / 3 : ℝ) : ℂ))
    ‖a * (1 - 2 * ω + ω ^ 2 * ((‖a‖ ^ 2 : ℝ) : ℂ))‖ ^ 2 = 1 - (1 - ‖a‖ ^ 2) ^ 3 := by
  intro ω
  set r : ℝ := ‖a‖ ^ 2
  set ε : ℝ := 1 - r
  have hr : r = 1 - ε := by ring
  rw [norm_mul, mul_pow]
  have hω : ω = ((1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    simpa [ω] using one_sub_exp_pi_div_three
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hfactor : 1 - 2 * ω + ω ^ 2 * (r : ℂ) =
      ((-r / 2 : ℝ) : ℂ) + (((Real.sqrt 3 * (2 - r) / 2 : ℝ) : ℂ)) * Complex.I := by
    rw [hω]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, sq,
        Complex.re_ofNat, Complex.im_ofNat]
      linear_combination -(r / 4) * hs3
    · simp only [Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, sq,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
  rw [hfactor]
  have hnorm_fac : ‖((-r / 2 : ℝ) : ℂ) + (((Real.sqrt 3 * (2 - r) / 2 : ℝ) : ℂ)) * Complex.I‖ ^ 2 =
      (-r / 2) ^ 2 + (Real.sqrt 3 * (2 - r) / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [sq]
  rw [hnorm_fac]
  have hs3' : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsimp : (-r / 2) ^ 2 + (Real.sqrt 3 * (2 - r) / 2) ^ 2 = 1 + ε + ε ^ 2 := by
    rw [hr]
    have : (Real.sqrt 3 * (2 - (1 - ε)) / 2) ^ 2 =
        Real.sqrt 3 ^ 2 * (1 + ε) ^ 2 / 4 := by ring
    rw [this, hs3']
    ring
  rw [hsimp]
  change r * (1 + ε + ε ^ 2) = 1 - ε ^ 3
  rw [hr]
  ring

/-- Eq. `eq-pi3-epsilon` (`main.tex:462`): after $m$ recursion steps ($q_m = (3^m - 1)/2$ queries),
the success probability is $|\langle t | U_m | s \rangle|^2 = 1 - (1 - \lambda)^{3^m}$. -/
theorem piThirdSearch_successProb (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (m : ℕ) :
    ‖⟪t, piThirdUnitary U hs ht m s⟫_ℂ‖ ^ 2 = 1 - (1 - ‖⟪t, U s⟫_ℂ‖ ^ 2) ^ (3 ^ m) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [piThirdUnitary_succ_apply, piThird_step_inner (piThirdUnitary U hs ht m) hs ht,
      piThird_step_norm_sq, ih]
    rw [sub_sub_cancel, ← pow_mul, pow_succ 3 m]

/-- Equivalent form in terms of query count $q_m$:
$|\langle t | U_m | s \rangle|^2 = 1 - (1 - \lambda)^{2 q_m + 1}$ (`main.tex:462`). -/
theorem piThirdSearch_successProb_queryCount (U : H ≃ₗᵢ[ℂ] H) {s t : H}
    (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (m : ℕ) :
    ‖⟪t, piThirdUnitary U hs ht m s⟫_ℂ‖ ^ 2 =
      1 - (1 - ‖⟪t, U s⟫_ℂ‖ ^ 2) ^ (2 * piThirdQueryCount m + 1) := by
  rw [two_mul_piThirdQueryCount_add_one, piThirdSearch_successProb]

/-- Fixed-point convergence (`main.tex:464`): when $\lambda = |\langle t | U | s \rangle|^2 > 0$,
we have $|\langle t | U_m | s \rangle|^2 \to 1$ monotonically as $m \to \infty$. -/
theorem piThirdSearch_tendsto_one (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (hlam : 0 < ‖⟪t, U s⟫_ℂ‖ ^ 2) :
    Tendsto (fun m ↦ ‖⟪t, piThirdUnitary U hs ht m s⟫_ℂ‖ ^ 2) atTop (𝓝 1) := by
  have hle1 : ‖⟪t, U s⟫_ℂ‖ ^ 2 ≤ 1 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) t (U s)
    rw [ht, U.norm_map, hs, mul_one] at hcs
    nlinarith [norm_nonneg ⟪t, U s⟫_ℂ]
  have hε0 : 0 ≤ 1 - ‖⟪t, U s⟫_ℂ‖ ^ 2 := by linarith
  have hε1 : 1 - ‖⟪t, U s⟫_ℂ‖ ^ 2 < 1 := by linarith
  have hpow : Tendsto (fun m ↦ (1 - ‖⟪t, U s⟫_ℂ‖ ^ 2) ^ (3 ^ m)) atTop (𝓝 0) := by
    refine (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε1).comp ?_
    exact tendsto_atTop_mono (fun m ↦ (Nat.lt_pow_self (a := 3) (n := m) (by norm_num)).le)
      tendsto_id
  have h1 : Tendsto (fun m ↦ 1 - (1 - ‖⟪t, U s⟫_ℂ‖ ^ 2) ^ (3 ^ m)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  simpa [piThirdSearch_successProb] using h1

/-- Exact query characterization (`main.tex:464`): for $0 < \delta < 1$ and $0 < \lambda < 1$,
$|\langle t | U_m | s \rangle|^2 \ge 1 - \delta$ holds if and only if
$q_m \ge \frac{1}{2}\big(\frac{\ln\delta}{\ln(1 - \lambda)} - 1\big)$. -/
theorem piThirdSearch_query_iff (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hlam0 : 0 < ‖⟪t, U s⟫_ℂ‖ ^ 2) (hlam1 : ‖⟪t, U s⟫_ℂ‖ ^ 2 < 1)
    (m : ℕ) :
    1 - δ ≤ ‖⟪t, piThirdUnitary U hs ht m s⟫_ℂ‖ ^ 2 ↔
      (Real.log δ / Real.log (1 - ‖⟪t, U s⟫_ℂ‖ ^ 2) - 1) / 2 ≤ (piThirdQueryCount m : ℝ) := by
  set lam : ℝ := ‖⟪t, U s⟫_ℂ‖ ^ 2
  have hε0 : 0 < 1 - lam := by linarith
  have hε1 : 1 - lam < 1 := by linarith
  have hlog_neg : Real.log (1 - lam) < 0 := Real.log_neg hε0 hε1
  rw [piThirdSearch_successProb_queryCount]
  change 1 - δ ≤ 1 - (1 - lam) ^ (2 * piThirdQueryCount m + 1) ↔ _
  have h1 : 1 - δ ≤ 1 - (1 - lam) ^ (2 * piThirdQueryCount m + 1) ↔
      (1 - lam) ^ (2 * piThirdQueryCount m + 1) ≤ δ := by
    constructor <;> intro h <;> linarith
  rw [h1]
  have h2 : (1 - lam) ^ (2 * piThirdQueryCount m + 1) ≤ δ ↔
      Real.log ((1 - lam) ^ (2 * piThirdQueryCount m + 1)) ≤ Real.log δ :=
    (Real.log_le_log_iff (pow_pos hε0 _) hδ0).symm
  rw [h2, Real.log_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  constructor
  · intro h
    have hdiv : Real.log δ / Real.log (1 - lam) ≤ 2 * (piThirdQueryCount m : ℝ) + 1 :=
      (div_le_iff_of_neg hlog_neg).mpr h
    linarith
  · intro h
    have hdiv : Real.log δ / Real.log (1 - lam) ≤ 2 * (piThirdQueryCount m : ℝ) + 1 := by linarith
    exact (div_le_iff_of_neg hlog_neg).mp hdiv

/-- Sufficient $\mathcal{O}(1/\lambda)$ query bound (`main.tex:466`): if
$q_m \ge \frac{1}{2}(-\frac{\ln\delta}{\lambda} - 1)$, then
$|\langle t | U_m | s \rangle|^2 \ge 1 - \delta$. -/
theorem piThirdSearch_query_suff (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlam0 : 0 < ‖⟪t, U s⟫_ℂ‖ ^ 2) (hlam1 : ‖⟪t, U s⟫_ℂ‖ ^ 2 < 1)
    {m : ℕ} (hq : (-Real.log δ / ‖⟪t, U s⟫_ℂ‖ ^ 2 - 1) / 2 ≤ (piThirdQueryCount m : ℝ)) :
    1 - δ ≤ ‖⟪t, piThirdUnitary U hs ht m s⟫_ℂ‖ ^ 2 := by
  set lam : ℝ := ‖⟪t, U s⟫_ℂ‖ ^ 2
  rw [piThirdSearch_query_iff U hs ht hδ0 hlam0 hlam1]
  have hε0 : 0 < 1 - lam := by linarith
  have hlog_le : Real.log (1 - lam) ≤ -lam := by
    have h := Real.log_le_sub_one_of_pos hε0
    linarith
  have hlogδ_neg : Real.log δ < 0 := Real.log_neg hδ0 hδ1
  have hlogε_neg : Real.log (1 - lam) < 0 := Real.log_neg hε0 (by linarith)
  have hcomp : Real.log δ / Real.log (1 - lam) ≤ -Real.log δ / lam := by
    have h1 : Real.log δ / Real.log (1 - lam) = (-Real.log δ) / (-Real.log (1 - lam)) := by
      rw [neg_div_neg_eq]
    rw [h1]
    have hpos1 : 0 < -Real.log (1 - lam) := by linarith
    have hle2 : lam ≤ -Real.log (1 - lam) := by linarith
    have hnum_pos : 0 < -Real.log δ := by linarith
    rw [div_le_div_iff₀ hpos1 hlam0]
    nlinarith
  linarith

/-- Matching $\Omega(1/\lambda)$ lower bound (`main.tex:466-468`), confirming no quadratic speedup:
for $0 < \delta < 1$ and $0 < \lambda < 1$, $|\langle t | U_m | s \rangle|^2 \ge 1 - \delta$
forces $q_m \ge \frac{1}{2}\big(\frac{(1-\lambda)(-\ln\delta)}{\lambda} - 1\big)$. -/
theorem piThirdSearch_query_lower (U : H ≃ₗᵢ[ℂ] H) {s t : H} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hlam0 : 0 < ‖⟪t, U s⟫_ℂ‖ ^ 2) (hlam1 : ‖⟪t, U s⟫_ℂ‖ ^ 2 < 1)
    {m : ℕ} (hsucc : 1 - δ ≤ ‖⟪t, piThirdUnitary U hs ht m s⟫_ℂ‖ ^ 2) :
    ((1 - ‖⟪t, U s⟫_ℂ‖ ^ 2) * (-Real.log δ) / ‖⟪t, U s⟫_ℂ‖ ^ 2 - 1) / 2 ≤
      (piThirdQueryCount m : ℝ) := by
  set lam : ℝ := ‖⟪t, U s⟫_ℂ‖ ^ 2
  have hq := (piThirdSearch_query_iff U hs ht hδ0 hlam0 hlam1 m).mp hsucc
  have hε0 : 0 < 1 - lam := by linarith
  have hinv_pos : 0 < (1 - lam)⁻¹ := inv_pos.mpr hε0
  have hden_le : -Real.log (1 - lam) ≤ lam / (1 - lam) := by
    have h := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at h
    have hsub : (1 - lam)⁻¹ - 1 = lam / (1 - lam) := by
      field_simp [hε0.ne']
      ring
    linarith
  have hpos_den : 0 < -Real.log (1 - lam) := by
    have := Real.log_neg hε0 (by linarith : 1 - lam < 1)
    linarith
  have hnum_pos : 0 < -Real.log δ := by
    have := Real.log_neg hδ0 hδ1
    linarith
  have hcomp : (1 - lam) * (-Real.log δ) / lam ≤ Real.log δ / Real.log (1 - lam) := by
    rw [show Real.log δ / Real.log (1 - lam) = (-Real.log δ) / (-Real.log (1 - lam)) by
      rw [neg_div_neg_eq]]
    rw [div_le_div_iff₀ hlam0 hpos_den]
    have hmul : (1 - lam) * (-Real.log (1 - lam)) ≤ lam := by
      have h := mul_le_mul_of_nonneg_left hden_le hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at h
    nlinarith
  linarith

/-- Concrete $L^2(X, \mu; \mathbb{C})$ instantiation of the $\pi/3$ fixed-point continuous search
algorithm (`main.tex:442-463`) for $|\varphi\rangle = U |s\rangle$ and target region $Q$. -/
theorem piThirdSearch_csp_successProb {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Q : Set X} (hQ : MeasurableSet Q) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) {s : Lp ℂ 2 μ}
    (hs : ‖s‖ = 1) (hlam : 0 < targetOverlap Q hQ (U s)) (m : ℕ) :
    ‖⟪targetState Q hQ (U s),
        piThirdUnitary U hs (norm_targetState hQ hlam) m s⟫_ℂ‖ ^ 2 =
      1 - (1 - targetOverlap Q hQ (U s)) ^ (3 ^ m) := by
  rw [piThirdSearch_successProb, norm_sq_inner_targetState hQ hlam]

end PiThirdAlgorithm

end Papers.arxiv_2502_15556

end
