module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Tebaldi, Roberto Zanasi, "On the
   Analysis of Qualitative Nyquist Plots", arXiv:2503.23805 (v1),
   https://arxiv.org/abs/2503.23805, DOI: https://doi.org/10.1016/j.sysconle.2025.106164.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2503_23805.TransferFunction

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Polynomial

/-!
# Power Series Expansion, $\Delta_{\tau_k}$ Parameters, and Recursive Coefficient Identities

Formalizes the Taylor expansion, even/odd frequency-response decomposition, parameter
$\Delta_{\tau_k}$, determinant $\Delta_{ij}$, odd-index recursion, and repaired all-index
recursion
(`\label{Prop_Gi_all}`, $k \ge 1$) of Tebaldi and Zanasi (2025), *On the Analysis of Qualitative
Nyquist Plots* (`arXiv:2503.23805v1`).

## Main declarations

- `Papers.arxiv_2503_23805.taylorSeries`, `Papers.arxiv_2503_23805.taylorCoeff`,
  `Papers.arxiv_2503_23805.taylorPartialSum`, `Papers.arxiv_2503_23805.remainderPoly`,
  `Papers.arxiv_2503_23805.evalComplex_sub_taylorPartialSum`.
- `Papers.arxiv_2503_23805.analyticAt_evalComplex_zero`,
  `Papers.arxiv_2503_23805.taylorCoeff_eq_iteratedDeriv_div_factorial`,
  `Papers.arxiv_2503_23805.hasSum_evalComplex_taylorCoeff`.
- `Papers.arxiv_2503_23805.evenPart`, `Papers.arxiv_2503_23805.oddPart`,
  `Papers.arxiv_2503_23805.hasSum_freqResp_even_add_I_mul_odd`,
  `Papers.arxiv_2503_23805.freqResp_eq_evenPart_add_I_mul_oddPart`.
- `Papers.arxiv_2503_23805.deltaTau`, `Papers.arxiv_2503_23805.detCoeff`,
  `Papers.arxiv_2503_23805.nablaCoeff`, `Papers.arxiv_2503_23805.denomQuadCoeff`.
- `Papers.arxiv_2503_23805.taylorCoeff_odd_eq`,
  `Papers.arxiv_2503_23805.taylorCoeff_odd_of_vanishing`,
  `Papers.arxiv_2503_23805.deltaTau_odd_of_vanishing`,
  `Papers.arxiv_2503_23805.taylorCoeff_rec`.

## Source correspondence

- `\label{Gs}`: `taylorSeries`, `taylorCoeff`, `taylorCoeff_eq_iteratedDeriv_div_factorial`,
  `hasSum_evalComplex_taylorCoeff`.
- `\label{Gjw}`: `evenPart`, `oddPart`, `hasSum_freqResp_even_add_I_mul_odd`,
  `freqResp_eq_evenPart_add_I_mul_oddPart`, `re_freqResp_eq_evenPart`,
  `im_freqResp_eq_mul_oddPart`.
- `\label{Def_Delta_tau}`: `deltaTau`.
- `\label{Def_1}`: `detCoeff`, `detCoeff_eq_matrix_det`.
- `\label{Prop_Gi_odd}`: `nablaCoeff`, `denomQuadCoeff`, `taylorCoeff_odd_eq`.
- `\label{New_Delta_tau}` (algebraic part): `taylorCoeff_odd_of_vanishing`,
  `deltaTau_odd_of_vanishing`.
- `\label{Prop_Gi_all}`: `taylorCoeff_rec` (valid for $k \ge 1$, with base case
  `taylorCoeff_zero`).

## Formalization Notes

In Property 3, the recurrence formula is stated for $k \ge 0$, whereas at
$k = 0$ the right-hand side vanishes while $G_0 = a_0 / b_0 \neq 0$; we formalize the valid range
$k \ge 1$ together with the base case $G_0 = a_0 / b_0$.
-/

@[expose] public section

open Complex Filter Polynomial PowerSeries
open scoped Topology

namespace Papers.arxiv_2503_23805

/-! ### Formal Taylor series, truncation remainder, and analytic convergence -/

/-- Formal Taylor power series $\sum_{k=0}^\infty G_k s^k = A(s) B(s)^{-1}$ of $G(s) = A(s)/B(s)$
at $s = 0$. -/
noncomputable def taylorSeries (A B : ℝ[X]) : PowerSeries ℝ :=
  (A : PowerSeries ℝ) * (B : PowerSeries ℝ)⁻¹

theorem taylorSeries_def (A B : ℝ[X]) :
    taylorSeries A B = (A : PowerSeries ℝ) * (B : PowerSeries ℝ)⁻¹ := rfl

/-- $k$-th Taylor coefficient $G_k$ of $G(s) = A(s) / B(s)$ at $s = 0$. -/
noncomputable def taylorCoeff (A B : ℝ[X]) (k : ℕ) : ℝ :=
  PowerSeries.coeff k (taylorSeries A B)

theorem taylorCoeff_def (A B : ℝ[X]) (k : ℕ) :
    taylorCoeff A B k = PowerSeries.coeff k (taylorSeries A B) := rfl

@[simp]
lemma taylorCoeff_zero (A B : ℝ[X]) :
    taylorCoeff A B 0 = staticGain A B := by
  rw [taylorCoeff_def, taylorSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    PowerSeries.constantCoeff_inv, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
    staticGain_def, div_eq_mul_inv]

/-- Clearing the denominator in formal power series: $G(s) B(s) = A(s)$ whenever $b_0 \neq 0$. -/
theorem taylorSeries_mul_denom {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    taylorSeries A B * (B : PowerSeries ℝ) = (A : PowerSeries ℝ) := by
  have hconst : PowerSeries.constantCoeff (B : PowerSeries ℝ) ≠ 0 := by
    simpa using hB
  rw [taylorSeries_def, mul_assoc, PowerSeries.inv_mul_cancel _ hconst, mul_one]

/-- Coefficient-wise Cauchy product relation $\sum_{j=0}^k G_{k-j} b_j = a_k$ when $b_0 \neq 0$. -/
theorem sum_taylorCoeff_mul_coeff {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), taylorCoeff A B (k - j) * B.coeff j = A.coeff k := by
  have h := congrArg (PowerSeries.coeff k) (taylorSeries_mul_denom (A := A) hB)
  rw [Polynomial.coeff_coe, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (taylorSeries A B) * PowerSeries.coeff j (B : PowerSeries ℝ)),
    ← Finset.sum_range_reflect] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k + 1 := Finset.mem_range.mp hj
  have h1 : k.succ - 1 - j = k - j := by omega
  have h2 : k - (k - j) = j := by omega
  simp only [taylorCoeff_def, Polynomial.coeff_coe, h1, h2]

/-- $N$-th Taylor partial sum $\sum_{k=0}^N G_k X^k \in \mathbb{R}[X]$. -/
noncomputable def taylorPartialSum (A B : ℝ[X]) (N : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (N + 1), Polynomial.C (taylorCoeff A B k) * Polynomial.X ^ k

theorem taylorPartialSum_def (A B : ℝ[X]) (N : ℕ) :
    taylorPartialSum A B N =
      ∑ k ∈ Finset.range (N + 1), Polynomial.C (taylorCoeff A B k) * Polynomial.X ^ k := rfl

lemma coeff_taylorPartialSum (A B : ℝ[X]) (N k : ℕ) :
    (taylorPartialSum A B N).coeff k = if k ≤ N then taylorCoeff A B k else 0 := by
  simp only [taylorPartialSum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hne
      rw [ite_eq_right_iff]
      intro hbk
      exact (hne hbk.symm).elim
    · intro hk_not
      exact (hk_not (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · exact Finset.sum_eq_zero fun b hb ↦ by
      have hlt : b < N + 1 := Finset.mem_range.mp hb
      rw [ite_eq_right_iff]
      intro hbk
      omega

/-- Exact quotient polynomial $Q_N \in \mathbb{R}[X]$ such that
$A(s) - B(s) \sum_{k=0}^N G_k s^k = s^{N+1} Q_N(s)$. -/
noncomputable def remainderPoly (A B : ℝ[X]) (N : ℕ) : ℝ[X] :=
  let R := A - B * taylorPartialSum A B N
  ∑ i ∈ Finset.range (R.natDegree + 1),
    Polynomial.C (R.coeff (N + 1 + i)) * Polynomial.X ^ i

private lemma coeff_sub_mul_taylorPartialSum_eq_zero {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0)
    (N k : ℕ) (hk : k ≤ N) :
    (A - B * taylorPartialSum A B N).coeff k = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ B.coeff i * (taylorPartialSum A B N).coeff j)]
  have hsum : ∑ i ∈ Finset.range (k + 1), B.coeff i * (taylorPartialSum A B N).coeff (k - i) =
      ∑ i ∈ Finset.range (k + 1), taylorCoeff A B (k - i) * B.coeff i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_le : k - i ≤ N := by omega
    rw [coeff_taylorPartialSum, ite_eq_left_iff.mpr (fun h ↦ (h hi_le).elim), mul_comm]
  rw [hsum, sum_taylorCoeff_mul_coeff hB k, sub_self]

/-- Polynomial remainder identity $A - B S_N = X^{N+1} Q_N$. -/
theorem sub_mul_taylorPartialSum_eq {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) (N : ℕ) :
    A - B * taylorPartialSum A B N = Polynomial.X ^ (N + 1) * remainderPoly A B N := by
  set R := A - B * taylorPartialSum A B N
  ext k
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hk
  · simp only [remainderPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    set m := k - (N + 1)
    have hkm : N + 1 + m = k := by omega
    by_cases hm : m < R.natDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp [hkm, R]
      · intro i _ hne
        rw [ite_eq_right_iff]
        intro him
        exact (hne him.symm).elim
      · intro hm_not
        exact (hm_not (Finset.mem_range.mpr hm)).elim
    · rw [Finset.sum_eq_zero fun i hi ↦ by
          have hi_lt : i < R.natDegree + 1 := Finset.mem_range.mp hi
          rw [ite_eq_right_iff]
          intro him
          exact (hm (him ▸ hi_lt)).elim]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · exact coeff_sub_mul_taylorPartialSum_eq_zero hB N k (by omega)

/-- Exact complex Taylor remainder formula for $G(s)$ at any $s \in \mathbb{C}$ with $B(s) \neq 0$:
$G(s) - \sum_{k=0}^N G_k s^k = s^{N+1} Q_N(s) / B(s)$. -/
theorem evalComplex_sub_taylorPartialSum {A B : ℝ[X]} (hB0 : B.coeff 0 ≠ 0) (N : ℕ) {s : ℂ}
    (hBs : (B.map (algebraMap ℝ ℂ)).eval s ≠ 0) :
    evalComplex A B s - ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval s =
      s ^ (N + 1) * ((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval s /
        (B.map (algebraMap ℝ ℂ)).eval s := by
  have hpoly := congrArg (fun P : ℝ[X] ↦ (P.map (algebraMap ℝ ℂ)).eval s)
    (sub_mul_taylorPartialSum_eq (A := A) hB0 N)
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hpoly
  rw [evalComplex_def, eq_div_iff hBs, sub_mul, div_mul_cancel₀ _ hBs, mul_comm _
    ((B.map (algebraMap ℝ ℂ)).eval s), hpoly]

private lemma analyticAt_polynomial_eval (P : ℝ[X]) (z₀ : ℂ) :
    AnalyticAt ℂ (fun s : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval s) z₀ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfun : (fun s : ℂ ↦ ((p + q).map (algebraMap ℝ ℂ)).eval s) =
        (fun s ↦ (p.map (algebraMap ℝ ℂ)).eval s) +
          (fun s ↦ (q.map (algebraMap ℝ ℂ)).eval s) := by
      ext s
      simp
    rw [hfun]
    exact hp.add hq
  | monomial n a =>
    have hfun : (fun s : ℂ ↦ ((Polynomial.monomial n a).map (algebraMap ℝ ℂ)).eval s) =
        (fun _ ↦ (a : ℂ)) * (fun s : ℂ ↦ s) ^ n := by
      ext s
      simp
    rw [hfun]
    exact analyticAt_const.mul (analyticAt_id.pow n)

/-- $G(s) = A(s)/B(s)$ is complex-analytic at $s = 0$ whenever $b_0 \neq 0$. -/
theorem analyticAt_evalComplex_zero {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    AnalyticAt ℂ (evalComplex A B) 0 := by
  have hBc : (B.map (algebraMap ℝ ℂ)).eval (0 : ℂ) ≠ 0 := by
    simpa [Polynomial.eval_map, Polynomial.eval₂_at_zero] using hB
  exact (analyticAt_polynomial_eval A 0).div (analyticAt_polynomial_eval B 0) hBc

private lemma isBigO_evalComplex_sub_taylorPartialSum {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) (N : ℕ) :
    (fun s : ℂ ↦ evalComplex A B s - ((taylorPartialSum A B N).map (algebraMap ℝ ℂ)).eval s)
      =O[𝓝 (0 : ℂ)] fun s ↦ ‖s‖ ^ (N + 1) := by
  have hBcont : Continuous (fun s : ℂ ↦ (B.map (algebraMap ℝ ℂ)).eval s) :=
    (B.map (algebraMap ℝ ℂ)).continuous
  have hB0c : (B.map (algebraMap ℝ ℂ)).eval (0 : ℂ) ≠ 0 := by
    simpa [Polynomial.eval_map, Polynomial.eval₂_at_zero] using hB
  have hQcont : ContinuousAt
      (fun s : ℂ ↦ ((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval s /
        (B.map (algebraMap ℝ ℂ)).eval s) 0 :=
    ((remainderPoly A B N).map (algebraMap ℝ ℂ)).continuous.continuousAt.div
      hBcont.continuousAt hB0c
  set q0 : ℂ :=
    ((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval 0 / (B.map (algebraMap ℝ ℂ)).eval 0
  set c : ℝ := ‖q0‖ + 1
  have h_bound : ∀ᶠ s : ℂ in 𝓝 0,
      ‖((remainderPoly A B N).map (algebraMap ℝ ℂ)).eval s /
        (B.map (algebraMap ℝ ℂ)).eval s‖ ≤ c :=
    hQcont.norm.eventually_le_const (lt_add_one ‖q0‖)
  have hB_ne : ∀ᶠ s : ℂ in 𝓝 0, (B.map (algebraMap ℝ ℂ)).eval s ≠ 0 :=
    hBcont.continuousAt.eventually_ne hB0c
  refine Asymptotics.isBigO_iff.mpr ⟨c, ?_⟩
  filter_upwards [h_bound, hB_ne] with s hs_bound hBs
  rw [evalComplex_sub_taylorPartialSum hB N hBs, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv,
    norm_mul, norm_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg s) (N + 1))]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hs_bound (pow_nonneg (norm_nonneg s) (N + 1))

private lemma coeff_eq_zero_of_mul_pow_isBigO {k : ℕ} {c : ℂ}
    (h : (fun y : ℂ ↦ c * y ^ k) =O[𝓝 (0 : ℂ)] fun y ↦ ‖y‖ ^ (k + 1)) : c = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm ?_ (norm_nonneg c)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp h
  obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.mp hC_ev
  set t : ℝ := min (δ / 2) (ε / (|C| + 1))
  have ht_pos : 0 < t := lt_min (by positivity) (div_pos hε (by positivity))
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    linarith [min_le_left (δ / 2) (ε / (|C| + 1))]
  have h_ineq := hδ ht_mem
  simp only [Set.mem_ofPred_eq, norm_mul, norm_pow, norm_norm, Complex.norm_real] at h_ineq
  have h_ineq' : ‖c‖ * t ^ k ≤ C * t * t ^ k := by
    simpa [Real.norm_of_nonneg ht_pos.le, pow_succ', ← mul_assoc] using h_ineq
  have htk : 0 < t ^ k := pow_pos ht_pos k
  have h_le : ‖c‖ ≤ C * t := le_of_mul_le_mul_right h_ineq' htk
  calc
    ‖c‖ ≤ C * t := h_le
    _ ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht_pos.le
    _ ≤ |C| * (ε / (|C| + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg C)
    _ ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg C, hε]

private lemma taylorCoeff_eq_coeff_of_hasFPowerSeries {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∀ k : ℕ, (taylorCoeff A B k : ℂ) = iteratedDeriv k (evalComplex A B) 0 / k.factorial := by
  have hAn := analyticAt_evalComplex_zero (A := A) hB
  set pCoeff : ℕ → ℂ := fun k ↦ iteratedDeriv k (evalComplex A B) 0 / k.factorial
  set p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ pCoeff
  have hr : HasFPowerSeriesAt (evalComplex A B) p 0 := hAn.hasFPowerSeriesAt
  have hp_eq : ∀ k : ℕ, (taylorCoeff A B k : ℂ) = pCoeff k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have h1 : (fun y : ℂ ↦ evalComplex A B y - p.partialSum (k + 1) y)
          =O[𝓝 (0 : ℂ)] fun y ↦ ‖y‖ ^ (k + 1) := by
        simpa only [zero_add] using hr.isBigO_sub_partialSum_pow (k + 1)
      have h2 : (fun y : ℂ ↦
          evalComplex A B y - ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval y)
          =O[𝓝 (0 : ℂ)] fun y ↦ ‖y‖ ^ (k + 1) :=
        isBigO_evalComplex_sub_taylorPartialSum hB k
      have hdiff : (fun y : ℂ ↦
          p.partialSum (k + 1) y - ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval y)
          =O[𝓝 (0 : ℂ)] fun y ↦ ‖y‖ ^ (k + 1) := by
        simpa only [sub_sub_sub_cancel_left] using h2.sub h1
      have hfun : (fun y : ℂ ↦
          p.partialSum (k + 1) y - ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval y) =
          fun y ↦ (pCoeff k - (taylorCoeff A B k : ℂ)) * y ^ k := by
        ext y
        have hp_sum : p.partialSum (k + 1) y = ∑ j ∈ Finset.range (k + 1), pCoeff j * y ^ j := by
          simp only [FormalMultilinearSeries.partialSum, p,
            FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
        have hpoly_sum : ((taylorPartialSum A B k).map (algebraMap ℝ ℂ)).eval y =
            ∑ j ∈ Finset.range (k + 1), (taylorCoeff A B j : ℂ) * y ^ j := by
          let φ : ℝ[X] →+* ℂ :=
            (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (algebraMap ℝ ℂ))
          change φ (taylorPartialSum A B k) = _
          simp [taylorPartialSum, map_sum, φ]
        rw [hp_sum, hpoly_sum, Finset.sum_range_succ, Finset.sum_range_succ]
        have h_init : ∑ j ∈ Finset.range k, pCoeff j * y ^ j =
            ∑ j ∈ Finset.range k, (taylorCoeff A B j : ℂ) * y ^ j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [ih j (Finset.mem_range.mp hj)]
        rw [h_init]
        ring
      rw [hfun] at hdiff
      have h0 : pCoeff k - (taylorCoeff A B k : ℂ) = 0 := coeff_eq_zero_of_mul_pow_isBigO hdiff
      exact (sub_eq_zero.mp h0).symm
  exact hp_eq

/-- Exact match between the formal Taylor coefficients $G_k$ and the complex derivatives
$\frac{1}{k!} \frac{d^k G}{ds^k}(0)$ from `\label{Gs}`. -/
theorem taylorCoeff_eq_iteratedDeriv_div_factorial {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) (k : ℕ) :
    (taylorCoeff A B k : ℂ) = iteratedDeriv k (evalComplex A B) 0 / k.factorial :=
  taylorCoeff_eq_coeff_of_hasFPowerSeries hB k

/-- Convergent complex Taylor expansion $G(s) = \sum_{k=0}^\infty G_k s^k$ near $s = 0$. -/
theorem hasSum_evalComplex_taylorCoeff {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ s : ℂ, ‖s‖ < R →
      HasSum (fun k : ℕ ↦ (taylorCoeff A B k : ℂ) * s ^ k) (evalComplex A B s) := by
  rcases (analyticAt_evalComplex_zero (A := A) hB).hasFPowerSeriesAt with ⟨r, hr⟩
  have h_pos : 0 < r := hr.r_pos
  rcases ENNReal.lt_iff_exists_real_btwn.mp h_pos with ⟨R, _, hR0, hRr⟩
  have hRpos : 0 < R := ENNReal.ofReal_pos.mp hR0
  refine ⟨R, hRpos, fun s hs ↦ ?_⟩
  have hsr : s ∈ Metric.eball (0 : ℂ) r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hs.le) hRr
  have hsum := hr.hasSum hsr
  simpa only [zero_add] using hsum.congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← taylorCoeff_eq_iteratedDeriv_div_factorial hB k]

/-! ### Even/odd decomposition of $G(j\omega)$ and $\Delta_{\tau_k}$ parameters -/

/-- Even part $G_{\mathrm{ev}}(\omega) = \sum_{n=0}^\infty G_{2n} (-1)^n \omega^{2n}$ of
$G(j\omega)$ from `\label{Gjw}`. -/
noncomputable def evenPart (A B : ℝ[X]) (ω : ℝ) : ℝ :=
  ∑' n : ℕ, taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n)

theorem evenPart_def (A B : ℝ[X]) (ω : ℝ) :
    evenPart A B ω = ∑' n : ℕ, taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n) := rfl

/-- Odd factor $G_{\mathrm{od}}(\omega) = \sum_{n=0}^\infty G_{2n+1} (-1)^n \omega^{2n}$ of
$G(j\omega)$ from `\label{Gjw}`. -/
noncomputable def oddPart (A B : ℝ[X]) (ω : ℝ) : ℝ :=
  ∑' n : ℕ, taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n)

theorem oddPart_def (A B : ℝ[X]) (ω : ℝ) :
    oddPart A B ω = ∑' n : ℕ, taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) := rfl

private lemma summable_taylorCoeff_bound {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, |taylorCoeff A B k| * R ^ k ≤ C := by
  rcases hasSum_evalComplex_taylorCoeff (A := A) hB with ⟨R₀, hR₀, hsum⟩
  set R : ℝ := R₀ / 2
  have hRpos : 0 < R := by positivity
  have hnormR : ‖(R : ℂ)‖ < R₀ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hRpos.le]
    exact half_lt_self hR₀
  have htend := (hsum (R : ℂ) hnormR).summable.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  set M : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
    fun k ↦ |taylorCoeff A B k| * R ^ k
  refine ⟨R, hRpos, max M 1, le_max_of_le_right zero_le_one, fun k ↦ ?_⟩
  by_cases hk : k ≤ N
  · exact le_trans (Finset.le_sup' (fun j ↦ |taylorCoeff A B j| * R ^ j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (le_max_left M 1)
  · have hkN : N ≤ k := by omega
    have hlt := hN k hkN
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hRpos.le] at hlt
    exact le_trans hlt.le (le_max_right M 1)

private lemma summable_evenPart_of_le {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : ℝ, |ω| < R →
      Summable (fun n : ℕ ↦ taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n)) := by
  rcases summable_taylorCoeff_bound (A := A) hB with ⟨R, hR, C, _, hbound⟩
  refine ⟨R, hR, fun ω hω ↦ ?_⟩
  set r : ℝ := (|ω| / R) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt : r < 1 := by
    have hdiv : |ω| / R < 1 := (div_lt_one hR).mpr hω
    have hdiv_nn : 0 ≤ |ω| / R := div_nonneg (abs_nonneg ω) hR.le
    nlinarith
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ C * r ^ n)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left C) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_pow]
  have hRn : R ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hR.ne'
  have hrn : r ^ n = (|ω| ^ (2 * n)) / R ^ (2 * n) := by
    rw [← pow_mul, div_pow, mul_comm 2 n]
  calc
    |taylorCoeff A B (2 * n)| * |ω| ^ (2 * n)
        = (|taylorCoeff A B (2 * n)| * R ^ (2 * n)) * (|ω| ^ (2 * n) / R ^ (2 * n)) := by
          field_simp [hRn]
    _ ≤ C * (|ω| ^ (2 * n) / R ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right (hbound (2 * n)) (by positivity)
    _ = C * r ^ n := by rw [hrn]

private lemma summable_oddPart_of_le {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : ℝ, |ω| < R →
      Summable (fun n : ℕ ↦ taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n)) := by
  rcases summable_taylorCoeff_bound (A := A) hB with ⟨R, hR, C, _, hbound⟩
  refine ⟨R, hR, fun ω hω ↦ ?_⟩
  set r : ℝ := (|ω| / R) ^ 2
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt : r < 1 := by
    have hdiv : |ω| / R < 1 := (div_lt_one hR).mpr hω
    have hdiv_nn : 0 ≤ |ω| / R := div_nonneg (abs_nonneg ω) hR.le
    nlinarith
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (C / R) * r ^ n)
    ((summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (C / R)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    abs_pow]
  have hbd : |taylorCoeff A B (2 * n + 1)| * R ^ (2 * n) ≤ C / R := by
    rw [le_div_iff₀ hR, mul_assoc, ← pow_succ]
    exact hbound (2 * n + 1)
  have hRn : R ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hR.ne'
  have hrn : r ^ n = (|ω| ^ (2 * n)) / R ^ (2 * n) := by
    rw [← pow_mul, div_pow, mul_comm 2 n]
  calc
    |taylorCoeff A B (2 * n + 1)| * |ω| ^ (2 * n)
        = (|taylorCoeff A B (2 * n + 1)| * R ^ (2 * n)) * (|ω| ^ (2 * n) / R ^ (2 * n)) := by
          field_simp [hRn]
    _ ≤ (C / R) * (|ω| ^ (2 * n) / R ^ (2 * n)) :=
          mul_le_mul_of_nonneg_right hbd (by positivity)
    _ = (C / R) * r ^ n := by rw [hrn]

private lemma I_mul_ofReal_pow_even (n : ℕ) (ω : ℝ) :
    (I * (ω : ℂ)) ^ (2 * n) = (((-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ) := by
  rw [mul_pow, pow_mul, Complex.I_sq]
  push_cast
  ring

private lemma I_mul_ofReal_pow_odd (n : ℕ) (ω : ℝ) :
    (I * (ω : ℂ)) ^ (2 * n + 1) = I * (ω : ℂ) * (((-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ) := by
  rw [pow_succ, I_mul_ofReal_pow_even]
  ring

/-- Convergent even/odd decomposition of $G(j\omega)$ from `\label{Gjw}` for small $|\omega|$. -/
theorem hasSum_freqResp_even_add_I_mul_odd {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : ℝ, |ω| < R →
      Summable (fun n : ℕ ↦ taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n)) ∧
      Summable (fun n : ℕ ↦ taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n)) ∧
      HasSum (fun n : ℕ ↦
        ((taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ) +
          I * (ω : ℂ) * ((taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
        (freqResp A B ω) := by
  rcases hasSum_evalComplex_taylorCoeff (A := A) hB with ⟨R₁, hR₁, hsum⟩
  rcases summable_evenPart_of_le (A := A) hB with ⟨R₂, hR₂, heven⟩
  rcases summable_oddPart_of_le (A := A) hB with ⟨R₃, hR₃, hodd⟩
  refine ⟨min R₁ (min R₂ R₃), lt_min hR₁ (lt_min hR₂ hR₃), fun ω hω ↦ ?_⟩
  have hω₁ : ‖I * (ω : ℂ)‖ < R₁ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_lt_of_le hω (min_le_left _ _)
  have hω₂ : |ω| < R₂ := lt_of_lt_of_le hω (le_trans (min_le_right _ _) (min_le_left _ _))
  have hω₃ : |ω| < R₃ := lt_of_lt_of_le hω (le_trans (min_le_right _ _) (min_le_right _ _))
  have hev := heven ω hω₂
  have hod := hodd ω hω₃
  refine ⟨hev, hod, ?_⟩
  have hce : HasSum (fun n : ℕ ↦ ((taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
      ((evenPart A B ω : ℝ) : ℂ) := by
    simpa only [evenPart_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hev.hasSum
  have hco_real :
      HasSum (fun n : ℕ ↦ ((taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
        ((oddPart A B ω : ℝ) : ℂ) := by
    simpa only [oddPart_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hod.hasSum
  have hco : HasSum (fun n : ℕ ↦
      I * (ω : ℂ) * ((taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
      (I * (ω : ℂ) * ((oddPart A B ω : ℝ) : ℂ)) :=
    hco_real.mul_left (I * (ω : ℂ))
  have hpair : HasSum (fun n : ℕ ↦
      ((taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ) +
        I * (ω : ℂ) * ((taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
      (((evenPart A B ω : ℝ) : ℂ) + I * (ω : ℂ) * ((oddPart A B ω : ℝ) : ℂ)) :=
    hce.add hco
  have hsum_full := hsum (I * (ω : ℂ)) hω₁
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range (2 * N), (taylorCoeff A B k : ℂ) * (I * (ω : ℂ)) ^ k =
        ∑ n ∈ Finset.range N,
          (((taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ) +
            I * (ω : ℂ) *
              ((taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
      congr 1
      rw [I_mul_ofReal_pow_even, I_mul_ofReal_pow_odd]
      push_cast
      ring
  have hlim1 : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range (2 * N), (taylorCoeff A B k : ℂ) * (I * (ω : ℂ)) ^ k)
      atTop (𝓝 (freqResp A B ω)) := by
    rw [freqResp_def]
    exact hsum_full.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) fun b ↦ ⟨b, by omega⟩)
  have hlim2 : Tendsto (fun N : ℕ ↦
      ∑ k ∈ Finset.range (2 * N), (taylorCoeff A B k : ℂ) * (I * (ω : ℂ)) ^ k)
      atTop (𝓝 (((evenPart A B ω : ℝ) : ℂ) + I * (ω : ℂ) * ((oddPart A B ω : ℝ) : ℂ))) := by
    simp_rw [hpartial]
    exact hpair.tendsto_sum_nat
  have heq := tendsto_nhds_unique hlim1 hlim2
  rwa [heq]

/-- For sufficiently small $|\omega|$, $G(j\omega) = G_{\mathrm{ev}}(\omega) + j\omega\,
G_{\mathrm{od}}(\omega)$. -/
theorem freqResp_eq_evenPart_add_I_mul_oddPart {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : ℝ, |ω| < R →
      Summable (fun n : ℕ ↦ taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n)) ∧
      Summable (fun n : ℕ ↦ taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n)) ∧
      freqResp A B ω = (evenPart A B ω : ℂ) + I * (ω : ℂ) * (oddPart A B ω : ℂ) := by
  rcases hasSum_freqResp_even_add_I_mul_odd (A := A) hB with ⟨R, hR, h⟩
  refine ⟨R, hR, fun ω hω ↦ ?_⟩
  rcases h ω hω with ⟨hev, hod, hsum⟩
  refine ⟨hev, hod, ?_⟩
  have h1 : HasSum (fun n : ℕ ↦ ((taylorCoeff A B (2 * n) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
      ((evenPart A B ω : ℝ) : ℂ) := by
    simpa only [evenPart_def, Complex.ofRealCLM_apply] using Complex.ofRealCLM.hasSum hev.hasSum
  have h2 : HasSum (fun n : ℕ ↦
      I * (ω : ℂ) * ((taylorCoeff A B (2 * n + 1) * (-1 : ℝ) ^ n * ω ^ (2 * n) : ℝ) : ℂ))
      (I * (ω : ℂ) * ((oddPart A B ω : ℝ) : ℂ)) := by
    simpa only [oddPart_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasSum hod.hasSum).mul_left (I * (ω : ℂ))
  exact hsum.unique (h1.add h2)

/-- For sufficiently small $|\omega|$, $\mathrm{Re}(G(j\omega)) = G_{\mathrm{ev}}(\omega)$. -/
theorem re_freqResp_eq_evenPart {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : ℝ, |ω| < R → (freqResp A B ω).re = evenPart A B ω := by
  rcases freqResp_eq_evenPart_add_I_mul_oddPart (A := A) hB with ⟨R, hR, h⟩
  refine ⟨R, hR, fun ω hω ↦ ?_⟩
  rcases h ω hω with ⟨_, _, heq⟩
  rw [heq]
  simp [Complex.add_re, Complex.mul_re]

/-- For sufficiently small $|\omega|$,
$\mathrm{Im}(G(j\omega)) = \omega\, G_{\mathrm{od}}(\omega)$. -/
theorem im_freqResp_eq_mul_oddPart {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : ℝ, |ω| < R → (freqResp A B ω).im = ω * oddPart A B ω := by
  rcases freqResp_eq_evenPart_add_I_mul_oddPart (A := A) hB with ⟨R, hR, h⟩
  refine ⟨R, hR, fun ω hω ↦ ?_⟩
  rcases h ω hω with ⟨_, _, heq⟩
  rw [heq]
  simp [Complex.add_im, Complex.mul_im]

/-! ### $\Delta_{\tau_k}$, determinants $\Delta_{ij}$, and recursive formulas -/

/-- Parameter $\Delta_{\tau_k} = (-1)^{\lfloor k/2 \rfloor} \frac{G_k}{G_0}$ from
`\label{Def_Delta_tau}`. -/
noncomputable def deltaTau (A B : ℝ[X]) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k / 2) * (taylorCoeff A B k / staticGain A B)

theorem deltaTau_def (A B : ℝ[X]) (k : ℕ) :
    deltaTau A B k = (-1 : ℝ) ^ (k / 2) * (taylorCoeff A B k / staticGain A B) := rfl

lemma deltaTau_odd (A B : ℝ[X]) {k : ℕ} (hk : Odd k) :
    deltaTau A B k = (-1 : ℝ) ^ ((k - 1) / 2) * (taylorCoeff A B k / staticGain A B) := by
  rcases hk with ⟨m, rfl⟩
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  rw [deltaTau_def, h1, h2]

lemma deltaTau_even (A B : ℝ[X]) (m : ℕ) :
    deltaTau A B (2 * m) = (-1 : ℝ) ^ m * (taylorCoeff A B (2 * m) / staticGain A B) := by
  rw [deltaTau_def, show (2 * m) / 2 = m by omega]

/-- Determinant $\Delta_{ij} = a_i b_j - a_j b_i$ from `\label{Def_1}`. -/
def detCoeff (A B : ℝ[X]) (i j : ℕ) : ℝ :=
  A.coeff i * B.coeff j - A.coeff j * B.coeff i

theorem detCoeff_def (A B : ℝ[X]) (i j : ℕ) :
    detCoeff A B i j = A.coeff i * B.coeff j - A.coeff j * B.coeff i := rfl

@[simp]
lemma detCoeff_self (A B : ℝ[X]) (i : ℕ) : detCoeff A B i i = 0 := by
  simp [detCoeff_def]

lemma detCoeff_skew (A B : ℝ[X]) (i j : ℕ) : detCoeff A B i j = -detCoeff A B j i := by
  simp [detCoeff_def]

/-- Characterization of `detCoeff A B i j` as the $2 \times 2$ determinant of the polynomial
coefficients $a_i, a_j, b_i, b_j$. -/
theorem detCoeff_eq_matrix_det (A B : ℝ[X]) (i j : ℕ) :
    detCoeff A B i j =
      Matrix.det (Matrix.of ![![A.coeff i, A.coeff j], ![B.coeff i, B.coeff j]]) := by
  rw [detCoeff_def, Matrix.det_fin_two_of]

/-- Alternating determinant sum $\nabla_k = \sum_{j=0}^{(k-1)/2} (-1)^j \Delta_{k-j, j}$ from
`\label{Prop_Gi_odd}`. -/
def nablaCoeff (A B : ℝ[X]) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range ((k - 1) / 2 + 1), (-1 : ℝ) ^ j * detCoeff A B (k - j) j

theorem nablaCoeff_def (A B : ℝ[X]) (k : ℕ) :
    nablaCoeff A B k =
      ∑ j ∈ Finset.range ((k - 1) / 2 + 1), (-1 : ℝ) ^ j * detCoeff A B (k - j) j := rfl

/-- Denominator quadratic form $B_h = b_h^2 + 2 \sum_{j=1}^h (-1)^j b_{h-j} b_{h+j}$ from
`\label{Prop_Gi_odd}`. -/
def denomQuadCoeff (B : ℝ[X]) (h : ℕ) : ℝ :=
  B.coeff h ^ 2 + 2 * ∑ j ∈ Finset.Icc 1 h, (-1 : ℝ) ^ j * B.coeff (h - j) * B.coeff (h + j)

theorem denomQuadCoeff_def (B : ℝ[X]) (h : ℕ) :
    denomQuadCoeff B h =
      B.coeff h ^ 2 +
        2 * ∑ j ∈ Finset.Icc 1 h, (-1 : ℝ) ^ j * B.coeff (h - j) * B.coeff (h + j) := rfl

@[simp]
lemma denomQuadCoeff_zero (B : ℝ[X]) : denomQuadCoeff B 0 = B.coeff 0 ^ 2 := by
  simp [denomQuadCoeff_def]

private lemma coeff_comp_neg_X (P : ℝ[X]) (k : ℕ) :
    (P.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    have hcomp : (Polynomial.monomial n a).comp (-Polynomial.X) =
        Polynomial.C (a * (-1 : ℝ) ^ n) * Polynomial.X ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, show (-Polynomial.X : ℝ[X]) =
          Polynomial.C (-1 : ℝ) * Polynomial.X by simp, mul_pow, ← map_pow, ← mul_assoc,
        ← map_mul]
    rw [hcomp, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : k = n
    · simp [h]
      ring
    · simp [h]

private lemma neg_one_pow_sub_odd {m j : ℕ} (hj : j ≤ 2 * m + 1) :
    (-1 : ℝ) ^ (2 * m + 1 - j) = -(-1 : ℝ) ^ j := by
  have hmul : (-1 : ℝ) ^ (2 * m + 1 - j) * (-1 : ℝ) ^ j = -1 := by
    rw [← pow_add, Nat.sub_add_cancel hj, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hinv : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ (2 * m + 1 - j)
      = ((-1 : ℝ) ^ (2 * m + 1 - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by
        rw [mul_assoc, hinv, mul_one]
    _ = -(-1 : ℝ) ^ j := by rw [hmul]; ring

private lemma neg_one_pow_sub_even {h j : ℕ} (hj : j ≤ h) :
    (-1 : ℝ) ^ (h - j) = (-1 : ℝ) ^ h * (-1 : ℝ) ^ j := by
  have hmul : (-1 : ℝ) ^ (h - j) * (-1 : ℝ) ^ j = (-1 : ℝ) ^ h := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  have hinv : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (-1 : ℝ) ^ (h - j)
      = ((-1 : ℝ) ^ (h - j) * (-1 : ℝ) ^ j) * (-1 : ℝ) ^ j := by rw [mul_assoc, hinv, mul_one]
    _ = (-1 : ℝ) ^ h * (-1 : ℝ) ^ j := by rw [hmul]

private lemma neg_one_pow_add_even (h j : ℕ) :
    (-1 : ℝ) ^ (h + j) = (-1 : ℝ) ^ h * (-1 : ℝ) ^ j :=
  pow_add (-1 : ℝ) h j

private lemma sum_Icc_one_eq_sum_range (h : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 1 h, f j = ∑ j ∈ Finset.range h, f (j + 1) := by
  have hIcc : Finset.Icc 1 h = Finset.Ico 1 (h + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hlen : h + 1 - 1 = h := by omega
  rw [hlen]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j]

private lemma coeff_mul_comp_neg_X_odd (A B : ℝ[X]) {k : ℕ} (hk : Odd k) :
    (A * B.comp (-Polynomial.X)).coeff k = nablaCoeff A B k := by
  rcases hk with ⟨m, rfl⟩
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ A.coeff i * (B.comp (-Polynomial.X)).coeff j)]
  have hrew : ∑ x ∈ Finset.range (2 * m + 1 + 1),
      A.coeff x * (B.comp (-Polynomial.X)).coeff (2 * m + 1 - x) =
      ∑ j ∈ Finset.range ((m + 1) + (m + 1)),
        (-1 : ℝ) ^ j * A.coeff (2 * m + 1 - j) * B.coeff j := by
    rw [← Finset.sum_range_reflect (fun x ↦
      A.coeff x * (B.comp (-Polynomial.X)).coeff (2 * m + 1 - x)) (2 * m + 1 + 1)]
    refine Finset.sum_congr (by congr 1; omega) fun j hj ↦ ?_
    have hj_lt : j < (m + 1) + (m + 1) := Finset.mem_range.mp hj
    rw [show 2 * m + 1 + 1 - 1 - j = 2 * m + 1 - j by omega,
      show 2 * m + 1 - (2 * m + 1 - j) = j by omega, coeff_comp_neg_X]
    ring
  rw [hrew, Finset.sum_range_add]
  nth_rw 2 [← Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib, nablaCoeff_def, show (2 * m + 1 - 1) / 2 + 1 = m + 1 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < m + 1 := Finset.mem_range.mp hj
  have hidx1 : m + 1 + (m + 1 - 1 - j) = 2 * m + 1 - j := by omega
  have hidx2 : 2 * m + 1 - (2 * m + 1 - j) = j := by omega
  rw [hidx1, hidx2, neg_one_pow_sub_odd (by omega), detCoeff_def]
  ring

private lemma coeff_denom_mul_comp_neg_X_odd (B : ℝ[X]) (h : ℕ) :
    (B * B.comp (-Polynomial.X)).coeff (2 * h + 1) = 0 := by
  rw [coeff_mul_comp_neg_X_odd B B ⟨h, rfl⟩, nablaCoeff_def]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [detCoeff_def, mul_comm]

private lemma coeff_denom_mul_comp_neg_X_even (B : ℝ[X]) (h : ℕ) :
    (B * B.comp (-Polynomial.X)).coeff (2 * h) = (-1 : ℝ) ^ h * denomQuadCoeff B h := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ B.coeff i * (B.comp (-Polynomial.X)).coeff j)]
  set g : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * B.coeff (2 * h - j) * B.coeff j
  have hrew : ∑ x ∈ Finset.range (2 * h + 1),
      B.coeff x * (B.comp (-Polynomial.X)).coeff (2 * h - x) =
      ∑ j ∈ Finset.range (2 * h + 1), g j := by
    rw [← Finset.sum_range_reflect (fun x ↦
      B.coeff x * (B.comp (-Polynomial.X)).coeff (2 * h - x)) (2 * h + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < 2 * h + 1 := Finset.mem_range.mp hj
    rw [show 2 * h + 1 - 1 - j = 2 * h - j by omega,
      show 2 * h - (2 * h - j) = j by omega, coeff_comp_neg_X]
    dsimp [g]
    ring
  rw [hrew, show 2 * h + 1 = h + (h + 1) by omega, Finset.sum_range_add,
    Finset.sum_range_succ' (fun j ↦ g (h + j)) h]
  nth_rw 1 [← Finset.sum_range_reflect g h]
  have hpair : (∑ j ∈ Finset.range h, g (h - 1 - j)) +
      ((∑ j ∈ Finset.range h, g (h + (j + 1))) + g (h + 0)) =
      g (h + 0) + ∑ j ∈ Finset.range h, (g (h - 1 - j) + g (h + (j + 1))) := by
    rw [Finset.sum_add_distrib]
    ring
  rw [hpair, denomQuadCoeff_def, mul_add]
  have hg0 : g (h + 0) = (-1 : ℝ) ^ h * B.coeff h ^ 2 := by
    dsimp [g]
    rw [show 2 * h - h = h by omega]
    ring
  rw [hg0]
  congr 1
  rw [sum_Icc_one_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < h := Finset.mem_range.mp hj
  have hsub1 : h - 1 - j = h - (j + 1) := by omega
  have hsub2 : 2 * h - (h - (j + 1)) = h + (j + 1) := by omega
  have hsub3 : 2 * h - (h + (j + 1)) = h - (j + 1) := by omega
  dsimp [g]
  rw [hsub1, hsub2, hsub3, neg_one_pow_sub_even (by omega), neg_one_pow_add_even]
  ring

/-- Odd-index recursion for Taylor coefficients:
for odd $k \ge 1$ and $b_0 \neq 0$,
$G_k = \frac{1}{b_0^2} \bigl(\nabla_k - \sum_{h=1}^{(k-1)/2} (-1)^h G_{k-2h} B_h\bigr)$. -/
theorem taylorCoeff_odd_eq {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk : Odd k) :
    taylorCoeff A B k = (1 / B.coeff 0 ^ 2) * (nablaCoeff A B k -
      ∑ h ∈ Finset.Icc 1 ((k - 1) / 2),
        (-1 : ℝ) ^ h * taylorCoeff A B (k - 2 * h) * denomQuadCoeff B h) := by
  have hps : taylorSeries A B * ((B * B.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ) =
      ((A * B.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← mul_assoc, taylorSeries_mul_denom hB]
  have hcoeff := congrArg (PowerSeries.coeff k) hps
  rw [Polynomial.coeff_coe, coeff_mul_comp_neg_X_odd A B hk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (taylorSeries A B) *
        PowerSeries.coeff j ((B * B.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ))] at hcoeff
  rcases hk with ⟨m, rfl⟩
  have hm_eq : (2 * m + 1 - 1) / 2 = m := by omega
  have hsum_even : ∑ i ∈ Finset.range (2 * m + 1 + 1),
      PowerSeries.coeff i (taylorSeries A B) *
        PowerSeries.coeff (2 * m + 1 - i) ((B * B.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ) =
      ∑ h ∈ Finset.range (m + 1),
        taylorCoeff A B (2 * m + 1 - 2 * h) *
          (B * B.comp (-Polynomial.X)).coeff (2 * h) := by
    have hsplit : ∑ i ∈ Finset.range (2 * m + 1 + 1),
        PowerSeries.coeff i (taylorSeries A B) *
          PowerSeries.coeff (2 * m + 1 - i)
            ((B * B.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ) =
        ∑ j ∈ Finset.range (2 * m + 1 + 1),
          taylorCoeff A B (2 * m + 1 - j) * (B * B.comp (-Polynomial.X)).coeff j := by
      rw [← Finset.sum_range_reflect (fun i ↦ PowerSeries.coeff i (taylorSeries A B) *
        PowerSeries.coeff (2 * m + 1 - i) ((B * B.comp (-Polynomial.X) : ℝ[X]) : PowerSeries ℝ))
        (2 * m + 1 + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < 2 * m + 2 := Finset.mem_range.mp hj
      rw [show 2 * m + 1 + 1 - 1 - j = 2 * m + 1 - j by omega,
        show 2 * m + 1 - (2 * m + 1 - j) = j by omega]
      simp only [taylorCoeff_def, Polynomial.coeff_coe]
    rw [hsplit]
    have hpair : ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N),
        taylorCoeff A B (2 * m + 1 - j) * (B * B.comp (-Polynomial.X)).coeff j =
        ∑ h ∈ Finset.range N,
          taylorCoeff A B (2 * m + 1 - 2 * h) * (B * B.comp (-Polynomial.X)).coeff (2 * h) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ,
          coeff_denom_mul_comp_neg_X_odd B N, mul_zero, add_zero]
    simpa [show 2 * (m + 1) = 2 * m + 1 + 1 by omega] using hpair (m + 1)
  rw [hsum_even, Finset.sum_range_succ'] at hcoeff
  have hzero_term :
      taylorCoeff A B (2 * m + 1 - 2 * 0) * (B * B.comp (-Polynomial.X)).coeff (2 * 0) =
      taylorCoeff A B (2 * m + 1) * B.coeff 0 ^ 2 := by
    rw [mul_zero, Nat.sub_zero]
    have h0 := coeff_denom_mul_comp_neg_X_even B 0
    rw [mul_zero, denomQuadCoeff_zero, pow_zero, one_mul] at h0
    rw [h0]
  have htail : ∑ h ∈ Finset.range m,
      taylorCoeff A B (2 * m + 1 - 2 * (h + 1)) * (B * B.comp (-Polynomial.X)).coeff (2 * (h + 1)) =
      ∑ h ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ h * taylorCoeff A B (2 * m + 1 - 2 * h) * denomQuadCoeff B h := by
    rw [sum_Icc_one_eq_sum_range]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [coeff_denom_mul_comp_neg_X_even]
    ring
  rw [hzero_term, htail] at hcoeff
  rw [hm_eq]
  have hb2 : B.coeff 0 ^ 2 ≠ 0 := pow_ne_zero 2 hB
  field_simp [hb2]
  linarith

/-- When all strictly smaller odd Taylor coefficients vanish, $G_k = \nabla_k / b_0^2$. -/
theorem taylorCoeff_odd_of_vanishing {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk : Odd k)
    (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0) :
    taylorCoeff A B k = nablaCoeff A B k / B.coeff 0 ^ 2 := by
  rw [taylorCoeff_odd_eq hB hk]
  have hsum : ∑ h ∈ Finset.Icc 1 ((k - 1) / 2),
      (-1 : ℝ) ^ h * taylorCoeff A B (k - 2 * h) * denomQuadCoeff B h = 0 := by
    refine Finset.sum_eq_zero fun h hh ↦ ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh2 : h ≤ (k - 1) / 2 := (Finset.mem_Icc.mp hh).2
    have hodd_sub : Odd (k - 2 * h) := by
      rcases hk with ⟨m, rfl⟩
      exact ⟨m - h, by omega⟩
    have hlt_sub : k - 2 * h < k := by
      rcases hk with ⟨m, rfl⟩
      omega
    rw [hvan (k - 2 * h) hodd_sub hlt_sub, mul_zero, zero_mul]
  rw [hsum, sub_zero, one_div, mul_comm, div_eq_mul_inv]

/-- Explicit determinant formula for $\Delta_{\tau_k}$ when all preceding odd coefficients
vanish. -/
theorem deltaTau_odd_of_vanishing {A B : ℝ[X]} (hA : A.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0)
    {k : ℕ} (hk : Odd k) (hvan : ∀ j : ℕ, Odd j → j < k → taylorCoeff A B j = 0) :
    deltaTau A B k = (-1 : ℝ) ^ ((k - 1) / 2) * (nablaCoeff A B k / (A.coeff 0 * B.coeff 0)) := by
  rw [deltaTau_odd A B hk, taylorCoeff_odd_of_vanishing hB hk hvan, staticGain_def]
  congr 1
  field_simp [hA, hB]

/-- Repaired all-index recursion valid for every $k \ge 1$:
$G_k = \frac{1}{b_0^2}\bigl(\Delta_{k0} - b_0 \sum_{j=1}^{k-1} G_{k-j} b_j\bigr)$
(with base case `taylorCoeff_zero`: $G_0 = a_0 / b_0$). -/
theorem taylorCoeff_rec {A B : ℝ[X]} (hB : B.coeff 0 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    taylorCoeff A B k = (1 / B.coeff 0 ^ 2) * (detCoeff A B k 0 -
      B.coeff 0 * ∑ j ∈ Finset.Icc 1 (k - 1), taylorCoeff A B (k - j) * B.coeff j) := by
  have hsum := sum_taylorCoeff_mul_coeff (A := A) hB k
  rw [Finset.sum_range_succ, Nat.sub_self, taylorCoeff_zero, staticGain_def] at hsum
  have hsplit : ∑ x ∈ Finset.range k, taylorCoeff A B (k - x) * B.coeff x =
      (∑ j ∈ Finset.range (k - 1), taylorCoeff A B (k - (j + 1)) * B.coeff (j + 1)) +
        taylorCoeff A B k * B.coeff 0 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, Finset.sum_range_succ']
    simp only [Nat.sub_zero]
    rw [show k - 1 + 1 = k by omega]
  have htail : ∑ j ∈ Finset.range (k - 1), taylorCoeff A B (k - (j + 1)) * B.coeff (j + 1) =
      ∑ j ∈ Finset.Icc 1 (k - 1), taylorCoeff A B (k - j) * B.coeff j := by
    rw [sum_Icc_one_eq_sum_range]
  rw [hsplit, htail] at hsum
  have hmul : taylorCoeff A B k * B.coeff 0 = A.coeff k - (A.coeff 0 / B.coeff 0) * B.coeff k -
      ∑ j ∈ Finset.Icc 1 (k - 1), taylorCoeff A B (k - j) * B.coeff j := by linarith
  have hb2 : B.coeff 0 ^ 2 ≠ 0 := pow_ne_zero 2 hB
  rw [detCoeff_def, eq_comm, one_div, inv_mul_eq_div, div_eq_iff hb2]
  calc
    (A.coeff k * B.coeff 0 - A.coeff 0 * B.coeff k -
        B.coeff 0 * ∑ j ∈ Finset.Icc 1 (k - 1), taylorCoeff A B (k - j) * B.coeff j)
      = B.coeff 0 * (A.coeff k - (A.coeff 0 / B.coeff 0) * B.coeff k -
          ∑ j ∈ Finset.Icc 1 (k - 1), taylorCoeff A B (k - j) * B.coeff j) := by
          field_simp [hB]
    _ = B.coeff 0 * (taylorCoeff A B k * B.coeff 0) := by rw [hmul]
    _ = taylorCoeff A B k * B.coeff 0 ^ 2 := by ring

end Papers.arxiv_2503_23805
