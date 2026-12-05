module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michelle Wynne Sze, David Zsolt Manrique,
   David Muñoz Ramo, Nathan Fitzpatrick, "Shorter width truncated Taylor series for Hamiltonian
   dynamics simulations", arXiv:2511.09461, https://arxiv.org/abs/2511.09461. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2511_09461.BlockEncoding
public import Papers.arxiv_2511_09461.Hamiltonian
public import Papers.arxiv_2511_09461.ShorterWidthCircuit

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Bounds and Average Runtime Analysis of Mid-Circuit Measurements

This module formalizes the runtime analysis of both $W_{\widetilde{H}^k}$ and the full
shorter-width circuit $\widetilde{W}$ from Sze et al. (`arXiv:2511.09461`, `main.tex:329-418`,
Eq. (15) `eq:runtime_Hk`, and Eq. (16) `main.tex:415`).

## Main definitions

* `midCircuitSingleShotRuntime`: exact weighted sum of early-abort and completion runtimes for
  $W_{\widetilde{H}^k}$ (`main.tex:338`).
* `algoControlSeq`, `selectVtildePrefix`, and `wTildeStepSurvivalProb`: exact step-by-step
  survival probabilities $Q_s$ of Algorithm 1 (`main.tex:577-586`) on $\widetilde{W}$.
* `wTildeSingleShotRuntime` and `wTildeAvgRuntime`: exact single-shot and per-success average
  runtime $RT_{\mathrm{ave}}$ of $\widetilde{W}$.

## Main results

* `successProb_Hk_ge_spectral` and `deferredRuntime_Hk_le_spectral`: spectral lower bound
  $(\lambda_0 / \|\alpha\|_1)^{2k} \le \langle \psi | (\widetilde{H}^\dagger)^k \widetilde{H}^k |
  \psi \rangle$ and deferred runtime upper bound $k d (\|\alpha\|_1 / \lambda_0)^{2k}$
  (`main.tex:331-333`).
* `midCircuitSingleShotRuntime_eq`, `midCircuitTotalRuntime_Hk_le_deferred`, and
  `midCircuitTotalRuntime_Hk_eq_of_unitary`: telescoping identity (`main.tex:338`), Eq. (15)
  (`eq:runtime_Hk`), and equality when $\widetilde{H}$ is unitary (`main.tex:346`).
* `wTildeStepSurvivalProb_eq_prefix_norm_sq` and `wTildeStepOneFailProb_eq`: exact connection
  to Algorithm 1 and exact first-step failure probability (`main.tex:411`).
* `wTildeAvgRuntime_le_firstOrder_sharp` and `wTildeAvgRuntime_lt_firstOrder_sharp`: sharp
  repaired upper bound on $RT_{\mathrm{ave}}$ including the exact $(K - 1) / K$ savings factor.
* `wTildeAvgRuntime_literal_eq16_counterexample_K1` and
  `wTildeAvgRuntime_literal_eq16_counterexample_K3`: counterexamples to the unscaled literal
  Eq. (16) (`main.tex:415`) on a concrete 1-qubit Pauli-string Hamiltonian for $K = 1$ and $K = 3$.
* `wTildeAvgRuntime_literal_eq16_of_large_tau`: sufficient parameter regime under which literal
  Eq. (16) holds.
-/

public section

open scoped NNReal Matrix Kronecker

namespace Papers.arxiv_2511_09461

section SpectralAndHkRuntime

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Spectral lower bound (`main.tex:331-332`): for a Hermitian LCU Hamiltonian $H$ with
$\|\alpha\|_1 > 0$, smallest eigenvalue magnitude $\lambda_0 \ge 0$
($|\lambda_r| \ge \lambda_0$ for all $r$), and any unit vector $|\psi\rangle$,
$(\lambda_0 / \|\alpha\|_1)^{2k} \le \|\widetilde{H}^k |\psi\rangle\|^2$. -/
theorem successProb_Hk_ge_spectral {L : ℕ} (H : LCUHamiltonian ι L)
    (hH : H.hamiltonian.IsHermitian) (hα : 0 < H.l1Norm)
    {lam₀ : ℝ} (hlam₀_nn : 0 ≤ lam₀) (hlam₀ : ∀ r : ι, lam₀ ≤ |hH.eigenvalues r|)
    (k : ℕ) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (lam₀ / H.l1Norm) ^ (2 * k) ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ^ 2 := by
  let b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := hH.eigenvectorBasis
  have hpow_eig : ∀ r : ι,
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) (b r) =
        ((-Complex.I * (hH.eigenvalues r : ℂ) / (H.l1Norm : ℂ)) ^ k) • b r := by
    intro r
    have h1 : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian (b r) =
        (-Complex.I * (hH.eigenvalues r : ℂ) / (H.l1Norm : ℂ)) • b r := by
      rw [H.rescaledHamiltonian_eq_smul, map_smul, FunLike.coe_smul, Pi.smul_apply]
      have hHb : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.hamiltonian (b r) =
          (hH.eigenvalues r : ℂ) • b r := by
        ext i
        have hm := congr_fun (hH.mulVec_eigenvectorBasis r) i
        simpa [b, toEuclideanCLM_ofLp] using hm
      rw [hHb, smul_smul]
      congr 1
      ring
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
        map_smul, h1, smul_smul, ← pow_succ]
  have hexpand :
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ =
        ∑ r : ι,
          (b.repr ψ r * (-Complex.I * (hH.eigenvalues r : ℂ) / (H.l1Norm : ℂ)) ^ k) • b r := by
    conv_lhs => rw [← b.sum_repr ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, hpow_eig r, smul_smul]
  have hnorm_sq :
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ^ 2 =
        ∑ r : ι, ‖b.repr ψ r‖ ^ 2 * (|hH.eigenvalues r| / H.l1Norm) ^ (2 * k) := by
    rw [← b.repr.norm_map, hexpand, map_sum, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcoord :
        (∑ j : ι, b.repr
            ((b.repr ψ j * (-Complex.I * (hH.eigenvalues j : ℂ) / (H.l1Norm : ℂ)) ^ k) •
              b j)).ofLp r =
          b.repr ψ r * (-Complex.I * (hH.eigenvalues r : ℂ) / (H.l1Norm : ℂ)) ^ k := by
      simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul]
      have horth : ∀ j : ι, (b.repr (b j)).ofLp r = if r = j then (1 : ℂ) else 0 := fun j ↦ by
        rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]
      simp_rw [horth]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hcoord, norm_mul, mul_pow, norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hα), ← pow_mul, mul_comm k 2]
  have hsum_coeff : ∑ r : ι, ‖b.repr ψ r‖ ^ 2 = 1 := by
    have h := b.repr.norm_map ψ
    rw [hψ] at h
    rw [← EuclideanSpace.norm_sq_eq, h, one_pow]
  rw [hnorm_sq]
  calc
    (lam₀ / H.l1Norm) ^ (2 * k) =
        (∑ r : ι, ‖b.repr ψ r‖ ^ 2) * (lam₀ / H.l1Norm) ^ (2 * k) := by
      rw [hsum_coeff, one_mul]
    _ = ∑ r : ι, ‖b.repr ψ r‖ ^ 2 * (lam₀ / H.l1Norm) ^ (2 * k) := by
      rw [Finset.sum_mul]
    _ ≤ ∑ r : ι, ‖b.repr ψ r‖ ^ 2 * (|hH.eigenvalues r| / H.l1Norm) ^ (2 * k) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hdiv : lam₀ / H.l1Norm ≤ |hH.eigenvalues r| / H.l1Norm := by
        exact div_le_div_of_nonneg_right (hlam₀ r) (le_of_lt hα)
      have hpow : (lam₀ / H.l1Norm) ^ (2 * k) ≤ (|hH.eigenvalues r| / H.l1Norm) ^ (2 * k) :=
        pow_le_pow_left₀ (div_nonneg hlam₀_nn (le_of_lt hα)) hdiv (2 * k)
      exact mul_le_mul_of_nonneg_left hpow (sq_nonneg _)

/-- Deferred-measurement total runtime upper bound (`main.tex:332-333`):
$k d / \langle \psi | (\widetilde{H}^\dagger)^k \widetilde{H}^k | \psi \rangle \le
k d (\|\alpha\|_1 / \lambda_0)^{2k}$ whenever $\lambda_0 > 0$ and $d \ge 0$. -/
theorem deferredRuntime_Hk_le_spectral {L : ℕ} (H : LCUHamiltonian ι L)
    (hH : H.hamiltonian.IsHermitian) (hα : 0 < H.l1Norm)
    {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀ : ∀ r : ι, lam₀ ≤ |hH.eigenvalues r|)
    (d : ℝ) (hd : 0 ≤ d) (k : ℕ) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (k : ℝ) * d /
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ^ 2 ≤
      (k : ℝ) * d * (H.l1Norm / lam₀) ^ (2 * k) := by
  have hlb := successProb_Hk_ge_spectral H hH hα (le_of_lt hlam₀_pos) hlam₀ k ψ hψ
  have hpos : 0 < (lam₀ / H.l1Norm) ^ (2 * k) := pow_pos (div_pos hlam₀_pos hα) (2 * k)
  have hdiv :
      (k : ℝ) * d /
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ‖ ^ 2 ≤
        (k : ℝ) * d / (lam₀ / H.l1Norm) ^ (2 * k) :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) hd) hpos hlb
  have hinv : (k : ℝ) * d / (lam₀ / H.l1Norm) ^ (2 * k) =
      (k : ℝ) * d * (H.l1Norm / lam₀) ^ (2 * k) := by
    rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]
  rw [← hinv]
  exact hdiv

/-- Exact expected single-shot runtime of $W_{\widetilde{H}^k}$ with mid-circuit measurements
(`main.tex:338`), where `p i` is the success probability $p_{i+1}$ of the $(i+1)$-th block:
$\left[\sum_{j=1}^{k-1} (1 - p_j) \left(\prod_{i=1}^{j-1} p_i\right) j d\right] +
p_1 \cdots p_{k-1} k d$. -/
def midCircuitSingleShotRuntime (p : ℕ → ℝ) (d : ℝ) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (k - 1),
      (1 - p j) * (∏ i ∈ Finset.range j, p i) * ((j + 1 : ℕ) : ℝ) * d) +
    (∏ i ∈ Finset.range (k - 1), p i) * (k : ℝ) * d

/-- Telescoping runtime identity (`main.tex:338, 343`): for every $k \ge 1$,
$\mathrm{midCircuitSingleShotRuntime}\, p\, d\, k =
d \sum_{j=0}^{k-1} \prod_{i=0}^{j-1} p_i = d (1 + p_1 + p_1 p_2 + \cdots + p_1 \cdots p_{k-1})$. -/
theorem midCircuitSingleShotRuntime_eq (p : ℕ → ℝ) (d : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    midCircuitSingleShotRuntime p d k =
      d * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 m]
  clear hk
  induction m with
  | zero =>
    simp [midCircuitSingleShotRuntime]
  | succ m ih =>
    unfold midCircuitSingleShotRuntime at ih ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_range_succ (f := fun j ↦ (1 - p j) * (∏ i ∈ Finset.range j, p i) *
        ((j + 1 : ℕ) : ℝ) * d)]
    rw [Finset.sum_range_succ (f := fun j ↦ ∏ i ∈ Finset.range j, p i)]
    rw [Finset.prod_range_succ]
    have hsplit :
        (∑ j ∈ Finset.range m,
            (1 - p j) * (∏ i ∈ Finset.range j, p i) * ((j + 1 : ℕ) : ℝ) * d) +
          (1 - p m) * (∏ i ∈ Finset.range m, p i) * ((m + 1 : ℕ) : ℝ) * d +
          (∏ i ∈ Finset.range m, p i) * p m * ((m + 1 + 1 : ℕ) : ℝ) * d =
        ((∑ j ∈ Finset.range m,
            (1 - p j) * (∏ i ∈ Finset.range j, p i) * ((j + 1 : ℕ) : ℝ) * d) +
          (∏ i ∈ Finset.range m, p i) * ((m + 1 : ℕ) : ℝ) * d) +
          d * ((∏ i ∈ Finset.range m, p i) * p m) := by
      push_cast
      ring
    rw [hsplit, ih, mul_add]

private lemma prod_stepSuccessProb_rescaled_le_one {L : ℕ} (H : LCUHamiltonian ι L)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) (j : ℕ) :
    ∏ i ∈ Finset.range j, stepSuccessProb H.rescaledHamiltonian ψ₀ i ≤ 1 := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have hnn : 0 ≤ ∏ i ∈ Finset.range m, stepSuccessProb H.rescaledHamiltonian ψ₀ i :=
      Finset.prod_nonneg fun i _ ↦ stepSuccessProb_nonneg _ _ i
    have hm_nn := stepSuccessProb_nonneg H.rescaledHamiltonian ψ₀ m
    have hm_le := stepSuccessProb_rescaled_le_one H ψ₀ hψ₀ m
    nlinarith

/-- Eq. (15) (`eq:runtime_Hk`, `main.tex:343`): the total expected runtime of a successful
implementation of $W_{\widetilde{H}^k}$ with mid-circuit measurements is bounded above by the
deferred-measurement total runtime:
$\frac{d(1 + p_1 + p_1 p_2 + \cdots + p_1 \cdots p_{k-1})}{p_1 \cdots p_k} \le
\frac{k d}{\langle \psi | (\widetilde{H}^\dagger)^k \widetilde{H}^k | \psi \rangle}$. -/
theorem midCircuitTotalRuntime_Hk_le_deferred {L : ℕ} (H : LCUHamiltonian ι L)
    (d : ℝ) (hd : 0 ≤ d) {k : ℕ} (hk : 1 ≤ k)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) :
    let p := stepSuccessProb H.rescaledHamiltonian ψ₀
    midCircuitSingleShotRuntime p d k / (∏ i ∈ Finset.range k, p i) ≤
      (k : ℝ) * d /
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ₀‖ ^ 2 := by
  intro p
  rw [midCircuitSingleShotRuntime_eq p d hk,
    prod_stepSuccessProb_eq H.rescaledHamiltonian ψ₀ hψ₀ k]
  have hsum_le : ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i ≤ (k : ℝ) := by
    calc
      ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i
        ≤ ∑ _j ∈ Finset.range k, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ prod_stepSuccessProb_rescaled_le_one H ψ₀ hψ₀ j
      _ = (k : ℝ) := by simp
  have hnum : d * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i ≤ (k : ℝ) * d := by
    rw [mul_comm (k : ℝ) d]
    exact mul_le_mul_of_nonneg_left hsum_le hd
  exact div_le_div_of_nonneg_right hnum (sq_nonneg _)

/-- Equality condition in Eq. (15) (`main.tex:346`): if $\widetilde{H}$ is unitary, then
mid-circuit and deferred total runtimes are equal. -/
theorem midCircuitTotalRuntime_Hk_eq_of_unitary {L : ℕ} (H : LCUHamiltonian ι L)
    (hU : H.rescaledHamiltonian ∈ Matrix.unitaryGroup ι ℂ)
    (d : ℝ) {k : ℕ} (hk : 1 ≤ k) (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1) :
    let p := stepSuccessProb H.rescaledHamiltonian ψ₀
    midCircuitSingleShotRuntime p d k / (∏ i ∈ Finset.range k, p i) =
      (k : ℝ) * d /
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ₀‖ ^ 2 := by
  intro p
  rw [midCircuitSingleShotRuntime_eq p d hk,
    prod_stepSuccessProb_eq H.rescaledHamiltonian ψ₀ hψ₀ k]
  have hnorm_pow : ∀ m : ℕ,
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ m) ψ₀‖ = 1 := by
    intro m
    induction m with
    | zero => simpa using hψ₀
    | succ m ih =>
      rw [pow_succ', map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU, ih]
  have hp1 : ∀ i : ℕ, p i = 1 := by
    intro i
    have hne : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ i) ψ₀ ≠ 0 := by
      intro h0
      have := hnorm_pow i
      rw [h0, norm_zero] at this
      norm_num at this
    dsimp only [p]
    rw [stepSuccessProb_eq, (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM _).mp hU,
      norm_iterPostState H.rescaledHamiltonian ψ₀ hψ₀ hne, one_pow]
  simp [hp1, mul_comm]

/-- Strict runtime advantage in Eq. (15) (`main.tex:346`): when $k \ge 2$, $d > 0$,
$\|\widetilde{H}^k |\psi_0\rangle\|^2 > 0$, and $p_1 < 1$, mid-circuit measurements give a
strictly smaller expected total runtime than deferred measurements. -/
theorem midCircuitTotalRuntime_Hk_lt_of_prob_lt_one {L : ℕ} (H : LCUHamiltonian ι L)
    (d : ℝ) (hd : 0 < d) {k : ℕ} (hk : 2 ≤ k)
    (ψ₀ : EuclideanSpace ℂ ι) (hψ₀ : ‖ψ₀‖ = 1)
    (hpos : 0 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ₀‖ ^ 2)
    (hp1 : stepSuccessProb H.rescaledHamiltonian ψ₀ 0 < 1) :
    let p := stepSuccessProb H.rescaledHamiltonian ψ₀
    midCircuitSingleShotRuntime p d k / (∏ i ∈ Finset.range k, p i) <
      (k : ℝ) * d /
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.rescaledHamiltonian ^ k) ψ₀‖ ^ 2 := by
  intro p
  rw [midCircuitSingleShotRuntime_eq p d (by omega),
    prod_stepSuccessProb_eq H.rescaledHamiltonian ψ₀ hψ₀ k]
  have hsum_lt : ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i < (k : ℝ) := by
    have h1mem : 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    calc
      ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i
        < ∑ _j ∈ Finset.range k, (1 : ℝ) := by
          refine Finset.sum_lt_sum
            (fun j _ ↦ prod_stepSuccessProb_rescaled_le_one H ψ₀ hψ₀ j) ⟨1, h1mem, ?_⟩
          simpa using hp1
      _ = (k : ℝ) := by simp
  have hnum : d * ∑ j ∈ Finset.range k, ∏ i ∈ Finset.range j, p i < (k : ℝ) * d := by
    rw [mul_comm (k : ℝ) d]
    exact mul_lt_mul_of_pos_left hsum_lt hd
  exact div_lt_div_of_pos_right hnum hpos

end SpectralAndHkRuntime

section WTildeRuntime

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- Exact sequence of control qubits executed by Algorithm 1 (`main.tex:577-586`):
for $i = 0, \dots, \kappa - 1$, apply $2^i$ singly-controlled $U_{\widetilde{H}}$ blocks controlled
on qubit $i$. -/
def algoControlSeq (κ : ℕ) : List (Fin κ) :=
  (List.finRange κ).flatMap fun i ↦ List.replicate (2 ^ i.val) i

/-- Total number of singly-controlled $U_{\widetilde{H}}$ steps in Algorithm 1 is
$K = 2^\kappa - 1$ (`main.tex:198`). -/
theorem algoControlSeq_length (κ : ℕ) : (algoControlSeq κ).length = 2 ^ κ - 1 := by
  unfold algoControlSeq
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have hsum : ((List.finRange κ).map fun i : Fin κ ↦ 2 ^ i.val).sum =
      ∑ i ∈ Finset.range κ, 2 ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) κ]
    simpa using (Fin.sum_univ_def (fun i : Fin κ ↦ 2 ^ i.val)).symm
  rw [hsum]
  have hpow : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      omega
  exact hpow κ

/-- The prefix operator of the first $s$ singly-controlled $U_{\widetilde{H}}$ + postselection
steps of Algorithm 1 (`main.tex:577-586`). -/
def selectVtildePrefix (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (κ s : ℕ) :
    Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ :=
  ((algoControlSeq κ).take s).foldl (fun acc i ↦ postselectedCtrlStep U zero i * acc) 1

/-- Executing all $K = 2^\kappa - 1$ steps of `selectVtildePrefix` recovers `selectVtildeOp`. -/
theorem selectVtildePrefix_full (U : Matrix.unitaryGroup (α × ι) ℂ) (zero : α) (κ : ℕ) :
    selectVtildePrefix U zero κ (2 ^ κ - 1) = selectVtildeOp U zero κ := by
  rw [selectVtildeOp_eq_foldl]
  unfold selectVtildePrefix algoControlSeq
  have htake : ((List.finRange κ).flatMap fun i ↦ List.replicate (2 ^ i.val) i).take (2 ^ κ - 1) =
      (List.finRange κ).flatMap fun i ↦ List.replicate (2 ^ i.val) i := by
    rw [List.take_of_length_le]
    have := algoControlSeq_length κ
    unfold algoControlSeq at this
    omega
  rw [htake]
  have hrep : ∀ (m : ℕ) (i : Fin κ)
      (acc : Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ),
      (List.replicate m i).foldl (fun a j ↦ postselectedCtrlStep U zero j * a) acc =
        postselectedCtrlStep U zero i ^ m * acc := by
    intro m i
    induction m with
    | zero => intro acc; simp
    | succ m ih =>
      intro acc
      simp only [List.replicate_succ, List.foldl_cons, ih]
      rw [← Matrix.mul_assoc, ← pow_succ]
  have hflat : ∀ (l : List (Fin κ))
      (acc : Matrix ((Fin κ → Bool) × (α × ι)) ((Fin κ → Bool) × (α × ι)) ℂ),
      (l.flatMap fun i ↦ List.replicate (2 ^ i.val) i).foldl
          (fun a j ↦ postselectedCtrlStep U zero j * a) acc =
        l.foldl (fun a i ↦ postselectedCtrlStep U zero i ^ (2 ^ i.val) * a) acc := by
    intro l
    induction l with
    | nil => intro acc; rfl
    | cons i tl ih =>
      intro acc
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, hrep]
      exact ih _
  exact hflat (List.finRange κ) 1

/-- Number of times $U_{\widetilde{H}}$ has been applied on branch $|k\rangle$ during the first
$s$ steps of Algorithm 1. -/
def wTildeStepAppliedCount (κ s k : ℕ) : ℕ :=
  ((algoControlSeq κ).take s).countP fun i ↦ Nat.testBit k i.val

/-- At $s = 0$, no controlled-$U_{\widetilde{H}}$ block has run yet. -/
@[simp]
theorem wTildeStepAppliedCount_zero (κ k : ℕ) : wTildeStepAppliedCount κ 0 k = 0 := by
  simp [wTildeStepAppliedCount]

/-- At $s = 1$ (for $\kappa \ge 1$), the first step is controlled on bit $0$ (parity of $k$). -/
theorem wTildeStepAppliedCount_one {κ : ℕ} (hκ : 1 ≤ κ) (k : ℕ) :
    wTildeStepAppliedCount κ 1 k = if Nat.testBit k 0 then 1 else 0 := by
  unfold wTildeStepAppliedCount algoControlSeq
  cases κ with
  | zero => omega
  | succ m =>
    simp [List.finRange_succ, List.flatMap_cons]

/-- Monotonicity of `wTildeStepAppliedCount` in the step index $s$. -/
theorem wTildeStepAppliedCount_mono (κ k : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    wTildeStepAppliedCount κ s₁ k ≤ wTildeStepAppliedCount κ s₂ k := by
  unfold wTildeStepAppliedCount
  have hsplit : (algoControlSeq κ).take s₂ =
      (algoControlSeq κ).take s₁ ++ ((algoControlSeq κ).drop s₁).take (s₂ - s₁) := by
    have h1 := List.take_add (l := algoControlSeq κ) (i := s₁) (j := s₂ - s₁)
    rw [Nat.add_sub_cancel' h] at h1
    exact h1
  rw [hsplit, List.countP_append]
  omega

/-- Exact survival probability $Q_s$ of passing the first $s$ mid-circuit $|\bar{0}\rangle_\ell$
postselections in $\widetilde{W}$ (`main.tex:409-415, 577-586`) for cutoff $K = 2^\kappa - 1$. -/
noncomputable def wTildeStepSurvivalProb {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    (κ s : ℕ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ κ),
    (H.taylorCoeff τ k / H.taylorL1Norm τ (2 ^ κ - 1)) *
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
        (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s k) ψ‖ ^ 2

/-- Exact physical justification of `wTildeStepSurvivalProb`: for every $s \in \mathbb{N}$, $Q_s$
equals the exact squared norm of the unnormalized postselected quantum state after the first $s$
mid-circuit measurements of Algorithm 1. -/
theorem wTildeStepSurvivalProb_eq_prefix_norm_sq {L : ℕ} (H : LCUHamiltonian ι L)
    (emb : Fin L ↪ α) (P : Matrix.unitaryGroup α ℂ) (zero : α)
    (hP : IsPrepareUnitary P zero (prepareVec H.coeff emb)) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (κ : ℕ)
    (Btilde : Matrix.unitaryGroup (Fin κ → Bool) ℂ)
    (hB : IsPrepareUnitary Btilde (fun _ ↦ false)
      (taylorPrepareVec H τ (2 ^ κ - 1) κ (Nat.sub_lt (Nat.two_pow_pos κ) zero_lt_one)))
    (s : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
        (selectVtildePrefix (lcuBlockUnitary H emb P) zero κ s *
          ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ)))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ))‖ ^ 2 =
      wTildeStepSurvivalProb H τ κ s ψ := by
  let U := lcuBlockUnitary H emb P
  let K := 2 ^ κ - 1
  have hK : K < 2 ^ κ := Nat.sub_lt (Nat.two_pow_pos κ) zero_lt_one
  have hU := lcuBlockUnitary_condState_zero H emb P zero hP hα
  have hprefix_ket : ∀ (l : List (Fin κ)) (b : Fin κ → Bool),
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          (l.foldl (fun acc i ↦ postselectedCtrlStep U zero i * acc) 1)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket b)
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        Cslib.Quantum.prodState (Cslib.Quantum.ket b)
          (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
            (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
              (H.rescaledHamiltonian ^ (l.countP fun i ↦ b i)) ψ)) := by
    intro l b
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l i ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, map_mul,
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, List.countP_append,
        List.countP_cons, List.countP_nil, zero_add]
      rw [postselectedCtrlStep_apply_ket_of_blockEncoding U zero H.rescaledHamiltonian hU i b]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← pow_add]
      cases b i <;> simp [add_comm]
  have hprep :
      Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
          ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) ⊗ₖ (1 : Matrix (α × ι) (α × ι) ℂ))
          (Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ ↦ false))
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        ∑ k ∈ Finset.range (2 ^ κ),
          ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ) := by
    ext ⟨b, p⟩
    simp only [toEuclideanCLM_ofLp, Cslib.Quantum.kronecker_mulVec_prodState, Matrix.one_mulVec,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
    have hBb : ((Btilde : Matrix (Fin κ → Bool) (Fin κ → Bool) ℂ) *ᵥ
        (Cslib.Quantum.ket (fun _ : Fin κ ↦ false)).ofLp) b =
        (taylorPrepareVec H τ K κ hK).ofLp b := by
      simpa [toEuclideanCLM_ofLp] using
        congr_arg (fun v : EuclideanSpace ℂ (Fin κ → Bool) ↦ v.ofLp b) hB.apply_ket
    have hble : bitsToNat b ≤ K := Nat.le_sub_one_of_lt (bitsToNat_lt b)
    have hpull :
        ∑ x ∈ Finset.range (2 ^ κ),
            ((Real.sqrt (H.taylorCoeff τ x / H.taylorL1Norm τ K) : ℝ) : ℂ) *
              ((if b = natToBits κ x then (1 : ℂ) else 0) *
                ((if p.1 = zero then (1 : ℂ) else 0) * ψ.ofLp p.2)) =
          (∑ x ∈ Finset.range (2 ^ κ),
              ((Real.sqrt (H.taylorCoeff τ x / H.taylorL1Norm τ K) : ℝ) : ℂ) *
                (if b = natToBits κ x then (1 : ℂ) else 0)) *
            ((if p.1 = zero then (1 : ℂ) else 0) * ψ.ofLp p.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hBb, taylorPrepareVec_apply, hpull]
    simp only [hble, ↓reduceIte]
    congr 1
    rw [Finset.sum_eq_single (bitsToNat b)]
    · simp [natToBits_bitsToNat b]
    · intro k hk hne
      have hk_lt : k < 2 ^ κ := Finset.mem_range.mp hk
      have hnb : b ≠ natToBits κ k := fun heq ↦ hne (by rw [← bitsToNat_natToBits hk_lt, ← heq])
      simp [hnb]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (bitsToNat_lt b))).elim
  rw [map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hprep, map_sum]
  have hsum_eq :
      ∑ k ∈ Finset.range (2 ^ κ),
          Matrix.toEuclideanCLM (n := (Fin κ → Bool) × (α × ι)) (𝕜 := ℂ)
            (selectVtildePrefix U zero κ s)
            (((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                (Cslib.Quantum.prodState (Cslib.Quantum.ket zero) ψ)) =
        ∑ k ∈ Finset.range (2 ^ κ),
          ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
            Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
              (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                  (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s k) ψ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    unfold selectVtildePrefix wTildeStepAppliedCount
    simpa only [natToBits_apply] using hprefix_ket ((algoControlSeq κ).take s) (natToBits κ k)
  rw [hsum_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  have hcoord : ∀ b : Fin κ → Bool,
      ∑ p : α × ι,
          ‖(∑ k ∈ Finset.range (2 ^ κ),
              ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
                Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                  (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                      (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s k) ψ))).ofLp
            (b, p)‖ ^ 2 =
        (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s (bitsToNat b)) ψ‖ ^ 2 := by
    intro b
    have hentry : ∀ p : α × ι,
        (∑ k ∈ Finset.range (2 ^ κ),
            ((Real.sqrt (H.taylorCoeff τ k / H.taylorL1Norm τ K) : ℝ) : ℂ) •
              Cslib.Quantum.prodState (Cslib.Quantum.ket (natToBits κ k))
                (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
                  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                    (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s k) ψ))).ofLp (b, p) =
          ((Real.sqrt (H.taylorCoeff τ (bitsToNat b) / H.taylorL1Norm τ K) : ℝ) : ℂ) *
            (Cslib.Quantum.prodState (Cslib.Quantum.ket zero)
              (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
                (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s (bitsToNat b)) ψ)).ofLp p := by
      intro p
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply]
      rw [Finset.sum_eq_single (bitsToNat b)]
      · simp [natToBits_bitsToNat b]
      · intro k hk hne
        have hk_lt : k < 2 ^ κ := Finset.mem_range.mp hk
        have hnb : b ≠ natToBits κ k := fun heq ↦ hne (by rw [← bitsToNat_natToBits hk_lt, ← heq])
        simp [hnb]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (bitsToNat_lt b))).elim
    simp_rw [hentry, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (div_nonneg (H.taylorCoeff_nonneg τ _) (le_of_lt (H.taylorL1Norm_pos τ K))),
      ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, Cslib.Quantum.norm_prodState,
      Cslib.Quantum.norm_ket, one_mul]
  simp_rw [hcoord]
  unfold wTildeStepSurvivalProb
  have himg : (Finset.range (2 ^ κ)).image (natToBits κ) = Finset.univ := by
    ext b
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
    exact ⟨bitsToNat b, bitsToNat_lt b, natToBits_bitsToNat b⟩
  rw [← himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [bitsToNat_natToBits (Finset.mem_range.mp hk)]
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [← bitsToNat_natToBits (Finset.mem_range.mp (Finset.mem_coe.mp hk₁)),
      ← bitsToNat_natToBits (Finset.mem_range.mp (Finset.mem_coe.mp hk₂)), heq]

/-- At $s = 0$, the survival probability is $Q_0 = 1$ for any unit input state $|\psi\rangle$. -/
theorem wTildeStepSurvivalProb_zero {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (κ : ℕ)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    wTildeStepSurvivalProb H τ κ 0 ψ = 1 := by
  unfold wTildeStepSurvivalProb
  simp only [wTildeStepAppliedCount_zero, pow_zero, map_one, one_apply_eq_self,
    hψ, one_pow, mul_one, ← Finset.sum_div]
  have hK1 : 2 ^ κ - 1 + 1 = 2 ^ κ := Nat.sub_add_cancel Nat.one_le_two_pow
  have hnum : ∑ k ∈ Finset.range (2 ^ κ), H.taylorCoeff τ k = H.taylorL1Norm τ (2 ^ κ - 1) := by
    rw [H.taylorL1Norm_eq_sum, hK1]
  rw [hnum]
  exact div_self (ne_of_gt (H.taylorL1Norm_pos τ (2 ^ κ - 1)))

/-- Survival probabilities are antitone in the step count:
$s_1 \le s_2 \implies Q_{s_2} \le Q_{s_1}$. -/
theorem wTildeStepSurvivalProb_antitone {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0) (κ : ℕ)
    (ψ : EuclideanSpace ℂ ι) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    wTildeStepSurvivalProb H τ κ s₂ ψ ≤ wTildeStepSurvivalProb H τ κ s₁ ψ := by
  unfold wTildeStepSurvivalProb
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hcoeff : 0 ≤ H.taylorCoeff τ k / H.taylorL1Norm τ (2 ^ κ - 1) :=
    div_nonneg (H.taylorCoeff_nonneg τ k) (le_of_lt (H.taylorL1Norm_pos τ _))
  refine mul_le_mul_of_nonneg_left ?_ hcoeff
  have hle := wTildeStepAppliedCount_mono κ k hs
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, add_comm, pow_add, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  have hnorm := H.norm_rescaledHamiltonian_pow_mulVec_le d
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s₁ k) ψ)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
    (H.rescaledHamiltonian ^ d)
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ s₁ k) ψ))]

/-- Exact step-1 failure probability formula (`main.tex:411`): for $\kappa \ge 1$
($K = 2^\kappa - 1$) and unit $|\psi\rangle$, the probability $1 - Q_1$ of aborting on the very
first controlled-$U_{\widetilde{H}}$ postselection equals
$\frac{1 - p_1}{\|\widetilde{\beta}\|_1} \sum_{m=0}^{(K-1)/2}
\frac{(\tau \|\alpha\|_1)^{2m+1}}{(2m+1)!}$. -/
theorem wTildeStepOneFailProb_eq {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    {κ : ℕ} (hκ : 1 ≤ κ) (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    let p₁ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2
    1 - wTildeStepSurvivalProb H τ κ 1 ψ =
      ((1 - p₁) / H.taylorL1Norm τ (2 ^ κ - 1)) *
        ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1) := by
  intro p₁
  have hQ0 := wTildeStepSurvivalProb_zero H τ κ ψ hψ
  conv_lhs => rw [← hQ0]
  unfold wTildeStepSurvivalProb
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (2 ^ κ),
      (H.taylorCoeff τ k / H.taylorL1Norm τ (2 ^ κ - 1)) *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ 0 k) ψ‖ ^ 2 -
        (H.taylorCoeff τ k / H.taylorL1Norm τ (2 ^ κ - 1)) *
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            (H.rescaledHamiltonian ^ wTildeStepAppliedCount κ 1 k) ψ‖ ^ 2 =
      if Nat.testBit k 0 then
        ((1 - p₁) / H.taylorL1Norm τ (2 ^ κ - 1)) * H.taylorCoeff τ k
      else 0 := by
    intro k _
    rw [wTildeStepAppliedCount_zero, wTildeStepAppliedCount_one hκ k]
    cases htb : Nat.testBit k 0
    · simp
    · simp only [↓reduceIte, pow_zero, map_one, one_apply_eq_self, hψ,
        one_pow, mul_one, pow_one, p₁]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
  have hpow : 2 ^ κ = 2 * 2 ^ (κ - 1) := by
    cases κ with
    | zero => omega
    | succ r => simp [pow_succ']
  have hsub :
      ∑ k ∈ (Finset.range (2 ^ (κ - 1))).image (fun m ↦ 2 * m + 1),
          (if Nat.testBit k 0 then
            ((1 - p₁) / H.taylorL1Norm τ (2 ^ κ - 1)) * H.taylorCoeff τ k
          else 0) =
        ∑ k ∈ Finset.range (2 ^ κ),
          (if Nat.testBit k 0 then
            ((1 - p₁) / H.taylorL1Norm τ (2 ^ κ - 1)) * H.taylorCoeff τ k
          else 0) := by
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      rw [Finset.mem_range] at hm ⊢
      omega
    · intro k hk hk_not
      have htb : Nat.testBit k 0 = false := by
        rw [Nat.testBit_zero]
        by_contra htrue
        have hmod : k % 2 = 1 := by
          cases hm : k % 2 with
          | zero => simp [hm] at htrue
          | succ r =>
            have : r = 0 := by omega
            omega
        have hk_lt := Finset.mem_range.mp hk
        exact hk_not (Finset.mem_image.mpr ⟨k / 2, Finset.mem_range.mpr (by omega), by omega⟩)
      simp [htb]
  rw [← hsub, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have htb : Nat.testBit (2 * m + 1) 0 = true := by
      rw [Nat.testBit_zero]
      have : (2 * m + 1) % 2 = 1 := by omega
      simp [this]
    simp [htb]
  · intro m₁ _ m₂ _ h
    dsimp only at h
    omega

/-- Exact expected single-shot runtime of $\widetilde{W}$ under Algorithm 1's early-abort protocol:
weighted sum of early-abort runtimes $(Q_{s-1} - Q_s) s \widetilde{d}$ for $1 \le s \le K - 1$ plus
completion runtime $Q_{K-1} K \widetilde{d}$ (`main.tex:409-415, 577-586`). -/
noncomputable def wTildeSingleShotRuntime {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    (κ : ℕ) (dTilde : ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  let K := 2 ^ κ - 1
  (∑ s ∈ Finset.range (K - 1),
      (wTildeStepSurvivalProb H τ κ s ψ - wTildeStepSurvivalProb H τ κ (s + 1) ψ) *
        ((s + 1 : ℕ) : ℝ) * dTilde) +
    wTildeStepSurvivalProb H τ κ (K - 1) ψ * (K : ℝ) * dTilde

/-- Telescoping identity for `wTildeSingleShotRuntime`: for $\kappa \ge 1$
($K = 2^\kappa - 1 \ge 1$), the expected single-shot runtime equals
$\widetilde{d} \sum_{s=0}^{K-1} Q_s$. -/
theorem wTildeSingleShotRuntime_eq {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    {κ : ℕ} (hκ : 1 ≤ κ) (dTilde : ℝ) (ψ : EuclideanSpace ℂ ι) :
    wTildeSingleShotRuntime H τ κ dTilde ψ =
      dTilde * ∑ s ∈ Finset.range (2 ^ κ - 1), wTildeStepSurvivalProb H τ κ s ψ := by
  have hK_pos : 1 ≤ 2 ^ κ - 1 := by
    have : 2 ≤ 2 ^ κ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
    omega
  -- General telescoping lemma for any sequence `Q : ℕ → ℝ`
  have htel : ∀ (Q : ℕ → ℝ) (K : ℕ), 1 ≤ K →
      (∑ s ∈ Finset.range (K - 1), (Q s - Q (s + 1)) * ((s + 1 : ℕ) : ℝ) * dTilde) +
        Q (K - 1) * (K : ℝ) * dTilde =
      dTilde * ∑ s ∈ Finset.range K, Q s := by
    intro Q K hK
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [add_comm 1 m]
    clear hK
    induction m with
    | zero => simp [mul_comm]
    | succ m ih =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      rw [Finset.sum_range_succ (f := fun s ↦ (Q s - Q (s + 1)) * ((s + 1 : ℕ) : ℝ) * dTilde),
        Finset.sum_range_succ (f := Q)]
      have hsplit :
          (∑ s ∈ Finset.range m, (Q s - Q (s + 1)) * ((s + 1 : ℕ) : ℝ) * dTilde) +
            (Q m - Q (m + 1)) * ((m + 1 : ℕ) : ℝ) * dTilde +
            Q (m + 1) * ((m + 1 + 1 : ℕ) : ℝ) * dTilde =
          ((∑ s ∈ Finset.range m, (Q s - Q (s + 1)) * ((s + 1 : ℕ) : ℝ) * dTilde) +
            Q m * ((m + 1 : ℕ) : ℝ) * dTilde) + dTilde * Q (m + 1) := by
        push_cast; ring
      rw [hsplit, ih, mul_add]
  exact htel (fun s ↦ wTildeStepSurvivalProb H τ κ s ψ) (2 ^ κ - 1) hK_pos

/-- Exact total expected runtime $RT_{\mathrm{ave}}$ of a successful implementation of
$\widetilde{W}$: single-shot average runtime divided by success probability $p_{\widetilde{W}}$
(`main.tex:409-416`). -/
noncomputable def wTildeAvgRuntime {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    (κ : ℕ) (dTilde : ℝ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  let pW := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (H.truncatedTaylor τ (2 ^ κ - 1)) ψ‖ ^ 2 / H.taylorL1Norm τ (2 ^ κ - 1) ^ 2
  wTildeSingleShotRuntime H τ κ dTilde ψ / pW

/-- Sharp repaired Eq. (16) (with exact $(K - 1) / K$ factor and full odd-order sum):
for all $\kappa \ge 1$ ($K = 2^\kappa - 1$), $\widetilde{d} \ge 0$, and unit $|\psi\rangle$,
$RT_{\mathrm{ave}} \le \frac{K \widetilde{d}}{p_{\widetilde{W}}} \left[ 1 - \frac{K - 1}{K}
\frac{1 - p_1}{\|\widetilde{\beta}\|_1} \sum_{m=0}^{(K-1)/2} \widetilde{\beta}_{2m+1} \right]
\le \frac{K \widetilde{d}}{p_{\widetilde{W}}} \left[ 1 - \frac{K - 1}{K}
\frac{\tau \|\alpha\|_1}{\|\widetilde{\beta}\|_1} (1 - p_1) \right]$. -/
theorem wTildeAvgRuntime_le_firstOrder_sharp {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    {κ : ℕ} (hκ : 1 ≤ κ) (dTilde : ℝ) (hd : 0 ≤ dTilde)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    let K := 2 ^ κ - 1
    let pW := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ‖ ^ 2 /
      H.taylorL1Norm τ K ^ 2
    let p₁ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2
    wTildeAvgRuntime H τ κ dTilde ψ ≤
      ((K : ℝ) * dTilde / pW) *
        (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
          (((1 - p₁) / H.taylorL1Norm τ K) *
            ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1))) ∧
    ((K : ℝ) * dTilde / pW) *
        (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
          (((1 - p₁) / H.taylorL1Norm τ K) *
            ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1))) ≤
      ((K : ℝ) * dTilde / pW) *
        (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
          (((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁))) := by
  intro K pW p₁
  have hK_pos : 1 ≤ K := by
    have : 2 ≤ 2 ^ κ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
    omega
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpW_nn : 0 ≤ pW := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQ0 := wTildeStepSurvivalProb_zero H τ κ ψ hψ
  have hfail := wTildeStepOneFailProb_eq H τ hκ ψ hψ
  have hsum_le :
      ∑ s ∈ Finset.range K, wTildeStepSurvivalProb H τ κ s ψ ≤
        1 + ((K - 1 : ℕ) : ℝ) * wTildeStepSurvivalProb H τ κ 1 ψ := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hK_pos
    have hK_eq : K = m + 1 := by omega
    rw [hK_eq, Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, hQ0]
    have hrest :
        ∑ s ∈ Finset.range m, wTildeStepSurvivalProb H τ κ (s + 1) ψ ≤
          (m : ℝ) * wTildeStepSurvivalProb H τ κ 1 ψ := by
      calc
        ∑ s ∈ Finset.range m, wTildeStepSurvivalProb H τ κ (s + 1) ψ
          ≤ ∑ _s ∈ Finset.range m, wTildeStepSurvivalProb H τ κ 1 ψ := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            exact wTildeStepSurvivalProb_antitone H τ κ ψ (by omega)
        _ = (m : ℝ) * wTildeStepSurvivalProb H τ κ 1 ψ := by simp
    linarith
  have hsingle_le :
      wTildeSingleShotRuntime H τ κ dTilde ψ ≤
        (K : ℝ) * dTilde *
          (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
            (((1 - p₁) / H.taylorL1Norm τ K) *
              ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1))) := by
    rw [wTildeSingleShotRuntime_eq H τ hκ dTilde ψ]
    have hrew :
        (K : ℝ) * dTilde *
            (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (1 - wTildeStepSurvivalProb H τ κ 1 ψ)) =
          dTilde * (1 + ((K - 1 : ℕ) : ℝ) * wTildeStepSurvivalProb H τ κ 1 ψ) := by
      have hKsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK_pos, Nat.cast_one]
      rw [hKsub]
      field_simp [hK_ne]
      ring
    rw [← hfail, hrew]
    exact mul_le_mul_of_nonneg_left hsum_le hd
  constructor
  · unfold wTildeAvgRuntime
    dsimp only
    have hdiv := div_le_div_of_nonneg_right hsingle_le hpW_nn
    have heq :
        (K : ℝ) * dTilde *
            (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
              (((1 - p₁) / H.taylorL1Norm τ K) *
                ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1))) / pW =
          ((K : ℝ) * dTilde / pW) *
            (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
              (((1 - p₁) / H.taylorL1Norm τ K) *
                ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1))) := by
      ring
    rw [← heq]
    exact hdiv
  · have hodd_ge : (τ : ℝ) * H.l1Norm ≤
        ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1) := by
      have h0mem : 0 ∈ Finset.range (2 ^ (κ - 1)) := Finset.mem_range.mpr (Nat.two_pow_pos _)
      calc
        (τ : ℝ) * H.l1Norm = H.taylorCoeff τ (2 * 0 + 1) := by simp
        _ ≤ ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1) :=
          Finset.single_le_sum (f := fun m ↦ H.taylorCoeff τ (2 * m + 1))
            (fun m _ ↦ H.taylorCoeff_nonneg τ _) h0mem
    have hp1_le : p₁ ≤ 1 := by
      have hn := H.norm_rescaledHamiltonian_mulVec_le ψ
      rw [hψ] at hn
      dsimp only [p₁]
      nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ)]
    have h1mp1 : 0 ≤ 1 - p₁ := sub_nonneg.mpr hp1_le
    have hfac_nn : 0 ≤ ((K : ℝ) * dTilde / pW) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg K) hd) hpW_nn
    refine mul_le_mul_of_nonneg_left ?_ hfac_nn
    have hcoeff_nn : 0 ≤ (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((1 - p₁) / H.taylorL1Norm τ K) :=
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (div_nonneg h1mp1 (le_of_lt (H.taylorL1Norm_pos τ K)))
    have hineq :
        (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
            (((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁)) ≤
          (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
            (((1 - p₁) / H.taylorL1Norm τ K) *
              ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hodd_ge hcoeff_nn
      linarith [show (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((1 - p₁) / H.taylorL1Norm τ K) *
          ((τ : ℝ) * H.l1Norm) =
          (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
            (((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁)) by ring,
        show (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((1 - p₁) / H.taylorL1Norm τ K) *
          (∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) =
          (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
            (((1 - p₁) / H.taylorL1Norm τ K) *
              ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) by ring]
    linarith

/-- Strict inequality version of the sharp repaired Eq. (16) for all $\kappa \ge 2$ ($K \ge 3$)
under non-degenerate parameters ($\tau > 0$, $\|\alpha\|_1 > 0$, $\widetilde{d} > 0$, $p_1 < 1$,
$p_{\widetilde{W}} > 0$). -/
theorem wTildeAvgRuntime_lt_firstOrder_sharp {L : ℕ} (H : LCUHamiltonian ι L) (hα : 0 < H.l1Norm)
    (τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) {κ : ℕ} (hκ : 2 ≤ κ) (dTilde : ℝ) (hd : 0 < dTilde)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (hpW : 0 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (H.truncatedTaylor τ (2 ^ κ - 1)) ψ‖ ^ 2 / H.taylorL1Norm τ (2 ^ κ - 1) ^ 2)
    (hp1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 < 1) :
    let K := 2 ^ κ - 1
    let pW := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ‖ ^ 2 /
      H.taylorL1Norm τ K ^ 2
    let p₁ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2
    wTildeAvgRuntime H τ κ dTilde ψ <
      ((K : ℝ) * dTilde / pW) *
        (1 - (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
          (((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁))) := by
  intro K pW p₁
  have hκ1 : 1 ≤ κ := by omega
  have h1 := (wTildeAvgRuntime_le_firstOrder_sharp H τ hκ1 dTilde (le_of_lt hd) ψ hψ).1
  refine lt_of_le_of_lt h1 ?_
  have hK_ge3 : 3 ≤ K := by
    have : 4 ≤ 2 ^ κ := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
    omega
  have h2pow : 2 ≤ 2 ^ (κ - 1) := by
    have : 1 ≤ κ - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (κ - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hodd_gt : (τ : ℝ) * H.l1Norm <
      ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1) := by
    have h0mem : 0 ∈ Finset.range (2 ^ (κ - 1)) := Finset.mem_range.mpr (by omega)
    have h1mem : 1 ∈ (Finset.range (2 ^ (κ - 1))).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hsplit := Finset.add_sum_erase (Finset.range (2 ^ (κ - 1)))
      (fun m ↦ H.taylorCoeff τ (2 * m + 1)) h0mem
    have hb3_pos : 0 < H.taylorCoeff τ 3 := by
      rw [H.taylorCoeff_eq]
      have : 0 < (τ : ℝ) * H.l1Norm := mul_pos hτ hα
      positivity
    have hrest_pos :
        0 < ∑ m ∈ (Finset.range (2 ^ (κ - 1))).erase 0, H.taylorCoeff τ (2 * m + 1) :=
      lt_of_lt_of_le hb3_pos
        (Finset.single_le_sum (f := fun m ↦ H.taylorCoeff τ (2 * m + 1))
          (fun m _ ↦ H.taylorCoeff_nonneg τ _) h1mem)
    have hb1 : H.taylorCoeff τ (2 * 0 + 1) = (τ : ℝ) * H.l1Norm := by simp
    linarith
  have hfac_pos : 0 < (K : ℝ) * dTilde / pW :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hd) hpW
  refine mul_lt_mul_of_pos_left ?_ hfac_pos
  have hcoeff_pos : 0 < (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((1 - p₁) / H.taylorL1Norm τ K) :=
    mul_pos (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      (div_pos (sub_pos.mpr hp1) (H.taylorL1Norm_pos τ K))
  have hmul := mul_lt_mul_of_pos_left hodd_gt hcoeff_pos
  have heq1 : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((1 - p₁) / H.taylorL1Norm τ K) *
      ((τ : ℝ) * H.l1Norm) =
      (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
        (((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁)) := by ring
  have heq2 : (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * ((1 - p₁) / H.taylorL1Norm τ K) *
      (∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) =
      (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
        (((1 - p₁) / H.taylorL1Norm τ K) *
          ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) := by ring
  linarith

/-- Sufficient regime under which the paper's unscaled literal Eq. (16) (`main.tex:415`) holds:
when $\kappa \ge 2$ and $\tau \|\alpha\|_1$ is large enough that
$\frac{K - 1}{K} \sum_{m=0}^{(K-1)/2} \widetilde{\beta}_{2m+1} > \tau \|\alpha\|_1$, the higher
odd-order terms compensate for the missing $(K - 1)/K$ factor. -/
theorem wTildeAvgRuntime_literal_eq16_of_large_tau {L : ℕ} (H : LCUHamiltonian ι L) (τ : ℝ≥0)
    {κ : ℕ} (hκ : 1 ≤ κ) (dTilde : ℝ) (hd : 0 < dTilde)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1)
    (hpW : 0 < ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
      (H.truncatedTaylor τ (2 ^ κ - 1)) ψ‖ ^ 2 / H.taylorL1Norm τ (2 ^ κ - 1) ^ 2)
    (hp1 : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2 < 1)
    (hlarge : (τ : ℝ) * H.l1Norm <
      (((2 ^ κ - 1 - 1 : ℕ) : ℝ) / ((2 ^ κ - 1 : ℕ) : ℝ)) *
        ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) :
    let K := 2 ^ κ - 1
    let pW := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (H.truncatedTaylor τ K) ψ‖ ^ 2 /
      H.taylorL1Norm τ K ^ 2
    let p₁ := ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2
    wTildeAvgRuntime H τ κ dTilde ψ <
      ((K : ℝ) * dTilde / pW) *
        (1 - ((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁)) := by
  intro K pW p₁
  have h1 := (wTildeAvgRuntime_le_firstOrder_sharp H τ hκ dTilde (le_of_lt hd) ψ hψ).1
  refine lt_of_le_of_lt h1 ?_
  have hK_pos : 1 ≤ K := by
    have : 2 ≤ 2 ^ κ := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
    omega
  have hfac_pos : 0 < (K : ℝ) * dTilde / pW :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) hd) hpW
  refine mul_lt_mul_of_pos_left ?_ hfac_pos
  have hc_pos : 0 < (1 - p₁) / H.taylorL1Norm τ K :=
    div_pos (sub_pos.mpr hp1) (H.taylorL1Norm_pos τ K)
  have hmul := mul_lt_mul_of_pos_left hlarge hc_pos
  have heq1 : ((1 - p₁) / H.taylorL1Norm τ K) * ((τ : ℝ) * H.l1Norm) =
      ((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁) := by ring
  have heq2 : ((1 - p₁) / H.taylorL1Norm τ K) *
      ((((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
        ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) =
      (((K - 1 : ℕ) : ℝ) / (K : ℝ)) *
        (((1 - p₁) / H.taylorL1Norm τ K) *
          ∑ m ∈ Finset.range (2 ^ (κ - 1)), H.taylorCoeff τ (2 * m + 1)) := by ring
  linarith

/-- Concrete 1-qubit Pauli-string Hamiltonian $H = \frac{1}{2} I + \frac{1}{2} Z$
($L = 2, n = 1, \|\alpha\|_1 = 1$) used for counterexamples to the unscaled literal Eq. (16)
(`main.tex:415`). -/
noncomputable def oneQubitIZHamiltonian : LCUHamiltonian (Fin 1 → Bool) 2 :=
  pauliLCU 1 2 (fun _ ↦ (1 / 2 : ℝ≥0)) (fun _ ↦ 0)
    (fun ℓ _ ↦ if ℓ = 0 then PauliOp.I else PauliOp.Z)

private lemma oneQubitIZHamiltonian_l1Norm : oneQubitIZHamiltonian.l1Norm = 1 := by
  rw [LCUHamiltonian.l1Norm_eq_sum]
  unfold oneQubitIZHamiltonian
  simp only [pauliLCU_coeff, Fin.sum_univ_two]
  norm_num

private lemma oneQubitIZHamiltonian_rescaled_ket_true :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
        oneQubitIZHamiltonian.rescaledHamiltonian
        (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)) = 0 := by
  ext x
  rw [toEuclideanCLM_ofLp, LCUHamiltonian.rescaledHamiltonian_eq_smul,
    LCUHamiltonian.hamiltonian_eq_sum, oneQubitIZHamiltonian_l1Norm]
  unfold oneQubitIZHamiltonian
  simp only [pauliLCU_coeff, pauliLCU_term, phasedPauliUnitary_coe, Matrix.smul_mulVec,
    Pi.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_two,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  have hI : (pauliStringMatrix (n := 1) (fun _ ↦ PauliOp.I) *ᵥ
      (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)).ofLp) x =
      if x = fun _ ↦ true then 1 else 0 := by
    simp only [Matrix.mulVec, dotProduct, pauliStringMatrix_apply, PauliOp.matrix_I,
      Matrix.one_apply, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    by_cases hx : x = fun _ ↦ true
    · subst hx; simp
    · have hx0 : x 0 = false := by
        cases h0 : x 0 with
        | false => rfl
        | true => exfalso; apply hx; ext i; fin_cases i; exact h0
      simp [hx, hx0]
  have hZ : (pauliStringMatrix (n := 1) (fun _ ↦ PauliOp.Z) *ᵥ
      (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)).ofLp) x =
      if x = fun _ ↦ true then -1 else 0 := by
    simp only [Matrix.mulVec, dotProduct, pauliStringMatrix_apply, PauliOp.matrix_Z,
      Cslib.Quantum.pauliZ_apply, Cslib.Quantum.ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton]
    by_cases hx : x = fun _ ↦ true
    · subst hx; simp
    · have hx0 : x 0 = false := by
        cases h0 : x 0 with
        | false => rfl
        | true => exfalso; apply hx; ext i; fin_cases i; exact h0
      simp [hx, hx0]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [hI, hZ]
  by_cases hx : x = fun _ ↦ true <;> simp [hx]

private lemma oneQubitIZHamiltonian_pow_ket_true {m : ℕ} (hm : 1 ≤ m) :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
        (oneQubitIZHamiltonian.rescaledHamiltonian ^ m)
        (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm 1 r, pow_succ, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    oneQubitIZHamiltonian_rescaled_ket_true, map_zero]

private lemma oneQubitIZHamiltonian_truncatedTaylor_ket_true (τ : ℝ≥0) (K : ℕ) :
    Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
        (oneQubitIZHamiltonian.truncatedTaylor τ K)
        (Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)) =
      Cslib.Quantum.ket (fun _ : Fin 1 ↦ true) := by
  rw [LCUHamiltonian.truncatedTaylor_eq_sum]
  rw [map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [map_smul, FunLike.coe_smul, Pi.smul_apply,
      oneQubitIZHamiltonian_pow_ket_true (Nat.one_le_iff_ne_zero.mpr hk), smul_zero]
  · intro h; exact (h (Finset.mem_range.mpr (Nat.succ_pos K))).elim

/-- Counterexample to the literal unscaled Eq. (16) (`main.tex:415`) for $K = 1$ ($\kappa = 1$):
on the 1-qubit Pauli-string Hamiltonian $H = \frac{1}{2} I + \frac{1}{2} Z$ with $|\psi\rangle =
|1\rangle$, every $\tau > 0$ and $\widetilde{d} > 0$ satisfies all standing hypotheses
($\|\alpha\|_1 = 1 > 0, \|\psi\| = 1, p_1 = 0 < 1, p_{\widetilde{W}} > 0$) yet strictly reverses
Eq. (16). -/
theorem wTildeAvgRuntime_literal_eq16_counterexample_K1 (τ : ℝ≥0) (hτ : 0 < (τ : ℝ))
    (dTilde : ℝ) (hd : 0 < dTilde) :
    let H := oneQubitIZHamiltonian
    let ψ := Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)
    let K := 2 ^ 1 - 1
    let pW := ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (H.truncatedTaylor τ K) ψ‖ ^ 2 / H.taylorL1Norm τ K ^ 2
    let p₁ := ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2
    0 < H.l1Norm ∧ ‖ψ‖ = 1 ∧ p₁ < 1 ∧ 0 < pW ∧
    ((K : ℝ) * dTilde / pW) *
        (1 - ((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁)) <
      wTildeAvgRuntime H τ 1 dTilde ψ := by
  intro H ψ K pW p₁
  have hl1 : H.l1Norm = 1 := oneQubitIZHamiltonian_l1Norm
  have hψ : ‖ψ‖ = 1 := Cslib.Quantum.norm_ket _
  have hp1_eq : p₁ = 0 := by simp [p₁, H, ψ, oneQubitIZHamiltonian_rescaled_ket_true]
  have hpW_eq : pW = 1 / H.taylorL1Norm τ 1 ^ 2 := by
    simp [pW, K, H, ψ, oneQubitIZHamiltonian_truncatedTaylor_ket_true, hψ]
  have hpW_pos : 0 < pW := by
    rw [hpW_eq]; exact div_pos zero_lt_one (sq_pos_of_pos (H.taylorL1Norm_pos τ 1))
  refine ⟨by rw [hl1]; norm_num, hψ, by rw [hp1_eq]; norm_num, hpW_pos, ?_⟩
  unfold wTildeAvgRuntime
  rw [wTildeSingleShotRuntime_eq H τ (le_refl 1) dTilde ψ]
  have hK1 : K = 1 := by norm_num [K]
  have hsum1 : ∑ s ∈ Finset.range (2 ^ 1 - 1), wTildeStepSurvivalProb H τ 1 s ψ = 1 := by
    simp [wTildeStepSurvivalProb_zero H τ 1 ψ hψ]
  rw [hsum1, mul_one]
  have hrhs :
      dTilde /
          (‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
            (H.truncatedTaylor τ (2 ^ 1 - 1)) ψ‖ ^ 2 / H.taylorL1Norm τ (2 ^ 1 - 1) ^ 2) =
        dTilde / pW := rfl
  rw [hrhs, hK1, Nat.cast_one, hl1, hp1_eq, one_mul, mul_one, sub_zero]
  have hfrac_pos : 0 < (τ : ℝ) / H.taylorL1Norm τ 1 :=
    div_pos hτ (H.taylorL1Norm_pos τ 1)
  have hdp_pos : 0 < dTilde / pW := div_pos hd hpW_pos
  nlinarith

/-- Counterexample to the literal unscaled Eq. (16) (`main.tex:415`) for $K = 3$ ($\kappa = 2$)
at the paper's own time step $\tau = 0.05$ (`main.tex:286`): on the 1-qubit Pauli-string
Hamiltonian $H = \frac{1}{2} I + \frac{1}{2} Z$ with $|\psi\rangle = |1\rangle$, $\tau = 1/20$,
and $\widetilde{d} = 1$, all standing hypotheses hold yet $RT_{\mathrm{ave}}$ strictly exceeds the
claimed upper bound in Eq. (16). -/
theorem wTildeAvgRuntime_literal_eq16_counterexample_K3 :
    let H := oneQubitIZHamiltonian
    let ψ := Cslib.Quantum.ket (fun _ : Fin 1 ↦ true)
    let τ : ℝ≥0 := (1 / 20 : ℝ≥0)
    let K := 2 ^ 2 - 1
    let pW := ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
      (H.truncatedTaylor τ K) ψ‖ ^ 2 / H.taylorL1Norm τ K ^ 2
    let p₁ := ‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) H.rescaledHamiltonian ψ‖ ^ 2
    0 < H.l1Norm ∧ ‖ψ‖ = 1 ∧ p₁ < 1 ∧ 0 < pW ∧
    ((K : ℝ) * 1 / pW) *
        (1 - ((τ : ℝ) * H.l1Norm / H.taylorL1Norm τ K) * (1 - p₁)) <
      wTildeAvgRuntime H τ 2 1 ψ := by
  intro H ψ τ K pW p₁
  have hl1 : H.l1Norm = 1 := oneQubitIZHamiltonian_l1Norm
  have hψ : ‖ψ‖ = 1 := Cslib.Quantum.norm_ket _
  have hpow1 :
      Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ 1) ψ = 0 :=
    oneQubitIZHamiltonian_pow_ket_true (le_refl 1)
  have hpow2 :
      Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ) (H.rescaledHamiltonian ^ 2) ψ = 0 :=
    oneQubitIZHamiltonian_pow_ket_true (by norm_num)
  have hp1_eq : p₁ = 0 := by simp [p₁, H, ψ, oneQubitIZHamiltonian_rescaled_ket_true]
  have hpW_eq : pW = 1 / H.taylorL1Norm τ 3 ^ 2 := by
    simp [pW, K, H, ψ, oneQubitIZHamiltonian_truncatedTaylor_ket_true, hψ]
  have hβ_pos : 0 < H.taylorL1Norm τ 3 := H.taylorL1Norm_pos τ 3
  have hpW_pos : 0 < pW := by
    rw [hpW_eq]; exact div_pos zero_lt_one (sq_pos_of_pos hβ_pos)
  refine ⟨by rw [hl1]; norm_num, hψ, by rw [hp1_eq]; norm_num, hpW_pos, ?_⟩
  have hQ0 : wTildeStepSurvivalProb H τ 2 0 ψ = 1 := wTildeStepSurvivalProb_zero H τ 2 ψ hψ
  have hQ1 : wTildeStepSurvivalProb H τ 2 1 ψ =
      (H.taylorCoeff τ 0 + H.taylorCoeff τ 2) / H.taylorL1Norm τ 3 := by
    unfold wTildeStepSurvivalProb
    have hcnt0 : wTildeStepAppliedCount 2 1 0 = 0 := by decide
    have hcnt1 : wTildeStepAppliedCount 2 1 1 = 1 := by decide
    have hcnt2 : wTildeStepAppliedCount 2 1 2 = 0 := by decide
    have hcnt3 : wTildeStepAppliedCount 2 1 3 = 1 := by decide
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    have h3 : 2 ^ 2 - 1 = 3 := by norm_num
    rw [h3, h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [hcnt0, hcnt1, hcnt2, hcnt3, hpow1]
    simp only [pow_zero, map_one, one_apply_eq_self, hψ, one_pow, mul_one, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    ring
  have hQ2 : wTildeStepSurvivalProb H τ 2 2 ψ = H.taylorCoeff τ 0 / H.taylorL1Norm τ 3 := by
    unfold wTildeStepSurvivalProb
    have hcnt0 : wTildeStepAppliedCount 2 2 0 = 0 := by decide
    have hcnt1 : wTildeStepAppliedCount 2 2 1 = 1 := by decide
    have hcnt2 : wTildeStepAppliedCount 2 2 2 = 1 := by decide
    have hcnt3 : wTildeStepAppliedCount 2 2 3 = 2 := by decide
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    have h3 : 2 ^ 2 - 1 = 3 := by norm_num
    rw [h3, h4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    rw [hcnt0, hcnt1, hcnt2, hcnt3, hpow1, hpow2]
    simp only [pow_zero, map_one, one_apply_eq_self, hψ, one_pow, mul_one, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
  have hτ_val : (τ : ℝ) = 1 / 20 := by norm_num [τ]
  have hβ_val : H.taylorL1Norm τ 3 = 1 + 1 / 20 + (1 / 20) ^ 2 / 2 + (1 / 20) ^ 3 / 6 := by
    rw [LCUHamiltonian.taylorL1Norm_eq_sum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [LCUHamiltonian.taylorCoeff_eq, hl1, hτ_val, mul_one, Nat.factorial]
    norm_num
  have hQ1_val : wTildeStepSurvivalProb H τ 2 1 ψ =
      (1 + (1 / 20) ^ 2 / 2) / H.taylorL1Norm τ 3 := by
    rw [hQ1]
    simp only [LCUHamiltonian.taylorCoeff_eq, hl1, hτ_val, mul_one, Nat.factorial]
    norm_num
  have hQ2_val : wTildeStepSurvivalProb H τ 2 2 ψ = 1 / H.taylorL1Norm τ 3 := by
    rw [hQ2, H.taylorCoeff_zero]
  unfold wTildeAvgRuntime
  rw [wTildeSingleShotRuntime_eq H τ (by norm_num) 1 ψ]
  have hsum3 :
      ∑ s ∈ Finset.range (2 ^ 2 - 1), wTildeStepSurvivalProb H τ 2 s ψ =
        1 + (1 + (1 / 20) ^ 2 / 2) / H.taylorL1Norm τ 3 + 1 / H.taylorL1Norm τ 3 := by
    rw [show 2 ^ 2 - 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hQ0, hQ1_val, hQ2_val]
  rw [hsum3, one_mul]
  have hrhs :
      (1 + (1 + (1 / 20) ^ 2 / 2) / H.taylorL1Norm τ 3 + 1 / H.taylorL1Norm τ 3) /
          (‖Matrix.toEuclideanCLM (n := Fin 1 → Bool) (𝕜 := ℂ)
            (H.truncatedTaylor τ (2 ^ 2 - 1)) ψ‖ ^ 2 / H.taylorL1Norm τ (2 ^ 2 - 1) ^ 2) =
        (1 + (1 + (1 / 20) ^ 2 / 2) / H.taylorL1Norm τ 3 + 1 / H.taylorL1Norm τ 3) / pW := rfl
  have hK3 : K = 3 := by norm_num [K]
  rw [hrhs, hK3, hl1, hp1_eq, hτ_val, mul_one, mul_one, sub_zero, mul_one, div_mul_eq_mul_div]
  refine div_lt_div_of_pos_right ?_ hpW_pos
  rw [hβ_val]
  norm_num

end WTildeRuntime

end Papers.arxiv_2511_09461
