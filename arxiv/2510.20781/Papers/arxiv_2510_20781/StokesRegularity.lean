module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import Papers.arxiv_2510_20781.StokesDivergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Regularity Conditions for WKBJ Amplitudes via Stokes Phenomenon

This module formalizes the optimal-truncation remainder equation, inner error-function Stokes
smoothing, and real-axis boundary-condition obstruction theory for the singularly perturbed WKBJ
amplitude hierarchy in `main.tex` (`arXiv:2510.20781v1`) under
standard Lean axioms, building on the outer singularity and factorial-over-power divergence theory
in `Papers.arxiv_2510_20781.StokesDivergence`.

Truncating the divergent outer expansion at $N \sim \lambda r^2 / (2 \varepsilon)$ produces an
exponentially small remainder $R_N$ governed by a singularly perturbed second-order ODE whose rapid
WKBJ mode $\tilde{R}_N(u) \exp(\psi(u) / \varepsilon)$ switches across the imaginary Stokes line
$u - u^* \in i\mathbb{R}$ via a Gaussian-error-function boundary layer. Because a single
integration constant $\mathcal{S}$ cannot simultaneously cancel the complementary limits
$\mathrm{erf}(\pm\infty) = \pm 1$ on both real rays $u > u^*$ and $u < u^*$, algebraic/polynomial
boundedness forces the Stokes multiplier $Q = 0$, exchanging far-field boundary conditions for
local smoothness at $u = u^*$.

## Main declarations

* `Papers.arxiv_2510_20781.stokesRemainder` and `Papers.arxiv_2510_20781.stokesRemainder_ode`:
  exact truncated remainder $R_N$ and its governing singularly perturbed ODE
  $\varepsilon R_N'' - \lambda(u - u^*) R_N' - (\sigma + \mathcal{D}(u) k^2) R_N =
  -\varepsilon^N q_{N-1}''$.
* `Papers.arxiv_2510_20781.stokesOptimalTrunc`, `Papers.arxiv_2510_20781.stokesRapidPhase`,
  and `Papers.arxiv_2510_20781.stokesRapidAmp`: optimal truncation scale, rapid WKBJ phase
  $\psi(u) = \lambda (u - u^*)^2 / 2 = -\lambda v(u)$, and rapid amplitude
  $\tilde{R}_N(u) = ((u - u^*) q_h(u))^{-1}$ solving
  $\lambda(u - u^*)\tilde{R}_N' - (\sigma + \mathcal{D}(u) k^2 - \lambda)\tilde{R}_N = 0$.
* `Papers.arxiv_2510_20781.stokesSwitchingDamping_re`,
  `Papers.arxiv_2510_20781.stokesSwitchingDamping_eq_zero_iff`, and
  `Papers.arxiv_2510_20781.stokesAntiStokesLocus_iff`: complex Stokes line ($\cos\theta = 0$,
  equivalently $\mathrm{Re}(r e^{i\theta}) = 0$) and anti-Stokes line
  ($|\mathrm{Re}(z)| = |\mathrm{Im}(z)|$) characterizations.
* `Papers.arxiv_2510_20781.stokesInnerSwitch`,
  `Papers.arxiv_2510_20781.stokesSwitchedRemainder`, and
  `Papers.arxiv_2510_20781.stokesRealSwitchedRemainder`: inner error-function transition
  profile $\tilde{S}(\tilde{\theta}) = Q(\mathcal{S} - \mathrm{erf}(\sqrt{\lambda} r
  \tilde{\theta}))$ and outer switched remainder $R_N$.
* `Papers.arxiv_2510_20781.stokesObstruction_eps_tendsto_zero`,
  `Papers.arxiv_2510_20781.stokesObstruction_eps_tendsto_zero_homogeneousQh`, and
  `Papers.arxiv_2510_20781.stokesObstruction_farField_atTop`: culminating Stokes regularity
  obstruction theorems proving $Q = 0$ under two-sided algebraic boundedness as
  $\varepsilon \to 0^+$ and under far-field polynomial growth bounds as $u \to +\infty$.

## Source correspondence

* Appendix A (`\label{app:stokes}`, lines 814–897 of `main.tex` in `arXiv:2510.20781v1`):
  `\label{eqn:canonical_RN_def}`, `\label{eqn:canonical_RN_full_sol}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_20781

open Filter Real Set
open scoped Topology

/-! ### 1. Exact truncated remainder ODE and rapid WKBJ mode -/

/-- Exact truncated outer series remainder
$R_N(u) = q(u) - \sum_{j = 0}^{N - 1} q_j(u) \varepsilon^j$. -/
def stokesRemainder (q : ℝ → ℝ) (qSeq : ℕ → ℝ → ℝ) (ε : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  q u - ∑ j ∈ Finset.range N, qSeq j u * ε ^ j

/-- Defining formula for `stokesRemainder`. -/
theorem stokesRemainder_def (q : ℝ → ℝ) (qSeq : ℕ → ℝ → ℝ) (ε : ℝ) (N : ℕ) (u : ℝ) :
    stokesRemainder q qSeq ε N u = q u - ∑ j ∈ Finset.range N, qSeq j u * ε ^ j := by
  rfl

/-- Simp evaluation lemma for `stokesRemainder`. -/
@[simp, grind =]
theorem stokesRemainder_apply (q : ℝ → ℝ) (qSeq : ℕ → ℝ → ℝ) (ε : ℝ) (N : ℕ) (u : ℝ) :
    stokesRemainder q qSeq ε N u = q u - ∑ j ∈ Finset.range N, qSeq j u * ε ^ j := by
  rfl

/-- Exact Remainder ODE Theorem: for any $N \ge 1$, if $q$ solves
$\varepsilon q''(u) - \lambda(u - u^*) q'(u) - (\sigma + \mathcal{D}(u) k^2) q(u) =
\mathrm{rhs}_0(u)$, $q_0$ solves $\lambda(u - u^*) q_0'(u) + (\sigma + \mathcal{D}(u) k^2) q_0(u)
= -\mathrm{rhs}_0(u)$, and $q_j$ ($1 \le j < N$) solves
$\lambda(u - u^*) q_j'(u) + (\sigma + \mathcal{D}(u) k^2) q_j(u) = q_{j-1}''(u)$, with $q$ and
$q_0, \ldots, q_{N-1}$ all $C^2$ at $u$, then $R_N = \mathrm{stokesRemainder}\;q\;q_{\mathrm{seq}}
\;\varepsilon\;N$ satisfies identically
$\varepsilon R_N''(u) - \lambda(u - u^*) R_N'(u) - (\sigma + \mathcal{D}(u) k^2) R_N(u) =
-\varepsilon^N q_{N-1}''(u)$. -/
theorem stokesRemainder_ode {q rhs0 D : ℝ → ℝ} {qSeq : ℕ → ℝ → ℝ}
    {ε lam σ k uStar u : ℝ} {N : ℕ}
    (hN : 1 ≤ N)
    (hq_cd : ContDiffAt ℝ 2 q u)
    (hqSeq_cd : ∀ j < N, ContDiffAt ℝ 2 (qSeq j) u)
    (hq_ode : ε * iteratedDeriv 2 q u - lam * (u - uStar) * deriv q u -
      (σ + D u * k ^ 2) * q u = rhs0 u)
    (hq0_ode : lam * (u - uStar) * deriv (qSeq 0) u +
      (σ + D u * k ^ 2) * qSeq 0 u = -rhs0 u)
    (hqj_ode : ∀ j, 1 ≤ j → j < N →
      lam * (u - uStar) * deriv (qSeq j) u + (σ + D u * k ^ 2) * qSeq j u =
        iteratedDeriv 2 (qSeq (j - 1)) u) :
    ε * iteratedDeriv 2 (stokesRemainder q qSeq ε N) u -
      lam * (u - uStar) * deriv (stokesRemainder q qSeq ε N) u -
      (σ + D u * k ^ 2) * stokesRemainder q qSeq ε N u =
      -ε ^ N * iteratedDeriv 2 (qSeq (N - 1)) u := by
  let S_N : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.range N, qSeq j x * ε ^ j
  have hterm_cd : ∀ j ∈ Finset.range N, ContDiffAt ℝ 2 (fun x ↦ qSeq j x * ε ^ j) u := by
    intro j hj
    exact (hqSeq_cd j (Finset.mem_range.mp hj)).mul contDiffAt_const
  have hSN_cd : ContDiffAt ℝ 2 S_N u := ContDiffAt.sum hterm_cd
  have hterm_diff : ∀ j ∈ Finset.range N, DifferentiableAt ℝ (fun x ↦ qSeq j x * ε ^ j) u := by
    intro j hj
    exact (hterm_cd j hj).differentiableAt (by norm_num)
  have hRN_eq : stokesRemainder q qSeq ε N = fun x ↦ q x - S_N x :=
    funext (stokesRemainder_def q qSeq ε N)
  have hderiv_RN : deriv (stokesRemainder q qSeq ε N) u =
      deriv q u - ∑ j ∈ Finset.range N, deriv (qSeq j) u * ε ^ j := by
    rw [hRN_eq]
    have hq_diff : DifferentiableAt ℝ q u := hq_cd.differentiableAt (by norm_num)
    have hSN_diff : DifferentiableAt ℝ S_N u := hSN_cd.differentiableAt (by norm_num)
    have hsub_d : deriv (fun x ↦ q x - S_N x) u = deriv q u - deriv S_N u :=
      (hq_diff.hasDerivAt.sub hSN_diff.hasDerivAt).deriv
    rw [hsub_d]
    have hsum_d : deriv S_N u = ∑ j ∈ Finset.range N, deriv (fun x ↦ qSeq j x * ε ^ j) u := by
      dsimp only [S_N]
      exact (HasDerivAt.fun_sum fun j hj ↦ (hterm_diff j hj).hasDerivAt).deriv
    rw [hsum_d]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hqj_d : DifferentiableAt ℝ (qSeq j) u :=
      (hqSeq_cd j (Finset.mem_range.mp hj)).differentiableAt (by norm_num)
    exact deriv_mul_const hqj_d (ε ^ j)
  have hit2_RN : iteratedDeriv 2 (stokesRemainder q qSeq ε N) u =
      iteratedDeriv 2 q u - ∑ j ∈ Finset.range N, iteratedDeriv 2 (qSeq j) u * ε ^ j := by
    rw [hRN_eq]
    have hsub : (fun x ↦ q x - S_N x) = q - S_N := rfl
    rw [hsub, iteratedDeriv_sub hq_cd hSN_cd]
    have hSN_it2 : iteratedDeriv 2 S_N u =
        ∑ j ∈ Finset.range N, iteratedDeriv 2 (fun x ↦ qSeq j x * ε ^ j) u :=
      iteratedDeriv_fun_sum hterm_cd
    rw [hSN_it2]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact iteratedDeriv_mul_const_field (qSeq j) (ε ^ j)
  rw [hit2_RN, hderiv_RN, stokesRemainder_def]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  simp only [Nat.add_sub_cancel]
  have htele : ∀ n : ℕ, n ≤ m →
      ε * (∑ j ∈ Finset.range (n + 1), iteratedDeriv 2 (qSeq j) u * ε ^ j) -
        lam * (u - uStar) * (∑ j ∈ Finset.range (n + 1), deriv (qSeq j) u * ε ^ j) -
        (σ + D u * k ^ 2) * (∑ j ∈ Finset.range (n + 1), qSeq j u * ε ^ j) =
      rhs0 u + ε ^ (n + 1) * iteratedDeriv 2 (qSeq n) u := by
    intro n hn
    induction n with
    | zero =>
      rw [zero_add, Finset.sum_range_one, Finset.sum_range_one, Finset.sum_range_one,
        pow_zero, mul_one, mul_one, mul_one, pow_one]
      linarith [hq0_ode]
    | succ r ih =>
      have hr_le : r ≤ m := Nat.le_of_succ_le hn
      have hr_lt : r + 1 < m + 1 := Nat.succ_lt_succ (Nat.lt_of_succ_le hn)
      have hqr := hqj_ode (r + 1) (by omega) hr_lt
      simp only [Nat.add_sub_cancel] at hqr
      rw [Finset.sum_range_succ _ (r + 1), Finset.sum_range_succ _ (r + 1),
        Finset.sum_range_succ _ (r + 1)]
      have hprev := ih hr_le
      have hstep_alg :
          ε * ((∑ j ∈ Finset.range (r + 1), iteratedDeriv 2 (qSeq j) u * ε ^ j) +
              iteratedDeriv 2 (qSeq (r + 1)) u * ε ^ (r + 1)) -
            lam * (u - uStar) * ((∑ j ∈ Finset.range (r + 1), deriv (qSeq j) u * ε ^ j) +
              deriv (qSeq (r + 1)) u * ε ^ (r + 1)) -
            (σ + D u * k ^ 2) * ((∑ j ∈ Finset.range (r + 1), qSeq j u * ε ^ j) +
              qSeq (r + 1) u * ε ^ (r + 1)) =
          (ε * (∑ j ∈ Finset.range (r + 1), iteratedDeriv 2 (qSeq j) u * ε ^ j) -
            lam * (u - uStar) * (∑ j ∈ Finset.range (r + 1), deriv (qSeq j) u * ε ^ j) -
            (σ + D u * k ^ 2) * (∑ j ∈ Finset.range (r + 1), qSeq j u * ε ^ j)) -
            (lam * (u - uStar) * deriv (qSeq (r + 1)) u +
              (σ + D u * k ^ 2) * qSeq (r + 1) u) * ε ^ (r + 1) +
            ε ^ (r + 1 + 1) * iteratedDeriv 2 (qSeq (r + 1)) u := by
        rw [pow_succ' ε (r + 1)]; ring
      rw [hstep_alg, hprev, hqr]
      ring
  have hfull := htele m le_rfl
  linarith [hq_ode, hfull]

/-- Optimal truncation index scale $N(\varepsilon) = \lambda r^2 / (2 \varepsilon) + N_0$. -/
def stokesOptimalTrunc (lam r ε N₀ : ℝ) : ℝ :=
  lam * r ^ 2 / (2 * ε) + N₀

/-- Defining formula for `stokesOptimalTrunc`. -/
theorem stokesOptimalTrunc_def (lam r ε N₀ : ℝ) :
    stokesOptimalTrunc lam r ε N₀ = lam * r ^ 2 / (2 * ε) + N₀ := by
  rfl

/-- Simp evaluation lemma for `stokesOptimalTrunc`. -/
@[simp, grind =]
theorem stokesOptimalTrunc_apply (lam r ε N₀ : ℝ) :
    stokesOptimalTrunc lam r ε N₀ = lam * r ^ 2 / (2 * ε) + N₀ := by
  rfl

/-- Divergence of the optimal truncation scale $N(\varepsilon) \to +\infty$ as
$\varepsilon \to 0^+$ when $\lambda > 0$ and $r > 0$. -/
theorem stokesOptimalTrunc_tendsto_atTop {lam r N₀ : ℝ}
    (hlam : 0 < lam) (hr : 0 < r) :
    Tendsto (fun ε ↦ stokesOptimalTrunc lam r ε N₀) (𝓝[>] 0) atTop := by
  have hc_pos : 0 < lam * r ^ 2 / 2 := by positivity
  have hinv : Tendsto (fun ε : ℝ ↦ (lam * r ^ 2 / 2) * ε⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hc_pos tendsto_inv_nhdsGT_zero
  have hadd : Tendsto (fun ε : ℝ ↦ (lam * r ^ 2 / 2) * ε⁻¹ + N₀) (𝓝[>] 0) atTop :=
    Filter.Tendsto.atTop_add hinv tendsto_const_nhds
  refine hadd.congr fun ε ↦ ?_
  rw [stokesOptimalTrunc_def]
  ring

/-- Rapid WKBJ remainder phase $\psi(u) = \lambda (u - u^*)^2 / 2$. -/
def stokesRapidPhase (lam uStar u : ℝ) : ℝ :=
  lam * (u - uStar) ^ 2 / 2

/-- Defining formula for `stokesRapidPhase`. -/
theorem stokesRapidPhase_def (lam uStar u : ℝ) :
    stokesRapidPhase lam uStar u = lam * (u - uStar) ^ 2 / 2 := by
  rfl

/-- Simp evaluation lemma for `stokesRapidPhase`. -/
@[simp, grind =]
theorem stokesRapidPhase_apply (lam uStar u : ℝ) :
    stokesRapidPhase lam uStar u = lam * (u - uStar) ^ 2 / 2 := by
  rfl

/-- Duality $\psi(u) = -\lambda v(u)$ between the rapid WKBJ remainder phase `stokesRapidPhase`
and the outer factorial-over-power singulant `stokesSingulant`. -/
theorem stokesRapidPhase_eq_neg_mul_stokesSingulant (lam uStar u : ℝ) :
    stokesRapidPhase lam uStar u = -lam * stokesSingulant uStar u := by
  rw [stokesRapidPhase_def, stokesSingulant_def]
  ring

/-- Exact derivative of `stokesRapidPhase`: $\psi'(u) = \lambda (u - u^*)$. -/
theorem hasDerivAt_stokesRapidPhase (lam uStar u : ℝ) :
    HasDerivAt (stokesRapidPhase lam uStar) (lam * (u - uStar)) u := by
  have h1 : HasDerivAt (fun x : ℝ ↦ lam * (x - uStar) ^ 2 / 2)
      (lam * (2 * (u - uStar) ^ 1 * 1) / 2) u :=
    ((((hasDerivAt_id u).sub_const uStar).fun_pow 2).const_mul lam).div_const 2
  have hfn : stokesRapidPhase lam uStar = fun x : ℝ ↦ lam * (x - uStar) ^ 2 / 2 :=
    funext (stokesRapidPhase_def lam uStar)
  rw [hfn]
  refine h1.congr_deriv ?_
  ring

/-- Derivative formula for `stokesRapidPhase`. -/
@[simp]
theorem stokesRapidPhase_deriv (lam uStar u : ℝ) :
    deriv (stokesRapidPhase lam uStar) u = lam * (u - uStar) :=
  (hasDerivAt_stokesRapidPhase lam uStar u).deriv

/-- Leading-order rapid WKBJ homogeneous amplitude $\tilde{R}_N(u) = \frac{1}{(u - u^*) q_h(u)}$. -/
def stokesRapidAmp (qh : ℝ → ℝ) (uStar u : ℝ) : ℝ :=
  1 / ((u - uStar) * qh u)

/-- Defining formula for `stokesRapidAmp`. -/
theorem stokesRapidAmp_def (qh : ℝ → ℝ) (uStar u : ℝ) :
    stokesRapidAmp qh uStar u = 1 / ((u - uStar) * qh u) := by
  rfl

/-- Simp evaluation lemma for `stokesRapidAmp`. -/
@[simp, grind =]
theorem stokesRapidAmp_apply (qh : ℝ → ℝ) (uStar u : ℝ) :
    stokesRapidAmp qh uStar u = 1 / ((u - uStar) * qh u) := by
  rfl

/-- Exact WKBJ rapid amplitude ODE satisfaction (with general eigenvalue parameter $\sigma$):
whenever $q_h$ solves $\lambda(u - u^*) q_h'(u) + (\sigma + \mathcal{D}(u) k^2) q_h(u) = 0$ with
$q_h(u) \ne 0$ and $u \ne u^*$, $\tilde{R}_N(u) = ((u - u^*) q_h(u))^{-1}$ is differentiable at
$u$ and satisfies identically
$\lambda(u - u^*) \tilde{R}_N'(u) - (\sigma + \mathcal{D}(u) k^2 - \lambda) \tilde{R}_N(u) = 0$. -/
theorem stokesRapidAmp_ode_general {D qh : ℝ → ℝ} {σ k lam uStar u : ℝ}
    (hqh_diff : DifferentiableAt ℝ qh u) (hqh_ne : qh u ≠ 0) (hu : u ≠ uStar)
    (hqh_ode : lam * (u - uStar) * deriv qh u + (σ + D u * k ^ 2) * qh u = 0) :
    DifferentiableAt ℝ (stokesRapidAmp qh uStar) u ∧
      lam * (u - uStar) * deriv (stokesRapidAmp qh uStar) u -
        (σ + D u * k ^ 2 - lam) * stokesRapidAmp qh uStar u = 0 := by
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  have hprod_ne : (u - uStar) * qh u ≠ 0 := mul_ne_zero hs_ne hqh_ne
  have hprod_hd : HasDerivAt (fun x ↦ (x - uStar) * qh x)
      (1 * qh u + (u - uStar) * deriv qh u) u :=
    ((hasDerivAt_id u).sub_const uStar).mul hqh_diff.hasDerivAt
  have hamp_hd : HasDerivAt (stokesRapidAmp qh uStar)
      (-(1 * qh u + (u - uStar) * deriv qh u) / ((u - uStar) * qh u) ^ 2) u := by
    have hfn : stokesRapidAmp qh uStar = fun x ↦ ((x - uStar) * qh x)⁻¹ := by
      ext x; rw [stokesRapidAmp_def, one_div]
    rw [hfn]
    exact hprod_hd.inv hprod_ne
  refine ⟨hamp_hd.differentiableAt, ?_⟩
  rw [hamp_hd.deriv, stokesRapidAmp_def]
  have h1 : lam * (u - uStar) * deriv qh u = -(σ + D u * k ^ 2) * qh u := by linarith
  field_simp [hs_ne, hqh_ne]
  have h2 : -(lam * (qh u + (u - uStar) * deriv qh u)) =
      -lam * qh u - lam * (u - uStar) * deriv qh u := by ring
  rw [h2, h1]
  ring

/-- Specialization of `stokesRapidAmp_ode_general` at the marginal bifurcation point $\sigma = 0$:
$\lambda(u - u^*) \tilde{R}_N'(u) - (\mathcal{D}(u) k^2 - \lambda) \tilde{R}_N(u) = 0$. -/
theorem stokesRapidAmp_ode {D qh : ℝ → ℝ} {k lam uStar u : ℝ}
    (hqh_diff : DifferentiableAt ℝ qh u) (hqh_ne : qh u ≠ 0) (hu : u ≠ uStar)
    (hqh_ode : lam * (u - uStar) * deriv qh u + D u * k ^ 2 * qh u = 0) :
    DifferentiableAt ℝ (stokesRapidAmp qh uStar) u ∧
      lam * (u - uStar) * deriv (stokesRapidAmp qh uStar) u -
        (D u * k ^ 2 - lam) * stokesRapidAmp qh uStar u = 0 := by
  have h0 : lam * (u - uStar) * deriv qh u + (0 + D u * k ^ 2) * qh u = 0 := by
    simpa using hqh_ode
  simpa using stokesRapidAmp_ode_general (σ := 0) hqh_diff hqh_ne hu h0

/-! ### 2. Complex Stokes and anti-Stokes lines -/

/-- Exact trigonometric identity $\mathrm{Re}(1 + e^{2 i \theta}) = 2 \cos^2 \theta \ge 0$
governing the exponential damping factor in the Stokes switching equation. -/
theorem stokesSwitchingDamping_re (θ : ℝ) :
    (1 + Complex.exp (2 * Complex.I * (θ : ℂ))).re = 2 * Real.cos θ ^ 2 ∧
      0 ≤ (1 + Complex.exp (2 * Complex.I * (θ : ℂ))).re := by
  have hexp : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  have hre : (1 + Complex.exp (2 * Complex.I * (θ : ℂ))).re = 1 + Real.cos (2 * θ) := by
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  have hcos2 : 1 + Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 := by
    rw [Real.cos_two_mul]; ring
  rw [hre, hcos2]
  exact ⟨rfl, by positivity⟩

/-- Complex Stokes line characterization: for $z = r e^{i \theta} \in \mathbb{C}$ with $r > 0$,
the exponential damping factor $\mathrm{Re}(1 + e^{2 i \theta})$ vanishes if and only if
$\cos \theta = 0$, and if and only if $\mathrm{Re}(z) = 0$ (the imaginary axis
$u - u^* \in i\mathbb{R}$, $\theta \in \{\pi/2, 3\pi/2\} \pmod{2\pi}$, across which Stokes
switching occurs). -/
theorem stokesSwitchingDamping_eq_zero_iff {r θ : ℝ} (hr : 0 < r) :
    ((1 + Complex.exp (2 * Complex.I * (θ : ℂ))).re = 0 ↔ Real.cos θ = 0) ∧
      ((1 + Complex.exp (2 * Complex.I * (θ : ℂ))).re = 0 ↔
        ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = 0) := by
  have hz_re : ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))).re = r * Real.cos θ := by
    rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im]
    ring
  have h1 : (1 + Complex.exp (2 * Complex.I * (θ : ℂ))).re = 0 ↔ Real.cos θ = 0 := by
    rw [(stokesSwitchingDamping_re θ).1]
    constructor
    · intro h
      have hsq : Real.cos θ ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    · intro hcos
      rw [hcos]
      ring
  refine ⟨h1, h1.trans ⟨fun hcos ↦ by rw [hz_re, hcos, mul_zero], fun hz ↦ ?_⟩⟩
  rw [hz_re] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hr)

/-- Complex anti-Stokes line characterization: $\mathrm{Re}(z^2) = 0$ if and only if
$|\mathrm{Re}(z)| = |\mathrm{Im}(z)|$. -/
theorem stokesAntiStokesLocus_iff (z : ℂ) :
    (z ^ 2).re = 0 ↔ |z.re| = |z.im| := by
  have hre2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  rw [hre2, sub_eq_zero, sq_eq_sq_iff_abs_eq_abs]

/-! ### 3. Inner error-function smoothing and real-axis Stokes obstruction -/

/-- Inner Stokes switching profile
$\tilde{S}(\tilde{\theta}) = Q(\mathcal{S} - \mathrm{erf}(\sqrt{\lambda} r \tilde{\theta}))$. -/
def stokesInnerSwitch (Q Sconst lam r θtilde : ℝ) : ℝ :=
  Q * (Sconst - TauCeti.Real.erf (Real.sqrt lam * r * θtilde))

/-- Defining formula for `stokesInnerSwitch`. -/
theorem stokesInnerSwitch_def (Q Sconst lam r θtilde : ℝ) :
    stokesInnerSwitch Q Sconst lam r θtilde =
      Q * (Sconst - TauCeti.Real.erf (Real.sqrt lam * r * θtilde)) := by
  rfl

/-- Simp evaluation lemma for `stokesInnerSwitch`. -/
@[simp, grind =]
theorem stokesInnerSwitch_apply (Q Sconst lam r θtilde : ℝ) :
    stokesInnerSwitch Q Sconst lam r θtilde =
      Q * (Sconst - TauCeti.Real.erf (Real.sqrt lam * r * θtilde)) := by
  rfl

/-- Exact Gaussian inner Stokes ODE satisfied by `stokesInnerSwitch` when $\lambda \ge 0$:
$\frac{\mathrm{d}\tilde{S}}{\mathrm{d}\tilde{\theta}}(\tilde{\theta}) =
-Q \frac{2 \sqrt{\lambda} r}{\sqrt{\pi}} e^{-\lambda r^2 \tilde{\theta}^2}$. -/
theorem hasDerivAt_stokesInnerSwitch {Q Sconst lam r : ℝ} (hlam : 0 ≤ lam) (θtilde : ℝ) :
    HasDerivAt (stokesInnerSwitch Q Sconst lam r)
      (-Q * (2 * Real.sqrt lam * r / Real.sqrt Real.pi) *
        Real.exp (-lam * r ^ 2 * θtilde ^ 2))
      θtilde := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Real.sqrt lam * r * t) (Real.sqrt lam * r) θtilde := by
    simpa using (hasDerivAt_id θtilde).const_mul (Real.sqrt lam * r)
  have herf : HasDerivAt (fun t : ℝ ↦ TauCeti.Real.erf (Real.sqrt lam * r * t))
      ((2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt lam * r * θtilde) ^ 2)) *
        (Real.sqrt lam * r)) θtilde :=
    (TauCeti.Real.hasDerivAt_erf (Real.sqrt lam * r * θtilde)).comp θtilde hlin
  have hsub : HasDerivAt
      (fun t : ℝ ↦ Q * (Sconst - TauCeti.Real.erf (Real.sqrt lam * r * t)))
      (Q * -((2 / Real.sqrt Real.pi * Real.exp (-(Real.sqrt lam * r * θtilde) ^ 2)) *
        (Real.sqrt lam * r))) θtilde :=
    (herf.const_sub Sconst).const_mul Q
  have hfn : stokesInnerSwitch Q Sconst lam r =
      fun t : ℝ ↦ Q * (Sconst - TauCeti.Real.erf (Real.sqrt lam * r * t)) :=
    funext (stokesInnerSwitch_def Q Sconst lam r)
  rw [hfn]
  refine hsub.congr_deriv ?_
  have hsq : -(Real.sqrt lam * r * θtilde) ^ 2 = -lam * r ^ 2 * θtilde ^ 2 := by
    calc
      -(Real.sqrt lam * r * θtilde) ^ 2 = -(Real.sqrt lam ^ 2 * r ^ 2 * θtilde ^ 2) := by ring
      _ = -lam * r ^ 2 * θtilde ^ 2 := by rw [Real.sq_sqrt hlam]; ring
  rw [hsq]; ring

/-- Polar-form switched remainder profile along rays of angle $\theta$ at radius $r = |u - u^*|$. -/
def stokesSwitchedRemainder (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε r θ : ℝ) : ℝ :=
  (Q * ε ^ ((1 : ℝ) / 2 - h₀) / ((r * Real.cos θ) * qh (uStar + r * Real.cos θ))) *
    Real.exp (lam * (r * Real.cos θ) ^ 2 / (2 * ε)) *
    (Sconst - TauCeti.Real.erf (Real.sqrt (lam / ε) * r * (Real.pi / 2 - θ)))

/-- Defining formula for `stokesSwitchedRemainder`. -/
theorem stokesSwitchedRemainder_def (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε r θ : ℝ) :
    stokesSwitchedRemainder Q h₀ Sconst lam uStar qh ε r θ =
      (Q * ε ^ ((1 : ℝ) / 2 - h₀) / ((r * Real.cos θ) * qh (uStar + r * Real.cos θ))) *
        Real.exp (lam * (r * Real.cos θ) ^ 2 / (2 * ε)) *
        (Sconst - TauCeti.Real.erf (Real.sqrt (lam / ε) * r * (Real.pi / 2 - θ))) := by
  rfl

/-- Simp evaluation lemma for `stokesSwitchedRemainder`. -/
@[simp, grind =]
theorem stokesSwitchedRemainder_apply (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε r θ : ℝ) :
    stokesSwitchedRemainder Q h₀ Sconst lam uStar qh ε r θ =
      (Q * ε ^ ((1 : ℝ) / 2 - h₀) / ((r * Real.cos θ) * qh (uStar + r * Real.cos θ))) *
        Real.exp (lam * (r * Real.cos θ) ^ 2 / (2 * ε)) *
        (Sconst - TauCeti.Real.erf (Real.sqrt (lam / ε) * r * (Real.pi / 2 - θ))) := by
  rfl

/-- Real-axis switched remainder profile parameterized directly by $u \ne u^*$ ($\theta = 0$ for
$u > u^*$ and $\theta = \pi$ for $u < u^*$, with $r = |u - u^*|$). -/
def stokesRealSwitchedRemainder (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε u : ℝ) : ℝ :=
  (Q * ε ^ ((1 : ℝ) / 2 - h₀) / ((u - uStar) * qh u)) *
    Real.exp (lam * (u - uStar) ^ 2 / (2 * ε)) *
    (Sconst - TauCeti.Real.erf
      (Real.sqrt (lam / ε) * |u - uStar| * (if uStar < u then Real.pi / 2 else -Real.pi / 2)))

/-- Defining formula for `stokesRealSwitchedRemainder`. -/
theorem stokesRealSwitchedRemainder_def (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε u : ℝ) :
    stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u =
      (Q * ε ^ ((1 : ℝ) / 2 - h₀) / ((u - uStar) * qh u)) *
        Real.exp (lam * (u - uStar) ^ 2 / (2 * ε)) *
        (Sconst - TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u - uStar| *
            (if uStar < u then Real.pi / 2 else -Real.pi / 2))) := by
  rfl

/-- Simp evaluation lemma for `stokesRealSwitchedRemainder`. -/
@[simp, grind =]
theorem stokesRealSwitchedRemainder_apply (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε u : ℝ) :
    stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u =
      (Q * ε ^ ((1 : ℝ) / 2 - h₀) / ((u - uStar) * qh u)) *
        Real.exp (lam * (u - uStar) ^ 2 / (2 * ε)) *
        (Sconst - TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u - uStar| *
            (if uStar < u then Real.pi / 2 else -Real.pi / 2))) := by
  rfl

/-- Exact agreement between `stokesRealSwitchedRemainder` and the polar profile
`stokesSwitchedRemainder` on the positive ray $u > u^*$ ($\theta = 0$) and the negative ray
$u < u^*$ ($\theta = \pi$). -/
theorem stokesRealSwitchedRemainder_polar_consistency
    (Q h₀ Sconst lam uStar : ℝ) (qh : ℝ → ℝ) (ε : ℝ) :
    (∀ u > uStar, stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u =
      stokesSwitchedRemainder Q h₀ Sconst lam uStar qh ε |u - uStar| 0) ∧
    (∀ u < uStar, stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u =
      stokesSwitchedRemainder Q h₀ Sconst lam uStar qh ε |u - uStar| Real.pi) := by
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have hs_pos : 0 < u - uStar := sub_pos.mpr hu
    rw [stokesRealSwitchedRemainder_def, stokesSwitchedRemainder_def]
    simp only [hu, ↓reduceIte, Real.cos_zero, mul_one, sub_zero, abs_of_pos hs_pos,
      add_sub_cancel]
  · have hs_neg : u - uStar < 0 := sub_neg.mpr hu
    have hnot : ¬uStar < u := not_lt.mpr (le_of_lt hu)
    rw [stokesRealSwitchedRemainder_def, stokesSwitchedRemainder_def]
    have habs : |u - uStar| = -(u - uStar) := abs_of_neg hs_neg
    have hrcos : |u - uStar| * Real.cos Real.pi = u - uStar := by
      rw [habs, Real.cos_pi]; ring
    have hu_rec : uStar + (u - uStar) = u := by ring
    have hangle : Real.pi / 2 - Real.pi = -Real.pi / 2 := by ring
    simp only [hnot, ↓reduceIte, hrcos, hu_rec, hangle]

/-- Helper limit: for any $a > 0$ and any exponent $p \in \mathbb{R}$,
$\varepsilon^p \exp(a / \varepsilon) \to +\infty$ as $\varepsilon \to 0^+$. -/
private theorem tendsto_rpow_mul_exp_inv_nhdsGT_zero {a : ℝ} (ha : 0 < a) (p : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε ^ p * Real.exp (a / ε)) (𝓝[>] 0) atTop := by
  have hy_top : Tendsto (fun ε : ℝ ↦ a / ε) (𝓝[>] 0) atTop := by
    have h1 := Filter.Tendsto.const_mul_atTop ha tendsto_inv_nhdsGT_zero
    exact h1.congr fun ε ↦ (div_eq_mul_inv a ε).symm
  have hexp_div : Tendsto (fun y : ℝ ↦ Real.exp y / y ^ p) atTop atTop :=
    tendsto_exp_div_rpow_atTop p
  have hcomp : Tendsto (fun ε : ℝ ↦ a ^ p * (Real.exp (a / ε) / (a / ε) ^ p))
      (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos ha p) (hexp_div.comp hy_top)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  rw [Real.div_rpow (le_of_lt ha) (le_of_lt hε_pos)]
  have ha_ne : a ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha p)
  have hε_ne : ε ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hε_pos p)
  field_simp [ha_ne, hε_ne]

/-- Auxiliary contradiction: if a real remainder of the form `stokesRealSwitchedRemainder` at
some fixed point `u ≠ uStar` (`qh u ≠ 0`) has its bracket bounded below by `δ > 0` eventually
along `𝓝[>] 0`, then algebraic boundedness `|R| ≤ C * ε^(-M)` forces `Q = 0`. -/
private theorem stokesObstruction_point_contradiction
    {Q h₀ Sconst lam uStar u M C δ : ℝ} {qh : ℝ → ℝ}
    (hlam : 0 < lam) (hu : u ≠ uStar) (hqh : qh u ≠ 0) (hδ : 0 < δ) (hQ : Q ≠ 0)
    (hbr : ∀ᶠ ε in 𝓝[>] 0, δ ≤ |Sconst - TauCeti.Real.erf
      (Real.sqrt (lam / ε) * |u - uStar| * (if uStar < u then Real.pi / 2 else -Real.pi / 2))|)
    (hbd : ∀ᶠ ε in 𝓝[>] 0,
      |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u| ≤ C * ε ^ (-M)) :
    False := by
  have hs_ne : u - uStar ≠ 0 := sub_ne_zero.mpr hu
  let K : ℝ := |Q| * δ / |(u - uStar) * qh u|
  have hK_pos : 0 < K :=
    div_pos (mul_pos (abs_pos.mpr hQ) hδ) (abs_pos.mpr (mul_ne_zero hs_ne hqh))
  let a : ℝ := lam * (u - uStar) ^ 2 / 2
  have ha_pos : 0 < a := by
    dsimp only [a]
    have hsq : 0 < (u - uStar) ^ 2 := sq_pos_of_ne_zero hs_ne
    positivity
  have hgrow : Tendsto
      (fun ε : ℝ ↦ K * (ε ^ ((1 : ℝ) / 2 - h₀ + M) * Real.exp (a / ε)))
      (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hK_pos
      (tendsto_rpow_mul_exp_inv_nhdsGT_zero ha_pos ((1 : ℝ) / 2 - h₀ + M))
  have hev_gt : ∀ᶠ ε in 𝓝[>] 0,
      C < K * (ε ^ ((1 : ℝ) / 2 - h₀ + M) * Real.exp (a / ε)) :=
    hgrow.eventually_gt_atTop C
  have hall : ∀ᶠ ε in 𝓝[>] 0, (0 : ℝ) < ε ∧
      δ ≤ |Sconst - TauCeti.Real.erf
        (Real.sqrt (lam / ε) * |u - uStar| *
          (if uStar < u then Real.pi / 2 else -Real.pi / 2))| ∧
      |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u| ≤ C * ε ^ (-M) ∧
      C < K * (ε ^ ((1 : ℝ) / 2 - h₀ + M) * Real.exp (a / ε)) := by
    filter_upwards [self_mem_nhdsWithin, hbr, hbd, hev_gt] with ε h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨ε, hε_pos, hbr_ε, hub, hstrict⟩ := hall.exists
  have hrem_ge : K * ε ^ ((1 : ℝ) / 2 - h₀) * Real.exp (a / ε) ≤
      |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u| := by
    rw [stokesRealSwitchedRemainder_def]
    have hexp_eq : lam * (u - uStar) ^ 2 / (2 * ε) = a / ε := by dsimp only [a]; ring
    rw [hexp_eq, abs_mul, abs_mul, abs_div, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hε_pos _), abs_of_pos (Real.exp_pos _)]
    have hpref_pos : 0 ≤ (|Q| * ε ^ ((1 : ℝ) / 2 - h₀) / |(u - uStar) * qh u|) *
        Real.exp (a / ε) := by positivity
    have hm := mul_le_mul_of_nonneg_left hbr_ε hpref_pos
    refine le_trans ?_ hm
    dsimp only [K]; ring_nf; exact le_rfl
  have hcomb : K * ε ^ ((1 : ℝ) / 2 - h₀) * Real.exp (a / ε) ≤ C * ε ^ (-M) :=
    hrem_ge.trans hub
  have hmul_M := mul_le_mul_of_nonneg_right hcomb
    (le_of_lt (Real.rpow_pos_of_pos hε_pos M))
  have hcancel_rhs : C * ε ^ (-M) * ε ^ M = C := by
    rw [mul_assoc, ← Real.rpow_add hε_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hcancel_lhs : K * ε ^ ((1 : ℝ) / 2 - h₀) * Real.exp (a / ε) * ε ^ M =
      K * (ε ^ ((1 : ℝ) / 2 - h₀ + M) * Real.exp (a / ε)) := by
    have hr : ε ^ ((1 : ℝ) / 2 - h₀) * ε ^ M = ε ^ ((1 : ℝ) / 2 - h₀ + M) :=
      (Real.rpow_add hε_pos _ _).symm
    calc
      K * ε ^ ((1 : ℝ) / 2 - h₀) * Real.exp (a / ε) * ε ^ M =
          K * ((ε ^ ((1 : ℝ) / 2 - h₀) * ε ^ M) * Real.exp (a / ε)) := by ring
      _ = K * (ε ^ ((1 : ℝ) / 2 - h₀ + M) * Real.exp (a / ε)) := by rw [hr]
  rw [hcancel_lhs, hcancel_rhs] at hmul_M
  linarith

/-- **Stokes Obstruction Theorem (Small-$\varepsilon$ Two-Ray Version)**:
For any $\lambda > 0$, any two real points $u_1 < u^* < u_2$ on opposite sides of $u^*$ with
$q_h(u_1) \ne 0$ and $q_h(u_2) \ne 0$, and **any** Stokes constant $\mathcal{S} \in \mathbb{R}$,
if on both $u_1$ and $u_2$ the switched remainder `stokesRealSwitchedRemainder` is algebraically
bounded as $\varepsilon \to 0^+$ (there exist $M_i \in \mathbb{R}$ and $C_i > 0$ such that
eventually $|R_N(\varepsilon, u_i)| \le C_i \varepsilon^{-M_i}$), then the Stokes multiplier must
vanish: $Q = 0$. -/
theorem stokesObstruction_eps_tendsto_zero {Q h₀ Sconst lam uStar u₁ u₂ : ℝ} {qh : ℝ → ℝ}
    (hlam : 0 < lam) (hu₁ : u₁ < uStar) (hu₂ : uStar < u₂)
    (hqh₁ : qh u₁ ≠ 0) (hqh₂ : qh u₂ ≠ 0)
    (hbound₁ : ∃ M₁ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ ε in 𝓝[>] 0,
      |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u₁| ≤ C₁ * ε ^ (-M₁))
    (hbound₂ : ∃ M₂ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ ε in 𝓝[>] 0,
      |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u₂| ≤ C₂ * ε ^ (-M₂)) :
    Q = 0 := by
  by_contra hQ
  have hchoice : (1 : ℝ) ≤ |Sconst - 1| ∨ (1 : ℝ) ≤ |Sconst + 1| := by
    by_contra hboth
    push Not at hboth
    obtain ⟨h1, h2⟩ := hboth
    have hlt1 := abs_lt.mp h1
    have hlt2 := abs_lt.mp h2
    linarith
  have harg_top : ∀ {u : ℝ}, u ≠ uStar → Tendsto
      (fun ε : ℝ ↦ Real.sqrt (lam / ε) * |u - uStar| * (Real.pi / 2)) (𝓝[>] 0) atTop := by
    intro u hu
    have hdiv_top : Tendsto (fun ε : ℝ ↦ lam / ε) (𝓝[>] 0) atTop := by
      have h1 := Filter.Tendsto.const_mul_atTop hlam tendsto_inv_nhdsGT_zero
      exact h1.congr fun ε ↦ (div_eq_mul_inv lam ε).symm
    have hsqrt_top : Tendsto (fun ε : ℝ ↦ Real.sqrt (lam / ε)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hdiv_top |>.congr
        fun ε ↦ (Real.sqrt_eq_rpow (lam / ε)).symm
    have hconst_pos : 0 < |u - uStar| * (Real.pi / 2) :=
      mul_pos (abs_pos.mpr (sub_ne_zero.mpr hu)) (half_pos Real.pi_pos)
    exact (hsqrt_top.atTop_mul_const hconst_pos).congr fun ε ↦ by ring
  rcases hchoice with hS_right | hS_left
  · obtain ⟨M₂, C₂, _, hbd₂⟩ := hbound₂
    have habs_lim : Tendsto
        (fun ε : ℝ ↦ |Sconst - TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u₂ - uStar| *
            (if uStar < u₂ then Real.pi / 2 else -Real.pi / 2))|)
        (𝓝[>] 0) (𝓝 |Sconst - 1|) := by
      have herf : Tendsto
          (fun ε : ℝ ↦ Sconst - TauCeti.Real.erf
            (Real.sqrt (lam / ε) * |u₂ - uStar| * (Real.pi / 2)))
          (𝓝[>] 0) (𝓝 (Sconst - 1)) :=
        tendsto_const_nhds.sub (TauCeti.Real.tendsto_erf_atTop.comp (harg_top (ne_of_gt hu₂)))
      exact (herf.congr fun ε ↦ by simp [hu₂]).abs
    have hbr : ∀ᶠ ε in 𝓝[>] 0, (1 / 2 : ℝ) ≤ |Sconst - TauCeti.Real.erf
        (Real.sqrt (lam / ε) * |u₂ - uStar| *
          (if uStar < u₂ then Real.pi / 2 else -Real.pi / 2))| :=
      habs_lim.eventually (Ici_mem_nhds (by linarith))
    exact stokesObstruction_point_contradiction hlam (ne_of_gt hu₂) hqh₂ (by norm_num) hQ hbr hbd₂
  · obtain ⟨M₁, C₁, _, hbd₁⟩ := hbound₁
    have hnot : ¬uStar < u₁ := not_lt.mpr (le_of_lt hu₁)
    have habs_lim : Tendsto
        (fun ε : ℝ ↦ |Sconst - TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u₁ - uStar| *
            (if uStar < u₁ then Real.pi / 2 else -Real.pi / 2))|)
        (𝓝[>] 0) (𝓝 |Sconst + 1|) := by
      have herf : Tendsto
          (fun ε : ℝ ↦ Sconst + TauCeti.Real.erf
            (Real.sqrt (lam / ε) * |u₁ - uStar| * (Real.pi / 2)))
          (𝓝[>] 0) (𝓝 (Sconst + 1)) :=
        tendsto_const_nhds.add (TauCeti.Real.tendsto_erf_atTop.comp (harg_top (ne_of_lt hu₁)))
      refine (herf.congr fun ε ↦ ?_).abs
      simp only [hnot, ↓reduceIte]
      have hneg_arg : Real.sqrt (lam / ε) * |u₁ - uStar| * (-Real.pi / 2) =
          -(Real.sqrt (lam / ε) * |u₁ - uStar| * (Real.pi / 2)) := by ring
      rw [hneg_arg, TauCeti.Real.erf_neg]; ring
    have hbr : ∀ᶠ ε in 𝓝[>] 0, (1 / 2 : ℝ) ≤ |Sconst - TauCeti.Real.erf
        (Real.sqrt (lam / ε) * |u₁ - uStar| *
          (if uStar < u₁ then Real.pi / 2 else -Real.pi / 2))| :=
      habs_lim.eventually (Ici_mem_nhds (by linarith))
    exact stokesObstruction_point_contradiction hlam (ne_of_lt hu₁) hqh₁ (by norm_num) hQ hbr hbd₁

/-- Concrete specialization of `stokesObstruction_eps_tendsto_zero` to the canonical outer
homogeneous solution `stokesHomogeneousQh D k lam uStar` (whose non-vanishing on both rays holds
automatically by `stokesHomogeneousQh_pos`). -/
theorem stokesObstruction_eps_tendsto_zero_homogeneousQh
    {D : ℝ → ℝ} {Q k Sconst lam uStar u₁ u₂ : ℝ}
    (hlam : 0 < lam) (hu₁ : u₁ < uStar) (hu₂ : uStar < u₂)
    (hbound₁ : ∃ M₁ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ ε in 𝓝[>] 0,
      |stokesRealSwitchedRemainder Q (stokesDiffRatio D k lam uStar) Sconst lam uStar
        (stokesHomogeneousQh D k lam uStar) ε u₁| ≤ C₁ * ε ^ (-M₁))
    (hbound₂ : ∃ M₂ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ ε in 𝓝[>] 0,
      |stokesRealSwitchedRemainder Q (stokesDiffRatio D k lam uStar) Sconst lam uStar
        (stokesHomogeneousQh D k lam uStar) ε u₂| ≤ C₂ * ε ^ (-M₂)) :
    Q = 0 :=
  stokesObstruction_eps_tendsto_zero hlam hu₁ hu₂
    (ne_of_gt (stokesHomogeneousQh_pos D k lam uStar u₁))
    (ne_of_gt (stokesHomogeneousQh_pos D k lam uStar u₂))
    hbound₁ hbound₂

/-- **Stokes Obstruction Theorem (Far-Field $u \to +\infty$ and Two-Sided Uniqueness)**:
1. For fixed $\varepsilon > 0$ and $\lambda > 0$, if $|q_h(u)| \le C_q (u - u^*)^H$ eventually as
   $u \to +\infty$ ($C_q > 0$) and `stokesRealSwitchedRemainder` is polynomially bounded as
   $u \to +\infty$ ($|R_N(\varepsilon, u)| \le C_\infty u^M$ eventually), then either $Q = 0$ or
   $\mathcal{S} = 1$.
2. Consequently, if in addition at any point $u_1 < u^*$ with $q_h(u_1) \ne 0$ the remainder is
   algebraically bounded as $\varepsilon \to 0^+$ (for some $\varepsilon_0 > 0$ the far-field
   polynomial bound holds, and $|R_N(\varepsilon, u_1)| \le C_1 \varepsilon^{-M_1}$ as
   $\varepsilon \to 0^+$), then $\mathcal{S} = 1$ cannot suppress the left-ray exponential growth
   $\mathcal{S} - \mathrm{erf}(-\infty) = 2 \ne 0$, uniquely forcing $Q = 0$. -/
theorem stokesObstruction_farField_atTop {Q h₀ Sconst lam uStar : ℝ} {qh : ℝ → ℝ}
    (hlam : 0 < lam) :
    (∀ {ε Cq H Cinf M : ℝ}, 0 < ε → 0 < Cq → 0 < Cinf →
      (∀ᶠ u in atTop, qh u ≠ 0 ∧ |qh u| ≤ Cq * (u - uStar) ^ H) →
      (∀ᶠ u in atTop, |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u| ≤
        Cinf * u ^ M) →
      Q = 0 ∨ Sconst = 1) ∧
    (∀ {u₁ Cq H M₁ C₁ : ℝ}, u₁ < uStar → qh u₁ ≠ 0 → 0 < Cq →
      (∀ᶠ u in atTop, qh u ≠ 0 ∧ |qh u| ≤ Cq * (u - uStar) ^ H) →
      (∃ ε₀ > 0, ∃ Cinf > 0, ∃ M : ℝ,
        ∀ᶠ u in atTop, |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε₀ u| ≤
          Cinf * u ^ M) →
      (∀ᶠ ε in 𝓝[>] 0,
        |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u₁| ≤ C₁ * ε ^ (-M₁)) →
      Q = 0) := by
  have hpart1 : ∀ {ε Cq H Cinf M : ℝ}, 0 < ε → 0 < Cq → 0 < Cinf →
      (∀ᶠ u in atTop, qh u ≠ 0 ∧ |qh u| ≤ Cq * (u - uStar) ^ H) →
      (∀ᶠ u in atTop, |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u| ≤
        Cinf * u ^ M) →
      Q = 0 ∨ Sconst = 1 := by
    intro ε Cq H Cinf M hε hCq hCinf hqh_bd hrem_bd
    by_contra hnot
    push Not at hnot
    obtain ⟨hQ, hS1⟩ := hnot
    have hd_pos : 0 < |Sconst - 1| := abs_pos.mpr (sub_ne_zero.mpr hS1)
    have harg_top : Tendsto
        (fun u : ℝ ↦ Real.sqrt (lam / ε) * |u - uStar| * (Real.pi / 2))
        atTop atTop := by
      have hsub_top : Tendsto (fun u : ℝ ↦ u - uStar) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-uStar) tendsto_id
      have habs_top : Tendsto (fun u : ℝ ↦ |u - uStar|) atTop atTop :=
        tendsto_abs_atTop_atTop.comp hsub_top
      have hc_pos : 0 < Real.sqrt (lam / ε) * (Real.pi / 2) :=
        mul_pos (Real.sqrt_pos.mpr (div_pos hlam hε)) (half_pos Real.pi_pos)
      exact (Filter.Tendsto.const_mul_atTop hc_pos habs_top).congr fun u ↦ by ring
    have habs_lim : Tendsto
        (fun u : ℝ ↦ |Sconst - TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u - uStar| * (Real.pi / 2))|)
        atTop (𝓝 |Sconst - 1|) :=
      (tendsto_const_nhds.sub (TauCeti.Real.tendsto_erf_atTop.comp harg_top)).abs
    have hev_br : ∀ᶠ u in atTop,
        |Sconst - 1| / 2 ≤ |Sconst - TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u - uStar| * (Real.pi / 2))| :=
      habs_lim.eventually (Ici_mem_nhds (half_lt_self hd_pos))
    have hev_u : ∀ᶠ u in atTop, max (max (uStar + 1) (2 * |uStar| + 1)) 1 ≤ u :=
      eventually_ge_atTop _
    let α : ℝ := lam / (2 * ε)
    have hα_pos : 0 < α := div_pos hlam (mul_pos two_pos hε)
    let P : ℝ := |H + 1| + |M|
    have hy_top : Tendsto (fun u : ℝ ↦ α * (u - uStar) ^ 2) atTop atTop := by
      have hsub_top : Tendsto (fun u : ℝ ↦ u - uStar) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-uStar) tendsto_id
      have hsq_top : Tendsto (fun u : ℝ ↦ (u - uStar) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub_top
      exact Filter.Tendsto.const_mul_atTop hα_pos hsq_top
    have hexp_dom : Tendsto
        (fun u : ℝ ↦ Real.exp (α * (u - uStar) ^ 2) / (α * (u - uStar) ^ 2) ^ (P / 2))
        atTop atTop :=
      (tendsto_exp_div_rpow_atTop (P / 2)).comp hy_top
    let K_pref : ℝ := |Q| * ε ^ ((1 : ℝ) / 2 - h₀) * (|Sconst - 1| / 2) / Cq
    have hK_pos : 0 < K_pref := by
      dsimp only [K_pref]
      exact div_pos (mul_pos (mul_pos (abs_pos.mpr hQ) (Real.rpow_pos_of_pos hε _))
        (half_pos hd_pos)) hCq
    let Target : ℝ := (Cinf * (2 : ℝ) ^ |M|) / (K_pref * α ^ (P / 2))
    have hev_big : ∀ᶠ u in atTop,
        Target < Real.exp (α * (u - uStar) ^ 2) / (α * (u - uStar) ^ 2) ^ (P / 2) :=
      hexp_dom.eventually_gt_atTop Target
    have hall := ((hev_u.and hev_br).and (hqh_bd.and hrem_bd)).and hev_big
    obtain ⟨u, ⟨⟨⟨hu_large, hbr⟩, ⟨⟨hqh_ne, hqh_le⟩, hub⟩⟩, hstrict⟩⟩ := hall.exists
    have hu_gt_uStar : uStar < u := by
      have h1 : uStar + 1 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu_large)
      linarith
    have hs_ge1 : 1 ≤ u - uStar := by
      have h1 : uStar + 1 ≤ u := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hu_large)
      linarith
    have hs_pos : 0 < u - uStar := by linarith
    have hu_pos : 0 < u := by
      have h1 : (1 : ℝ) ≤ u := le_trans (le_max_right _ _) hu_large
      linarith
    have hu_le_2s : u ≤ 2 * (u - uStar) := by
      have h1 : 2 * |uStar| + 1 ≤ u :=
        le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hu_large)
      have h2 : uStar ≤ |uStar| := le_abs_self uStar
      linarith
    have hden_pos : 0 < |(u - uStar) * qh u| :=
      abs_pos.mpr (mul_ne_zero (ne_of_gt hs_pos) hqh_ne)
    have hden_le : |(u - uStar) * qh u| ≤ Cq * (u - uStar) ^ (H + 1) := by
      rw [abs_mul, abs_of_pos hs_pos]
      calc
        (u - uStar) * |qh u| ≤ (u - uStar) * (Cq * (u - uStar) ^ H) :=
          mul_le_mul_of_nonneg_left hqh_le (le_of_lt hs_pos)
        _ = Cq * ((u - uStar) ^ H * (u - uStar) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = Cq * (u - uStar) ^ (H + 1) := by rw [← Real.rpow_add hs_pos]
    have hrem_lower : K_pref * (u - uStar) ^ (-(H + 1)) * Real.exp (α * (u - uStar) ^ 2) ≤
        |stokesRealSwitchedRemainder Q h₀ Sconst lam uStar qh ε u| := by
      rw [stokesRealSwitchedRemainder_def]
      simp only [hu_gt_uStar, ↓reduceIte]
      have hexp_eq : lam * (u - uStar) ^ 2 / (2 * ε) = α * (u - uStar) ^ 2 := by
        dsimp only [α]; ring
      rw [hexp_eq, abs_mul, abs_mul, abs_div, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hε _), abs_of_pos (Real.exp_pos _)]
      have hinv_le : 1 / (Cq * (u - uStar) ^ (H + 1)) ≤ 1 / |(u - uStar) * qh u| :=
        one_div_le_one_div_of_le hden_pos hden_le
      have hnum_nn : 0 ≤ |Q| * ε ^ ((1 : ℝ) / 2 - h₀) * Real.exp (α * (u - uStar) ^ 2) := by
        positivity
      have hstep1 : |Q| * ε ^ ((1 : ℝ) / 2 - h₀) * Real.exp (α * (u - uStar) ^ 2) *
          (1 / (Cq * (u - uStar) ^ (H + 1))) * (|Sconst - 1| / 2) ≤
          (|Q| * ε ^ ((1 : ℝ) / 2 - h₀) / |(u - uStar) * qh u|) *
            Real.exp (α * (u - uStar) ^ 2) *
            |Sconst - TauCeti.Real.erf
              (Real.sqrt (lam / ε) * |u - uStar| * (Real.pi / 2))| := by
        have hm1 := mul_le_mul_of_nonneg_left hinv_le hnum_nn
        have hm2 := mul_le_mul hm1 hbr (le_of_lt (half_pos hd_pos)) (by positivity)
        refine le_trans hm2 ?_
        ring_nf; exact le_rfl
      refine le_trans ?_ hstep1
      dsimp only [K_pref]
      exact le_of_eq (by
        rw [Real.rpow_neg (le_of_lt hs_pos), one_div (Cq * (u - uStar) ^ (H + 1)),
          mul_inv, div_eq_mul_inv _ Cq]
        ring)
    have huM_le : Cinf * u ^ M ≤ Cinf * (2 : ℝ) ^ |M| * (u - uStar) ^ |M| := by
      have hu_ge1 : 1 ≤ u := le_trans (le_max_right _ _) hu_large
      have hrp1 : u ^ M ≤ u ^ |M| := Real.rpow_le_rpow_of_exponent_le hu_ge1 (le_abs_self M)
      have hrp2 : u ^ |M| ≤ (2 * (u - uStar)) ^ |M| :=
        Real.rpow_le_rpow (le_of_lt hu_pos) hu_le_2s (abs_nonneg M)
      rw [Real.mul_rpow zero_le_two (le_of_lt hs_pos)] at hrp2
      have hm := mul_le_mul_of_nonneg_left (hrp1.trans hrp2) (le_of_lt hCinf)
      linarith
    have hcomb : K_pref * (u - uStar) ^ (-(H + 1)) * Real.exp (α * (u - uStar) ^ 2) ≤
        Cinf * (2 : ℝ) ^ |M| * (u - uStar) ^ |M| := (hrem_lower.trans hub).trans huM_le
    have hrpow_P : (u - uStar) ^ (|M| + (H + 1)) ≤ (u - uStar) ^ P := by
      refine Real.rpow_le_rpow_of_exponent_le hs_ge1 ?_
      dsimp only [P]; linarith [le_abs_self (H + 1)]
    have hmul_s := mul_le_mul_of_nonneg_right hcomb
      (le_of_lt (Real.rpow_pos_of_pos hs_pos (H + 1)))
    have hlhs_s : K_pref * (u - uStar) ^ (-(H + 1)) * Real.exp (α * (u - uStar) ^ 2) *
        (u - uStar) ^ (H + 1) = K_pref * Real.exp (α * (u - uStar) ^ 2) := by
      have hc : (u - uStar) ^ (-(H + 1)) * (u - uStar) ^ (H + 1) = 1 := by
        rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
      calc
        K_pref * (u - uStar) ^ (-(H + 1)) * Real.exp (α * (u - uStar) ^ 2) *
            (u - uStar) ^ (H + 1) =
            K_pref * ((u - uStar) ^ (-(H + 1)) * (u - uStar) ^ (H + 1)) *
              Real.exp (α * (u - uStar) ^ 2) := by ring
        _ = K_pref * Real.exp (α * (u - uStar) ^ 2) := by rw [hc, mul_one]
    have hrhs_s : Cinf * (2 : ℝ) ^ |M| * (u - uStar) ^ |M| * (u - uStar) ^ (H + 1) ≤
        Cinf * (2 : ℝ) ^ |M| * (u - uStar) ^ P := by
      rw [mul_assoc (Cinf * (2 : ℝ) ^ |M|), ← Real.rpow_add hs_pos]
      exact mul_le_mul_of_nonneg_left hrpow_P (by positivity)
    rw [hlhs_s] at hmul_s
    have hineq_exp : K_pref * Real.exp (α * (u - uStar) ^ 2) ≤
        Cinf * (2 : ℝ) ^ |M| * (u - uStar) ^ P := hmul_s.trans hrhs_s
    have hy_rpow : (α * (u - uStar) ^ 2) ^ (P / 2) = α ^ (P / 2) * (u - uStar) ^ P := by
      rw [Real.mul_rpow (le_of_lt hα_pos) (sq_nonneg _), ← Real.rpow_natCast (u - uStar) 2,
        ← Real.rpow_mul (le_of_lt hs_pos)]
      congr 2; push_cast; ring
    have hαP_pos : 0 < α ^ (P / 2) := Real.rpow_pos_of_pos hα_pos (P / 2)
    have hstrict_mul := (lt_div_iff₀ (Real.rpow_pos_of_pos
      (mul_pos hα_pos (sq_pos_of_pos hs_pos)) _)).mp hstrict
    have htarget_expand : Target * (α * (u - uStar) ^ 2) ^ (P / 2) =
        (Cinf * (2 : ℝ) ^ |M| * (u - uStar) ^ P) / K_pref := by
      dsimp only [Target]; rw [hy_rpow]; field_simp [ne_of_gt hK_pos, ne_of_gt hαP_pos]
    rw [htarget_expand, div_lt_iff₀ hK_pos] at hstrict_mul
    linarith
  refine ⟨hpart1, ?_⟩
  intro u₁ Cq H M₁ C₁ hu₁ hqh₁ hCq hqh_bd hfar hleft_bd
  obtain ⟨ε₀, hε₀_pos, Cinf, hCinf_pos, M, hrem_far⟩ := hfar
  rcases hpart1 hε₀_pos hCq hCinf_pos hqh_bd hrem_far with hQ0 | hS1
  · exact hQ0
  · subst hS1
    by_contra hQ
    have hnot : ¬uStar < u₁ := not_lt.mpr (le_of_lt hu₁)
    have hbr : ∀ᶠ ε in 𝓝[>] 0, (1 : ℝ) ≤ |1 - TauCeti.Real.erf
        (Real.sqrt (lam / ε) * |u₁ - uStar| *
          (if uStar < u₁ then Real.pi / 2 else -Real.pi / 2))| := by
      filter_upwards [self_mem_nhdsWithin] with ε _
      simp only [hnot, ↓reduceIte]
      have harg_nn : 0 ≤ Real.sqrt (lam / ε) * |u₁ - uStar| * (Real.pi / 2) := by positivity
      have herf_nn : 0 ≤ TauCeti.Real.erf
          (Real.sqrt (lam / ε) * |u₁ - uStar| * (Real.pi / 2)) :=
        TauCeti.Real.erf_nonneg harg_nn
      have hneg_eq : Real.sqrt (lam / ε) * |u₁ - uStar| * (-Real.pi / 2) =
          -(Real.sqrt (lam / ε) * |u₁ - uStar| * (Real.pi / 2)) := by ring
      rw [hneg_eq, TauCeti.Real.erf_neg, sub_neg_eq_add, abs_of_nonneg (by linarith)]
      linarith
    exact stokesObstruction_point_contradiction hlam (ne_of_lt hu₁) hqh₁ one_pos hQ hbr hleft_bd

end Papers.arxiv_2510_20781
