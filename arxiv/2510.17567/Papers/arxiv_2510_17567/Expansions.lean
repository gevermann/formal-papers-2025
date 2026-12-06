module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexsandro A. Ferreira, Gauss M. Cordeiro,
   "The modified odd Burr XII-G family of distributions: Properties and Applications",
   arXiv:2510.17567 (v1), https://arxiv.org/abs/2510.17567. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2510_17567.Family

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Series Expansions and Exponentiated-G Mixture Recurrences for MOBXII-G

This module formalizes the power-series definitions, formal identities, and quotient representation
of Section 3.1 ("Useful expansions", Equations (7)–(12)) of Ferreira and Cordeiro
(`arXiv:2510.17567v1`), while `MixtureConvergence.lean` establishes the analytic
radius-of-convergence and exponentiated-G ($\text{exp-G}$) density mixture theorems:

* `mobxiiCdf_eq_ratio_rpow`: symmetric ratio representation of `mobxiiCdf` on $0 < G(x) < 1$;
* `mobxiiIndexSet`, `mobxiiACoeff`, `hasSum_mobxiiACoeff_mul_pow`, `tsum_mobxiiACoeff_mul_pow`:
  convergent double-binomial power series
  $\{1 - u(1 + u)/2\}^\tau = \sum_{m=0}^\infty a_m(\tau) u^m$ for $u \in [0, 1)$;
* `mobxiiBCoeff`, `mobxiiBCoeff_natCast`, `hasSum_mobxiiBCoeff_natCast_mul_pow`: binomial
  expansion of $u^\tau$ for natural shape parameters $\tau = n \in \mathbb{N}$ (for non-integer
  $\tau > 0$, the inner series defining $b_m(\tau)$ diverges once $m \ge \tau$; see `Errata.lean`);
* `mobxiiDCoeff`, `mobxiiOmegaCoeff`, `mobxiiFamilyDCoeff`, `mobxiiFamilyOmegaCoeff`,
  `mobxiiCdf_natCast_eq_ratio_tsum`, `powerSeries_mk_mobxiiOmegaCoeff`: denominator series,
  quotient recurrence $\omega_m$, ratio-of-series representation of `mobxiiCdf`, and formal
  power-series quotient identity;
* `mobxiiThetaCoeff`, `mobxiiFamilyThetaCoeff`, `mobxiiThetaCoeff_one`,
  `powerSeries_derivative_mobxiiThetaCoeff`: Miller–Munir recurrence for raising a power series
  to exponent $\lambda$, formal differential identity $S_\omega S_\vartheta' = \lambda S_\vartheta
  S_\omega'$ in `PowerSeries ℝ`, and $\lambda = 1$ reduction $\vartheta_m = \omega_m$;
* `expGPdf`, `mobxiiPhiCoeff`, `mobxiiFamilyPhiCoeff`, `hasDerivAt_neg_theta_mul_pow`:
  exponentiated-G density $\pi_\delta(x) = \delta g(x) G(x)^{\delta - 1}$, mixture weights
  $\varphi_m = -\vartheta_m$, and termwise differentiation.

## Main declarations

* `mobxiiCdf_eq_ratio_rpow`, `mobxiiCdf_natCast_eq_ratio_tsum`: ratio representations of
  `mobxiiCdf` on $0 < G(x) < 1$.
* `mobxiiIndexSet`, `mobxiiACoeff`, `hasSum_mobxiiACoeff_mul_pow`, `tsum_mobxiiACoeff_mul_pow`:
  double-binomial numerator series $\{1 - u(1 + u)/2\}^\tau$.
* `mobxiiBCoeff`, `mobxiiBCoeff_natCast`, `hasSum_mobxiiBCoeff_natCast_mul_pow`: natural-exponent
  binomial series $u^n$.
* `mobxiiDCoeff`, `mobxiiOmegaCoeff`, `mobxiiFamilyDCoeff`, `mobxiiFamilyOmegaCoeff`,
  `sum_mobxiiDCoeff_mul_mobxiiOmegaCoeff`, `powerSeries_mk_mobxiiOmegaCoeff`: quotient series
  coefficients and formal power-series inverse-product identity.
* `mobxiiThetaCoeff`, `mobxiiFamilyThetaCoeff`, `mobxiiThetaCoeff_recurrence_rel`,
  `mobxiiThetaCoeff_one`, `powerSeries_derivative_mobxiiThetaCoeff`: real-power recurrence and
  formal power-series differential equation.
* `expGPdf`, `mobxiiPhiCoeff`, `mobxiiFamilyPhiCoeff`, `hasDerivAt_neg_theta_mul_pow`:
  exponentiated-G density family and monomial derivative identity.

## Source correspondence

* Section 3.1, Equation 7 (lines 187–190) in
  `artigo_MOBXII-G.tex`: `mobxiiCdf_eq_ratio_rpow`.
* Section 3.1, Equation 8 (lines 192–200) in
  `artigo_MOBXII-G.tex`: `mobxiiIndexSet`, `mobxiiACoeff`,
  `hasSum_mobxiiACoeff_mul_pow`, `tsum_mobxiiACoeff_mul_pow`.
* Section 3.1, Equation 9 (lines 201–207) in
  `artigo_MOBXII-G.tex`: `mobxiiBCoeff`, `mobxiiBCoeff_natCast`,
  `hasSum_mobxiiBCoeff_natCast_mul_pow`, `tsum_mobxiiBCoeff_natCast_mul_pow`.
* Section 3.1 (unnumbered ratio of series, line 211) and Equation 10
  (lines 213–220) in `artigo_MOBXII-G.tex`: `mobxiiDCoeff`,
  `mobxiiOmegaCoeff`, `mobxiiFamilyDCoeff`, `mobxiiFamilyOmegaCoeff`,
  `mobxiiCdf_natCast_eq_ratio_tsum`, `powerSeries_mk_mobxiiOmegaCoeff`.
* Section 3.1, Equation 11 (lines 222–229) in
  `artigo_MOBXII-G.tex`: `mobxiiThetaCoeff`,
  `mobxiiFamilyThetaCoeff`, `mobxiiThetaCoeff_recurrence_rel`, `mobxiiThetaCoeff_one`,
  `powerSeries_derivative_mobxiiThetaCoeff`.
* Section 3.1, Equation 12 (lines 231–235) in
  `artigo_MOBXII-G.tex`: `expGPdf`, `mobxiiPhiCoeff`,
  `mobxiiFamilyPhiCoeff`, `hasDerivAt_neg_theta_mul_pow`.

## Formalization notes

* In Equation (9) (line 206 of `artigo_MOBXII-G.tex`), the series
  defining $b_m(\tau)$ diverges in $\mathbb{R}$ for non-integer $\tau > 0$ once $m \ge \tau$; see
  `Errata.lean`.
* In Equations (10)–(12),
  even for integer $\tau = 2$, the denominator polynomial $(1 - u(1 + u)/2)^2 + u^2$ has complex
  roots inside the open unit disk ($|u_0| \approx 0.9051 < 1$), so the power series
  $\sum_{m=0}^\infty \omega_m u^m$ has radius of convergence strictly less than $1$ rather than
  converging on all of $(0, 1)$; see `MixtureConvergence.lean` and `Errata.lean`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace Papers.arxiv_2510_17567

/-! ### Symmetric ratio form of the MOBXII-G cumulative distribution function -/

/-- On the interior support $0 < G(x) < 1$, the $\text{MOBXII-G}$ CDF admits the symmetric ratio
representation
$$F(x) = 1 - \left(\frac{\{1 - G(x)[1 + G(x)]/2\}^\tau}
{\{1 - G(x)[1 + G(x)]/2\}^\tau + G(x)^\tau}\right)^\lambda.$$ -/
theorem mobxiiCdf_eq_ratio_rpow {G : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (τ lam : ℝ) :
    mobxiiCdf G τ lam x =
      1 - ((1 - G x * (1 + G x) / 2) ^ τ /
        ((1 - G x * (1 + G x) / 2) ^ τ + G x ^ τ)) ^ lam := by
  rw [mobxiiCdf_of_mem_Ioo hGx₀ hGx₁]
  have hden : 0 < 2 - G x * (1 + G x) := two_sub_mul_one_add_pos (by linarith) hGx₁
  have hhalf : 0 < 1 - G x * (1 + G x) / 2 := by linarith
  have hlink : 2 * G x / (2 - G x * (1 + G x)) = G x / (1 - G x * (1 + G x) / 2) := by
    have h2 : 2 - G x * (1 + G x) = 2 * (1 - G x * (1 + G x) / 2) := by ring
    rw [h2, mul_div_mul_left _ _ two_ne_zero]
  have hnum_pos : 0 < G x ^ τ := Real.rpow_pos_of_pos hGx₀ τ
  have hden_pos : 0 < (1 - G x * (1 + G x) / 2) ^ τ := Real.rpow_pos_of_pos hhalf τ
  have hsum_pos : 0 < (1 - G x * (1 + G x) / 2) ^ τ + G x ^ τ := add_pos hden_pos hnum_pos
  have hbase_nonneg : 0 ≤ 1 + G x ^ τ / (1 - G x * (1 + G x) / 2) ^ τ := by positivity
  rw [hlink, Real.div_rpow hGx₀.le hhalf.le, Real.rpow_neg hbase_nonneg,
    ← Real.inv_rpow hbase_nonneg]
  congr 2
  field_simp [hden_pos.ne', hsum_pos.ne']

/-! ### Double-binomial expansion of $\{1 - u(1 + u)/2\}^\tau$ -/

/-- Index set $I_m = \{(i, j) \in \mathbb{N}_0^2 \mid i + j = m,\; j \le i\}$ for the
double-binomial expansion of $\{1 - u(1 + u)/2\}^\tau$. -/
@[nolint defsWithUnderscore]
def mobxiiIndexSet (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (m + 1)) ×ˢ (Finset.range (m + 1))).filter
    (fun p ↦ p.1 + p.2 = m ∧ p.2 ≤ p.1)

/-- Characterization of membership in `mobxiiIndexSet m`. -/
@[simp]
theorem mem_mobxiiIndexSet {m : ℕ} {p : ℕ × ℕ} :
    p ∈ mobxiiIndexSet m ↔ p.1 + p.2 = m ∧ p.2 ≤ p.1 := by
  simp only [mobxiiIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, h1, h2⟩

/-- Double-binomial coefficient $a_m(\tau)$:
$$a_m(\tau) = \sum_{(i, j) \in I_m} (-1)^i 2^{-i} \binom{\tau}{i} \binom{i}{j}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiACoeff (τ : ℝ) (m : ℕ) : ℝ :=
  ∑ p ∈ mobxiiIndexSet m,
    (-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose τ p.1 * (Nat.choose p.1 p.2 : ℝ)

/-- Unfolding lemma for `mobxiiACoeff`. -/
theorem mobxiiACoeff_def (τ : ℝ) (m : ℕ) :
    mobxiiACoeff τ m =
      ∑ p ∈ mobxiiIndexSet m,
        (-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose τ p.1 * (Nat.choose p.1 p.2 : ℝ) := by
  rw [mobxiiACoeff]

/-- Constant term $a_0(\tau) = 1$. -/
@[simp]
theorem mobxiiACoeff_zero (τ : ℝ) : mobxiiACoeff τ 0 = 1 := by
  have hset : mobxiiIndexSet 0 = {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [mem_mobxiiIndexSet, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [mobxiiACoeff_def, hset, Finset.sum_singleton]
  simp

/-- Bound $|{-u(1 + u)/2}| < 1$ on $u \in [0, 1)$. -/
private theorem abs_neg_half_mul_one_add_lt_one {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    |-(u * (1 + u) / 2)| < 1 := by
  have hnonneg : 0 ≤ u * (1 + u) / 2 := by positivity
  have hlt : u * (1 + u) / 2 < 1 := by nlinarith
  rw [abs_neg, abs_of_nonneg hnonneg]
  exact hlt

/-- Finite binomial expansion of a single term $\binom{\tau}{i} (-u(1 + u)/2)^i$. -/
private theorem choose_mul_neg_half_pow_eq_sum (τ u : ℝ) (i : ℕ) :
    Ring.choose τ i * (-(u * (1 + u) / 2)) ^ i =
      ∑ j ∈ Finset.range (i + 1),
        (-1 : ℝ) ^ i * (2 : ℝ) ^ (-(i : ℤ)) * Ring.choose τ i *
          (Nat.choose i j : ℝ) * u ^ (i + j) := by
  have hpow : (-(u * (1 + u) / 2)) ^ i =
      (-1 : ℝ) ^ i * (2 : ℝ) ^ (-(i : ℤ)) * u ^ i * (1 + u) ^ i := by
    have hsplit : -(u * (1 + u) / 2) = (-1 : ℝ) * (2 : ℝ)⁻¹ * u * (1 + u) := by ring
    rw [hsplit, mul_pow, mul_pow, mul_pow, zpow_neg, zpow_natCast, inv_pow]
  rw [hpow, add_comm 1 u, add_pow u 1 i]
  simp only [one_pow, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_add]
  ring

/-- Equivalence reindexing $\{(i, j) \mid j \le i\}$ by total degree $m = i + j$. -/
private def indexSigmaEquiv : (Σ i : ℕ, Fin (i + 1)) ≃ Σ m : ℕ, mobxiiIndexSet m where
  toFun p :=
    ⟨p.1 + p.2.1, ⟨(p.1, p.2.1), mem_mobxiiIndexSet.mpr ⟨rfl, Nat.le_of_lt_succ p.2.2⟩⟩⟩
  invFun q :=
    ⟨q.2.1.1, ⟨q.2.1.2, Nat.lt_succ_of_le (mem_mobxiiIndexSet.mp q.2.2).2⟩⟩
  left_inv p := by
    rcases p with ⟨i, ⟨j, hj⟩⟩
    rfl
  right_inv q := by
    rcases q with ⟨m, ⟨⟨i, j⟩, hp⟩⟩
    have hm : i + j = m := (mem_mobxiiIndexSet.mp hp).1
    subst hm
    rfl

/-- For $u \in [0, 1)$ and $\tau \in \mathbb{R}$, the power series
$\sum_{m=0}^\infty a_m(\tau) u^m$ converges to $\{1 - u(1 + u)/2\}^\tau$. -/
theorem hasSum_mobxiiACoeff_mul_pow {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) (τ : ℝ) :
    HasSum (fun m : ℕ ↦ mobxiiACoeff τ m * u ^ m) ((1 - u * (1 + u) / 2) ^ τ) := by
  let x : ℝ := -(u * (1 + u) / 2)
  have hx_abs : |x| < 1 := abs_neg_half_mul_one_add_lt_one hu₀ hu₁
  have hx_ball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr hx_abs
  have hbin : HasSum (fun i : ℕ ↦ Ring.choose τ i * x ^ i) ((1 - u * (1 + u) / 2) ^ τ) := by
    have h0 := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := τ)).hasSum hx_ball
    have h1x : 1 + (0 + x) = 1 - u * (1 + u) / 2 := by simp [x]; ring
    rw [h1x] at h0
    refine h0.congr_fun fun i ↦ ?_
    rw [binomialSeries_apply, smul_eq_mul, mul_comm]
    simp only [List.ofFn_const, List.prod_replicate]
    ring
  let f : (Σ i : ℕ, Fin (i + 1)) → ℝ := fun p ↦
    (-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) * Ring.choose τ p.1 *
      (Nat.choose p.1 p.2.1 : ℝ) * u ^ (p.1 + p.2.1)
  have hfiber : ∀ i : ℕ, HasSum (fun j : Fin (i + 1) ↦ f ⟨i, j⟩) (Ring.choose τ i * x ^ i) := by
    intro i
    convert hasSum_fintype (fun j : Fin (i + 1) ↦ f ⟨i, j⟩) using 1
    rw [choose_mul_neg_half_pow_eq_sum τ u i, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_range.mp hj, ↓reduceDIte]
    dsimp [f]
  have hnorm_i : ∀ i : ℕ,
      ∑' j : Fin (i + 1), ‖f ⟨i, j⟩‖ = ‖Ring.choose τ i * x ^ i‖ := by
    intro i
    let c : ℝ := (-1 : ℝ) ^ i * Ring.choose τ i
    let a : Fin (i + 1) → ℝ := fun j ↦
      (2 : ℝ) ^ (-(i : ℤ)) * (Nat.choose i j.1 : ℝ) * u ^ (i + j.1)
    have ha_nonneg : ∀ j : Fin (i + 1), 0 ≤ a j := fun j ↦ by
      dsimp [a]
      positivity
    have hf_eq : ∀ j : Fin (i + 1), f ⟨i, j⟩ = c * a j := fun j ↦ by
      dsimp [f, c, a]
      ring
    rw [tsum_fintype, ← (hfiber i).tsum_eq, tsum_fintype]
    simp_rw [hf_eq, norm_mul, Real.norm_of_nonneg (ha_nonneg _), ← Finset.mul_sum]
    rw [norm_mul c, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ ha_nonneg j)]
  have hsum_norm_outer : Summable (fun i : ℕ ↦ ∑' j : Fin (i + 1), ‖f ⟨i, j⟩‖) := by
    simp_rw [hnorm_i]
    exact hbin.summable.norm
  have hsum_f : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun i ↦ (hasSum_fintype _).summable, hsum_norm_outer⟩
  have hsigma : HasSum f ((1 - u * (1 + u) / 2) ^ τ) :=
    HasSum.sigma_of_hasSum hbin hfiber hsum_f
  have hsigma' : HasSum (f ∘ indexSigmaEquiv.symm) ((1 - u * (1 + u) / 2) ^ τ) :=
    indexSigmaEquiv.symm.hasSum_iff.mpr hsigma
  refine hsigma'.sigma fun m ↦ ?_
  convert hasSum_fintype (fun q : mobxiiIndexSet m ↦ (f ∘ indexSigmaEquiv.symm) ⟨m, q⟩) using 1
  rw [mobxiiACoeff_def, Finset.sum_mul,
    ← Finset.sum_attach (mobxiiIndexSet m)
      (fun p : ℕ × ℕ ↦ (-1 : ℝ) ^ p.1 * (2 : ℝ) ^ (-(p.1 : ℤ)) *
        Ring.choose τ p.1 * (Nat.choose p.1 p.2 : ℝ) * u ^ m)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp [f, indexSigmaEquiv]
  rw [(mem_mobxiiIndexSet.mp q.2).1]

/-- Series evaluation $\sum_{m=0}^\infty a_m(\tau) u^m = \{1 - u(1 + u)/2\}^\tau$ on
$u \in [0, 1)$. -/
theorem tsum_mobxiiACoeff_mul_pow {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u < 1) (τ : ℝ) :
    ∑' m : ℕ, mobxiiACoeff τ m * u ^ m = (1 - u * (1 + u) / 2) ^ τ :=
  (hasSum_mobxiiACoeff_mul_pow hu₀ hu₁ τ).tsum_eq

/-! ### Binomial expansion of $u^\tau$ for natural shape parameters -/

/-- Alternating binomial series coefficient $b_m(\tau)$, reindexed from $\ell = m + k \ge m$:
$$b_m(\tau) = \sum_{k=0}^\infty (-1)^{k + 2m} \binom{\tau}{k + m} \binom{k + m}{m}.$$ -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiBCoeff (τ : ℝ) (m : ℕ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ (k + 2 * m) * Ring.choose τ (k + m) * (Nat.choose (k + m) m : ℝ)

/-- Unfolding lemma for `mobxiiBCoeff`. -/
theorem mobxiiBCoeff_def (τ : ℝ) (m : ℕ) :
    mobxiiBCoeff τ m =
      ∑' k : ℕ, (-1 : ℝ) ^ (k + 2 * m) * Ring.choose τ (k + m) * (Nat.choose (k + m) m : ℝ) := by
  rw [mobxiiBCoeff]

/-- When $\tau = n \in \mathbb{N}$, the alternating binomial sum collapses to the Kronecker delta
$b_m(n) = \delta_{m, n}$. -/
@[simp]
theorem mobxiiBCoeff_natCast (n m : ℕ) :
    mobxiiBCoeff (n : ℝ) m = if m = n then 1 else 0 := by
  rw [mobxiiBCoeff_def]
  simp_rw [Ring.choose_natCast]
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = m + (d + 1) := ⟨n - m - 1, by omega⟩
    have hvanish : ∀ k ∉ Finset.range (d + 2),
        (-1 : ℝ) ^ (k + 2 * m) * (Nat.choose (m + (d + 1)) (k + m) : ℝ) *
          (Nat.choose (k + m) m : ℝ) = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have h0 : Nat.choose (m + (d + 1)) (k + m) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    rw [tsum_eq_sum hvanish]
    have hterm : ∀ k ∈ Finset.range (d + 2),
        (-1 : ℝ) ^ (k + 2 * m) * (Nat.choose (m + (d + 1)) (k + m) : ℝ) *
          (Nat.choose (k + m) m : ℝ) =
          (Nat.choose (m + (d + 1)) m : ℝ) *
            ((-1 : ℝ) ^ k * (Nat.choose (d + 1) k : ℝ)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hsign : (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k := by
        rw [pow_add, pow_mul]
        norm_num
      have hbinom : Nat.choose (m + (d + 1)) (k + m) * Nat.choose (k + m) m =
          Nat.choose (m + (d + 1)) m * Nat.choose (d + 1) k := by
        have hcm := Nat.choose_mul (n := m + (d + 1)) (Nat.le_add_left m k)
        have hsub1 : k + m - m = k := Nat.add_sub_cancel k m
        have hsub2 : m + (d + 1) - m = d + 1 := Nat.add_sub_cancel_left m (d + 1)
        rwa [hsub1, hsub2] at hcm
      have hbinomR : (Nat.choose (m + (d + 1)) (k + m) : ℝ) * (Nat.choose (k + m) m : ℝ) =
          (Nat.choose (m + (d + 1)) m : ℝ) * (Nat.choose (d + 1) k : ℝ) := by
        exact_mod_cast hbinom
      rw [hsign, mul_assoc, hbinomR]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have halt : ∑ k ∈ Finset.range (d + 2), (-1 : ℝ) ^ k * (Nat.choose (d + 1) k : ℝ) = 0 := by
      have hadd := add_pow (-1 : ℝ) (1 : ℝ) (d + 1)
      simp only [one_pow, mul_one, neg_add_cancel, zero_pow (Nat.succ_ne_zero d)] at hadd
      exact hadd.symm
    rw [halt, mul_zero]
  · simp only [↓reduceIte]
    refine (tsum_eq_single 0 ?_).trans ?_
    · intro k hk
      have h0 : Nat.choose m (k + m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    · simp only [zero_add, Nat.choose_self, Nat.cast_one, mul_one]
      rw [pow_mul]
      norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
    have hzero : ∀ k : ℕ,
        (-1 : ℝ) ^ (k + 2 * m) * (Nat.choose n (k + m) : ℝ) *
          (Nat.choose (k + m) m : ℝ) = 0 := by
      intro k
      have h0 : Nat.choose n (k + m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    simp [hzero]

/-- Power-series recovery $\sum_{m=0}^\infty b_m(n) u^m = u^n$ for every natural shape parameter
$\tau = n \in \mathbb{N}$ and $u \in \mathbb{R}$. -/
theorem hasSum_mobxiiBCoeff_natCast_mul_pow (n : ℕ) (u : ℝ) :
    HasSum (fun m : ℕ ↦ mobxiiBCoeff (n : ℝ) m * u ^ m) (u ^ n) := by
  have hfun : (fun m : ℕ ↦ mobxiiBCoeff (n : ℝ) m * u ^ m) =
      fun m : ℕ ↦ if m = n then u ^ n else 0 := by
    ext m
    rw [mobxiiBCoeff_natCast]
    split_ifs with h <;> simp [h]
  rw [hfun]
  exact hasSum_ite_eq n (u ^ n)

/-- Series value $\sum_{m=0}^\infty b_m(n) u^m = u^n$ for natural $\tau = n$. -/
theorem tsum_mobxiiBCoeff_natCast_mul_pow (n : ℕ) (u : ℝ) :
    ∑' m : ℕ, mobxiiBCoeff (n : ℝ) m * u ^ m = u ^ n :=
  (hasSum_mobxiiBCoeff_natCast_mul_pow n u).tsum_eq

/-! ### Quotient of two power series and concrete MOBXII-G specializations -/

/-- Denominator coefficient $d_m = a_m + b_m$. -/
@[nolint defsWithUnderscore]
def mobxiiDCoeff (a b : ℕ → ℝ) (m : ℕ) : ℝ :=
  a m + b m

/-- Unfolding lemma for `mobxiiDCoeff`. -/
@[simp]
theorem mobxiiDCoeff_apply (a b : ℕ → ℝ) (m : ℕ) :
    mobxiiDCoeff a b m = a m + b m := by
  rw [mobxiiDCoeff]

/-- Concrete MOBXII-G denominator coefficient sequence $d_m(\tau) = a_m(\tau) + b_m(\tau)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiFamilyDCoeff (τ : ℝ) : ℕ → ℝ :=
  mobxiiDCoeff (mobxiiACoeff τ) (mobxiiBCoeff τ)

/-- Pointwise evaluation of `mobxiiFamilyDCoeff`. -/
@[simp]
theorem mobxiiFamilyDCoeff_apply (τ : ℝ) (m : ℕ) :
    mobxiiFamilyDCoeff τ m = mobxiiACoeff τ m + mobxiiBCoeff τ m := by
  rw [mobxiiFamilyDCoeff, mobxiiDCoeff_apply]

/-- For $\tau = (n : \mathbb{R})$ with $n \ge 1$, the constant term $d_0(n) = 1$. -/
theorem mobxiiFamilyDCoeff_natCast_zero {n : ℕ} (hn : 1 ≤ n) :
    mobxiiFamilyDCoeff (n : ℝ) 0 = 1 := by
  rw [mobxiiFamilyDCoeff_apply, mobxiiACoeff_zero, mobxiiBCoeff_natCast]
  simp [Nat.ne_of_lt hn]

/-- Convergent denominator power series $\sum_{m=0}^\infty d_m(n) u^m =
(1 - u(1 + u)/2)^n + u^n$ for natural $\tau = n$ and $u \in [0, 1)$. -/
theorem hasSum_mobxiiFamilyDCoeff_natCast_mul_pow (n : ℕ) {u : ℝ}
    (hu₀ : 0 ≤ u) (hu₁ : u < 1) :
    HasSum (fun m : ℕ ↦ mobxiiFamilyDCoeff (n : ℝ) m * u ^ m)
      ((1 - u * (1 + u) / 2) ^ n + u ^ n) := by
  have ha := hasSum_mobxiiACoeff_mul_pow hu₀ hu₁ (n : ℝ)
  rw [Real.rpow_natCast] at ha
  have hb := hasSum_mobxiiBCoeff_natCast_mul_pow n u
  simpa [mobxiiFamilyDCoeff_apply, add_mul] using ha.add hb

/-- Ratio-of-power-series representation of `mobxiiCdf` for natural shape parameter $\tau = n$
on the interior support $0 < G(x) < 1$:
$$F(x) = 1 - \left(\frac{\sum_{m=0}^\infty a_m(n) G(x)^m}
{\sum_{m=0}^\infty d_m(n) G(x)^m}\right)^\lambda.$$ -/
theorem mobxiiCdf_natCast_eq_ratio_tsum {G : ℝ → ℝ} {x : ℝ} (hGx₀ : 0 < G x) (hGx₁ : G x < 1)
    (n : ℕ) (lam : ℝ) :
    mobxiiCdf G (n : ℝ) lam x =
      1 - ((∑' m : ℕ, mobxiiACoeff (n : ℝ) m * G x ^ m) /
        (∑' m : ℕ, mobxiiFamilyDCoeff (n : ℝ) m * G x ^ m)) ^ lam := by
  rw [mobxiiCdf_eq_ratio_rpow hGx₀ hGx₁,
    tsum_mobxiiACoeff_mul_pow hGx₀.le hGx₁ (n : ℝ),
    (hasSum_mobxiiFamilyDCoeff_natCast_mul_pow n hGx₀.le hGx₁).tsum_eq,
    Real.rpow_natCast, Real.rpow_natCast]

/-- Quotient power-series coefficient $\omega_m$: $\omega_0 = a_0 / d_0$ and
$\omega_m = \frac{1}{d_0}\left(a_m - \sum_{n=1}^m d_n \omega_{m-n}\right)$ for $m \ge 1$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiOmegaCoeff (a d : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0 / d 0
  | m + 1 =>
    (a (m + 1) - ∑ n ∈ (Finset.Icc 1 (m + 1)).attach,
      have : m + 1 - n.1 < m + 1 := by
        have := (Finset.mem_Icc.mp n.2).1
        omega
      d n.1 * mobxiiOmegaCoeff a d (m + 1 - n.1)) / d 0
termination_by m => m

/-- Evaluation of `mobxiiOmegaCoeff` at $m = 0$. -/
@[simp]
theorem mobxiiOmegaCoeff_zero (a d : ℕ → ℝ) :
    mobxiiOmegaCoeff a d 0 = a 0 / d 0 := by
  rw [mobxiiOmegaCoeff]

/-- Evaluation of `mobxiiOmegaCoeff` at $m + 1$. -/
@[simp]
theorem mobxiiOmegaCoeff_succ (a d : ℕ → ℝ) (m : ℕ) :
    mobxiiOmegaCoeff a d (m + 1) =
      (a (m + 1) - ∑ n ∈ Finset.Icc 1 (m + 1), d n * mobxiiOmegaCoeff a d (m + 1 - n)) / d 0 := by
  rw [mobxiiOmegaCoeff,
    Finset.sum_attach (Finset.Icc 1 (m + 1)) (fun n ↦ d n * mobxiiOmegaCoeff a d (m + 1 - n))]

/-- Concrete MOBXII-G quotient power-series coefficients $\omega_m(\tau)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiFamilyOmegaCoeff (τ : ℝ) : ℕ → ℝ :=
  mobxiiOmegaCoeff (mobxiiACoeff τ) (mobxiiFamilyDCoeff τ)

/-- Pointwise unfolding lemma for `mobxiiFamilyOmegaCoeff`. -/
theorem mobxiiFamilyOmegaCoeff_apply (τ : ℝ) (m : ℕ) :
    mobxiiFamilyOmegaCoeff τ m = mobxiiOmegaCoeff (mobxiiACoeff τ) (mobxiiFamilyDCoeff τ) m := by
  rw [mobxiiFamilyOmegaCoeff]

/-- Function-level unfolding lemma for `mobxiiFamilyOmegaCoeff`. -/
theorem mobxiiFamilyOmegaCoeff_def (τ : ℝ) :
    mobxiiFamilyOmegaCoeff τ = mobxiiOmegaCoeff (mobxiiACoeff τ) (mobxiiFamilyDCoeff τ) := by
  rw [mobxiiFamilyOmegaCoeff]

/-- Whenever $d_0 \ne 0$, the Cauchy product of $(d_n)$ and $(\omega_n)$ recovers $(a_m)$ at
every order $m \in \mathbb{N}$: $\sum_{n=0}^m d_n \omega_{m - n} = a_m$. -/
theorem sum_mobxiiDCoeff_mul_mobxiiOmegaCoeff (a d : ℕ → ℝ) (hd : d 0 ≠ 0) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), d n * mobxiiOmegaCoeff a d (m - n) = a m := by
  cases m with
  | zero =>
    simp [mul_div_cancel₀ _ hd]
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, mobxiiOmegaCoeff_succ]
    have hmul : d 0 *
        ((a (k + 1) - ∑ n ∈ Finset.Icc 1 (k + 1),
          d n * mobxiiOmegaCoeff a d (k + 1 - n)) / d 0) =
        a (k + 1) - ∑ n ∈ Finset.Icc 1 (k + 1),
          d n * mobxiiOmegaCoeff a d (k + 1 - n) :=
      mul_div_cancel₀ _ hd
    have hshift :
        ∑ n ∈ Finset.Icc 1 (k + 1), d n * mobxiiOmegaCoeff a d (k + 1 - n) =
          ∑ i ∈ Finset.range (k + 1), d (i + 1) * mobxiiOmegaCoeff a d (k + 1 - (i + 1)) := by
      have himg : Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).image (· + 1) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨n - 1, by omega, by omega⟩
        · rintro ⟨x, hx, rfl⟩
          omega
      rw [himg, Finset.sum_image (fun x _ y _ hxy ↦ Nat.add_right_cancel hxy)]
    rw [hmul, hshift]
    ring

/-- Formal power-series quotient identity in `PowerSeries ℝ`: whenever $d_0 \ne 0$,
$(\sum_{m=0}^\infty \omega_m X^m) \cdot (\sum_{m=0}^\infty d_m X^m) = \sum_{m=0}^\infty a_m X^m$,
equivalently `PowerSeries.mk (mobxiiOmegaCoeff a d) = PowerSeries.mk a * (PowerSeries.mk d)⁻¹`. -/
theorem powerSeries_mk_mobxiiOmegaCoeff (a d : ℕ → ℝ) (hd : d 0 ≠ 0) :
    PowerSeries.mk (mobxiiOmegaCoeff a d) =
      PowerSeries.mk a * (PowerSeries.mk d)⁻¹ := by
  have hc : PowerSeries.constantCoeff (PowerSeries.mk d) ≠ 0 := by
    simpa using hd
  rw [PowerSeries.eq_mul_inv_iff_mul_eq hc]
  ext m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk (mobxiiOmegaCoeff a d)) *
      PowerSeries.coeff j (PowerSeries.mk d))]
  simp only [PowerSeries.coeff_mk]
  have hswap :
      ∑ k ∈ Finset.range (m + 1), mobxiiOmegaCoeff a d k * d (m - k) =
        ∑ n ∈ Finset.range (m + 1), d n * mobxiiOmegaCoeff a d (m - n) := by
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : m + 1 - 1 - n = m - n := by omega
    have h2 : m - (m - n) = n := Nat.sub_sub_self hnm
    rw [h1, h2]
    ring
  rw [hswap, sum_mobxiiDCoeff_mul_mobxiiOmegaCoeff a d hd m]

/-! ### Power of a power series, formal ODE, and $\lambda = 1$ reduction -/

/-- Power-of-power-series coefficient $\vartheta_m$: $\vartheta_0 = \omega_0^\lambda$ and
$$\vartheta_m = \frac{1}{m\,\omega_0}
\sum_{q=0}^{m-1} [\lambda m - (\lambda + 1) q]\,\vartheta_q\,\omega_{m - q} \quad (m \ge 1).$$ -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiThetaCoeff (ω : ℕ → ℝ) (lam : ℝ) : ℕ → ℝ
  | 0 => ω 0 ^ lam
  | m + 1 =>
    (∑ q ∈ (Finset.range (m + 1)).attach,
      have : q.1 < m + 1 := Finset.mem_range.mp q.2
      (lam * (m + 1 : ℝ) - (lam + 1) * (q.1 : ℝ)) *
        mobxiiThetaCoeff ω lam q.1 * ω (m + 1 - q.1)) /
      ((m + 1 : ℝ) * ω 0)
termination_by m => m

/-- Evaluation of `mobxiiThetaCoeff` at $m = 0$. -/
@[simp]
theorem mobxiiThetaCoeff_zero (ω : ℕ → ℝ) (lam : ℝ) :
    mobxiiThetaCoeff ω lam 0 = ω 0 ^ lam := by
  rw [mobxiiThetaCoeff]

/-- Evaluation of `mobxiiThetaCoeff` at $m + 1$. -/
@[simp]
theorem mobxiiThetaCoeff_succ (ω : ℕ → ℝ) (lam : ℝ) (m : ℕ) :
    mobxiiThetaCoeff ω lam (m + 1) =
      (∑ q ∈ Finset.range (m + 1),
        (lam * (m + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
          mobxiiThetaCoeff ω lam q * ω (m + 1 - q)) /
        ((m + 1 : ℝ) * ω 0) := by
  rw [mobxiiThetaCoeff,
    Finset.sum_attach (Finset.range (m + 1))
      (fun q ↦ (lam * (m + 1 : ℝ) - (lam + 1) * (q : ℝ)) *
        mobxiiThetaCoeff ω lam q * ω (m + 1 - q))]

/-- Concrete MOBXII-G power-series coefficients $\vartheta_m(\tau, \lambda)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiFamilyThetaCoeff (τ lam : ℝ) : ℕ → ℝ :=
  mobxiiThetaCoeff (mobxiiFamilyOmegaCoeff τ) lam

/-- Pointwise unfolding lemma for `mobxiiFamilyThetaCoeff`. -/
@[simp]
theorem mobxiiFamilyThetaCoeff_apply (τ lam : ℝ) (m : ℕ) :
    mobxiiFamilyThetaCoeff τ lam m = mobxiiThetaCoeff (mobxiiFamilyOmegaCoeff τ) lam m := by
  rw [mobxiiFamilyThetaCoeff]

/-- Function-level unfolding lemma for `mobxiiFamilyThetaCoeff`. -/
theorem mobxiiFamilyThetaCoeff_def (τ lam : ℝ) :
    mobxiiFamilyThetaCoeff τ lam = mobxiiThetaCoeff (mobxiiFamilyOmegaCoeff τ) lam := by
  rw [mobxiiFamilyThetaCoeff]

/-- Recurrence relation: for $\omega_0 \ne 0$ and $m \ge 1$,
$$m\,\omega_0\,\vartheta_m =
\sum_{q=0}^{m-1} [\lambda m - (\lambda + 1) q]\,\vartheta_q\,\omega_{m - q}.$$ -/
theorem mobxiiThetaCoeff_recurrence_rel (ω : ℕ → ℝ) (hω : ω 0 ≠ 0) (lam : ℝ) {m : ℕ}
    (hm : 1 ≤ m) :
    (m : ℝ) * ω 0 * mobxiiThetaCoeff ω lam m =
      ∑ q ∈ Finset.range m,
        (lam * (m : ℝ) - (lam + 1) * (q : ℝ)) * mobxiiThetaCoeff ω lam q * ω (m - q) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨k, rfl⟩
  rw [mobxiiThetaCoeff_succ]
  have hden : ((k + 1 : ℕ) : ℝ) * ω 0 ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hω
  push_cast
  push_cast at hden
  exact mul_div_cancel₀ _ hden

/-- Cauchy-product differential identity at coefficient $k$: for $\omega_0 \ne 0$,
$$\sum_{q=0}^k \omega_{k - q}\,(q + 1)\,\vartheta_{q + 1} =
\lambda \sum_{q=0}^k \vartheta_q\,(k - q + 1)\,\omega_{k - q + 1}.$$ -/
theorem sum_omega_mul_deriv_mobxiiThetaCoeff (ω : ℕ → ℝ) (hω : ω 0 ≠ 0) (lam : ℝ) (k : ℕ) :
    ∑ q ∈ Finset.range (k + 1),
        ω (k - q) * ((q + 1 : ℝ) * mobxiiThetaCoeff ω lam (q + 1)) =
      lam * ∑ q ∈ Finset.range (k + 1),
        mobxiiThetaCoeff ω lam q * ((k - q + 1 : ℕ) * ω (k + 1 - q)) := by
  have hrec := mobxiiThetaCoeff_recurrence_rel ω hω lam (m := k + 1) (by omega)
  rw [Finset.sum_range_succ]
  simp only [Nat.sub_self]
  have hshift :
      ∑ q ∈ Finset.range k,
        ω (k - q) * ((q + 1 : ℝ) * mobxiiThetaCoeff ω lam (q + 1)) =
      ∑ q ∈ Finset.range (k + 1),
        (q : ℝ) * mobxiiThetaCoeff ω lam q * ω (k + 1 - q) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqk : q < k := Finset.mem_range.mp hq
    have hsub : k + 1 - (q + 1) = k - q := by omega
    rw [hsub]
    push_cast
    ring
  rw [hshift]
  have hhead : ω 0 * ((k + 1 : ℝ) * mobxiiThetaCoeff ω lam (k + 1)) =
      ((k + 1 : ℕ) : ℝ) * ω 0 * mobxiiThetaCoeff ω lam (k + 1) := by
    push_cast
    ring
  rw [hhead, hrec, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hcast : ((k - q + 1 : ℕ) : ℝ) = (k : ℝ) - (q : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hqk, Nat.cast_one]
  rw [hcast]
  push_cast
  ring

/-- Formal power-series differential equation in `PowerSeries ℝ`: whenever $\omega_0 \ne 0$,
$S_\omega \cdot \frac{d}{dX} S_\vartheta = \lambda\,S_\vartheta \cdot \frac{d}{dX} S_\omega$,
characterizing $S_\vartheta = S_\omega^\lambda$ formally for all real exponents $\lambda$. -/
theorem powerSeries_derivative_mobxiiThetaCoeff (ω : ℕ → ℝ) (hω : ω 0 ≠ 0) (lam : ℝ) :
    PowerSeries.mk ω * PowerSeries.derivative (PowerSeries.mk (mobxiiThetaCoeff ω lam)) =
      PowerSeries.C lam * PowerSeries.mk (mobxiiThetaCoeff ω lam) *
        PowerSeries.derivative (PowerSeries.mk ω) := by
  ext k
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk ω) *
        PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.mk (mobxiiThetaCoeff ω lam)))),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk (mobxiiThetaCoeff ω lam)) *
        PowerSeries.coeff j (PowerSeries.derivative (PowerSeries.mk ω)))]
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  have hlhs :
      ∑ i ∈ Finset.range k.succ,
        ω i * (mobxiiThetaCoeff ω lam (k - i + 1) * (((k - i : ℕ) : ℝ) + 1)) =
      ∑ q ∈ Finset.range (k + 1),
        ω (k - q) * ((q + 1 : ℝ) * mobxiiThetaCoeff ω lam (q + 1)) := by
    change ∑ i ∈ Finset.range (k + 1),
        ω i * (mobxiiThetaCoeff ω lam (k - i + 1) * (((k - i : ℕ) : ℝ) + 1)) = _
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have h1 : k + 1 - 1 - q = k - q := by omega
    have h2 : k - (k - q) = q := Nat.sub_sub_self hqk
    rw [h1, h2]
    ring
  have hrhs :
      ∑ q ∈ Finset.range k.succ,
        mobxiiThetaCoeff ω lam q * (ω (k - q + 1) * (((k - q : ℕ) : ℝ) + 1)) =
      ∑ q ∈ Finset.range (k + 1),
        mobxiiThetaCoeff ω lam q * (((k - q + 1 : ℕ) : ℝ) * ω (k + 1 - q)) := by
    change ∑ q ∈ Finset.range (k + 1),
        mobxiiThetaCoeff ω lam q * (ω (k - q + 1) * (((k - q : ℕ) : ℝ) + 1)) = _
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hidx : k - q + 1 = k + 1 - q := by omega
    have hcast : ((k - q + 1 : ℕ) : ℝ) = ((k - q : ℕ) : ℝ) + 1 := by push_cast; rfl
    rw [hcast, hidx]
    ring
  rw [hlhs, hrhs, sum_omega_mul_deriv_mobxiiThetaCoeff ω hω lam k]

/-- When $\lambda = 1$ and $\omega_0 \ne 0$, the power-series coefficients collapse to
$\vartheta_m = \omega_m$ for all $m \in \mathbb{N}$, recovering the $\text{MOLL-G}$ expansion. -/
theorem mobxiiThetaCoeff_one (ω : ℕ → ℝ) (hω : ω 0 ≠ 0) (m : ℕ) :
    mobxiiThetaCoeff ω 1 m = ω m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp
    | succ k =>
      rw [mobxiiThetaCoeff_succ]
      have hcongr :
          ∑ q ∈ Finset.range (k + 1),
            (1 * (k + 1 : ℝ) - (1 + 1) * (q : ℝ)) *
              mobxiiThetaCoeff ω 1 q * ω (k + 1 - q) =
            ∑ q ∈ Finset.range (k + 1),
              ((k + 1 : ℝ) - 2 * (q : ℝ)) * ω q * ω (k + 1 - q) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [ih q (Finset.mem_range.mp hq)]
        ring
      rw [hcongr, Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.sub_zero]
      let T : ℝ := ∑ j ∈ Finset.range k,
        ((k + 1 : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) * ω (j + 1) * ω (k + 1 - (j + 1))
      have hT_refl : T = -T := by
        dsimp [T]
        conv_lhs => rw [← Finset.sum_range_reflect]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hidx1 : k - 1 - j + 1 = k - j := by omega
        have hidx2 : k + 1 - (k - j) = j + 1 := by omega
        have hidx3 : k + 1 - (j + 1) = k - j := by omega
        rw [hidx1, hidx2, hidx3]
        have hcast : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hjk.le
        push_cast
        rw [hcast]
        ring
      have hT_zero : T = 0 := by linarith
      change (T + (k + 1 : ℝ) * ω 0 * ω (k + 1)) / ((k + 1 : ℝ) * ω 0) = ω (k + 1)
      rw [hT_zero, zero_add]
      have hden : (k + 1 : ℝ) * ω 0 ≠ 0 :=
        mul_ne_zero (by positivity) hω
      exact mul_div_cancel_left₀ (ω (k + 1)) hden

/-! ### Exponentiated-G densities and termwise differentiation -/

/-- Exponentiated-G ($\text{exp-G}$) probability density function
$\pi_\delta(x) = \delta\,g(x)\,G(x)^{\delta - 1}$ for $\delta > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def expGPdf (G g : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  δ * g x * G x ^ (δ - 1)

/-- Unfolding lemma for `expGPdf`. -/
@[simp]
theorem expGPdf_apply (G g : ℝ → ℝ) (δ x : ℝ) :
    expGPdf G g δ x = δ * g x * G x ^ (δ - 1) := by
  rw [expGPdf]

/-- Mixture weight $\varphi_m = -\vartheta_m$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiPhiCoeff (ω : ℕ → ℝ) (lam : ℝ) (m : ℕ) : ℝ :=
  -mobxiiThetaCoeff ω lam m

/-- Unfolding lemma for `mobxiiPhiCoeff`. -/
@[simp]
theorem mobxiiPhiCoeff_apply (ω : ℕ → ℝ) (lam : ℝ) (m : ℕ) :
    mobxiiPhiCoeff ω lam m = -mobxiiThetaCoeff ω lam m := by
  rw [mobxiiPhiCoeff]

/-- Concrete MOBXII-G mixture weights $\varphi_m(\tau, \lambda) = -\vartheta_m(\tau, \lambda)$. -/
@[nolint defsWithUnderscore]
noncomputable def mobxiiFamilyPhiCoeff (τ lam : ℝ) : ℕ → ℝ :=
  mobxiiPhiCoeff (mobxiiFamilyOmegaCoeff τ) lam

/-- Pointwise unfolding lemma for `mobxiiFamilyPhiCoeff`. -/
@[simp]
theorem mobxiiFamilyPhiCoeff_apply (τ lam : ℝ) (m : ℕ) :
    mobxiiFamilyPhiCoeff τ lam m = mobxiiPhiCoeff (mobxiiFamilyOmegaCoeff τ) lam m := by
  rw [mobxiiFamilyPhiCoeff]

/-- Function-level unfolding lemma for `mobxiiFamilyPhiCoeff`. -/
theorem mobxiiFamilyPhiCoeff_def (τ lam : ℝ) :
    mobxiiFamilyPhiCoeff τ lam = mobxiiPhiCoeff (mobxiiFamilyOmegaCoeff τ) lam := by
  rw [mobxiiFamilyPhiCoeff]

/-- For every $m \in \mathbb{N}$, differentiating $-\vartheta_{m+1} G(x)^{m+1}$ where
$G'(x) = g(x)$ yields $\varphi_{m+1} \pi_{m+1}(x)$. -/
theorem hasDerivAt_neg_theta_mul_pow {G g : ℝ → ℝ} {x : ℝ} (ω : ℕ → ℝ) (lam : ℝ) (m : ℕ)
    (hg : HasDerivAt G (g x) x) :
    HasDerivAt (fun t ↦ -mobxiiThetaCoeff ω lam (m + 1) * G t ^ (m + 1))
      (mobxiiPhiCoeff ω lam (m + 1) * expGPdf G g (m + 1 : ℝ) x) x := by
  have hpow : HasDerivAt (fun t ↦ G t ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * G x ^ (m + 1 - 1) * g x) x :=
    hg.pow (m + 1)
  have hmul := hpow.const_mul (-mobxiiThetaCoeff ω lam (m + 1))
  have hval : -mobxiiThetaCoeff ω lam (m + 1) *
      (((m + 1 : ℕ) : ℝ) * G x ^ (m + 1 - 1) * g x) =
      mobxiiPhiCoeff ω lam (m + 1) * expGPdf G g (m + 1 : ℝ) x := by
    rw [mobxiiPhiCoeff_apply, expGPdf_apply, Nat.add_sub_cancel]
    have hexp : (m + 1 : ℝ) - 1 = (m : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
    push_cast
    ring
  rwa [hval] at hmul

end Papers.arxiv_2510_17567
