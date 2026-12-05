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
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2506_00547.Concentration
public import Papers.arxiv_2506_00547.Defs
public import Papers.arxiv_2506_00547.MaximalMoment
public import Papers.arxiv_2506_00547.UnboundedSymmetrization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Centered Symmetrization, Sub-Exponential Optimization, and Corollary 3.2

Centered-observation unbounded symmetrization (`\label{main_convex}`), asymptotic dimension-growth
implication for Lemma 2.3(c) (`\label{sec:dep_ub}`), sub-exponential optimal truncation remainder
vanishing (Example 1, `\label{R12}`), and full asymptotic maximal moment bounds for
Corollary 3.2 (`\label{cor:max_mom}`, `\label{Eb}`) (`arXiv:2506.00547v1`).

## Main declarations

- `symmetrization_unbounded_centered`: two-sided unbounded symmetrization for centered sample
  averages `centeredSampleMean` (`\label{main_convex}`, `\label{prop:symm_dep_convex_unbound}`).
- `log_dim_le_exp_of_isLittleO`: remark following Lemma 2.3 showing $\ln(p) = o(n^\phi
  \mathcal{U}_n^\phi)$ implies $\ln(p) \le \exp(\mathcal{K} n^{\gamma - \phi}
  \mathcal{U}_n^{\gamma - \phi})$ eventually (`\label{sec:dep_ub}`).
- `subexp_optimal_remainder_le`, `subexp_optimal_remainder_tendsto_zero`: optimal remainder bound
  at $\mathcal{U}_n^*$ and convergence to $0$ under polynomial Kolmogorov decay (Example 1,
  `\label{R12}`).
- `cor_maximal_moment_case_a`, `cor_maximal_moment_case_b`: full asymptotic bounds of
  Corollary 3.2(a) and 3.2(b) (`\label{cor:max_mom}`, `\label{Eb}`).

## Source correspondence

`symm_convex_dep_v12.tex`: equation `\eqref{main_convex}`,
Remark at lines 590–596, Example 1 (lines 598–630), and Corollary 3.2 (`\label{cor:max_mom}`,
lines 701–720).

## Formalization notes

See `Papers/arxiv_2506_00547/Errata.lean` and `README.md#formalization-notes` for the
$2^{q-1}$ / $\tilde{\mathcal{R}}_{n,2}'$ / $n^{-q/2}$ remainder corrections, the
$g_n^{-r/(r-1)}$ dimension exponent in Corollary 3.2(a), and the lower truncation growth
conditions in Corollary 3.2(a)–(b).
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2506_00547

/-! ### 1. Centered Unbounded Symmetrization (`\label{main_convex}`) -/

section CenteredSymmetrization

/-- Two-sided unbounded symmetrization for centered observations $x_{i,t} - \mathbb{E}[x_{i,t}]$
(`\label{main_convex}`, Proposition 2.2). -/
theorem symmetrization_unbounded_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {U r : ℝ} (hU : 0 ≤ U) (hr : 1 < r) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ} (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    {ε : Fin N → Ω → ℝ} (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_x : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦ x i t ω - ∫ ω', x i t ω' ∂μ))) ^ r) μ)
    (hint_εx : ∀ t : Fin (N * b),
      Integrable (fun ω ↦ (ψ (2 * coordMaxAbs (fun i ↦
        blockMultiplier ε t ω * (x i t ω - ∫ ω', x i t ω' ∂μ)))) ^ r) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let xc : Fin p → Fin (N * b) → Ω → ℝ := fun i t ω ↦ x i t ω - ∫ ω', x i t ω' ∂μ
    let ρ := kolmogorovMaxDist μ (normPartialSum xc) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum xc ε) XGauss
    ∫ ω, ψ (coordMaxAbs (fun i ↦ centeredSampleMean μ x i ω)) ∂μ ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean xc ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ xc ψ U r ∧
    (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ symmSampleMean xc ε i ω)) ∂μ +
        2 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ xc ψ U r ≤
      (1 / 2 : ℝ) * ∫ ω, ψ (2 * coordMaxAbs (fun i ↦ centeredSampleMean μ x i ω)) ∂μ +
        4 * truncationBlockingRemainder ρ ρStar U (N * b) ψ' +
        truncationTailRemainder μ xc ψ U r +
        symmTruncationTailRemainder μ xc ε ψ U r := by
  intro xc ρ ρStar
  have hxc_meas : ∀ i t, AEMeasurable (xc i t) μ :=
    fun i t ↦ (hx_meas i t).sub aemeasurable_const
  have hmean : ∀ ω, (fun i ↦ sampleMean xc i ω) = fun i ↦ centeredSampleMean μ x i ω := by
    intro ω; ext i; rfl
  simpa only [hmean] using
    symmetrization_unbounded hU hr hψ hxc_meas hε_meas hint_x hint_εx XGauss

end CenteredSymmetrization

/-! ### 2. Non-Binding Dimension Condition for Lemma 2.3(c) -/

section DimensionCondition

/-- Remark after Lemma 2.3 (`\label{sec:dep_ub}`, lines 590–596): if $0 < \phi < \gamma$ and
$n \mathcal{U}_n \to \infty$, then $\ln(p_n) = o(n^\phi \mathcal{U}_n^\phi)$ implies
$\ln(p_n) \le \exp(\mathcal{K} n^{\gamma - \phi} \mathcal{U}_n^{\gamma - \phi})$ eventually for
every $\mathcal{K} > 0$. -/
theorem log_dim_le_exp_of_isLittleO {p : ℕ → ℕ} {U : ℕ → ℝ} {φ γ K : ℝ}
    (hφ : 0 < φ) (hφγ : φ < γ) (hK : 0 < K)
    (hp : ∀ᶠ n in atTop, 1 ≤ p n)
    (htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * U n) atTop atTop)
    (hdim_o : (fun n : ℕ ↦ Real.log (p n)) =o[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ φ * (U n) ^ φ)) :
    ∀ᶠ n in atTop, Real.log (p n) ≤
      Real.exp (K * (n : ℝ) ^ (γ - φ) * (U n) ^ (γ - φ)) := by
  have hγφ : 0 < γ - φ := sub_pos.mpr hφγ
  obtain ⟨k, hk⟩ := exists_nat_gt (φ / (γ - φ))
  have hk_pos : 0 < (k : ℝ) := lt_trans (div_pos hφ hγφ) hk
  have hφ_le : φ ≤ (k : ℝ) * (γ - φ) := (div_lt_iff₀ hγφ).mp hk |>.le
  let c : ℝ := K ^ k / (Nat.factorial k : ℝ)
  have hc : 0 < c := div_pos (pow_pos hK k) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  rw [isLittleO_iff] at hdim_o
  filter_upwards [hdim_o hc, hp, htend.eventually_ge_atTop 1, eventually_ge_atTop 1] with
    n hn_o hpn ht1 hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hU_pos : 0 < U n := by
    by_contra hle
    have hle' : U n ≤ 0 := le_of_not_gt hle
    have hprod : (n : ℝ) * U n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hle'
    linarith
  have ht_ge1 : (1 : ℝ) ≤ (n : ℝ) * U n := ht1
  have hlogp_nn : 0 ≤ Real.log (p n) := Real.log_nonneg (Nat.one_le_cast.mpr hpn)
  rw [Real.norm_of_nonneg hlogp_nn, Real.norm_of_nonneg (by positivity)] at hn_o
  have hpow_phi : (n : ℝ) ^ φ * (U n) ^ φ = ((n : ℝ) * U n) ^ φ :=
    (Real.mul_rpow hn_pos.le hU_pos.le).symm
  have hpow_diff : (n : ℝ) ^ (γ - φ) * (U n) ^ (γ - φ) = ((n : ℝ) * U n) ^ (γ - φ) :=
    (Real.mul_rpow hn_pos.le hU_pos.le).symm
  have hy_nn : 0 ≤ K * ((n : ℝ) * U n) ^ (γ - φ) := by positivity
  have hexp_lb : (K * ((n : ℝ) * U n) ^ (γ - φ)) ^ k / (Nat.factorial k : ℝ) ≤
      Real.exp (K * ((n : ℝ) * U n) ^ (γ - φ)) :=
    Real.pow_div_factorial_le_exp _ hy_nn k
  have hpow_le : c * ((n : ℝ) * U n) ^ φ ≤
      (K * ((n : ℝ) * U n) ^ (γ - φ)) ^ k / (Nat.factorial k : ℝ) := by
    have h1 : ((n : ℝ) * U n) ^ φ ≤ ((n : ℝ) * U n) ^ ((k : ℝ) * (γ - φ)) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 hφ_le
    have h2 : ((n : ℝ) * U n) ^ ((k : ℝ) * (γ - φ)) = (((n : ℝ) * U n) ^ (γ - φ)) ^ k := by
      rw [mul_comm (k : ℝ) (γ - φ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    calc c * ((n : ℝ) * U n) ^ φ
        ≤ c * (((n : ℝ) * U n) ^ (γ - φ)) ^ k :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) hc.le
      _ = (K * ((n : ℝ) * U n) ^ (γ - φ)) ^ k / (Nat.factorial k : ℝ) := by
          dsimp [c]; rw [mul_pow]; ring
  calc Real.log (p n) ≤ c * ((n : ℝ) ^ φ * (U n) ^ φ) := hn_o
    _ = c * ((n : ℝ) * U n) ^ φ := by rw [hpow_phi]
    _ ≤ (K * ((n : ℝ) * U n) ^ (γ - φ)) ^ k / (Nat.factorial k : ℝ) := hpow_le
    _ ≤ Real.exp (K * ((n : ℝ) * U n) ^ (γ - φ)) := hexp_lb
    _ = Real.exp (K * (n : ℝ) ^ (γ - φ) * (U n) ^ (γ - φ)) := by
        rw [← hpow_diff, mul_assoc]

end DimensionCondition

/-! ### 3. Sub-Exponential Optimal Truncation Example (`\label{R12}`) -/

section SubExponentialExample

/-- Example 1 (`\label{R12}`, lines 603–621): evaluating `subexp_combined_remainder_le` at the
optimal truncation level $\mathcal{U}_n^*$ yields
$\mathcal{K}(\phi, r, q) (\rho_n + \rho_n^*)^{\frac{\alpha}{q + \alpha}} B_n^{\frac{q}{q + \alpha}}$
with $\alpha = \phi (r - 1) / r$. -/
theorem subexp_optimal_remainder_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N b p : ℕ} [NeZero N] [NeZero b] [NeZero p]
    {ρ ρStar q r a φ : ℝ} (hq : 1 ≤ q) (hr : 1 < r) (ha : 0 ≤ a) (hφ : 0 < φ)
    (hp : Real.exp 1 < (p : ℝ)) (hρ : 0 < ρ + ρStar)
    (x : Fin p → Fin (N * b) → Ω → ℝ)
    (hM_pos : 0 < Finset.sup' Finset.univ Finset.univ_nonempty
      (fun t : Fin (N * b) ↦ lpNormReal μ (q * r) (fun ω ↦ coordMaxAbs (fun i ↦ x i t ω))))
    (hPtail : ∀ U : ℝ, 0 < U → μ.real {ω | U ≤ coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
      (1 + a) * (Real.log p /
        (((N * b : ℕ) : ℝ) ^ φ * U ^ φ * Real.log (Real.log p)))) :
    let M := Finset.sup' Finset.univ Finset.univ_nonempty
      (fun t : Fin (N * b) ↦ lpNormReal μ (q * r) (fun ω ↦ coordMaxAbs (fun i ↦ x i t ω)))
    let α := φ * (r - 1) / r
    let A := 2 ^ (q - 1) * (ρ + ρStar)
    let B := 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
      (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) * M ^ q
    let Ustar := optimalTruncationLevel A B q α
    2 * truncationBlockingRemainder ρ ρStar Ustar (N * b) (fun u ↦ q * u ^ (q - 1)) +
        truncationTailRemainder μ x (fun u ↦ u ^ q) Ustar r ≤
      (1 + α / q) * ((q * A / α) ^ (α / (q + α)) * B ^ (q / (q + α))) := by
  intro M α A B Ustar
  have hn : 1 ≤ N * b := Nat.mul_pos (NeZero.pos N) (NeZero.pos b)
  have hn_pos : (0 : ℝ) < ((N * b : ℕ) : ℝ) := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hα_pos : 0 < α := div_pos (mul_pos hφ (sub_pos.mpr hr)) hr_pos
  have hlogp_gt1 : 1 < Real.log p :=
    (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hp)
  have hlogp_pos : 0 < Real.log p := zero_lt_one.trans hlogp_gt1
  have hloglogp_pos : 0 < Real.log (Real.log p) := Real.log_pos hlogp_gt1
  have hA_pos : 0 < A := mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hρ
  have hB_pos : 0 < B := by
    have h1a : 0 < 1 + a := by linarith
    have hfrac : 0 < Real.log p / (((N * b : ℕ) : ℝ) ^ φ * Real.log (Real.log p)) := by
      positivity
    exact mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos h1a _)) (Real.rpow_pos_of_pos hfrac _))
      (Real.rpow_pos_of_pos hM_pos q)
  have hU_pos : 0 < Ustar := optimalTruncationLevel_pos hA_pos hB_pos hq_pos hα_pos
  have hcomb := subexp_combined_remainder_le μ (ρ := ρ) (ρStar := ρStar)
    hU_pos hq hr ha hp x (hPtail Ustar hU_pos)
  have hsplit : (Real.log p /
        (((N * b : ℕ) : ℝ) ^ φ * Ustar ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) =
      (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * Real.log (Real.log p))) ^ ((r - 1) / r) *
        Ustar ^ (-α) := by
    have hbase : Real.log p / (((N * b : ℕ) : ℝ) ^ φ * Ustar ^ φ * Real.log (Real.log p)) =
        (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * Real.log (Real.log p))) * (Ustar ^ φ)⁻¹ := by
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hU_pos φ).ne', hloglogp_pos.ne']
    rw [hbase, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (Real.rpow_nonneg hU_pos.le φ), ← Real.rpow_mul hU_pos.le,
      ← Real.rpow_neg hU_pos.le]
    congr 2; dsimp [α]; ring
  have hval := optimalTruncationLevel_value hA_pos hB_pos hq_pos hα_pos
  have hrhs_eq : 2 ^ (q - 1) * (ρ + ρStar) * Ustar ^ q +
      2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
        (Real.log p / (((N * b : ℕ) : ℝ) ^ φ * Ustar ^ φ * Real.log (Real.log p))) ^
          ((r - 1) / r) * M ^ q =
      A * Ustar ^ q + B * Ustar ^ (-α) := by
    rw [hsplit]; dsimp [A, B]; ring
  exact hcomb.trans_eq (hrhs_eq.trans hval)

/-- Example 1 (`\label{R12}`, lines 624–628): if $\rho_n + \rho_n^* = o(n^{-\rho_0})$ for some
$\rho_0 > 0$, $\ln(p_n) = O(n^{\phi (1 + \rho_0 / q)} \mathcal{M}_n^{-qr/(r-1)})$, and
$n \to \infty$, then the optimal sub-exponential remainder bound vanishes as $n \to \infty$. -/
theorem subexp_optimal_remainder_tendsto_zero {p n : ℕ → ℕ} {ρ ρStar M : ℕ → ℝ}
    {q r a φ ρ₀ : ℝ} (hq : 1 ≤ q) (hr : 1 < r) (ha : 0 ≤ a) (hφ : 0 < φ) (hρ₀ : 0 < ρ₀)
    (hp_gt : ∀ᶠ k in atTop, Real.exp 1 < (p k : ℝ))
    (hn_pos : ∀ᶠ k in atTop, 1 ≤ n k)
    (hρ_nn : ∀ᶠ k in atTop, 0 ≤ ρ k + ρStar k)
    (hM_pos : ∀ᶠ k in atTop, 0 < M k)
    (hρ_o : (fun k : ℕ ↦ ρ k + ρStar k) =o[atTop] (fun k : ℕ ↦ (n k : ℝ) ^ (-ρ₀)))
    (hdim_O : (fun k : ℕ ↦ Real.log (p k)) =O[atTop]
      (fun k : ℕ ↦ (n k : ℝ) ^ (φ * (1 + ρ₀ / q)) * (M k) ^ (-(q * r / (r - 1))))) :
    let α := φ * (r - 1) / r
    let A : ℕ → ℝ := fun k ↦ 2 ^ (q - 1) * (ρ k + ρStar k)
    let B : ℕ → ℝ := fun k ↦ 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
      (Real.log (p k) / ((n k : ℝ) ^ φ * Real.log (Real.log (p k)))) ^ ((r - 1) / r) *
      (M k) ^ q
    Tendsto (fun k : ℕ ↦ (1 + α / q) * ((q * A k / α) ^ (α / (q + α)) *
      (B k) ^ (q / (q + α)))) atTop (𝓝 0) := by
  intro α A B
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hα_pos : 0 < α := div_pos (mul_pos hφ hr1) hr_pos
  have hqα_pos : 0 < q + α := add_pos hq_pos hα_pos
  have h_e1 : 0 < α / (q + α) := div_pos hα_pos hqα_pos
  have h_e2 : 0 < q / (q + α) := div_pos hq_pos hqα_pos
  let K₀ : ℝ := Real.log (Real.log (3 : ℕ))
  have hlog3_gt1 : 1 < Real.log (3 : ℕ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
  have hK₀_pos : 0 < K₀ := Real.log_pos hlog3_gt1
  obtain ⟨C, hC_pos, hC_ev⟩ := hdim_O.exists_pos
  let C_A : ℝ := (q * 2 ^ (q - 1) / α) ^ (α / (q + α))
  let C_B : ℝ := 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) * (C / K₀) ^ ((r - 1) / r)
  let C_tot : ℝ := (1 + α / q) * C_A * C_B ^ (q / (q + α))
  have hC_A_pos : 0 < C_A :=
    Real.rpow_pos_of_pos (div_pos (mul_pos hq_pos (by positivity)) hα_pos) _
  have hC_B_pos : 0 < C_B := by
    have h1a : 0 < 1 + a := by linarith
    positivity
  have hC_tot_pos : 0 < C_tot := by
    have h1αq : 0 < 1 + α / q := by positivity
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [isLittleO_iff] at hρ_o
  let δ : ℝ := (ε / (2 * C_tot)) ^ ((q + α) / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
  have hfilt : ∀ᶠ k in atTop,
      (1 + α / q) * ((q * A k / α) ^ (α / (q + α)) * (B k) ^ (q / (q + α))) ≤ ε / 2 ∧
      0 ≤ (1 + α / q) * ((q * A k / α) ^ (α / (q + α)) * (B k) ^ (q / (q + α))) := by
    filter_upwards [hρ_o hδ_pos, hC_ev.bound, hp_gt, hn_pos, hρ_nn, hM_pos] with
      k hρk hdimk hpk hnk hρnn hMk
    have hn_p : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hnk
    have hlog_gt1 : 1 < Real.log (p k) :=
      (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hpk)
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hp3 : (3 : ℕ) ≤ p k := Nat.cast_lt.mp (h2e.trans hpk)
    have hloglog_ge : K₀ ≤ Real.log (Real.log (p k)) :=
      Real.log_le_log (zero_lt_one.trans hlog3_gt1)
        (Real.log_le_log (by norm_num) (by exact_mod_cast hp3))
    have hloglog_pos : 0 < Real.log (Real.log (p k)) := hK₀_pos.trans_le hloglog_ge
    have hlog_nn : 0 ≤ Real.log (p k) := zero_le_one.trans hlog_gt1.le
    have hA_nn : 0 ≤ A k := mul_nonneg (Real.rpow_nonneg zero_le_two _) hρnn
    have hB_nn : 0 ≤ B k := by
      have h1a : 0 ≤ 1 + a := by linarith
      have hfrac : 0 ≤ Real.log (p k) / ((n k : ℝ) ^ φ * Real.log (Real.log (p k))) := by
        positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg h1a _)) (Real.rpow_nonneg hfrac _)) (Real.rpow_nonneg hMk.le q)
    have hnn_all : 0 ≤ (1 + α / q) * ((q * A k / α) ^ (α / (q + α)) * (B k) ^ (q / (q + α))) :=
      mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg hB_nn _))
    refine ⟨?_, hnn_all⟩
    rw [Real.norm_of_nonneg hρnn, Real.norm_of_nonneg (Real.rpow_nonneg hn_p.le _)] at hρk
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hdimk
    have hA_le : (q * A k / α) ^ (α / (q + α)) ≤
        C_A * δ ^ (α / (q + α)) * ((n k : ℝ) ^ (-ρ₀ * (α / (q + α)))) := by
      have h1 : q * A k / α ≤ (q * 2 ^ (q - 1) / α) * (δ * (n k : ℝ) ^ (-ρ₀)) := by
        calc q * A k / α = (q * 2 ^ (q - 1) / α) * (ρ k + ρStar k) := by dsimp [A]; ring
          _ ≤ (q * 2 ^ (q - 1) / α) * (δ * (n k : ℝ) ^ (-ρ₀)) :=
              mul_le_mul_of_nonneg_left hρk (by positivity)
      calc (q * A k / α) ^ (α / (q + α))
          ≤ ((q * 2 ^ (q - 1) / α) * (δ * (n k : ℝ) ^ (-ρ₀))) ^ (α / (q + α)) :=
            Real.rpow_le_rpow (by positivity) h1 h_e1.le
        _ = C_A * (δ ^ (α / (q + α)) * ((n k : ℝ) ^ (-ρ₀)) ^ (α / (q + α))) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hδ_pos.le (Real.rpow_nonneg hn_p.le _)]
        _ = C_A * δ ^ (α / (q + α)) * ((n k : ℝ) ^ (-ρ₀ * (α / (q + α)))) := by
            rw [← Real.rpow_mul hn_p.le]; ring
    have hfrac_le : Real.log (p k) / ((n k : ℝ) ^ φ * Real.log (Real.log (p k))) ≤
        (C / K₀) * ((n k : ℝ) ^ (φ * ρ₀ / q) * (M k) ^ (-(q * r / (r - 1)))) := by
      have hdiv1 : Real.log (p k) / ((n k : ℝ) ^ φ * Real.log (Real.log (p k))) ≤
          Real.log (p k) / ((n k : ℝ) ^ φ * K₀) :=
        div_le_div_of_nonneg_left hlog_nn (mul_pos (Real.rpow_pos_of_pos hn_p φ) hK₀_pos)
          (mul_le_mul_of_nonneg_left hloglog_ge (Real.rpow_nonneg hn_p.le φ))
      have hdiv2 : Real.log (p k) / ((n k : ℝ) ^ φ * K₀) ≤
          (C * ((n k : ℝ) ^ (φ * (1 + ρ₀ / q)) * (M k) ^ (-(q * r / (r - 1))))) /
            ((n k : ℝ) ^ φ * K₀) :=
        div_le_div_of_nonneg_right hdimk (mul_nonneg (Real.rpow_nonneg hn_p.le φ) hK₀_pos.le)
      refine hdiv1.trans (hdiv2.trans_eq ?_)
      rw [show (C * ((n k : ℝ) ^ (φ * (1 + ρ₀ / q)) * (M k) ^ (-(q * r / (r - 1))))) /
            ((n k : ℝ) ^ φ * K₀) =
          (C / K₀) * (((n k : ℝ) ^ (φ * (1 + ρ₀ / q)) / (n k : ℝ) ^ φ) *
            (M k) ^ (-(q * r / (r - 1)))) by
          field_simp [hK₀_pos.ne', (Real.rpow_pos_of_pos hn_p φ).ne'],
        ← Real.rpow_sub hn_p, show φ * (1 + ρ₀ / q) - φ = φ * ρ₀ / q by ring]
    have hB_le : B k ≤ C_B * (n k : ℝ) ^ (α * ρ₀ / q) := by
      have hpow_le : (Real.log (p k) / ((n k : ℝ) ^ φ * Real.log (Real.log (p k)))) ^
            ((r - 1) / r) ≤
          (C / K₀) ^ ((r - 1) / r) * ((n k : ℝ) ^ (α * ρ₀ / q) * (M k) ^ (-q)) := by
        have hfr := (Real.rpow_le_rpow (by positivity) hfrac_le (div_pos hr1 hr_pos).le).trans_eq
          (by rw [Real.mul_rpow (div_pos hC_pos hK₀_pos).le (by positivity),
            Real.mul_rpow (Real.rpow_nonneg hn_p.le _) (Real.rpow_nonneg hMk.le _),
            ← Real.rpow_mul hn_p.le, ← Real.rpow_mul hMk.le,
            show (φ * ρ₀ / q) * ((r - 1) / r) = α * ρ₀ / q by dsimp [α]; ring,
            show -(q * r / (r - 1)) * ((r - 1) / r) = -q by
              field_simp [hr_pos.ne', hr1.ne']])
        exact hfr
      calc B k = 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
              (Real.log (p k) / ((n k : ℝ) ^ φ * Real.log (Real.log (p k)))) ^ ((r - 1) / r) *
              (M k) ^ q := rfl
        _ ≤ 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
              ((C / K₀) ^ ((r - 1) / r) * ((n k : ℝ) ^ (α * ρ₀ / q) * (M k) ^ (-q))) *
              (M k) ^ q := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le
              (mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg (by linarith) _)))
              (Real.rpow_nonneg hMk.le q)
        _ = C_B * (n k : ℝ) ^ (α * ρ₀ / q) * ((M k) ^ (-q) * (M k) ^ q) := by
            dsimp [C_B]; ring
        _ = C_B * (n k : ℝ) ^ (α * ρ₀ / q) := by
            rw [← Real.rpow_add hMk, neg_add_cancel, Real.rpow_zero, mul_one]
    have hBq_le : (B k) ^ (q / (q + α)) ≤
        C_B ^ (q / (q + α)) * (n k : ℝ) ^ (α * ρ₀ / (q + α)) := by
      calc (B k) ^ (q / (q + α))
          ≤ (C_B * (n k : ℝ) ^ (α * ρ₀ / q)) ^ (q / (q + α)) :=
            Real.rpow_le_rpow hB_nn hB_le h_e2.le
        _ = C_B ^ (q / (q + α)) * ((n k : ℝ) ^ (α * ρ₀ / q)) ^ (q / (q + α)) :=
            Real.mul_rpow hC_B_pos.le (Real.rpow_nonneg hn_p.le _)
        _ = C_B ^ (q / (q + α)) * (n k : ℝ) ^ (α * ρ₀ / (q + α)) := by
            rw [← Real.rpow_mul hn_p.le, show (α * ρ₀ / q) * (q / (q + α)) = α * ρ₀ / (q + α) by
              field_simp [hq_pos.ne', hqα_pos.ne']]
    have hδ_rpow : δ ^ (α / (q + α)) = ε / (2 * C_tot) := by
      dsimp [δ]
      rw [← Real.rpow_mul (div_pos hε (by positivity)).le,
        show ((q + α) / α) * (α / (q + α)) = 1 by field_simp [hα_pos.ne', hqα_pos.ne'],
        Real.rpow_one]
    have hn_cancel : (n k : ℝ) ^ (-ρ₀ * (α / (q + α))) * (n k : ℝ) ^ (α * ρ₀ / (q + α)) = 1 := by
      rw [← Real.rpow_add hn_p, show -ρ₀ * (α / (q + α)) + α * ρ₀ / (q + α) = 0 by ring,
        Real.rpow_zero]
    calc (1 + α / q) * ((q * A k / α) ^ (α / (q + α)) * (B k) ^ (q / (q + α)))
        ≤ (1 + α / q) *
            ((C_A * δ ^ (α / (q + α)) * (n k : ℝ) ^ (-ρ₀ * (α / (q + α)))) *
              (C_B ^ (q / (q + α)) * (n k : ℝ) ^ (α * ρ₀ / (q + α)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hA_le hBq_le (Real.rpow_nonneg hB_nn _)
            (by positivity)) (by positivity)
      _ = C_tot * δ ^ (α / (q + α)) *
            ((n k : ℝ) ^ (-ρ₀ * (α / (q + α))) * (n k : ℝ) ^ (α * ρ₀ / (q + α))) := by
          dsimp [C_tot]; ring
      _ = C_tot * (ε / (2 * C_tot)) * 1 := by rw [hδ_rpow, hn_cancel]
      _ = ε / 2 := by field_simp [hC_tot_pos.ne']
  rw [eventually_atTop] at hfilt
  obtain ⟨K₀, hK₀⟩ := hfilt
  refine ⟨K₀, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hK₀ k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
  linarith

end SubExponentialExample

/-! ### 4. Full Asymptotic Statements for Corollary 3.2 (`\label{cor:max_mom}`) -/

section Corollary32Full

private lemma blocking_rem_isLittleO_of_U_isLittleO {N b : ℕ → ℕ} {ρ ρStar U : ℕ → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hU_nn : ∀ᶠ k in atTop, 0 ≤ U k)
    (hρ_nn : ∀ᶠ k in atTop, 0 ≤ ρ k + ρStar k)
    (hU_o : U =o[atTop] (fun k : ℕ ↦ ((N k * b k : ℕ) : ℝ) ^ (1 / 2 : ℝ))) :
    (fun k : ℕ ↦ 2 ^ (q - 1) * (ρ k + ρStar k) * (U k) ^ q) =o[atTop]
      (fun k : ℕ ↦ (ρ k + ρStar k) * ((N k * b k : ℕ) : ℝ) ^ (q / 2)) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have h2q1 : 0 < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos zero_lt_two _
  rw [isLittleO_iff] at hU_o ⊢
  intro c hc
  let δ : ℝ := (c / 2 ^ (q - 1)) ^ (1 / q)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hc h2q1) _
  filter_upwards [hU_o hδ, hU_nn, hρ_nn] with k hUk hUnn hρnn
  rw [Real.norm_of_nonneg hUnn, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hUk
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg h2q1.le hρnn) (Real.rpow_nonneg hUnn q)),
    Real.norm_of_nonneg (mul_nonneg hρnn (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
  have hUq : (U k) ^ q ≤ (c / 2 ^ (q - 1)) * ((N k * b k : ℕ) : ℝ) ^ (q / 2) := by
    calc (U k) ^ q
        ≤ (δ * ((N k * b k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ q :=
          Real.rpow_le_rpow hUnn hUk hq_pos.le
      _ = δ ^ q * (((N k * b k : ℕ) : ℝ) ^ (1 / 2 : ℝ)) ^ q :=
          Real.mul_rpow hδ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (c / 2 ^ (q - 1)) * ((N k * b k : ℕ) : ℝ) ^ (q / 2) := by
          dsimp [δ]
          rw [← Real.rpow_mul (div_pos hc h2q1).le, ← Real.rpow_mul (Nat.cast_nonneg _),
            one_div_mul_cancel hq_pos.ne', Real.rpow_one, one_div_mul_eq_div]
  calc 2 ^ (q - 1) * (ρ k + ρStar k) * (U k) ^ q
      = (2 ^ (q - 1) * (U k) ^ q) * (ρ k + ρStar k) := by ring
    _ ≤ (2 ^ (q - 1) * ((c / 2 ^ (q - 1)) * ((N k * b k : ℕ) : ℝ) ^ (q / 2))) *
          (ρ k + ρStar k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUq h2q1.le) hρnn
    _ = c * ((ρ k + ρStar k) * ((N k * b k : ℕ) : ℝ) ^ (q / 2)) := by
        field_simp [h2q1.ne']

private lemma tail_rem_isLittleO_of_denom_lb {p : ℕ → ℕ} {M g D denom : ℕ → ℝ} {q r C cD : ℝ}
    (hr : 1 < r) (hC : 0 < C) (hcD : 0 < cD)
    (hlogp_pos : ∀ᶠ k : ℕ in atTop, 0 < Real.log (p k)) (hM_pos : ∀ᶠ k : ℕ in atTop, 0 < M k)
    (hg_pos : ∀ᶠ k : ℕ in atTop, 0 < g k) (hD_pos : ∀ᶠ k : ℕ in atTop, 0 < D k)
    (hdenom_lb : ∀ᶠ k : ℕ in atTop, cD * D k ≤ denom k)
    (hdim_o : (fun k : ℕ ↦ Real.log (p k)) =o[atTop]
      (fun k : ℕ ↦ (g k) ^ (-(r / (r - 1))) * (M k) ^ (-(q * r / (r - 1))) * D k)) :
    (fun k : ℕ ↦ C * (Real.log (p k) / denom k) ^ ((r - 1) / r) * (M k) ^ q) =o[atTop]
      (fun k : ℕ ↦ (g k)⁻¹) := by
  have hr_pos := zero_lt_one.trans hr; have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hmul : (r / (r - 1)) * ((r - 1) / r) = 1 := by field_simp [hr_pos.ne', hr1.ne']
  rw [isLittleO_iff] at hdim_o ⊢; intro ε hε
  filter_upwards [hdim_o (mul_pos hcD (Real.rpow_pos_of_pos (div_pos hε hC) (r / (r - 1)))),
    hlogp_pos, hM_pos, hg_pos, hD_pos, hdenom_lb] with k hk_o hlp hMk hgk hDk hdlb
  have hcDD := mul_pos hcD hDk; have hdenom_pos : 0 < denom k := hcDD.trans_le hdlb
  rw [Real.norm_of_nonneg hlp.le, Real.norm_of_nonneg (by positivity)] at hk_o
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hdiv : Real.log (p k) / denom k ≤
      (ε / C) ^ (r / (r - 1)) * (g k) ^ (-(r / (r - 1))) * (M k) ^ (-(q * r / (r - 1))) := by
    calc Real.log (p k) / denom k
        ≤ Real.log (p k) / (cD * D k) :=
          div_le_div_of_nonneg_left hlp.le hcDD hdlb
      _ ≤ (cD * (ε / C) ^ (r / (r - 1)) *
            ((g k) ^ (-(r / (r - 1))) * (M k) ^ (-(q * r / (r - 1))) * D k)) / (cD * D k) :=
          div_le_div_of_nonneg_right hk_o hcDD.le
      _ = (ε / C) ^ (r / (r - 1)) * (g k) ^ (-(r / (r - 1))) * (M k) ^ (-(q * r / (r - 1))) := by
          field_simp [hcD.ne', hDk.ne']
  have hrpow : (Real.log (p k) / denom k) ^ ((r - 1) / r) ≤
      (ε / C) * (g k)⁻¹ * (M k) ^ (-q) := by
    calc (Real.log (p k) / denom k) ^ ((r - 1) / r)
        ≤ ((ε / C) ^ (r / (r - 1)) * (g k) ^ (-(r / (r - 1))) *
            (M k) ^ (-(q * r / (r - 1)))) ^ ((r - 1) / r) :=
          Real.rpow_le_rpow (div_nonneg hlp.le hdenom_pos.le) hdiv (by positivity)
      _ = ((ε / C) ^ (r / (r - 1))) ^ ((r - 1) / r) *
            ((g k) ^ (-(r / (r - 1)))) ^ ((r - 1) / r) *
            ((M k) ^ (-(q * r / (r - 1)))) ^ ((r - 1) / r) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ = (ε / C) * (g k)⁻¹ * (M k) ^ (-q) := by
          rw [← Real.rpow_mul (div_pos hε hC).le, ← Real.rpow_mul hgk.le,
            ← Real.rpow_mul hMk.le, hmul, Real.rpow_one, neg_mul, hmul, Real.rpow_neg hgk.le,
            Real.rpow_one, neg_mul, mul_div_assoc q, mul_assoc q, hmul, mul_one]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hC.le)
    (by positivity)).trans_eq (by
    rw [show C * ((ε / C) * (g k)⁻¹ * (M k) ^ (-q)) * (M k) ^ q = (C * (ε / C)) * (g k)⁻¹ *
      ((M k) ^ (-q) * (M k) ^ q) by ring, mul_div_cancel₀ _ hC.ne', ← Real.rpow_add hMk,
      neg_add_cancel, Real.rpow_zero, mul_one])

private lemma eventually_maxCoordLpNorm_pos_of_dim_isLittleO {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) {N b p : ℕ → ℕ}
    [∀ k, NeZero (N k)] [∀ k, NeZero (b k)] [∀ k, NeZero (p k)] {g D : ℕ → ℝ} {q r : ℝ}
    (hq : 1 ≤ q) (hr : 1 < r) (x : ∀ k, Fin (p k) → Fin (N k * b k) → Ω k → ℝ)
    (hlogp_pos : ∀ᶠ k in atTop, 0 < Real.log (p k))
    (hdim_o : (fun k : ℕ ↦ Real.log (p k)) =o[atTop]
      (fun k : ℕ ↦ (g k) ^ (-(r / (r - 1))) *
        (maxCoordLpNorm (μ k) (q * r) (x k)) ^ (-(q * r / (r - 1))) * D k)) :
    ∀ᶠ k in atTop, 0 < maxCoordLpNorm (μ k) (q * r) (x k) := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hr_pos : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hexp_ne : -(q * r / (r - 1)) ≠ 0 := neg_ne_zero.mpr (by positivity)
  rw [isLittleO_iff] at hdim_o
  filter_upwards [hlogp_pos, hdim_o zero_lt_one] with k hlp hbd
  refine lt_of_le_of_ne (maxCoordLpNorm_nonneg _ _ _) fun h0 ↦ ?_
  rw [← h0, Real.zero_rpow hexp_ne, mul_zero, zero_mul, norm_zero, mul_zero,
    Real.norm_of_nonneg hlp.le] at hbd
  linarith

/-- Full asymptotic Corollary 3.2(a) (`\label{cor:max_mom}`, `\label{Eb}`): combining Theorem 3.1(a)
with $\mathcal{U}_n = o(n^{1/2})$, lower truncation growth, and the Case (a) dimension condition
yields $\mathbb{E}\max_i |\bar{x}_{i,n}|^q \le 2^{q-1} \mathrm{condHoeffdingBound} +
r_{\mathrm{block}}(n) + r_{\mathrm{tail}}(n)$ with $r_{\mathrm{block}}(n) =
o((\rho_n + \rho_n^*) n^{q/2})$ and $r_{\mathrm{tail}}(n) = o(1 / g_n)$. -/
theorem cor_maximal_moment_case_a {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    {N b p : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, NeZero (b k)] [∀ k, NeZero (p k)]
    {U g : ℕ → ℝ} {q r c δ : ℝ} (hq : 1 ≤ q) (hr : 1 < r) (hc : 0 ≤ c) (hδ : 0 < δ)
    (x : ∀ k, Fin (p k) → Fin (N k * b k) → Ω k → ℝ)
    (hx_meas : ∀ k i t, AEMeasurable (x k i t) (μ k))
    (ε : ∀ k, Fin (N k) → Ω k → ℝ)
    (hε_meas : ∀ k l, AEMeasurable (ε k l) (μ k))
    (hindep_xε : ∀ k, IndepFun (fun ω (q' : Fin (p k) × Fin (N k * b k)) ↦
      x k q'.1 q'.2 ω) (fun ω l ↦ ε k l ω) (μ k))
    (hε_indep : ∀ k, iIndepFun (ε k) (μ k))
    (hε_mean : ∀ k l, ∫ ω, ε k l ω ∂(μ k) = 0)
    (hε_bound : ∀ k l, ∀ᵐ ω ∂(μ k), |ε k l ω| ≤ c)
    (hint_x : ∀ k (t : Fin (N k * b k)),
      Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x k i t ω)) ^ (q * r)) (μ k))
    (XGauss : ∀ k, Fin (p k) → Ω k → ℝ)
    (hp_ge : ∀ᶠ k in atTop, 3 ≤ p k)
    (hU_pos : ∀ᶠ k in atTop, 0 < U k)
    (hg_pos : ∀ᶠ k in atTop, 0 < g k)
    (hmom_lt : ∀ᶠ k in atTop, (U k) ^ (-q) * maxCoordMoment (μ k) (x k) q < Real.log (p k))
    (hnm_gt : ∀ᶠ k in atTop, 1 < ((N k * b k : ℕ) : ℝ) / maxCoordMoment (μ k) (x k) q)
    (hU_growth : ∀ᶠ k in atTop,
      (((N k * b k : ℕ) : ℝ) / maxCoordMoment (μ k) (x k) q) ^ δ ≤
        (U k) ^ q / maxCoordMoment (μ k) (x k) q)
    (hU_o : U =o[atTop] (fun k : ℕ ↦ ((N k * b k : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
    (hdim_o : (fun k : ℕ ↦ Real.log (p k)) =o[atTop]
      (fun k : ℕ ↦ (g k) ^ (-(r / (r - 1))) *
        (maxCoordLpNorm (μ k) (q * r) (x k)) ^ (-(q * r / (r - 1))) *
        Real.log (((N k * b k : ℕ) : ℝ) / maxCoordMoment (μ k) (x k) q))) :
    let ρ : ℕ → ℝ := fun k ↦ kolmogorovMaxDist (μ k) (normPartialSum (x k)) (XGauss k)
    let ρStar : ℕ → ℝ :=
      fun k ↦ kolmogorovMaxDist (μ k) (normBlockPartialSum (x k) (ε k)) (XGauss k)
    ∃ rBlock rTail : ℕ → ℝ,
      (∀ᶠ k in atTop,
        ∫ ω, (coordMaxAbs (fun i ↦ sampleMean (x k) i ω)) ^ q ∂(μ k) ≤
          2 ^ (q - 1) * condHoeffdingBound (μ k) (x k) q c + rBlock k + rTail k) ∧
      (rBlock =o[atTop] (fun k : ℕ ↦ (ρ k + ρStar k) * ((N k * b k : ℕ) : ℝ) ^ (q / 2))) ∧
      (rTail =o[atTop] (fun k : ℕ ↦ (g k)⁻¹)) := by
  intro ρ ρStar
  let rBlock : ℕ → ℝ := fun k ↦ 2 ^ (q - 1) * (ρ k + ρStar k) * (U k) ^ q
  let rTail : ℕ → ℝ := fun k ↦ 2 ^ (q - 1 / r) * (Real.log (p k) /
    Real.log ((U k) ^ q * (maxCoordMoment (μ k) (x k) q)⁻¹ * Real.log (p k))) ^ ((r - 1) / r) *
    (maxCoordLpNorm (μ k) (q * r) (x k)) ^ q
  have hm_pos : ∀ᶠ k in atTop, 0 < maxCoordMoment (μ k) (x k) q := by
    filter_upwards [hnm_gt] with k hnm
    refine lt_of_le_of_ne (maxCoordMoment_nonneg _ _ _) fun h0 ↦ ?_
    rw [← h0, div_zero] at hnm
    linarith
  have hmom_pos : ∀ᶠ k in atTop, 0 < (U k) ^ (-q) * maxCoordMoment (μ k) (x k) q := by
    filter_upwards [hU_pos, hm_pos] with k hUk hm
    exact mul_pos (Real.rpow_pos_of_pos hUk (-q)) hm
  have hlogp_gt1 : ∀ᶠ k in atTop, 1 < Real.log (p k) :=
    hp_ge.mono fun k hk ↦ (Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3) |>.trans_le
        (by exact_mod_cast hk)))
  have hlogp_pos : ∀ᶠ k in atTop, 0 < Real.log (p k) :=
    hlogp_gt1.mono fun _ h ↦ zero_lt_one.trans h
  have hM_pos : ∀ᶠ k in atTop, 0 < maxCoordLpNorm (μ k) (q * r) (x k) :=
    eventually_maxCoordLpNorm_pos_of_dim_isLittleO μ hq hr x hlogp_pos hdim_o
  refine ⟨rBlock, rTail, ?_, ?_, ?_⟩
  · filter_upwards [hU_pos, hmom_pos, hmom_lt] with k hUk hmp hml
    exact maximal_moment_bound_case_a hUk hq hr hc (hx_meas k) (hε_meas k) (hindep_xε k)
      (hε_indep k) (hε_mean k) (hε_bound k) (hint_x k) hmp hml (XGauss k)
  · exact blocking_rem_isLittleO_of_U_isLittleO hq (hU_pos.mono fun _ h ↦ h.le)
      (Filter.Eventually.of_forall fun k ↦ add_nonneg (kolmogorovMaxDist_nonneg _ _)
        (kolmogorovMaxDist_nonneg _ _)) hU_o
  · refine tail_rem_isLittleO_of_denom_lb hr (Real.rpow_pos_of_pos zero_lt_two _) hδ hlogp_pos
      hM_pos hg_pos (hnm_gt.mono fun _ h ↦ Real.log_pos h) ?_ hdim_o
    filter_upwards [hlogp_gt1, hU_pos, hm_pos, hnm_gt, hU_growth] with
      k hlp1 hUk hmk hnm hUg
    rw [← Real.log_rpow (zero_lt_one.trans hnm) δ]
    exact Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans hnm) δ) <|
      (by simpa [div_eq_mul_inv] using hUg :
        (((N k * b k : ℕ) : ℝ) / maxCoordMoment (μ k) (x k) q) ^ δ ≤
          (U k) ^ q * (maxCoordMoment (μ k) (x k) q)⁻¹).trans
        (le_mul_of_one_le_right (by positivity) hlp1.le)

/-- Full asymptotic Corollary 3.2(b) (`\label{cor:max_mom}`, `\label{Eb}`): under
stretched-exponential tails $\mathbb{P}(|\bar{x}_{i,n}| \ge \mathcal{U}_n) \le
a \exp(-b_0 n^\gamma \mathcal{U}_n^\gamma)$ with $\phi \in (0, \gamma)$, $p_n > e$,
$\mathcal{U}_n = o(n^{1/2})$, lower truncation growth
$n^{\phi/2} \le \mathcal{U}_n^\phi \ln(\ln p_n)$, and $\ln(p_n) = o(g_n^{-r/(r-1)}
\mathcal{M}_n^{-qr/(r-1)} n^{3\phi/2})$, we obtain
$\mathbb{E}\max_i |\bar{x}_{i,n}|^q \le 2^{q-1} \mathrm{condHoeffdingBound} + r_{\mathrm{block}}(n)
+ r_{\mathrm{tail}}(n)$ with $r_{\mathrm{block}}(n) = o((\rho_n + \rho_n^*) n^{q/2})$ and
$r_{\mathrm{tail}}(n) = o(1 / g_n)$. -/
theorem cor_maximal_moment_case_b {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    {N b p : ℕ → ℕ} [∀ k, NeZero (N k)] [∀ k, NeZero (b k)] [∀ k, NeZero (p k)]
    {U g : ℕ → ℝ} {q r c a b₀ γ φ : ℝ} (hq : 1 ≤ q) (hr : 1 < r) (hc : 0 ≤ c)
    (ha : 0 < a) (hb₀ : 0 < b₀) (hγ : 0 < γ) (hφ : 0 < φ) (hφγ : φ < γ)
    (x : ∀ k, Fin (p k) → Fin (N k * b k) → Ω k → ℝ)
    (hx_meas : ∀ k i t, AEMeasurable (x k i t) (μ k))
    (ε : ∀ k, Fin (N k) → Ω k → ℝ)
    (hε_meas : ∀ k l, AEMeasurable (ε k l) (μ k))
    (hindep_xε : ∀ k, IndepFun (fun ω (q' : Fin (p k) × Fin (N k * b k)) ↦
      x k q'.1 q'.2 ω) (fun ω l ↦ ε k l ω) (μ k))
    (hε_indep : ∀ k, iIndepFun (ε k) (μ k))
    (hε_mean : ∀ k l, ∫ ω, ε k l ω ∂(μ k) = 0)
    (hε_bound : ∀ k l, ∀ᵐ ω ∂(μ k), |ε k l ω| ≤ c)
    (hint_x : ∀ k (t : Fin (N k * b k)),
      Integrable (fun ω ↦ (coordMaxAbs (fun i ↦ x k i t ω)) ^ (q * r)) (μ k))
    (XGauss : ∀ k, Fin (p k) → Ω k → ℝ)
    (hp_gt : ∀ᶠ k in atTop, Real.exp 1 < (p k : ℝ))
    (hU_pos : ∀ᶠ k in atTop, 0 < U k)
    (hg_pos : ∀ᶠ k in atTop, 0 < g k)
    (htail : ∀ᶠ k in atTop, ∀ i : Fin (p k), (μ k).real {ω | U k ≤ |sampleMean (x k) i ω|} ≤
      a * Real.exp (-b₀ * ((N k * b k : ℕ) : ℝ) ^ γ * (U k) ^ γ))
    (hdim : ∀ᶠ k in atTop, Real.log (p k) ≤
      Real.exp (b₀ * ((N k * b k : ℕ) : ℝ) ^ (γ - φ) * (U k) ^ (γ - φ)))
    (hU_lb : ∀ᶠ k in atTop,
      ((N k * b k : ℕ) : ℝ) ^ (φ / 2) ≤ (U k) ^ φ * Real.log (Real.log (p k)))
    (hU_o : U =o[atTop] (fun k : ℕ ↦ ((N k * b k : ℕ) : ℝ) ^ (1 / 2 : ℝ)))
    (hdim_o : (fun k : ℕ ↦ Real.log (p k)) =o[atTop]
      (fun k : ℕ ↦ (g k) ^ (-(r / (r - 1))) *
        (maxCoordLpNorm (μ k) (q * r) (x k)) ^ (-(q * r / (r - 1))) *
        ((N k * b k : ℕ) : ℝ) ^ (3 * φ / 2))) :
    let ρ : ℕ → ℝ := fun k ↦ kolmogorovMaxDist (μ k) (normPartialSum (x k)) (XGauss k)
    let ρStar : ℕ → ℝ :=
      fun k ↦ kolmogorovMaxDist (μ k) (normBlockPartialSum (x k) (ε k)) (XGauss k)
    ∃ rBlock rTail : ℕ → ℝ,
      (∀ᶠ k in atTop,
        ∫ ω, (coordMaxAbs (fun i ↦ sampleMean (x k) i ω)) ^ q ∂(μ k) ≤
          2 ^ (q - 1) * condHoeffdingBound (μ k) (x k) q c + rBlock k + rTail k) ∧
      (rBlock =o[atTop] (fun k : ℕ ↦ (ρ k + ρStar k) * ((N k * b k : ℕ) : ℝ) ^ (q / 2))) ∧
      (rTail =o[atTop] (fun k : ℕ ↦ (g k)⁻¹)) := by
  intro ρ ρStar
  let rBlock : ℕ → ℝ := fun k ↦ 2 ^ (q - 1) * (ρ k + ρStar k) * (U k) ^ q
  let rTail : ℕ → ℝ := fun k ↦ 2 ^ (q - 1) * (1 + a) ^ ((r - 1) / r) *
    (Real.log (p k) / (((N k * b k : ℕ) : ℝ) ^ φ * (U k) ^ φ *
      Real.log (Real.log (p k)))) ^ ((r - 1) / r) *
    (maxCoordLpNorm (μ k) (q * r) (x k)) ^ q
  have hlogp_pos : ∀ᶠ k in atTop, 0 < Real.log (p k) :=
    hp_gt.mono fun k hk ↦ zero_lt_one.trans
      ((Real.log_exp 1).symm.trans_lt (Real.log_lt_log (Real.exp_pos 1) hk))
  have hM_pos : ∀ᶠ k in atTop, 0 < maxCoordLpNorm (μ k) (q * r) (x k) :=
    eventually_maxCoordLpNorm_pos_of_dim_isLittleO μ hq hr x hlogp_pos hdim_o
  refine ⟨rBlock, rTail, ?_, ?_, ?_⟩
  · filter_upwards [hU_pos, hp_gt, htail, hdim] with k hUk hpk htk hdk
    exact maximal_moment_bound_case_b hUk hq hr hc ha hb₀ hγ hφ hφγ hpk (hx_meas k)
      (hε_meas k) (hindep_xε k) (hε_indep k) (hε_mean k) (hε_bound k) (hint_x k) htk hdk
      (XGauss k)
  · exact blocking_rem_isLittleO_of_U_isLittleO hq (hU_pos.mono fun _ h ↦ h.le)
      (Filter.Eventually.of_forall fun k ↦ add_nonneg (kolmogorovMaxDist_nonneg _ _)
        (kolmogorovMaxDist_nonneg _ _)) hU_o
  · refine tail_rem_isLittleO_of_denom_lb hr (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
        (Real.rpow_pos_of_pos (by linarith) _)) zero_lt_one hlogp_pos hM_pos hg_pos
      (Filter.Eventually.of_forall fun k ↦ Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos (N k)) (NeZero.pos (b k)))) _)
      ?_ hdim_o
    filter_upwards [hU_lb] with k hUlb
    have hn_pos : (0 : ℝ) < ((N k * b k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (NeZero.pos (N k)) (NeZero.pos (b k)))
    rw [one_mul, show (3 * φ / 2 : ℝ) = φ + φ / 2 by ring, Real.rpow_add hn_pos]
    exact (mul_le_mul_of_nonneg_left hUlb (Real.rpow_nonneg hn_pos.le φ)).trans_eq (by ring)

end Corollary32Full

end Papers.arxiv_2506_00547
