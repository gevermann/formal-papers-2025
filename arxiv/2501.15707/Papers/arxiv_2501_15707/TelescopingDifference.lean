module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Zhao, "Proof of Existence of Integers
   Excluding Two Residue Values in a Specific Range", arXiv:2501.15707v1,
   https://arxiv.org/abs/2501.15707v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15707.MertensTwoResidue
public import Papers.arxiv_2501_15707.PrimeGapEstimates

/-!
# Telescoping Difference `p_{k+1}^2 P(p_{k+1}^2) - p_k^2 P(p_k^2)` and Average-Gap Comparison

This module completes the core formalization of Section 2 and Remarks 2--3 of
`main.tex` (`arXiv:2501.15707`):
* quantitative evaluation and multiplicative $1 + O(1 / \ln x)$ asymptotic for
  $x^2 P_c^<(x^2)$ and $x^2 P(x^2)$ against `Papers.arxiv_2501_15707.mainApprox`
  (`Papers.arxiv_2501_15707.exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le`,
  `Papers.arxiv_2501_15707.sq_mul_twoResidueProd_sq_asymptotic`);
* the telescoping Euler product identity across consecutive prime squares $(p_k^2, p_{k+1}^2]$
  (`Papers.arxiv_2501_15707.strictMertensProd_sq_prime_succ_eq_mul`) and the rigorous telescoping
  difference `Papers.arxiv_2501_15707.deltaPrimeSq` / `Papers.arxiv_2501_15707.deltaTwoResidue` via
  the short-interval Brun--Titchmarsh bound, establishing both the Remark 3 extension for arbitrary
  real $c > 0$ (`Papers.arxiv_2501_15707.exists_abs_deltaPrimeSq_sub_le`), the unconditional $c = 2$
  quantitative bound (`Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_sub_le`), the main theorem
  along infinite gap sets
  (`Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap`), and
  the refutation of the claimed constant in Theorem 2
  (`Papers.arxiv_2501_15707.not_deltaTwoResidue_asymptotic_claimedConst`);
* Remark 2 comparing fixed prime gaps $h$ against average prime gaps $\sim \ln p_k$, both on
  `Papers.arxiv_2501_15707.mainApprox` and conditionally on
  `Papers.arxiv_2501_15707.deltaTwoResidue`
  (`Papers.arxiv_2501_15707.fixedGap_div_avgGap_isLittleO`,
  `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_log_sub_div`,
  `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap`);
* concrete prime-gap non-vacuity witnesses at $(h, k) = (2, 1), (4, 3), (6, 8)$
  (`Papers.arxiv_2501_15707.exists_deltaTwoResidue_witness`).

## Main declarations

- `Papers.arxiv_2501_15707.exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_mul_twoResidueProd_sq_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_mul_twoResidueProd_sq_div_sub_one_le`,
  `Papers.arxiv_2501_15707.sq_mul_twoResidueProd_sq_asymptotic`,
  `Papers.arxiv_2501_15707.tendsto_sq_mul_twoResidueProd_sq_div_mainApprox`
- `Papers.arxiv_2501_15707.deltaPrimeSq`, `Papers.arxiv_2501_15707.deltaPrimeSq_def`,
  `Papers.arxiv_2501_15707.deltaPrimeSq_apply`, `Papers.arxiv_2501_15707.deltaTwoResidue`,
  `Papers.arxiv_2501_15707.deltaTwoResidue_def`, `Papers.arxiv_2501_15707.deltaTwoResidue_apply`,
  `Papers.arxiv_2501_15707.deltaTwoResidue_eq`,
  `Papers.arxiv_2501_15707.strictMertensProd_sq_prime_succ_eq_mul`,
  `Papers.arxiv_2501_15707.abs_strictMertensProd_sq_succ_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_deltaPrimeSq_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_div_sub_one_le`,
  `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap`,
  `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_of_infinite_gap`,
  `Papers.arxiv_2501_15707.not_deltaTwoResidue_asymptotic_claimedConst`
- `Papers.arxiv_2501_15707.fixedGap_div_avgGap_isLittleO`,
  `Papers.arxiv_2501_15707.tendsto_fixedGap_div_avgGap_mul_log`,
  `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_log_sub_div`,
  `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap`
- `Papers.arxiv_2501_15707.nth_prime_gap_two_witness`,
  `Papers.arxiv_2501_15707.nth_prime_gap_four_witness`,
  `Papers.arxiv_2501_15707.nth_prime_gap_six_witness`,
  `Papers.arxiv_2501_15707.exists_deltaTwoResidue_witness`

## Source correspondence

`main.tex` (`arXiv:2501.15707`, lines 189--486):
- Lines 243--269 (evaluating $p^2 P(p^2)$):
  `Papers.arxiv_2501_15707.exists_abs_sq_mul_twoResidueProd_sq_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_sq_mul_twoResidueProd_sq_div_sub_one_le`,
  `Papers.arxiv_2501_15707.sq_mul_twoResidueProd_sq_asymptotic`,
  `Papers.arxiv_2501_15707.tendsto_sq_mul_twoResidueProd_sq_div_mainApprox`.
- Lines 189--240 (Theorem 2), lines 271--302, lines 457--468 (telescoping difference $\Delta_k$):
  `Papers.arxiv_2501_15707.deltaTwoResidue`,
  `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_sub_le`,
  `Papers.arxiv_2501_15707.exists_abs_deltaTwoResidue_div_sub_one_le`,
  `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap`,
  `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_of_infinite_gap`.
- Lines 482--483 (Remark 2, comparison to average gap):
  `Papers.arxiv_2501_15707.fixedGap_div_avgGap_isLittleO`,
  `Papers.arxiv_2501_15707.tendsto_fixedGap_div_avgGap_mul_log`,
  `Papers.arxiv_2501_15707.tendsto_mainApprox_two_add_log_sub_div`,
  `Papers.arxiv_2501_15707.tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap`.
- Lines 485--486 (Remark 3, extension to $(1 - c / p)$ for real $c > 0$):
  `Papers.arxiv_2501_15707.deltaPrimeSq`,
  `Papers.arxiv_2501_15707.strictMertensProd_sq_prime_succ_eq_mul`,
  `Papers.arxiv_2501_15707.exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le`,
  `Papers.arxiv_2501_15707.exists_abs_deltaPrimeSq_sub_le`.
-/

@[expose] public section

open Asymptotics Filter Finset EulerProduct
open scoped Topology

namespace Papers.arxiv_2501_15707

/-! ### Evaluating `x ^ 2 * P(x ^ 2)` Against `mainApprox` -/

section SqMulProdAsymptotic

/-- Quantitative comparison between $x^2 P_c^<(x^2)$ and `mainApprox c x`: for every real $c > 0$,
there exists $C > 0$ such that for all $x \ge 2$,
$\left|x^2 P_c^<(x^2) - \widetilde{R}_c(x)\right| \le C \frac{x^2}{(\ln x)^{c + 1}}$. -/
theorem exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |x ^ 2 * strictMertensProd c (x ^ 2) - mainApprox c x| ≤
        C * (x ^ 2 / (Real.log x) ^ (c + 1)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_strictMertensProd_mul_rpow_log_sub_le hc
  refine ⟨C₀ / (2 : ℝ) ^ (c + 1), by positivity, fun x hx2 ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hx_sq_ge2 : 2 ≤ x ^ 2 := by nlinarith
  have hlog_sq : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]
    norm_num
  have hrpow_sq : (Real.log (x ^ 2)) ^ c = (2 : ℝ) ^ c * (Real.log x) ^ c := by
    rw [hlog_sq, Real.mul_rpow two_pos.le hlogx_pos.le]
  have hlog_sq_pos : 0 < Real.log (x ^ 2) := by linarith
  have hrpow_sq_pos : 0 < (Real.log (x ^ 2)) ^ c := Real.rpow_pos_of_pos hlog_sq_pos c
  have hrpow_x_pos : 0 < (Real.log x) ^ c := Real.rpow_pos_of_pos hlogx_pos c
  have hrpow_sq_ne : (Real.log (x ^ 2)) ^ c ≠ 0 := hrpow_sq_pos.ne'
  have hrpow_x_ne : (Real.log x) ^ c ≠ 0 := hrpow_x_pos.ne'
  have h2c_ne : (2 : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos two_pos c).ne'
  have hscale :
      x ^ 2 * strictMertensProd c (x ^ 2) - mainApprox c x =
        (x ^ 2 / (Real.log (x ^ 2)) ^ c) *
          (strictMertensProd c (x ^ 2) * (Real.log (x ^ 2)) ^ c - (mertensGenConst c) ^ c) := by
    rw [mainApprox_apply, hrpow_sq]
    field_simp
  have hraw := hC₀ (x ^ 2) hx_sq_ge2
  have hrpow_add : (Real.log x) ^ (c + 1) = (Real.log x) ^ c * Real.log x := by
    simpa only [Real.rpow_one] using Real.rpow_add hlogx_pos c 1
  have h2_add : (2 : ℝ) ^ (c + 1) = (2 : ℝ) ^ c * 2 := by
    simpa only [Real.rpow_one] using Real.rpow_add two_pos c 1
  rw [hscale, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg x) hrpow_sq_pos.le)]
  calc (x ^ 2 / (Real.log (x ^ 2)) ^ c) *
          |strictMertensProd c (x ^ 2) * (Real.log (x ^ 2)) ^ c - (mertensGenConst c) ^ c|
      ≤ (x ^ 2 / (Real.log (x ^ 2)) ^ c) * (C₀ / Real.log (x ^ 2)) :=
        mul_le_mul_of_nonneg_left hraw (div_nonneg (sq_nonneg x) hrpow_sq_pos.le)
    _ = (C₀ / (2 : ℝ) ^ (c + 1)) * (x ^ 2 / (Real.log x) ^ (c + 1)) := by
        rw [hrpow_sq, hlog_sq, hrpow_add, h2_add]
        have hlogx_ne : Real.log x ≠ 0 := hlogx_pos.ne'
        field_simp

/-- Specialization of `exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le` to $c = 2$:
there exists $C > 0$ such that for all $x \ge 2$,
$\left|x^2 P(x^2) - \widetilde{R}(x)\right| \le C \frac{x^2}{(\ln x)^3}$. -/
theorem exists_abs_sq_mul_twoResidueProd_sq_sub_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |x ^ 2 * twoResidueProd (x ^ 2) - mainApprox 2 x| ≤ C * (x ^ 2 / (Real.log x) ^ 3) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le zero_lt_two
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have h := hC x hx2
  have h3 : (Real.log x) ^ ((2 : ℝ) + 1) = (Real.log x) ^ 3 := by
    rw [show (2 : ℝ) + 1 = (3 : ℝ) by norm_num, Real.rpow_ofNat]
  simpa only [twoResidueProd_apply, h3] using h

/-- Relative quantitative bound for $x^2 P(x^2) / \widetilde{R}(x) - 1$: there exists $C > 0$
such that for all $x \ge 2$, $\left|\frac{x^2 P(x^2)}{\widetilde{R}(x)} - 1\right| \le
\frac{C}{\ln x}$. -/
theorem exists_abs_sq_mul_twoResidueProd_sq_div_sub_one_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(x ^ 2 * twoResidueProd (x ^ 2)) / mainApprox 2 x - 1| ≤ C / Real.log x := by
  obtain ⟨C, _, hC⟩ := exists_abs_sq_mul_twoResidueProd_sq_sub_le
  refine ⟨4 * C / twoResidueConst, div_pos (by positivity) twoResidueConst_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hM_pos : 0 < mainApprox 2 x := mainApprox_pos 2 (by linarith)
  have hM_ne : mainApprox 2 x ≠ 0 := hM_pos.ne'
  rw [show (x ^ 2 * twoResidueProd (x ^ 2)) / mainApprox 2 x - 1 =
      (x ^ 2 * twoResidueProd (x ^ 2) - mainApprox 2 x) / mainApprox 2 x by field_simp,
    abs_div, abs_of_pos hM_pos]
  calc |x ^ 2 * twoResidueProd (x ^ 2) - mainApprox 2 x| / mainApprox 2 x
      ≤ (C * (x ^ 2 / (Real.log x) ^ 3)) / mainApprox 2 x :=
        div_le_div_of_nonneg_right (hC x hx2) hM_pos.le
    _ = (4 * C / twoResidueConst) / Real.log x := by
        rw [mainApprox_two_eq, ← twoResidueConst_def]
        have hx_ne : x ≠ 0 := hx_pos.ne'
        have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
        have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
        field_simp

/-- Multiplicative asymptotic $x^2 P(x^2) = \widetilde{R}(x)(1 + O(1 / \ln x))$ as
$x \to \infty$. -/
theorem sq_mul_twoResidueProd_sq_asymptotic :
    ∃ err : ℝ → ℝ,
      (err =O[atTop] fun x : ℝ ↦ 1 / Real.log x) ∧
        ∀ᶠ x : ℝ in atTop, x ^ 2 * twoResidueProd (x ^ 2) = mainApprox 2 x * (1 + err x) := by
  obtain ⟨C, _, hC⟩ := exists_abs_sq_mul_twoResidueProd_sq_div_sub_one_le
  let err : ℝ → ℝ := fun x ↦ (x ^ 2 * twoResidueProd (x ^ 2)) / mainApprox 2 x - 1
  refine ⟨err, ?_, ?_⟩
  · refine IsBigO.of_bound C ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog_pos), mul_one_div]
    exact hC x hx2
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx2
    have hM_ne : mainApprox 2 x ≠ 0 := mainApprox_ne_zero 2 (by linarith)
    dsimp only [err]
    field_simp
    ring

/-- Limit form: $(x^2 P(x^2)) / \widetilde{R}(x) \to 1$ as $x \to \infty$. -/
theorem tendsto_sq_mul_twoResidueProd_sq_div_mainApprox :
    Tendsto (fun x : ℝ ↦ (x ^ 2 * twoResidueProd (x ^ 2)) / mainApprox 2 x) atTop (𝓝 1) := by
  obtain ⟨err, herr, heq⟩ := sq_mul_twoResidueProd_sq_asymptotic
  have hlog : Tendsto (fun x : ℝ ↦ 1 / Real.log x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have herr_tend : Tendsto (fun x : ℝ ↦ 1 + err x) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (herr.trans_tendsto hlog)
  refine herr_tend.congr' ?_
  filter_upwards [heq, eventually_ge_atTop (2 : ℝ)] with x hx hx2
  have hM_ne : mainApprox 2 x ≠ 0 := mainApprox_ne_zero 2 (by linarith)
  rw [hx]
  field_simp

end SqMulProdAsymptotic

/-! ### Telescoping Difference `Δ_k` Across Consecutive Prime Squares -/

section DeltaTelescoping

/-- Generalized telescoping difference
$\Delta_k^{(c)} = p_{k+1}^2 P_c^<(p_{k+1}^2) - p_k^2 P_c^<(p_k^2)$. -/
noncomputable def deltaPrimeSq (c : ℝ) (k : ℕ) : ℝ :=
  (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
      strictMertensProd c ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
    (Nat.nth Nat.Prime k : ℝ) ^ 2 * strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2)

/-- Function-level defining equation for `Papers.arxiv_2501_15707.deltaPrimeSq`. -/
lemma deltaPrimeSq_def :
    deltaPrimeSq = fun (c : ℝ) (k : ℕ) ↦
      (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
          strictMertensProd c ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
        (Nat.nth Nat.Prime k : ℝ) ^ 2 * strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2) := rfl

/-- Evaluation equation for `Papers.arxiv_2501_15707.deltaPrimeSq`. -/
@[simp, grind =]
lemma deltaPrimeSq_apply (c : ℝ) (k : ℕ) :
    deltaPrimeSq c k =
      (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
          strictMertensProd c ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
        (Nat.nth Nat.Prime k : ℝ) ^ 2 * strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2) :=
  rfl

/-- The two-residue telescoping difference
$\Delta_k = p_{k+1}^2 P(p_{k+1}^2) - p_k^2 P(p_k^2)$. -/
noncomputable def deltaTwoResidue (k : ℕ) : ℝ :=
  deltaPrimeSq 2 k

/-- Function-level defining equation for `Papers.arxiv_2501_15707.deltaTwoResidue`. -/
lemma deltaTwoResidue_def : deltaTwoResidue = fun k : ℕ ↦ deltaPrimeSq 2 k := rfl

/-- Evaluation of `Papers.arxiv_2501_15707.deltaTwoResidue` in terms of
`Papers.arxiv_2501_15707.deltaPrimeSq`. -/
lemma deltaTwoResidue_apply (k : ℕ) : deltaTwoResidue k = deltaPrimeSq 2 k := rfl

/-- Evaluation of `Papers.arxiv_2501_15707.deltaTwoResidue` in terms of
`Papers.arxiv_2501_15707.twoResidueProd`. -/
theorem deltaTwoResidue_eq (k : ℕ) :
    deltaTwoResidue k =
      (Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
          twoResidueProd ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
        (Nat.nth Nat.Prime k : ℝ) ^ 2 * twoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2) := by
  rw [deltaTwoResidue_apply, deltaPrimeSq_apply, twoResidueProd_apply, twoResidueProd_apply]

private lemma not_prime_sq {m : ℕ} : ¬ (m ^ 2).Prime := by
  intro hm
  have hm2 : 2 ≤ m := by
    by_contra! hlt
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · exact Nat.not_prime_zero hm
    · exact Nat.not_prime_one hm
  have hdvd : m ∣ m ^ 2 := dvd_pow_self m two_ne_zero
  rcases hm.eq_one_or_self_of_dvd m hdvd with h1 | hsq
  · omega
  · nlinarith

private lemma strictMertensProd_sq_finset_eq {c : ℝ} (m : ℕ) :
    (Nat.primesBelow ⌈((m : ℝ) ^ 2)⌉₊).filter (fun r : ℕ ↦ c < (r : ℝ)) =
      (Nat.primesBelow (m ^ 2 + 1)).filter (fun r : ℕ ↦ c < (r : ℝ)) := by
  have hceil : ⌈((m : ℝ) ^ 2)⌉₊ = m ^ 2 := by
    rw [← Nat.cast_pow m 2, Nat.ceil_natCast]
  rw [hceil]
  ext r
  simp only [mem_filter, Nat.mem_primesBelow]
  constructor
  · rintro ⟨⟨hr_lt, hrp⟩, hcr⟩
    exact ⟨⟨by omega, hrp⟩, hcr⟩
  · rintro ⟨⟨hr_lt, hrp⟩, hcr⟩
    have hne : r ≠ m ^ 2 := fun heq ↦ not_prime_sq (heq ▸ hrp)
    exact ⟨⟨by omega, hrp⟩, hcr⟩

/-- Telescoping Euler-product factorization between consecutive prime squares: whenever $c < p_k^2$,
$P_c^<(p_{k+1}^2) = P_c^<(p_k^2) \prod_{p_k^2 < q \le p_{k+1}^2,\, q\text{ prime}} (1 - c / q)$. -/
theorem strictMertensProd_sq_prime_succ_eq_mul {c : ℝ} {k : ℕ}
    (hc : c < (Nat.nth Nat.Prime k : ℝ) ^ 2) :
    strictMertensProd c ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) =
      strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2) *
        ∏ q ∈ (Ioc (Nat.nth Nat.Prime k ^ 2) (Nat.nth Nat.Prime (k + 1) ^ 2)).filter Nat.Prime,
          (1 - c / (q : ℝ)) := by
  set p : ℕ := Nat.nth Nat.Prime k
  set q : ℕ := Nat.nth Nat.Prime (k + 1)
  have hp_lt_q : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hpq_sq : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hp_lt_q.le 2
  let sp := (Nat.primesBelow (p ^ 2 + 1)).filter (fun r : ℕ ↦ c < (r : ℝ))
  let sq := (Nat.primesBelow (q ^ 2 + 1)).filter (fun r : ℕ ↦ c < (r : ℝ))
  let sI := (Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime
  have hunion : sq = sp ∪ sI := by
    ext r
    simp only [sq, sp, sI, mem_union, mem_filter, Nat.mem_primesBelow, mem_Ioc]
    constructor
    · rintro ⟨⟨hr_le, hrp⟩, hcr⟩
      rcases lt_or_ge r (p ^ 2 + 1) with hr_small | hr_big
      · exact Or.inl ⟨⟨hr_small, hrp⟩, hcr⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hrp⟩
    · rintro (⟨⟨hr_le, hrp⟩, hcr⟩ | ⟨⟨hr1, hr2⟩, hrp⟩)
      · exact ⟨⟨by omega, hrp⟩, hcr⟩
      · have hc_lt_r : c < (r : ℝ) :=
          hc.trans (by exact_mod_cast hr1 : ((p : ℝ) ^ 2) < (r : ℝ))
        exact ⟨⟨by omega, hrp⟩, hc_lt_r⟩
  have hdisj : Disjoint sp sI := by
    rw [disjoint_left]
    intro r hr1 hr2
    simp only [sp, sI, mem_filter, Nat.mem_primesBelow, mem_Ioc] at hr1 hr2
    omega
  rw [strictMertensProd_apply, strictMertensProd_apply,
    strictMertensProd_sq_finset_eq q, strictMertensProd_sq_finset_eq p]
  change ∏ r ∈ sq, (1 - c / (r : ℝ)) =
    (∏ r ∈ sp, (1 - c / (r : ℝ))) * ∏ r ∈ sI, (1 - c / (r : ℝ))
  rw [hunion, prod_union hdisj]

private lemma one_sub_sum_le_prod_one_sub_local {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, sub_zero, prod_empty, le_refl]
  | insert x s hxs ih =>
    have hx := ha x (mem_insert_self x s)
    have hs : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1 := fun i hi ↦ ha i (mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi ↦ (hs i hi).1
    have hih := ih hs
    rw [sum_insert hxs, prod_insert hxs]
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith [hx.2])
    have hprod_nn : 0 ≤ a x * ∑ i ∈ s, a i := mul_nonneg hx.1 hsum_nn
    linarith

/-- Explicit Euler-tail increment bound between $p_k^2$ and $p_{k+1}^2$ for $0 \le c < p_k^2$:
$|P_c^<(p_{k+1}^2) - P_c^<(p_k^2)| \le P_c^<(p_k^2) \cdot \#\{q \text{ prime} : p_k^2 < q \le
p_{k+1}^2\} \cdot \frac{c}{p_k^2}$. -/
theorem abs_strictMertensProd_sq_succ_sub_le {c : ℝ} (hc0 : 0 ≤ c) {k : ℕ}
    (hc : c < (Nat.nth Nat.Prime k : ℝ) ^ 2) :
    |strictMertensProd c ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
        strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2)| ≤
      strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2) *
        ((((Ioc (Nat.nth Nat.Prime k ^ 2) (Nat.nth Nat.Prime (k + 1) ^ 2)).filter
            Nat.Prime).card : ℝ) *
          (c / (Nat.nth Nat.Prime k : ℝ) ^ 2)) := by
  set p : ℕ := Nat.nth Nat.Prime k
  set q : ℕ := Nat.nth Nat.Prime (k + 1)
  let sI := (Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by
    have : 2 ≤ p := (Nat.prime_nth_prime k).two_le
    positivity
  have hterm : ∀ r ∈ sI, 0 ≤ c / (r : ℝ) ∧ c / (r : ℝ) ≤ c / (p : ℝ) ^ 2 := by
    intro r hr
    rcases mem_Ioc.mp (mem_filter.mp hr).1 with ⟨hr1, _⟩
    have hp_lt_r : (p : ℝ) ^ 2 < (r : ℝ) := by exact_mod_cast hr1
    exact ⟨div_nonneg hc0 (by positivity), div_le_div_of_nonneg_left hc0 hp_pos hp_lt_r.le⟩
  have hterm01 : ∀ r ∈ sI, 0 ≤ c / (r : ℝ) ∧ c / (r : ℝ) ≤ 1 := fun r hr ↦ by
    rcases mem_Ioc.mp (mem_filter.mp hr).1 with ⟨hr1, _⟩
    have hc_lt_r : c < (r : ℝ) := hc.trans (by exact_mod_cast hr1 : (p : ℝ) ^ 2 < (r : ℝ))
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : 0 < p ^ 2 := Nat.pos_of_ne_zero (pow_ne_zero 2 (Nat.prime_nth_prime k).ne_zero)
      exact_mod_cast (this.trans hr1)
    exact ⟨(hterm r hr).1, (div_le_one hr_pos).mpr hc_lt_r.le⟩
  have hprod_le : ∏ r ∈ sI, (1 - c / (r : ℝ)) ≤ 1 :=
    prod_le_one₀ (fun r hr ↦ by linarith [(hterm01 r hr).2])
      (fun r hr ↦ by linarith [(hterm01 r hr).1])
  have hprod_ge : 1 - ∑ r ∈ sI, c / (r : ℝ) ≤ ∏ r ∈ sI, (1 - c / (r : ℝ)) :=
    one_sub_sum_le_prod_one_sub_local sI hterm01
  have hsum_le : ∑ r ∈ sI, c / (r : ℝ) ≤ (sI.card : ℝ) * (c / (p : ℝ) ^ 2) := by
    calc ∑ r ∈ sI, c / (r : ℝ)
        ≤ ∑ _r ∈ sI, (c / (p : ℝ) ^ 2) := sum_le_sum fun r hr ↦ (hterm r hr).2
      _ = (sI.card : ℝ) * (c / (p : ℝ) ^ 2) := by rw [sum_const, nsmul_eq_mul]
  have hdiff_tail :
      |∏ r ∈ sI, (1 - c / (r : ℝ)) - 1| ≤ (sI.card : ℝ) * (c / (p : ℝ) ^ 2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr hprod_le), neg_sub]
    linarith
  have hP_pos : 0 < strictMertensProd c ((p : ℝ) ^ 2) := strictMertensProd_pos c ((p : ℝ) ^ 2)
  rw [strictMertensProd_sq_prime_succ_eq_mul hc,
    show strictMertensProd c ((p : ℝ) ^ 2) * (∏ r ∈ sI, (1 - c / (r : ℝ))) -
        strictMertensProd c ((p : ℝ) ^ 2) =
      strictMertensProd c ((p : ℝ) ^ 2) * ((∏ r ∈ sI, (1 - c / (r : ℝ))) - 1) by ring,
    abs_mul, abs_of_pos hP_pos]
  exact mul_le_mul_of_nonneg_left hdiff_tail hP_pos.le

private lemma strictMertensProd_sq_le_div_rpow_log {c : ℝ} (hc : 0 < c) :
    ∃ M > 0, ∀ k : ℕ, 1 ≤ k →
      strictMertensProd c ((Nat.nth Nat.Prime k : ℝ) ^ 2) ≤
        M / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ c := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_strictMertensProd_mul_rpow_log_sub_le hc
  let M : ℝ := ((mertensGenConst c) ^ c + C₀ / (2 * Real.log 3)) / (2 : ℝ) ^ c
  refine ⟨M, ?_, fun k hk ↦ ?_⟩
  · have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hc_pos : 0 < (mertensGenConst c) ^ c := Real.rpow_pos_of_pos (mertensGenConst_pos c) c
    have h2c_pos : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos two_pos c
    positivity
  · set p : ℕ := Nat.nth Nat.Prime k
    have hp3 : 3 ≤ p := (Nat.add_le_add_right hk 2).trans (Nat.add_two_le_nth_prime k)
    have hpR3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog3_le : Real.log 3 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hpR3
    have hp_sq_ge2 : 2 ≤ (p : ℝ) ^ 2 := by nlinarith
    have hlog_sq : Real.log ((p : ℝ) ^ 2) = 2 * Real.log (p : ℝ) := by
      rw [Real.log_pow]
      norm_num
    have hrpow_sq : (Real.log ((p : ℝ) ^ 2)) ^ c = (2 : ℝ) ^ c * (Real.log (p : ℝ)) ^ c := by
      rw [hlog_sq, Real.mul_rpow two_pos.le hlogp_pos.le]
    have hraw := hC₀ ((p : ℝ) ^ 2) hp_sq_ge2
    have hmul_le :
        strictMertensProd c ((p : ℝ) ^ 2) * (Real.log ((p : ℝ) ^ 2)) ^ c ≤
          (mertensGenConst c) ^ c + C₀ / (2 * Real.log 3) := by
      have h1 : strictMertensProd c ((p : ℝ) ^ 2) * (Real.log ((p : ℝ) ^ 2)) ^ c ≤
          (mertensGenConst c) ^ c + C₀ / Real.log ((p : ℝ) ^ 2) := by
        linarith [(abs_le.mp hraw).2]
      have h2 : C₀ / Real.log ((p : ℝ) ^ 2) ≤ C₀ / (2 * Real.log 3) := by
        rw [hlog_sq]
        exact div_le_div_of_nonneg_left hC₀_pos.le (by positivity) (by linarith)
      linarith
    have h2c_pos : 0 < (2 : ℝ) ^ c := Real.rpow_pos_of_pos two_pos c
    have hrpow_pos : 0 < (Real.log (p : ℝ)) ^ c := Real.rpow_pos_of_pos hlogp_pos c
    rw [hrpow_sq] at hmul_le
    rw [le_div_iff₀ hrpow_pos]
    calc strictMertensProd c ((p : ℝ) ^ 2) * (Real.log (p : ℝ)) ^ c
        = (strictMertensProd c ((p : ℝ) ^ 2) * ((2 : ℝ) ^ c * (Real.log (p : ℝ)) ^ c)) /
            (2 : ℝ) ^ c := by
          have h2c_ne : (2 : ℝ) ^ c ≠ 0 := h2c_pos.ne'
          field_simp
      _ ≤ ((mertensGenConst c) ^ c + C₀ / (2 * Real.log 3)) / (2 : ℝ) ^ c :=
          div_le_div_of_nonneg_right hmul_le h2c_pos.le
      _ = M := rfl

/-- **Generalized telescoping difference asymptotic for arbitrary real $c > 0$**:
for every real $c > 0$ and every fixed integer gap $h \ge 1$, there exists $C > 0$ such that for
all $k \ge 1$ with $c < p_k^2$ and $p_{k+1} - p_k = h$,
$\left|\Delta_k^{(c)} - \frac{c_{\mathrm{gen}}(c)^c}{2^{c - 1}} \frac{h p_k}{(\ln p_k)^c}\right|
\le C \frac{p_k}{(\ln p_k)^{c + 1}}$. -/
theorem exists_abs_deltaPrimeSq_sub_le {c : ℝ} (hc : 0 < c) {h : ℕ} (hh : 1 ≤ h) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → c < (Nat.nth Nat.Prime k : ℝ) ^ 2 →
      Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h →
        |deltaPrimeSq c k -
            (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) *
              ((h : ℝ) * (Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ c)| ≤
          C * ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ (c + 1)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_sq_mul_strictMertensProd_sq_sub_mainApprox_le hc
  obtain ⟨M, hM_pos, hM⟩ := strictMertensProd_sq_le_div_rpow_log hc
  let C_tail : ℝ := (1 + (h : ℝ)) ^ 2 * M * c * (3 * Real.pi + 4) * (2 * (h : ℝ) + (h : ℝ) ^ 2)
  let C_total : ℝ := 2 * (h : ℝ) * C₁ + (h : ℝ) ^ 2 * M + C_tail
  have hC_total_pos : 0 < C_total := by
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
    have hpi_pos : 0 < 3 * Real.pi + 4 := by positivity [Real.pi_pos]
    positivity
  refine ⟨C_total, hC_total_pos, fun k hk hc_lt hgap ↦ ?_⟩
  set p : ℕ := Nat.nth Nat.Prime k
  set q : ℕ := Nat.nth Nat.Prime (k + 1)
  have hp3 : 3 ≤ p := (Nat.add_le_add_right hk 2).trans (Nat.add_two_le_nth_prime k)
  have hpR2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp_lt_q : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
  have hq_eq : q = p + h := by omega
  have hqR_eq : (q : ℝ) = (p : ℝ) + (h : ℝ) := by exact_mod_cast hq_eq
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hrpow_c_pos : 0 < (Real.log (p : ℝ)) ^ c := Real.rpow_pos_of_pos hlogp_pos c
  have hrpow_c1_pos : 0 < (Real.log (p : ℝ)) ^ (c + 1) := Real.rpow_pos_of_pos hlogp_pos (c + 1)
  have hrpow_add : (Real.log (p : ℝ)) ^ (c + 1) = (Real.log (p : ℝ)) ^ c * Real.log (p : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_add hlogp_pos c 1
  have h2_add : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
  have hsplit :
      deltaPrimeSq c k -
          (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) *
            ((h : ℝ) * (p : ℝ) / (Real.log (p : ℝ)) ^ c) =
        (2 * (h : ℝ) / (p : ℝ)) * ((p : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2) -
            mainApprox c (p : ℝ)) +
          (h : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2) +
          (q : ℝ) ^ 2 *
            (strictMertensProd c ((q : ℝ) ^ 2) - strictMertensProd c ((p : ℝ) ^ 2)) := by
    rw [deltaPrimeSq_apply, mainApprox_apply, h2_add]
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hrpow_ne : (Real.log (p : ℝ)) ^ c ≠ 0 := hrpow_c_pos.ne'
    have h2c_ne : (2 : ℝ) ^ (c - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos (c - 1)).ne'
    have hq2_sub : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = 2 * (h : ℝ) * (p : ℝ) + (h : ℝ) ^ 2 := by
      rw [hqR_eq]
      ring
    calc (q : ℝ) ^ 2 * strictMertensProd c ((q : ℝ) ^ 2) -
            (p : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2) -
            (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) *
              ((h : ℝ) * (p : ℝ) / (Real.log (p : ℝ)) ^ c)
        = ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) * strictMertensProd c ((p : ℝ) ^ 2) -
            (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) *
              ((h : ℝ) * (p : ℝ) / (Real.log (p : ℝ)) ^ c) +
            (q : ℝ) ^ 2 *
              (strictMertensProd c ((q : ℝ) ^ 2) - strictMertensProd c ((p : ℝ) ^ 2)) := by ring
      _ = _ := by
          rw [hq2_sub]
          field_simp
          ring
  have hP_le : strictMertensProd c ((p : ℝ) ^ 2) ≤ M / (Real.log (p : ℝ)) ^ c := hM k hk
  have h1 : |(2 * (h : ℝ) / (p : ℝ)) *
      ((p : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2) - mainApprox c (p : ℝ))| ≤
      (2 * (h : ℝ) * C₁) * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
    have h2hp_nn : 0 ≤ 2 * (h : ℝ) / (p : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg h2hp_nn]
    calc (2 * (h : ℝ) / (p : ℝ)) *
            |(p : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2) - mainApprox c (p : ℝ)|
        ≤ (2 * (h : ℝ) / (p : ℝ)) * (C₁ * ((p : ℝ) ^ 2 / (Real.log (p : ℝ)) ^ (c + 1))) :=
          mul_le_mul_of_nonneg_left (hC₁ (p : ℝ) hpR2) h2hp_nn
      _ = (2 * (h : ℝ) * C₁) * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
          have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
          field_simp
  have h2 : |(h : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2)| ≤
      ((h : ℝ) ^ 2 * M) * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
    have hP_pos : 0 < strictMertensProd c ((p : ℝ) ^ 2) := strictMertensProd_pos c ((p : ℝ) ^ 2)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (h : ℝ)), abs_of_pos hP_pos]
    have hlog_le_p : Real.log (p : ℝ) ≤ (p : ℝ) := Real.log_le_self hp_pos.le
    calc (h : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2)
        ≤ (h : ℝ) ^ 2 * (M / (Real.log (p : ℝ)) ^ c) :=
          mul_le_mul_of_nonneg_left hP_le (sq_nonneg _)
      _ = ((h : ℝ) ^ 2 * M) * (Real.log (p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
          rw [hrpow_add]
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
          field_simp
      _ ≤ ((h : ℝ) ^ 2 * M) * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
          gcongr
  have h3 : |(q : ℝ) ^ 2 *
      (strictMertensProd c ((q : ℝ) ^ 2) - strictMertensProd c ((p : ℝ) ^ 2))| ≤
      C_tail * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (q : ℝ))]
    have hinc := abs_strictMertensProd_sq_succ_sub_le hc.le hc_lt
    have hcard := card_primes_Ioc_sq_prime_succ_le hh hk hgap
    have hq_le : (q : ℝ) ≤ (1 + (h : ℝ)) * (p : ℝ) := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
      rw [hqR_eq]
      nlinarith
    have hq_sq_le : (q : ℝ) ^ 2 ≤ (1 + (h : ℝ)) ^ 2 * (p : ℝ) ^ 2 := by
      have hq_nn : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
      nlinarith [sq_le_sq' (by linarith) hq_le]
    have hpi_nn : 0 ≤ 3 * Real.pi + 4 := by positivity [Real.pi_pos]
    have hcard_nn : 0 ≤ (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
    have hP_nn : 0 ≤ strictMertensProd c ((p : ℝ) ^ 2) := (strictMertensProd_pos c _).le
    have hinner_nn : 0 ≤ (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) * (c / (p : ℝ) ^ 2) :=
      mul_nonneg hcard_nn (div_nonneg hc.le (sq_nonneg _))
    have hfactor_le :
        strictMertensProd c ((p : ℝ) ^ 2) *
            ((((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) * (c / (p : ℝ) ^ 2)) ≤
          (M / (Real.log (p : ℝ)) ^ c) *
            (((3 * Real.pi + 4) * (2 * (h : ℝ) + (h : ℝ) ^ 2) * ((p : ℝ) / Real.log (p : ℝ))) *
              (c / (p : ℝ) ^ 2)) :=
      mul_le_mul hP_le (mul_le_mul_of_nonneg_right hcard (div_nonneg hc.le (sq_nonneg _)))
        hinner_nn (div_nonneg hM_pos.le hrpow_c_pos.le)
    have hrhs_nn : 0 ≤ (M / (Real.log (p : ℝ)) ^ c) *
        (((3 * Real.pi + 4) * (2 * (h : ℝ) + (h : ℝ) ^ 2) * ((p : ℝ) / Real.log (p : ℝ))) *
          (c / (p : ℝ) ^ 2)) :=
      mul_nonneg (div_nonneg hM_pos.le hrpow_c_pos.le)
        (mul_nonneg (mul_nonneg (mul_nonneg hpi_nn (by positivity))
          (div_nonneg hp_pos.le hlogp_pos.le)) (div_nonneg hc.le (sq_nonneg _)))
    calc (q : ℝ) ^ 2 * |strictMertensProd c ((q : ℝ) ^ 2) - strictMertensProd c ((p : ℝ) ^ 2)|
        ≤ (q : ℝ) ^ 2 * (strictMertensProd c ((p : ℝ) ^ 2) *
            ((((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) * (c / (p : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left hinc (sq_nonneg _)
      _ ≤ ((1 + (h : ℝ)) ^ 2 * (p : ℝ) ^ 2) * ((M / (Real.log (p : ℝ)) ^ c) *
            (((3 * Real.pi + 4) * (2 * (h : ℝ) + (h : ℝ) ^ 2) * ((p : ℝ) / Real.log (p : ℝ))) *
              (c / (p : ℝ) ^ 2))) :=
          mul_le_mul hq_sq_le hfactor_le (mul_nonneg hP_nn hinner_nn)
            (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = C_tail * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
          dsimp only [C_tail]
          rw [hrpow_add]
          have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := hlogp_pos.ne'
          have hrpow_ne : (Real.log (p : ℝ)) ^ c ≠ 0 := hrpow_c_pos.ne'
          field_simp
  have htri :
      |deltaPrimeSq c k -
          (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) *
            ((h : ℝ) * (p : ℝ) / (Real.log (p : ℝ)) ^ c)| ≤
        |(2 * (h : ℝ) / (p : ℝ)) *
            ((p : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2) - mainApprox c (p : ℝ))| +
          |(h : ℝ) ^ 2 * strictMertensProd c ((p : ℝ) ^ 2)| +
          |(q : ℝ) ^ 2 *
            (strictMertensProd c ((q : ℝ) ^ 2) - strictMertensProd c ((p : ℝ) ^ 2))| := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |deltaPrimeSq c k -
          (mertensGenConst c) ^ c / (2 : ℝ) ^ (c - 1) *
            ((h : ℝ) * (p : ℝ) / (Real.log (p : ℝ)) ^ c)|
      ≤ (2 * (h : ℝ) * C₁) * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) +
          ((h : ℝ) ^ 2 * M) * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) +
          C_tail * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by linarith
    _ = C_total * ((p : ℝ) / (Real.log (p : ℝ)) ^ (c + 1)) := by
        dsimp only [C_total]
        ring

/-- **Unconditional quantitative two-residue telescoping difference bound**: for every fixed prime
gap $h \ge 2$, there exists $C > 0$ such that for every $k \in \mathbb{N}$ with
$p_{k+1} - p_k = h$,
$\left|\Delta_k - \frac{C_2 h}{2} \frac{p_k}{(\ln p_k)^2}\right| \le C \frac{p_k}{(\ln p_k)^3}$. -/
theorem exists_abs_deltaTwoResidue_sub_le {h : ℕ} (hh : 2 ≤ h) :
    ∃ C > 0, ∀ k : ℕ, Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h →
      |deltaTwoResidue k -
          twoResidueConst * (h : ℝ) / 2 *
            ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)| ≤
        C * ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 3) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_deltaPrimeSq_sub_le zero_lt_two (by omega : 1 ≤ h)
  refine ⟨C, hC_pos, fun k hgap ↦ ?_⟩
  have hk1 : 1 ≤ k := one_le_of_nth_prime_gap_ge_two hh hgap
  have hp3 : 3 ≤ Nat.nth Nat.Prime k := three_le_nth_prime_of_gap_ge_two hh hgap
  have h2_lt_sq : (2 : ℝ) < (Nat.nth Nat.Prime k : ℝ) ^ 2 := by
    have hpR3 : (3 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast hp3
    nlinarith
  have hraw := hC k hk1 h2_lt_sq hgap
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have h23 : (2 : ℝ) + 1 = (3 : ℝ) := by norm_num
  rw [h21, Real.rpow_one, Real.rpow_ofNat, Real.rpow_ofNat, h23, Real.rpow_ofNat] at hraw
  rw [deltaTwoResidue_apply, twoResidueConst_def]
  have hrhs : (mertensGenConst 2) ^ 2 / 2 * ((h : ℝ) * (Nat.nth Nat.Prime k : ℝ)) /
        (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2 =
      (mertensGenConst 2) ^ 2 * (h : ℝ) / 2 * (Nat.nth Nat.Prime k : ℝ) /
        (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2 := by ring
  simpa only [mul_div_assoc', mul_assoc, hrhs] using hraw

private lemma gap_main_term_pos {h k : ℕ} (hh : 2 ≤ h)
    (hgap : Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h) :
    0 < (Nat.nth Nat.Prime k : ℝ) ∧
      0 < Real.log (Nat.nth Nat.Prime k : ℝ) ∧
      0 < twoResidueConst * (h : ℝ) / 2 *
        ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) := by
  have hp3 : 3 ≤ Nat.nth Nat.Prime k := three_le_nth_prime_of_gap_ge_two hh hgap
  have hpR3 : (3 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) := by exact_mod_cast hp3
  have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime k : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Nat.nth Nat.Prime k : ℝ) := Real.log_pos (by linarith)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  exact ⟨hp_pos, hlog_pos, by positivity [twoResidueConst_pos]⟩

/-- Relative quantitative bound for $\Delta_k$ on every gap $p_{k+1} - p_k = h \ge 2$:
there exists $C > 0$ such that
$\left|\frac{\Delta_k}{(C_2 h / 2)(p_k / (\ln p_k)^2)} - 1\right| \le \frac{C}{\ln p_k}$. -/
theorem exists_abs_deltaTwoResidue_div_sub_one_le {h : ℕ} (hh : 2 ≤ h) :
    ∃ C > 0, ∀ k : ℕ, Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h →
      |deltaTwoResidue k /
          (twoResidueConst * (h : ℝ) / 2 *
            ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)) - 1| ≤
        C / Real.log (Nat.nth Nat.Prime k : ℝ) := by
  obtain ⟨C, _, hC⟩ := exists_abs_deltaTwoResidue_sub_le hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  refine ⟨2 * C / (twoResidueConst * (h : ℝ)),
    div_pos (by positivity) (mul_pos twoResidueConst_pos hh_pos), fun k hgap ↦ ?_⟩
  obtain ⟨hp_pos, hlog_pos, hM_pos⟩ := gap_main_term_pos hh hgap
  let M : ℝ := twoResidueConst * (h : ℝ) / 2 *
    ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)
  have hM_ne : M ≠ 0 := hM_pos.ne'
  rw [show deltaTwoResidue k / M - 1 = (deltaTwoResidue k - M) / M by field_simp,
    abs_div, abs_of_pos hM_pos]
  calc |deltaTwoResidue k - M| / M
      ≤ (C * ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 3)) / M :=
        div_le_div_of_nonneg_right (hC k hgap) hM_pos.le
    _ = (2 * C / (twoResidueConst * (h : ℝ))) / Real.log (Nat.nth Nat.Prime k : ℝ) := by
        dsimp only [M]
        have hp_ne : (Nat.nth Nat.Prime k : ℝ) ≠ 0 := hp_pos.ne'
        have hlog_ne : Real.log (Nat.nth Nat.Prime k : ℝ) ≠ 0 := hlog_pos.ne'
        have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
        have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
        field_simp

private lemma neBot_atTop_inf_principal_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    (atTop ⊓ Filter.principal S).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  rw [Filter.mem_atTop_sets] at hU
  obtain ⟨a, ha⟩ := hU
  obtain ⟨b, hbS, hba⟩ := hS.exists_gt a
  exact ⟨b, ha b hba.le, hbS⟩

/-- **Main telescoping difference theorem**: if there are infinitely many $k$ with
$p_{k+1} - p_k = h \ge 2$, then along `atTop ⊓ Filter.principal {k | p_{k+1} - p_k = h}` (which
is non-trivial by `NeBot`),
$\Delta_k = \frac{C_2 h}{2} \frac{p_k}{(\ln p_k)^2} [1 + O(1 / \ln p_k)]$, where
$C_2$ is `Papers.arxiv_2501_15707.twoResidueConst`. -/
theorem deltaTwoResidue_asymptotic_of_infinite_gap {h : ℕ} (hh : 2 ≤ h)
    (hInf : {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}.Infinite) :
    (atTop ⊓ Filter.principal
        {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}).NeBot ∧
      ∃ err : ℕ → ℝ,
        (err =O[atTop ⊓ Filter.principal
            {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}]
          fun k : ℕ ↦ 1 / Real.log (Nat.nth Nat.Prime k : ℝ)) ∧
          ∀ᶠ k : ℕ in atTop ⊓ Filter.principal
              {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h},
            deltaTwoResidue k =
              twoResidueConst * (h : ℝ) / 2 *
                ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) *
                (1 + err k) := by
  refine ⟨neBot_atTop_inf_principal_of_infinite hInf, ?_⟩
  obtain ⟨C, _, hC⟩ := exists_abs_deltaTwoResidue_div_sub_one_le hh
  let err : ℕ → ℝ := fun k ↦
    deltaTwoResidue k /
      (twoResidueConst * (h : ℝ) / 2 *
        ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)) - 1
  refine ⟨err, ?_, ?_⟩
  · refine IsBigO.of_bound C ?_
    rw [eventually_inf_principal]
    filter_upwards with k hgap
    obtain ⟨_, hlog_pos, _⟩ := gap_main_term_pos hh hgap
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hlog_pos), mul_one_div]
    exact hC k hgap
  · rw [eventually_inf_principal]
    filter_upwards with k hgap
    obtain ⟨_, _, hM_pos⟩ := gap_main_term_pos hh hgap
    have hM_ne : twoResidueConst * (h : ℝ) / 2 *
        ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) ≠ 0 := hM_pos.ne'
    have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
    dsimp only [err]
    field_simp
    ring

/-- Limit form of `Papers.arxiv_2501_15707.deltaTwoResidue_asymptotic_of_infinite_gap` along
infinite fixed
prime gaps $p_{k+1} - p_k = h \ge 2$. -/
theorem tendsto_deltaTwoResidue_div_of_infinite_gap {h : ℕ} (hh : 2 ≤ h)
    (hInf : {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}.Infinite) :
    (atTop ⊓ Filter.principal
        {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}).NeBot ∧
      Tendsto
        (fun k : ℕ ↦
          deltaTwoResidue k /
            (twoResidueConst * (h : ℝ) / 2 *
              ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)))
        (atTop ⊓ Filter.principal
          {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h})
        (𝓝 1) := by
  let S : Set ℕ := {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}
  obtain ⟨hne, err, herr, heq⟩ := deltaTwoResidue_asymptotic_of_infinite_gap hh hInf
  refine ⟨hne, ?_⟩
  have hp_tend : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ))
      (atTop ⊓ Filter.principal S) atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).mono_left inf_le_left
  have hinv_tend : Tendsto (fun k : ℕ ↦ 1 / Real.log (Nat.nth Nat.Prime k : ℝ))
      (atTop ⊓ Filter.principal S) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).comp hp_tend
  have herr_tend : Tendsto (fun k : ℕ ↦ 1 + err k) (atTop ⊓ Filter.principal S) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (herr.trans_tendsto hinv_tend)
  refine herr_tend.congr' ?_
  filter_upwards [heq, (eventually_inf_principal.mpr (Eventually.of_forall fun _ hmem ↦ hmem))] with
    k hk hgap
  obtain ⟨_, _, hM_pos⟩ := gap_main_term_pos hh hgap
  have hM_ne : twoResidueConst * (h : ℝ) / 2 *
      ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) ≠ 0 := hM_pos.ne'
  have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
  rw [hk]
  field_simp

/-- For any gap $h \ge 2$ with infinitely many $k$ satisfying $p_{k+1} - p_k = h$,
`Papers.arxiv_2501_15707.deltaTwoResidue` does not satisfy the $[1 + O(1 / \ln p_k)]$ telescoping
asymptotic along $\{k \mid p_{k+1} - p_k = h\}$ when `Papers.arxiv_2501_15707.twoResidueConst` is
replaced by `Papers.arxiv_2501_15707.claimedTwoResidueConst`. -/
theorem not_deltaTwoResidue_asymptotic_claimedConst {h : ℕ} (hh : 2 ≤ h)
    (hInf : {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}.Infinite) :
    ¬ ∃ err : ℕ → ℝ,
        (err =O[atTop ⊓ Filter.principal
            {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}]
          fun k : ℕ ↦ 1 / Real.log (Nat.nth Nat.Prime k : ℝ)) ∧
          ∀ᶠ k : ℕ in atTop ⊓ Filter.principal
              {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h},
            deltaTwoResidue k =
              claimedTwoResidueConst * (h : ℝ) / 2 *
                ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2) *
                (1 + err k) := by
  rintro ⟨err, herr, heq⟩
  let S : Set ℕ := {k : ℕ | Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = h}
  obtain ⟨hne, htrue⟩ := tendsto_deltaTwoResidue_div_of_infinite_gap hh hInf
  have hp_tend : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ))
      (atTop ⊓ Filter.principal S) atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).mono_left inf_le_left
  have hinv_tend : Tendsto (fun k : ℕ ↦ 1 / Real.log (Nat.nth Nat.Prime k : ℝ))
      (atTop ⊓ Filter.principal S) (𝓝 0) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).comp hp_tend
  have herr_tend : Tendsto (fun k : ℕ ↦ 1 + err k) (atTop ⊓ Filter.principal S) (𝓝 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (herr.trans_tendsto hinv_tend)
  have hrhs_tend :
      Tendsto (fun k : ℕ ↦ (claimedTwoResidueConst / twoResidueConst) * (1 + err k))
        (atTop ⊓ Filter.principal S) (𝓝 (claimedTwoResidueConst / twoResidueConst)) := by
    simpa only [mul_one] using
      (tendsto_const_nhds (x := claimedTwoResidueConst / twoResidueConst)).mul herr_tend
  have hclaim_tend :
      Tendsto
        (fun k : ℕ ↦
          deltaTwoResidue k /
            (twoResidueConst * (h : ℝ) / 2 *
              ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)))
        (atTop ⊓ Filter.principal S) (𝓝 (claimedTwoResidueConst / twoResidueConst)) := by
    refine hrhs_tend.congr' ?_
    filter_upwards [heq, (eventually_inf_principal.mpr (Eventually.of_forall fun _ hmem ↦ hmem))]
      with k hk hgap
    obtain ⟨hp_pos, hlog_pos, _⟩ := gap_main_term_pos hh hgap
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
    have hp_ne : (Nat.nth Nat.Prime k : ℝ) ≠ 0 := hp_pos.ne'
    have hlog_ne : Real.log (Nat.nth Nat.Prime k : ℝ) ≠ 0 := hlog_pos.ne'
    have hh_ne : (h : ℝ) ≠ 0 := hh_pos.ne'
    rw [hk]
    field_simp
  have huniq : (1 : ℝ) = claimedTwoResidueConst / twoResidueConst :=
    tendsto_nhds_unique htrue hclaim_tend
  have heq_const : twoResidueConst = claimedTwoResidueConst :=
    ((div_eq_one_iff_eq twoResidueConst_ne_zero).mp huniq.symm).symm
  exact twoResidueConst_lt_claimedTwoResidueConst.ne heq_const

end DeltaTelescoping

/-! ### Comparison to Average Gap (Remark 2) -/

section AverageGapComparison

/-- Exact $\ln x$ ratio comparison between the fixed-gap main term
$\frac{C_2 h}{2} \frac{x}{(\ln x)^2}$ and the average-gap main term
$\frac{C_2}{2} \frac{x}{\ln x}$: their quotient times $\ln x$ tends to $h$. -/
theorem tendsto_fixedGap_div_avgGap_mul_log (h : ℕ) :
    Tendsto
      (fun x : ℝ ↦
        (twoResidueConst * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)) /
          (twoResidueConst / 2 * (x / Real.log x)) * Real.log x)
      atTop (𝓝 (h : ℝ)) := by
  refine (tendsto_const_nhds (x := (h : ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hx_ne : x ≠ 0 := hx_pos.ne'
  have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
  have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
  field_simp

/-- The fixed-gap main term is strictly lower order than the average-gap main term as
$x \to \infty$:
$\frac{C_2 h}{2} \frac{x}{(\ln x)^2} = o\bigl(\frac{C_2}{2} \frac{x}{\ln x}\bigr)$. -/
theorem fixedGap_div_avgGap_isLittleO (h : ℕ) :
    (fun x : ℝ ↦ twoResidueConst * (h : ℝ) / 2 * (x / (Real.log x) ^ 2)) =o[atTop]
      fun x : ℝ ↦ twoResidueConst / 2 * (x / Real.log x) := by
  rw [isLittleO_iff_tendsto']
  · have hinv : Tendsto (fun x : ℝ ↦ (h : ℝ) / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
    have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
    field_simp
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx1 hzero
    have hx_pos : 0 < x := zero_lt_one.trans hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hpos : 0 < twoResidueConst / 2 * (x / Real.log x) :=
      mul_pos (half_pos twoResidueConst_pos) (div_pos hx_pos hlog_pos)
    exact (hpos.ne' hzero).elim

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]
    ring
  linarith

private lemma log_le_self_div_two_of_ge_sixteen {x : ℝ} (hx : 16 ≤ x) :
    Real.log x ≤ x / 2 := by
  have hx_pos : 0 < x := by linarith
  have hlog := log_le_two_mul_sqrt hx_pos
  have hsqrt16 : (4 : ℝ) = Real.sqrt 16 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs_ge4 : 4 ≤ Real.sqrt x := hsqrt16 ▸ Real.sqrt_le_sqrt hx
  have hs_sq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
  nlinarith

private lemma tendsto_log_div_self_atTop : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have hbd : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 (b ^ 2), fun x hx ↦ ?_⟩
      have hx_b : b ^ 2 ≤ x := (le_max_right 0 (b ^ 2)).trans hx
      rcases le_or_gt b 0 with hb | hb
      · exact hb.trans (Real.sqrt_nonneg x)
      · calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
          _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hx_b
    exact tendsto_const_nhds.div_atTop hsqrt
  refine squeeze_zero' ?_ ?_ hbd
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hlog := log_le_two_mul_sqrt hx
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right hlog hx.le
      _ = (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx.le]
      _ = 2 / Real.sqrt x := by
          have hs_ne : Real.sqrt x ≠ 0 := hs_pos.ne'
          field_simp

/-- Average-gap discrete-difference asymptotic on `mainApprox`:
$\widetilde{R}_2(x + \ln x) - \widetilde{R}_2(x)$ is asymptotic to
$\frac{C_2}{2} \frac{x}{\ln x}$ as $x \to \infty$. -/
theorem tendsto_mainApprox_two_add_log_sub_div :
    Tendsto
      (fun x : ℝ ↦
        (mainApprox 2 (x + Real.log x) - mainApprox 2 x) /
          (twoResidueConst / 2 * (x / Real.log x)))
      atTop (𝓝 1) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_abs_inv_rpow_log_add_sub_le zero_lt_two
  have herr_tend :
      Tendsto
        (fun x : ℝ ↦
          (mainApprox 2 (x + Real.log x) - mainApprox 2 x) /
            (twoResidueConst / 2 * (x / Real.log x)) - 1)
        atTop (𝓝 0) := by
    let K : ℝ := (3 * C₁ + 4) / 2
    have hbd_tend : Tendsto (fun x : ℝ ↦ K / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_tend
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx3
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogxh_pos : 0 < Real.log (x + Real.log x) := Real.log_pos (by linarith)
    have hlog_le : Real.log x ≤ Real.log (x + Real.log x) :=
      Real.log_le_log hx_pos (by linarith)
    have hM_pos : 0 < twoResidueConst / 2 * (x / Real.log x) :=
      mul_pos (half_pos twoResidueConst_pos) (div_pos hx_pos hlog_pos)
    have hinv_diff := hC₁ x hx3 (Real.log x) hlog_pos.le
    have h23 : (Real.log x) ^ ((2 : ℝ) + 1) = (Real.log x) ^ 3 := by
      rw [show (2 : ℝ) + 1 = (3 : ℝ) by norm_num, Real.rpow_ofNat]
    rw [h23] at hinv_diff
    have hinv_diff' :
        |(Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)| ≤
          C₁ / (x * (Real.log x) ^ 2) := by
      calc |(Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)|
          ≤ C₁ * Real.log x / (x * (Real.log x) ^ 3) := hinv_diff
        _ = C₁ / (x * (Real.log x) ^ 2) := by
            have hx_ne : x ≠ 0 := hx_pos.ne'
            have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
            field_simp
    have hsplit :
        mainApprox 2 (x + Real.log x) - mainApprox 2 x -
            twoResidueConst / 2 * (x / Real.log x) =
          (twoResidueConst / 4) *
            (x ^ 2 * ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)) +
              2 * Real.log x * x *
                ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)) +
              (Real.log x) ^ 2 * (Real.log (x + Real.log x)) ^ (-2 : ℝ)) := by
      have hp1 :
          (Real.log (x + Real.log x)) ^ (-2 : ℝ) = ((Real.log (x + Real.log x)) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlogxh_pos.le,
          Real.rpow_natCast]
      have hp2 : (Real.log x) ^ (-2 : ℝ) = ((Real.log x) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlog_pos.le,
          Real.rpow_natCast]
      rw [mainApprox_two_eq, mainApprox_two_eq, ← twoResidueConst_def, hp1, hp2]
      have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
      have hlogxh_ne : Real.log (x + Real.log x) ≠ 0 := hlogxh_pos.ne'
      have hx_ne : x ≠ 0 := hx_pos.ne'
      have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
      field_simp
      ring
    have h1 : |x ^ 2 * ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ))| ≤
        C₁ * (x / (Real.log x) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
      calc x ^ 2 * |(Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)|
          ≤ x ^ 2 * (C₁ / (x * (Real.log x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv_diff' (sq_nonneg x)
        _ = C₁ * (x / (Real.log x) ^ 2) := by
            have hx_ne : x ≠ 0 := hx_pos.ne'
            field_simp
    have h2 :
        |2 * Real.log x * x *
            ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ))| ≤
          2 * C₁ * (x / (Real.log x) ^ 2) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hlog_le_x : Real.log x ≤ x := Real.log_le_self hx_pos.le
      calc 2 * Real.log x * x *
              |(Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)|
          ≤ 2 * Real.log x * x * (C₁ / (x * (Real.log x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hinv_diff' (by positivity)
        _ = 2 * C₁ / Real.log x := by
            have hx_ne : x ≠ 0 := hx_pos.ne'
            have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
            field_simp
        _ ≤ 2 * C₁ * (x / (Real.log x) ^ 2) := by
            have h1_le : 1 ≤ x / Real.log x := (one_le_div hlog_pos).mpr hlog_le_x
            have hdiv : 2 * C₁ / Real.log x = (2 * C₁ / Real.log x) * 1 := (mul_one _).symm
            calc 2 * C₁ / Real.log x = (2 * C₁ / Real.log x) * 1 := hdiv
              _ ≤ (2 * C₁ / Real.log x) * (x / Real.log x) :=
                  mul_le_mul_of_nonneg_left h1_le (by positivity)
              _ = 2 * C₁ * (x / (Real.log x) ^ 2) := by ring
    have h3 : |(Real.log x) ^ 2 * (Real.log (x + Real.log x)) ^ (-2 : ℝ)| ≤
        4 * (x / (Real.log x) ^ 2) := by
      have hpos_rpow : 0 < (Real.log (x + Real.log x)) ^ (-2 : ℝ) :=
        Real.rpow_pos_of_pos hlogxh_pos (-2)
      have hrpow_le : (Real.log (x + Real.log x)) ^ (-2 : ℝ) ≤ (Real.log x) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hlogxh_pos.le, Real.rpow_neg hlog_pos.le, Real.rpow_ofNat,
          Real.rpow_ofNat]
        exact inv_anti₀ (sq_pos_of_pos hlog_pos) (sq_le_sq' (by linarith) hlog_le)
      have hsq_le : (Real.log x) ^ 2 ≤ 4 * x := by
        have hs := log_le_two_mul_sqrt hx_pos
        have hsq1 : (Real.log x) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg x]) hs
        linarith [Real.mul_self_sqrt hx_pos.le, show (2 * Real.sqrt x) ^ 2 =
          4 * (Real.sqrt x * Real.sqrt x) by ring]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos hpos_rpow]
      calc (Real.log x) ^ 2 * (Real.log (x + Real.log x)) ^ (-2 : ℝ)
          ≤ (Real.log x) ^ 2 * (Real.log x) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)
        _ = 1 := by
            rw [Real.rpow_neg hlog_pos.le, Real.rpow_ofNat]
            have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
            field_simp
        _ ≤ 4 * (x / (Real.log x) ^ 2) := by
            rw [show 4 * (x / (Real.log x) ^ 2) = (4 * x) / (Real.log x) ^ 2 by ring]
            exact (one_le_div (sq_pos_of_pos hlog_pos)).mpr hsq_le
    have htri :
        |mainApprox 2 (x + Real.log x) - mainApprox 2 x -
            twoResidueConst / 2 * (x / Real.log x)| ≤
          (twoResidueConst / 4) * ((3 * C₁ + 4) * (x / (Real.log x) ^ 2)) := by
      rw [hsplit, abs_mul, abs_of_pos (by positivity [twoResidueConst_pos])]
      have hab :
          |x ^ 2 * ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)) +
              2 * Real.log x * x *
                ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)) +
              (Real.log x) ^ 2 * (Real.log (x + Real.log x)) ^ (-2 : ℝ)| ≤
            (3 * C₁ + 4) * (x / (Real.log x) ^ 2) := by
        have htr1 := abs_add_le
          (x ^ 2 * ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)) +
            2 * Real.log x * x *
              ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)))
          ((Real.log x) ^ 2 * (Real.log (x + Real.log x)) ^ (-2 : ℝ))
        have htr2 := abs_add_le
          (x ^ 2 * ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)))
          (2 * Real.log x * x *
            ((Real.log (x + Real.log x)) ^ (-2 : ℝ) - (Real.log x) ^ (-2 : ℝ)))
        linarith
      exact mul_le_mul_of_nonneg_left hab (by positivity [twoResidueConst_pos])
    have hsub_eq :
        (mainApprox 2 (x + Real.log x) - mainApprox 2 x) /
            (twoResidueConst / 2 * (x / Real.log x)) - 1 =
          (mainApprox 2 (x + Real.log x) - mainApprox 2 x -
            twoResidueConst / 2 * (x / Real.log x)) /
            (twoResidueConst / 2 * (x / Real.log x)) := by
      have hM_ne : twoResidueConst / 2 * (x / Real.log x) ≠ 0 := hM_pos.ne'
      have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
      field_simp
    rw [sub_zero, Real.norm_eq_abs, hsub_eq, abs_div, abs_of_pos hM_pos]
    calc |mainApprox 2 (x + Real.log x) - mainApprox 2 x -
            twoResidueConst / 2 * (x / Real.log x)| /
          (twoResidueConst / 2 * (x / Real.log x))
        ≤ ((twoResidueConst / 4) * ((3 * C₁ + 4) * (x / (Real.log x) ^ 2))) /
            (twoResidueConst / 2 * (x / Real.log x)) :=
          div_le_div_of_nonneg_right htri hM_pos.le
      _ = K / Real.log x := by
          dsimp only [K]
          have hx_ne : x ≠ 0 := hx_pos.ne'
          have hlog_ne : Real.log x ≠ 0 := hlog_pos.ne'
          have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
          field_simp
          ring
  simpa using herr_tend.add_const 1

/-- Conditional average-gap asymptotic for `deltaTwoResidue`: along any filter `F ≤ atTop` where
the prime gap satisfies $p_{k+1} - p_k \sim \ln p_k$, the telescoping difference $\Delta_k$ is
asymptotic to $\frac{C_2}{2} \frac{p_k}{\ln p_k}$. -/
theorem tendsto_deltaTwoResidue_div_avgGap_of_tendsto_gap {F : Filter ℕ} (hF : F ≤ atTop)
    (hgap : Tendsto (fun k : ℕ ↦
      ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
        Real.log (Nat.nth Nat.Prime k : ℝ)) F (𝓝 1)) :
    Tendsto
      (fun k : ℕ ↦
        deltaTwoResidue k /
          (twoResidueConst / 2 * ((Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ))))
      F (𝓝 1) := by
  obtain ⟨M, hM_pos, hM⟩ := strictMertensProd_sq_le_div_rpow_log zero_lt_two
  have hp_atTop : Tendsto (fun k : ℕ ↦ (Nat.nth Nat.Prime k : ℝ)) F atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop).mono_left hF
  have hlogp_atTop : Tendsto (fun k : ℕ ↦ Real.log (Nat.nth Nat.Prime k : ℝ)) F atTop :=
    Real.tendsto_log_atTop.comp hp_atTop
  have hev_p1 : ∀ᶠ k : ℕ in F, 1 ≤ k := hF (eventually_ge_atTop 1)
  have hev_p16 : ∀ᶠ k : ℕ in F, (16 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) :=
    hp_atTop (eventually_ge_atTop (16 : ℝ))
  have hev_p : ∀ᶠ k : ℕ in F, 1 ≤ k ∧ (16 : ℝ) ≤ (Nat.nth Nat.Prime k : ℝ) :=
    hev_p1.and hev_p16
  have hev_lo : ∀ᶠ k : ℕ in F,
      (1 / 2 : ℝ) ≤ ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
        Real.log (Nat.nth Nat.Prime k : ℝ) :=
    hgap (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hev_hi : ∀ᶠ k : ℕ in F,
      ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
        Real.log (Nat.nth Nat.Prime k : ℝ) ≤ 3 / 2 :=
    hgap (Iic_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
  have hev_gap : ∀ᶠ k : ℕ in F,
      (1 / 2 : ℝ) ≤ ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
        Real.log (Nat.nth Nat.Prime k : ℝ) ∧
      ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
        Real.log (Nat.nth Nat.Prime k : ℝ) ≤ 3 / 2 :=
    hev_lo.and hev_hi
  have hev_log_big : ∀ᶠ k : ℕ in F, 4 ≤ Real.log (Nat.nth Nat.Prime k : ℝ) :=
    hlogp_atTop (eventually_ge_atTop (4 : ℝ))
  have hmain_tend :
      Tendsto (fun k : ℕ ↦
        ((((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 - (Nat.nth Nat.Prime k : ℝ) ^ 2) *
            twoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2)) /
          (twoResidueConst / 2 *
            ((Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ))))) F (𝓝 1) := by
    have hp_prod_tend :
        Tendsto (fun k : ℕ ↦
          twoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2) *
            (Real.log ((Nat.nth Nat.Prime k : ℝ) ^ 2)) ^ 2) F (𝓝 twoResidueConst) :=
      tendsto_twoResidueProd_mul_log_sq.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hp_atTop)
    have hP_scaled :
        Tendsto (fun k : ℕ ↦
          twoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2) *
            (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2 / (twoResidueConst / 4)) F (𝓝 1) := by
      have hc4_ne : twoResidueConst / 4 ≠ 0 := by positivity [twoResidueConst_pos]
      have hdiv : Tendsto (fun k : ℕ ↦
          (twoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2) *
            (Real.log ((Nat.nth Nat.Prime k : ℝ) ^ 2)) ^ 2) / 4 / (twoResidueConst / 4))
          F (𝓝 (twoResidueConst / 4 / (twoResidueConst / 4))) :=
        (hp_prod_tend.div_const 4).div_const (twoResidueConst / 4)
      rw [div_self hc4_ne] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hev_p] with k ⟨_, _⟩
      have hlog_sq : Real.log ((Nat.nth Nat.Prime k : ℝ) ^ 2) =
          2 * Real.log (Nat.nth Nat.Prime k : ℝ) := by
        rw [Real.log_pow]
        norm_num
      rw [hlog_sq]
      ring
    have hgap_fac :
        Tendsto (fun k : ℕ ↦
          (((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
            Real.log (Nat.nth Nat.Prime k : ℝ)) *
          (1 + ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
            (2 * (Nat.nth Nat.Prime k : ℝ)))) F (𝓝 (1 * (1 + 0))) := by
      have hratio_zero :
          Tendsto (fun k : ℕ ↦
            ((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
              (2 * (Nat.nth Nat.Prime k : ℝ))) F (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦
            (((Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k : ℕ) : ℝ) /
              Real.log (Nat.nth Nat.Prime k : ℝ)) *
            (Real.log (Nat.nth Nat.Prime k : ℝ) / (2 * (Nat.nth Nat.Prime k : ℝ)))) F
            (𝓝 (1 * 0)) := by
          have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / (2 * x)) atTop (𝓝 0) := by
            have hfun : (fun x : ℝ ↦ Real.log x / (2 * x)) = fun x ↦ (Real.log x / x) / 2 := by
              funext x
              ring
            rw [hfun]
            simpa only [zero_div] using tendsto_log_div_self_atTop.div_const 2
          exact hgap.mul (hlog_div.comp hp_atTop)
        rw [mul_zero] at h0
        refine h0.congr' ?_
        filter_upwards [hev_p] with k ⟨_, hp16⟩
        have hlog_ne : Real.log (Nat.nth Nat.Prime k : ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
        field_simp
      exact hgap.mul (tendsto_const_nhds.add hratio_zero)
    rw [show (1 : ℝ) * (1 + 0) = 1 by ring] at hgap_fac
    simpa only [mul_one] using (hgap_fac.mul hP_scaled).congr' (by
      filter_upwards [hev_p, hev_gap] with k ⟨_, hp16⟩ ⟨_, _⟩
      set p : ℕ := Nat.nth Nat.Prime k
      set q : ℕ := Nat.nth Nat.Prime (k + 1)
      have hp_lt_q : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      have hgap_cast : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hp_lt_q.le
      have hq_sub : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 =
          2 * ((q : ℝ) - (p : ℝ)) * (p : ℝ) + ((q : ℝ) - (p : ℝ)) ^ 2 := by ring
      rw [hgap_cast, hq_sub]
      have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hlog_ne : Real.log (p : ℝ) ≠ 0 := hlog_pos.ne'
      have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
      field_simp
      ring)
  have htail_tend :
      Tendsto (fun k : ℕ ↦
        ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2 *
            (twoResidueProd ((Nat.nth Nat.Prime (k + 1) : ℝ) ^ 2) -
              twoResidueProd ((Nat.nth Nat.Prime k : ℝ) ^ 2))) /
          (twoResidueConst / 2 *
            ((Nat.nth Nat.Prime k : ℝ) / Real.log (Nat.nth Nat.Prime k : ℝ)))) F (𝓝 0) := by
    let B : ℝ := 4 * (81 / 16 : ℝ) * M * (3 * Real.pi + 4) * (9 / 2 : ℝ) / twoResidueConst
    have hbd_tend : Tendsto (fun k : ℕ ↦ B / Real.log (Nat.nth Nat.Prime k : ℝ)) F (𝓝 0) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).comp hp_atTop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_tend
    filter_upwards [hev_p, hev_gap, hev_log_big] with k ⟨hk1, hp16⟩ ⟨hlo, hhi⟩ hlog4
    set p : ℕ := Nat.nth Nat.Prime k
    set q : ℕ := Nat.nth Nat.Prime (k + 1)
    have hlog_half : Real.log (p : ℝ) ≤ (p : ℝ) / 2 := log_le_self_div_two_of_ge_sixteen hp16
    have hp_lt_q : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self k)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hgap_cast : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hp_lt_q.le
    have hlo_diff : 1 / 2 * Real.log (p : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
      rw [← hgap_cast]
      exact (le_div_iff₀ hlog_pos).mp hlo
    have hhi_diff : (q : ℝ) - (p : ℝ) ≤ 3 / 2 * Real.log (p : ℝ) := by
      rw [← hgap_cast]
      exact (div_le_iff₀ hlog_pos).mp hhi
    have hh_ge2 : 2 ≤ (q : ℝ) - (p : ℝ) := by linarith
    have hq_le : (q : ℝ) ≤ 7 / 4 * (p : ℝ) := by linarith
    have hdiff_ge2 : 2 ≤ ((q ^ 2 : ℕ) : ℝ) - ((p ^ 2 : ℕ) : ℝ) := by
      push_cast
      have h1 : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = ((q : ℝ) - (p : ℝ)) * ((q : ℝ) + (p : ℝ)) := by ring
      nlinarith
    have hcard_eq :
        (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) =
          (Nat.primeCounting (q ^ 2) : ℝ) - (Nat.primeCounting (p ^ 2) : ℝ) := by
      have hsub : Nat.primesLE (p ^ 2) ⊆ Nat.primesLE (q ^ 2) :=
        Nat.primesLE_mono (Nat.pow_le_pow_left hp_lt_q.le 2)
      have hset : (Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime =
          Nat.primesLE (q ^ 2) \ Nat.primesLE (p ^ 2) := by
        ext r
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE,
          Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hr1, hr2⟩, hrp⟩
          exact ⟨⟨hr2, hrp⟩, fun ⟨hr3, _⟩ ↦ by omega⟩
        · rintro ⟨⟨hr2, hrp⟩, hrnot⟩
          have hr1 : p ^ 2 < r := by
            by_contra! hle
            exact hrnot ⟨hle, hrp⟩
          exact ⟨⟨hr1, hr2⟩, hrp⟩
      rw [hset, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub),
        Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    have hbt := primeCounting_floor_sub_le_brunTitchmarsh (a := ((p ^ 2 : ℕ) : ℝ))
      (b := ((q ^ 2 : ℕ) : ℝ)) (Nat.cast_nonneg _) hdiff_ge2
    rw [Nat.floor_natCast, Nat.floor_natCast] at hbt
    push_cast at hbt
    rw [← hcard_eq] at hbt
    have hdiff_le : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 ≤ (9 / 2 : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by
      have h1 : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = ((q : ℝ) - (p : ℝ)) * ((q : ℝ) + (p : ℝ)) := by ring
      have h3 : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 ≤ (3 / 2 * Real.log (p : ℝ)) * (3 * (p : ℝ)) := by
        rw [h1]
        exact mul_le_mul hhi_diff (by linarith) (by linarith) (by positivity)
      linarith
    have hlog_diff : Real.log (p : ℝ) ≤ Real.log ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) :=
      Real.log_le_log hp_pos (by
        have h1 : (q : ℝ) ^ 2 - (p : ℝ) ^ 2 = ((q : ℝ) - (p : ℝ)) * ((q : ℝ) + (p : ℝ)) := by ring
        nlinarith)
    have hcard_le :
        (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) ≤
          (3 * Real.pi + 4) * (9 / 2 : ℝ) * (p : ℝ) := by
      have hpi : 0 ≤ 3 * Real.pi + 4 := by positivity [Real.pi_pos]
      calc (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ)
          ≤ (3 * Real.pi + 4) * ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) /
              Real.log ((q : ℝ) ^ 2 - (p : ℝ) ^ 2) := hbt
        _ ≤ (3 * Real.pi + 4) * ((9 / 2 : ℝ) * (p : ℝ) * Real.log (p : ℝ)) / Real.log (p : ℝ) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hdiff_le hpi) hlog_pos hlog_diff
        _ = (3 * Real.pi + 4) * (9 / 2 : ℝ) * (p : ℝ) := by
            have hlog_ne : Real.log (p : ℝ) ≠ 0 := hlog_pos.ne'
            field_simp
    have h2_lt_sq : (2 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hinc := abs_strictMertensProd_sq_succ_sub_le zero_le_two h2_lt_sq
    have hP_le : twoResidueProd ((p : ℝ) ^ 2) ≤ M / (Real.log (p : ℝ)) ^ 2 := by
      have h := hM k hk1
      simpa only [twoResidueProd_apply, Real.rpow_two] using h
    have hM_den_pos : 0 < twoResidueConst / 2 * ((p : ℝ) / Real.log (p : ℝ)) :=
      mul_pos (half_pos twoResidueConst_pos) (div_pos hp_pos hlog_pos)
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_of_pos hM_den_pos, abs_mul,
      abs_of_nonneg (sq_nonneg (q : ℝ))]
    have hq_sq_le : (q : ℝ) ^ 2 ≤ (9 / 4 : ℝ) ^ 2 * (p : ℝ) ^ 2 := by nlinarith
    have hcard_nn : 0 ≤ (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
    have hP_nn : 0 ≤ twoResidueProd ((p : ℝ) ^ 2) := (twoResidueProd_pos _).le
    have hinner_nn : 0 ≤ (((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) * (2 / (p : ℝ) ^ 2) :=
      mul_nonneg hcard_nn (div_nonneg zero_le_two (sq_nonneg _))
    have hpi_nn : 0 ≤ 3 * Real.pi + 4 := by positivity [Real.pi_pos]
    have hfac_le :
        twoResidueProd ((p : ℝ) ^ 2) *
            ((((Ioc (p ^ 2) (q ^ 2)).filter Nat.Prime).card : ℝ) * (2 / (p : ℝ) ^ 2)) ≤
          (M / (Real.log (p : ℝ)) ^ 2) *
            (((3 * Real.pi + 4) * (9 / 2 : ℝ) * (p : ℝ)) * (2 / (p : ℝ) ^ 2)) :=
      mul_le_mul hP_le (mul_le_mul_of_nonneg_right hcard_le (div_nonneg zero_le_two (sq_nonneg _)))
        hinner_nn (div_nonneg hM_pos.le (sq_nonneg _))
    have hnum_le :
        (q : ℝ) ^ 2 * |twoResidueProd ((q : ℝ) ^ 2) - twoResidueProd ((p : ℝ) ^ 2)| ≤
          ((9 / 4 : ℝ) ^ 2 * (p : ℝ) ^ 2) *
            ((M / (Real.log (p : ℝ)) ^ 2) *
              (((3 * Real.pi + 4) * (9 / 2 : ℝ) * (p : ℝ)) * (2 / (p : ℝ) ^ 2))) := by
      rw [twoResidueProd_apply, twoResidueProd_apply]
      refine mul_le_mul hq_sq_le (hinc.trans hfac_le) (abs_nonneg _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    calc (q : ℝ) ^ 2 * |twoResidueProd ((q : ℝ) ^ 2) - twoResidueProd ((p : ℝ) ^ 2)| /
            (twoResidueConst / 2 * ((p : ℝ) / Real.log (p : ℝ)))
        ≤ (((9 / 4 : ℝ) ^ 2 * (p : ℝ) ^ 2) *
              ((M / (Real.log (p : ℝ)) ^ 2) *
                (((3 * Real.pi + 4) * (9 / 2 : ℝ) * (p : ℝ)) * (2 / (p : ℝ) ^ 2)))) /
            (twoResidueConst / 2 * ((p : ℝ) / Real.log (p : ℝ))) :=
          div_le_div_of_nonneg_right hnum_le hM_den_pos.le
      _ = B / Real.log (p : ℝ) := by
          dsimp only [B]
          have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
          have hlog_ne : Real.log (p : ℝ) ≠ 0 := hlog_pos.ne'
          have hc_ne : twoResidueConst ≠ 0 := twoResidueConst_ne_zero
          field_simp
          ring
  simpa only [add_zero] using (hmain_tend.add htail_tend).congr' (by
    filter_upwards with k
    rw [deltaTwoResidue_eq]
    ring)

end AverageGapComparison

/-! ### Concrete Prime-Gap Non-Vacuity Witnesses -/

section PrimeGapWitnesses

private lemma nth_prime_eq_of_count {p k : ℕ} (hp : p.Prime)
    (hcnt : ((Finset.range p).filter Nat.Prime).card = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← Nat.count_eq_card_filter_range] at hcnt
  rw [← hcnt]
  exact Nat.nth_count hp

/-- Concrete twin-prime gap witness at $k = 1$: $p_2 - p_1 = 5 - 3 = 2$. -/
theorem nth_prime_gap_two_witness : Nat.nth Nat.Prime 2 - Nat.nth Nat.Prime 1 = 2 := by
  have hp1 : Nat.nth Nat.Prime 1 = 3 := nth_prime_eq_of_count (by decide) (by decide)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := nth_prime_eq_of_count (by decide) (by decide)
  rw [hp1, hp2]

/-- Concrete cousin-prime gap witness at $k = 3$: $p_4 - p_3 = 11 - 7 = 4$. -/
theorem nth_prime_gap_four_witness : Nat.nth Nat.Prime 4 - Nat.nth Nat.Prime 3 = 4 := by
  have hp3 : Nat.nth Nat.Prime 3 = 7 := nth_prime_eq_of_count (by decide) (by decide)
  have hp4 : Nat.nth Nat.Prime 4 = 11 := nth_prime_eq_of_count (by decide) (by decide)
  rw [hp3, hp4]

/-- Concrete prime-gap witness of size $6$ at $k = 8$: $p_9 - p_8 = 29 - 23 = 6$. -/
theorem nth_prime_gap_six_witness : Nat.nth Nat.Prime 9 - Nat.nth Nat.Prime 8 = 6 := by
  have hp8 : Nat.nth Nat.Prime 8 = 23 := nth_prime_eq_of_count (by decide) (by decide)
  have hp9 : Nat.nth Nat.Prime 9 = 29 := nth_prime_eq_of_count (by decide) (by decide)
  rw [hp8, hp9]

/-- Concrete prime-gap witness for the quantitative two-residue telescoping bound: there exist a
constant $C > 0$ and a prime index $k = 1$ with $p_{k+1} - p_k = 2 \ge 2$ satisfying the
$O(p_k / (\ln p_k)^3)$ remainder estimate for `Papers.arxiv_2501_15707.deltaTwoResidue`. -/
theorem exists_deltaTwoResidue_witness :
    ∃ C > 0, ∃ k : ℕ,
      Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k = 2 ∧
        |deltaTwoResidue k -
            twoResidueConst * (2 : ℝ) / 2 *
              ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 2)| ≤
          C * ((Nat.nth Nat.Prime k : ℝ) / (Real.log (Nat.nth Nat.Prime k : ℝ)) ^ 3) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_deltaTwoResidue_sub_le (h := 2) le_rfl
  exact ⟨C, hC_pos, 1, nth_prime_gap_two_witness, hC 1 nth_prime_gap_two_witness⟩

end PrimeGapWitnesses

end Papers.arxiv_2501_15707
