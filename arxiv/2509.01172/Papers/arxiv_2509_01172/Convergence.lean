module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Michal Yemini, and
   Hoi-To Wai, "Asynchronous and Stochastic Distributed Resource Allocation",
   arXiv:2509.01172 (v1), https://arxiv.org/abs/2509.01172. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2509_01172.WindowContraction

/-!
# Auxiliary Series Bound (Lemma 4), Main Convergence Theorem (Theorem 1), and Benchmark

This module proves Lemma 4 (`\label{lem:aux}`, Appendix A), the main $\mathcal{O}(1/t)$
second-moment convergence theorem for `Asyn-PD` (`\label{thm:asyn-spd}`, Theorem 1) across the
full step-size range $\gamma_1 \le 2 / (p\mu)$ with no auxiliary step-size variation or delay-ratio
hypotheses and parameterized by general dual norm bound $D_\Lambda$ (specializing to $D$ when
$0 \in \Lambda$), its explicit diminishing step-size specialization $\gamma_t = c_0 / (c_1 + t)$,
and a concrete intended-domain joint satisfiability witness modeled on Section IV
(`\label{sec:simu}`).

## Main declarations

* `aux_series_bound`: repaired Lemma 4 (`\label{lem:aux}`) bounding
  $\sum_{j=1}^k \gamma_j^{p+1} \prod_{\ell=j+1}^k (1 - \gamma_\ell a) \le (2/a) \gamma_k^p$.
* `step_window_var_of_ratio`, `step_delay_ratio_of_ratio`: derive the window step-size variation
  and delayed step-size ratio bounds directly from `Antitone`, $\gamma_1 \le 2/(p\mu)$, and the
  Theorem 1 step-size ratio condition.
* `window_unroll_bound`, `window_unroll_bound_two`: inductive unrolling of the $B$-step expected
  error contraction for $\gamma_1 \le 1/a$ and across the full $\gamma_1 \le 2/a$ range under
  strong-monotonicity iterate domination.
* `asynPD_convergence_window_multiple`, `asynPD_convergence`, and `_of_zero_mem` specializations:
  Theorem 1 (`\label{thm:asyn-spd}`) at complete window multiples `B ∣ k + 1` and arbitrary `k`.
* `diminishingStep`, `diminishingStep_satisfies_hypotheses`,
  `asynPD_convergence_diminishingStep`, `asynPD_convergence_diminishingStep_of_zero_mem`: explicit
  $\mathcal{O}(1/k)$ rate for $\gamma_t = c_0 / (c_1 + t)$.
* `section4_benchmark_joint_satisfiability`: intended-domain joint non-vacuity check on a
  concrete 5-worker distributed resource allocation instance modeled on Section IV.

## Source correspondence

* `\label{lem:aux}` (`main_cdc.tex` ll. 772–777): `aux_series_bound`.
* `\label{thm:asyn-spd}` (`main_cdc.tex` ll. 579–595, 691–715): `step_window_var_of_ratio`,
  `step_delay_ratio_of_ratio`, `window_unroll_bound_two`, `asynPD_convergence_window_multiple`,
  `asynPD_convergence`, `asynPD_convergence_diminishingStep`.
* `\label{sec:simu}` (`main_cdc.tex` ll. 740–748): `section4_benchmark_joint_satisfiability`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2509_01172

open Optimization

/-! ### Auxiliary Scalar Series Bound (Lemma 4, `\label{lem:aux}`) -/

section AuxiliaryLemma

/-- **Lemma 4 (`\label{lem:aux}`, repaired)**: for `a > 0`, `1 ≤ p`, and a positive non-increasing
sequence `γ : ℕ → ℝ` (`1`-indexed) with `γ 1 ≤ 1 / a`, `p = 1 ∨ γ 1 ≤ 1`, and
`γ (k - 1) ^ p / γ k ^ p ≤ 1 + (a / 2) * γ k ^ p` for all `k ≥ 2`, we have
`∑ j ∈ Icc 1 k, γ j ^ (p + 1) * ∏ l ∈ Icc (j + 1) k, (1 - γ l * a) ≤ (2 / a) * γ k ^ p`
for every `k ≥ 1`. -/
theorem aux_series_bound {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 ≤ p)
    {γ : ℕ → ℝ} (hγ_pos : ∀ k, 1 ≤ k → 0 < γ k)
    (hγ_anti : ∀ k l, 1 ≤ k → k ≤ l → γ l ≤ γ k)
    (hγ_top : γ 1 ≤ 1 / a) (hp1 : p = 1 ∨ γ 1 ≤ 1)
    (hγ_ratio : ∀ k, 2 ≤ k → γ (k - 1) ^ p / γ k ^ p ≤ 1 + (a / 2) * γ k ^ p)
    {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k,
        γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) k, (1 - γ l * a)) ≤
      (2 / a) * γ k ^ p := by
  have hγ_two : γ 1 ≤ 2 / a := hγ_top.trans (by gcongr; norm_num)
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceAdd]
    have h1 : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [h1, Finset.prod_empty, mul_one, pow_succ']
    exact mul_le_mul_of_nonneg_right hγ_two (pow_nonneg (hγ_pos 1 le_rfl).le p)
  | succ k hk ih =>
    have hsplit : (∑ j ∈ Finset.Icc 1 (k + 1),
          γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) (k + 1), (1 - γ l * a)) =
        (1 - γ (k + 1) * a) *
          (∑ j ∈ Finset.Icc 1 k,
            γ j ^ (p + 1) * ∏ l ∈ Finset.Icc (j + 1) k, (1 - γ l * a)) +
        γ (k + 1) ^ (p + 1) := by
      have h_icc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_not_mem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [h_icc, Finset.sum_insert h_not_mem, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j + 1 ≤ k + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
        have h_prod_icc : Finset.Icc (j + 1) (k + 1) =
            insert (k + 1) (Finset.Icc (j + 1) k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h_not_mem2 : k + 1 ∉ Finset.Icc (j + 1) k := by simp
        rw [h_prod_icc, Finset.prod_insert h_not_mem2]
        ring
      · have h_empty : Finset.Icc (k + 1 + 1) (k + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h_empty, Finset.prod_empty, mul_one]
    rw [hsplit]
    have hgk1_pos : 0 < γ (k + 1) := hγ_pos (k + 1) (by omega)
    have hgk1_le_1 : γ (k + 1) ≤ 1 / a := (hγ_anti 1 (k + 1) le_rfl (by omega)).trans hγ_top
    have hfac : 0 ≤ 1 - γ (k + 1) * a := by
      have : γ (k + 1) * a ≤ 1 := (le_div_iff₀ ha).mp hgk1_le_1
      linarith
    have hrat := hγ_ratio (k + 1) (by omega)
    rw [Nat.add_sub_cancel] at hrat
    have hgk_pow : γ k ^ p ≤ (1 + (a / 2) * γ (k + 1) ^ p) * γ (k + 1) ^ p := by
      rwa [div_le_iff₀ (pow_pos hgk1_pos p)] at hrat
    have h1 := mul_le_mul_of_nonneg_left ih hfac
    set x := γ (k + 1)
    have hx_pos : 0 < x := hgk1_pos
    have ha_ne : a ≠ 0 := ha.ne'
    have h_alg : (1 - x * a) * ((2 / a) * ((1 + (a / 2) * x ^ p) * x ^ p)) + x ^ (p + 1) =
        (2 / a) * x ^ p - x ^ (p + 1) * (1 - x ^ (p - 1)) - a * x ^ (2 * p + 1) := by
      have hpow0 : x * x ^ p = x ^ (p + 1) := by rw [pow_succ']
      have hpow1 : x ^ (p + 1) * x ^ (p - 1) = x ^ (2 * p) := by
        rw [← pow_add, show (p + 1) + (p - 1) = 2 * p by omega]
      have hpow2 : x ^ p * x ^ p = x ^ (2 * p) := by
        rw [← pow_add, show p + p = 2 * p by omega]
      have hpow3 : x * x ^ (2 * p) = x ^ (2 * p + 1) := by
        rw [pow_succ']
      field_simp [ha_ne]
      linear_combination (a - a ^ 2 * x) * hpow2 - a * hpow1 - a ^ 2 * hpow3 - 2 * a * hpow0
    have h_rem_nonneg : 0 ≤ x ^ (p + 1) * (1 - x ^ (p - 1)) := by
      rcases hp1 with rfl | hle1
      · simp
      · have hx1 : x ≤ 1 := (hγ_anti 1 (k + 1) le_rfl (by omega)).trans hle1
        have hxp : x ^ (p - 1) ≤ 1 := pow_le_one₀ hx_pos.le hx1
        exact mul_nonneg (pow_nonneg hx_pos.le _) (sub_nonneg.mpr hxp)
    have h_tail_nonneg : 0 ≤ a * x ^ (2 * p + 1) :=
      mul_nonneg ha.le (pow_nonneg hx_pos.le _)
    have h_mid : (1 - x * a) * ((2 / a) * γ k ^ p) + x ^ (p + 1) ≤ (2 / a) * x ^ p := by
      have h2a : (1 - x * a) * ((2 / a) * γ k ^ p) + x ^ (p + 1) ≤
          (1 - x * a) * ((2 / a) * ((1 + (a / 2) * x ^ p) * x ^ p)) + x ^ (p + 1) := by
        have h_coeff : 0 ≤ (1 - x * a) * (2 / a) := mul_nonneg hfac (by positivity)
        calc (1 - x * a) * ((2 / a) * γ k ^ p) + x ^ (p + 1)
            = ((1 - x * a) * (2 / a)) * γ k ^ p + x ^ (p + 1) := by ring
          _ ≤ ((1 - x * a) * (2 / a)) * ((1 + (a / 2) * x ^ p) * x ^ p) + x ^ (p + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left hgk_pow h_coeff) le_rfl
          _ = _ := by ring
      linarith [h2a, h_alg]
    linarith

end AuxiliaryLemma

/-! ### Derived Step-Size Properties, Window Unrolling, and Theorem 1 (`\label{thm:asyn-spd}`) -/

section Theorem1

/-- Explicit delay-ratio multiplier `(2 : ℝ) ^ ((2 * tauBar + B - 1) / B)` derived from the
Theorem 1 step-size hypotheses without any extra delay-ratio assumption. -/
noncomputable def delayStepRatio (tauBar B : ℕ) : ℝ :=
  (2 : ℝ) ^ ((2 * tauBar + B - 1) / B)

/-- Definitional unfolding of `delayStepRatio`. -/
theorem delayStepRatio_def (tauBar B : ℕ) :
    delayStepRatio tauBar B = (2 : ℝ) ^ ((2 * tauBar + B - 1) / B) := rfl

/-- Nonnegativity of `delayStepRatio`. -/
theorem delayStepRatio_nonneg (tauBar B : ℕ) : 0 ≤ delayStepRatio tauBar B := by
  rw [delayStepRatio_def]; positivity

/-- Derives the window step-size variation bound
`γ (k₀ + 1) - γ (k₀ + B) ≤ (a / 2) * γ (k₀ + 1) ^ 2`
directly from positivity, antitonicity, and the Theorem 1 step-size ratio condition. -/
theorem step_window_var_of_ratio {B : ℕ} (hB : 1 ≤ B) {a : ℝ} (ha : 0 < a)
    {γ : ℕ → ℝ} (hγ_pos : ∀ s, 1 ≤ s → 0 < γ s)
    (hγ_anti : Antitone fun s ↦ γ (s + 1))
    (hγ_ratio : ∀ s, 1 ≤ s → γ s / γ (s + B) ≤ 1 + (a / 2) * γ (s + B))
    (k₀ : ℕ) :
    γ (k₀ + 1) - γ (k₀ + B) ≤ (a / 2) * γ (k₀ + 1) ^ 2 := by
  have hsB_pos : 0 < γ (k₀ + 1 + B) := hγ_pos (k₀ + 1 + B) (by omega)
  have hrat := (div_le_iff₀ hsB_pos).mp (hγ_ratio (k₀ + 1) (by omega))
  have hrat_sub : γ (k₀ + 1) - γ (k₀ + 1 + B) ≤ (a / 2) * γ (k₀ + 1 + B) ^ 2 := by
    have hexp : (1 + a / 2 * γ (k₀ + 1 + B)) * γ (k₀ + 1 + B) =
        γ (k₀ + 1 + B) + (a / 2) * γ (k₀ + 1 + B) ^ 2 := by ring
    linarith
  have hanti1 : γ (k₀ + 1 + B) ≤ γ (k₀ + B) := by
    have h1 : k₀ + B = (k₀ + B - 1) + 1 := by omega
    have h2 : k₀ + 1 + B = (k₀ + B) + 1 := by omega
    rw [h1, h2]
    exact hγ_anti (by omega)
  have hanti2 : γ (k₀ + 1 + B) ≤ γ (k₀ + 1) := by
    have h2 : k₀ + 1 + B = (k₀ + B) + 1 := by omega
    rw [h2]
    exact hγ_anti (by omega)
  have hsq : γ (k₀ + 1 + B) ^ 2 ≤ γ (k₀ + 1) ^ 2 :=
    pow_le_pow_left₀ hsB_pos.le hanti2 2
  have hmul : (a / 2) * γ (k₀ + 1 + B) ^ 2 ≤ (a / 2) * γ (k₀ + 1) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Derives the delayed step-size ratio bound
`γ ((k₀ - 2 * tauBar) + 1) ≤ delayStepRatio tauBar B * γ (k₀ + 1)`
directly from positivity, antitonicity, `γ 1 ≤ 2 / a`, and the Theorem 1 ratio condition. -/
theorem step_delay_ratio_of_ratio {B : ℕ} (hB : 1 ≤ B) (tauBar : ℕ) {a : ℝ} (ha : 0 < a)
    {γ : ℕ → ℝ} (hγ_pos : ∀ s, 1 ≤ s → 0 < γ s)
    (hγ_anti : Antitone fun s ↦ γ (s + 1))
    (hγ_top : γ 1 ≤ 2 / a)
    (hγ_ratio : ∀ s, 1 ≤ s → γ s / γ (s + B) ≤ 1 + (a / 2) * γ (s + B))
    (k₀ : ℕ) :
    γ ((k₀ - 2 * tauBar) + 1) ≤ delayStepRatio tauBar B * γ (k₀ + 1) := by
  have hone : ∀ s, 1 ≤ s → γ s ≤ 2 * γ (s + B) := fun s hs ↦ by
    have hsB_pos : 0 < γ (s + B) := hγ_pos (s + B) (by omega)
    have hsB_le : γ (s + B) ≤ γ 1 := by
      have heq : s + B = (s + B - 1) + 1 := by omega
      rw [heq]
      exact hγ_anti (Nat.zero_le _)
    have hprod : (a / 2) * γ (s + B) ≤ 1 := by
      have h1 : γ (s + B) ≤ 2 / a := hsB_le.trans hγ_top
      have h2 := (le_div_iff₀ ha).mp h1
      linarith
    have hrat : γ s / γ (s + B) ≤ 2 := (hγ_ratio s hs).trans (by linarith)
    have hmul := (div_le_iff₀ hsB_pos).mp hrat
    linarith
  have hiter : ∀ j s, 1 ≤ s → γ s ≤ (2 : ℝ) ^ j * γ (s + j * B) := by
    intro j
    induction j with
    | zero =>
      intro s _
      simp only [pow_zero, Nat.zero_mul, add_zero, one_mul, le_rfl]
    | succ j ih =>
      intro s hs
      have h1 := ih s hs
      have h2 := hone (s + j * B) (by omega)
      have hidx : s + j * B + B = s + (j + 1) * B := by ring
      rw [hidx] at h2
      calc γ s ≤ (2 : ℝ) ^ j * γ (s + j * B) := h1
        _ ≤ (2 : ℝ) ^ j * (2 * γ (s + (j + 1) * B)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (2 : ℝ) ^ (j + 1) * γ (s + (j + 1) * B) := by ring
  set m := (2 * tauBar + B - 1) / B
  have hmod : (2 * tauBar + B - 1) % B < B := Nat.mod_lt _ hB
  have hdiv := Nat.div_add_mod (2 * tauBar + B - 1) B
  have hmB : 2 * tauBar ≤ m * B := by
    have hcomm : B * m = m * B := Nat.mul_comm B m
    change B * m + (2 * tauBar + B - 1) % B = 2 * tauBar + B - 1 at hdiv
    omega
  have hstep := hiter m ((k₀ - 2 * tauBar) + 1) (by omega)
  have hanti : γ (((k₀ - 2 * tauBar) + 1) + m * B) ≤ γ (k₀ + 1) := by
    have heq : ((k₀ - 2 * tauBar) + 1) + m * B = ((k₀ - 2 * tauBar) + m * B) + 1 := by omega
    rw [heq]
    exact hγ_anti (by omega)
  rw [delayStepRatio_def]
  exact hstep.trans (mul_le_mul_of_nonneg_left hanti (by positivity))

/-- Unrolling a scalar linear contraction
`E (q + 1) ≤ (1 - a * γ̃ (q + 1)) * E q + C * γ̃ (q + 1) ^ 2`
over `q ≥ 1` windows using `aux_series_bound` (`p = 1`) when `γ̃ 1 ≤ 1 / a`. -/
theorem window_unroll_bound {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {E : ℕ → ℝ}
    {γ_win : ℕ → ℝ} (hγ_pos : ∀ j, 1 ≤ j → 0 < γ_win j)
    (hγ_anti : ∀ j l, 1 ≤ j → j ≤ l → γ_win l ≤ γ_win j)
    (hγ_top : γ_win 1 ≤ 1 / a)
    (hγ_ratio : ∀ j, 2 ≤ j → γ_win (j - 1) / γ_win j ≤ 1 + (a / 2) * γ_win j)
    (hrec : ∀ q, E (q + 1) ≤ (1 - a * γ_win (q + 1)) * E q + C * γ_win (q + 1) ^ 2)
    {q : ℕ} (hq : 1 ≤ q) :
    E q ≤ (∏ j ∈ Finset.Icc 1 q, (1 - a * γ_win j)) * E 0 + (2 * C / a) * γ_win q := by
  have hexpand : ∀ m : ℕ,
      E m ≤ (∏ j ∈ Finset.Icc 1 m, (1 - a * γ_win j)) * E 0 +
        C * ∑ j ∈ Finset.Icc 1 m,
          γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ihm =>
      have hgm1_le : γ_win (m + 1) ≤ 1 / a :=
        (hγ_anti 1 (m + 1) le_rfl (by omega)).trans hγ_top
      have hfac : 0 ≤ 1 - a * γ_win (m + 1) := by
        have : a * γ_win (m + 1) ≤ 1 := by
          have := (le_div_iff₀ ha).mp hgm1_le
          linarith
        linarith
      have hstep := hrec m
      have hmul := mul_le_mul_of_nonneg_left ihm hfac
      have h_icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_not_mem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hprod_eq : (1 - a * γ_win (m + 1)) * (∏ j ∈ Finset.Icc 1 m, (1 - a * γ_win j)) =
          ∏ j ∈ Finset.Icc 1 (m + 1), (1 - a * γ_win j) := by
        rw [h_icc, Finset.prod_insert h_not_mem]
      have hsum_eq : (1 - a * γ_win (m + 1)) *
            (C * ∑ j ∈ Finset.Icc 1 m,
              γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l)) +
          C * γ_win (m + 1) ^ 2 =
          C * ∑ j ∈ Finset.Icc 1 (m + 1),
            γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) (m + 1), (1 - a * γ_win l) := by
        rw [h_icc, Finset.sum_insert h_not_mem]
        have h_empty : Finset.Icc (m + 1 + 1) (m + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h_empty, Finset.prod_empty, mul_one]
        have hterm : ∀ j ∈ Finset.Icc 1 m,
            (1 - a * γ_win (m + 1)) *
              (γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l)) =
            γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) (m + 1), (1 - a * γ_win l) := fun j hj ↦ by
          have hj_le : j + 1 ≤ m + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
          have h_prod_icc : Finset.Icc (j + 1) (m + 1) =
              insert (m + 1) (Finset.Icc (j + 1) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h_not_mem2 : m + 1 ∉ Finset.Icc (j + 1) m := by simp
          rw [h_prod_icc, Finset.prod_insert h_not_mem2]
          ring
        have hsum_congr : ∑ j ∈ Finset.Icc 1 m,
            (1 - a * γ_win (m + 1)) *
              (γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l)) =
            ∑ j ∈ Finset.Icc 1 m,
              γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) (m + 1), (1 - a * γ_win l) :=
          Finset.sum_congr rfl hterm
        calc (1 - a * γ_win (m + 1)) *
              (C * ∑ j ∈ Finset.Icc 1 m,
                γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l)) +
              C * γ_win (m + 1) ^ 2
            = C * (γ_win (m + 1) ^ 2 + (1 - a * γ_win (m + 1)) *
                ∑ j ∈ Finset.Icc 1 m,
                  γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l)) := by ring
          _ = C * (γ_win (m + 1) ^ 2 + ∑ j ∈ Finset.Icc 1 m,
                (1 - a * γ_win (m + 1)) *
                  (γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l))) := by
              rw [Finset.mul_sum]
          _ = C * (γ_win (m + 1) ^ 2 + ∑ j ∈ Finset.Icc 1 m,
                γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) (m + 1), (1 - a * γ_win l)) := by
              rw [hsum_congr]
      calc E (m + 1)
          ≤ (1 - a * γ_win (m + 1)) * E m + C * γ_win (m + 1) ^ 2 := hstep
        _ ≤ (1 - a * γ_win (m + 1)) * ((∏ j ∈ Finset.Icc 1 m, (1 - a * γ_win j)) * E 0 +
              C * ∑ j ∈ Finset.Icc 1 m,
                γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) m, (1 - a * γ_win l)) +
              C * γ_win (m + 1) ^ 2 := by linarith
        _ = (∏ j ∈ Finset.Icc 1 (m + 1), (1 - a * γ_win j)) * E 0 +
              C * ∑ j ∈ Finset.Icc 1 (m + 1),
                γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) (m + 1), (1 - a * γ_win l) := by
            rw [← hprod_eq, ← hsum_eq]; ring
  have haux := aux_series_bound ha le_rfl hγ_pos hγ_anti hγ_top (Or.inl rfl)
    (fun j hj ↦ by simpa only [pow_one] using hγ_ratio j hj) hq
  have haux_comm : (∑ j ∈ Finset.Icc 1 q,
      γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) q, (1 - a * γ_win l)) ≤ (2 / a) * γ_win q := by
    have heq : (∑ j ∈ Finset.Icc 1 q,
        γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) q, (1 - a * γ_win l)) =
        ∑ j ∈ Finset.Icc 1 q,
          γ_win j ^ (1 + 1) * ∏ l ∈ Finset.Icc (j + 1) q, (1 - γ_win l * a) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      exact Finset.prod_congr rfl fun l _ ↦ by ring
    rw [heq]
    simpa only [pow_one] using haux
  have hexp_q := hexpand q
  have hC_mul := mul_le_mul_of_nonneg_left haux_comm hC
  calc E q
      ≤ (∏ j ∈ Finset.Icc 1 q, (1 - a * γ_win j)) * E 0 +
          C * ∑ j ∈ Finset.Icc 1 q,
            γ_win j ^ 2 * ∏ l ∈ Finset.Icc (j + 1) q, (1 - a * γ_win l) := hexp_q
    _ ≤ (∏ j ∈ Finset.Icc 1 q, (1 - a * γ_win j)) * E 0 + C * ((2 / a) * γ_win q) := by linarith
    _ = (∏ j ∈ Finset.Icc 1 q, (1 - a * γ_win j)) * E 0 + (2 * C / a) * γ_win q := by ring

/-- Unrolling a scalar linear contraction across the full stability range `γ_win 1 ≤ 2 / a` when
`0 ≤ E 0`, `∀ q, E q ≤ E_max`, and `a ^ 2 * E_max ≤ C`. -/
theorem window_unroll_bound_two {a C E_max : ℝ} (ha : 0 < a)
    {E : ℕ → ℝ} (hE0_nn : 0 ≤ E 0) (hE_bd : ∀ q, E q ≤ E_max)
    (hC_dom : a ^ 2 * E_max ≤ C)
    {γ_win : ℕ → ℝ} (hγ_pos : ∀ j, 1 ≤ j → 0 < γ_win j)
    (hγ_anti : ∀ j l, 1 ≤ j → j ≤ l → γ_win l ≤ γ_win j)
    (hγ_top : γ_win 1 ≤ 2 / a)
    (hγ_ratio : ∀ j, 2 ≤ j → γ_win (j - 1) / γ_win j ≤ 1 + (a / 2) * γ_win j)
    (hrec : ∀ q, E (q + 1) ≤ (1 - a * γ_win (q + 1)) * E q + C * γ_win (q + 1) ^ 2)
    {q : ℕ} (hq : 1 ≤ q) :
    E q ≤ (∏ j ∈ Finset.Icc 1 q, (1 - a * γ_win j)) * E 0 + (2 * C / a) * γ_win q := by
  have hEmax_nn : 0 ≤ E_max := hE0_nn.trans (hE_bd 0)
  have hC : 0 ≤ C := (mul_nonneg (sq_nonneg a) hEmax_nn).trans hC_dom
  have habs_fac : ∀ j, 1 ≤ j → |1 - a * γ_win j| ≤ 1 := fun j hj ↦ by
    have hpos : 0 < γ_win j := hγ_pos j hj
    have hle : γ_win j ≤ 2 / a := (hγ_anti 1 j le_rfl hj).trans hγ_top
    have hag : a * γ_win j ≤ 2 := by
      have h1 := (le_div_iff₀ ha).mp hle
      linarith
    have hag_pos : 0 < a * γ_win j := mul_pos ha hpos
    rw [abs_le]
    constructor <;> linarith
  have hprod_lb : ∀ k : ℕ, -E_max ≤ (∏ j ∈ Finset.Icc 1 k, (1 - a * γ_win j)) * E 0 := fun k ↦ by
    have habs : |∏ j ∈ Finset.Icc 1 k, (1 - a * γ_win j)| ≤ 1 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h_icc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h_not : k + 1 ∉ Finset.Icc 1 k := by simp
        rw [h_icc, Finset.prod_insert h_not, abs_mul]
        calc |1 - a * γ_win (k + 1)| * |∏ j ∈ Finset.Icc 1 k, (1 - a * γ_win j)|
            ≤ 1 * 1 := mul_le_mul (habs_fac (k + 1) (by omega)) ih (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hneg1 : -1 ≤ ∏ j ∈ Finset.Icc 1 k, (1 - a * γ_win j) := (abs_le.mp habs).1
    have hmul := mul_le_mul_of_nonneg_right hneg1 hE0_nn
    have h0 := hE_bd 0
    linarith
  have hlarge : ∀ k : ℕ, 1 / a < γ_win k →
      E k ≤ (∏ j ∈ Finset.Icc 1 k, (1 - a * γ_win j)) * E 0 + (2 * C / a) * γ_win k :=
    fun k hgt ↦ by
      have h1 : 1 < a * γ_win k := by
        have := (div_lt_iff₀ ha).mp hgt
        linarith
      have hgk_pos : 0 < γ_win k := lt_trans (by positivity) hgt
      have h2E : 2 * E_max ≤ (2 * C / a) * γ_win k := by
        have hdom_div : 2 * a * E_max ≤ 2 * C / a := by
          rw [le_div_iff₀ ha]
          linarith
        calc 2 * E_max ≤ 2 * E_max * (a * γ_win k) :=
              le_mul_of_one_le_right (by positivity) h1.le
          _ = (2 * a * E_max) * γ_win k := by ring
          _ ≤ (2 * C / a) * γ_win k := mul_le_mul_of_nonneg_right hdom_div hgk_pos.le
      linarith [hE_bd k, hprod_lb k]
  induction q, hq using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.prod_singleton]
    have hstep := hrec 0
    have hg1_nn : 0 ≤ γ_win 1 := (hγ_pos 1 le_rfl).le
    have hquad : C * γ_win 1 ^ 2 ≤ (2 * C / a) * γ_win 1 := by
      calc C * γ_win 1 ^ 2 = C * γ_win 1 * γ_win 1 := by ring
        _ ≤ C * (2 / a) * γ_win 1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_top hC) hg1_nn
        _ = (2 * C / a) * γ_win 1 := by ring
    linarith
  | succ m hm ih =>
    by_cases hgt : 1 / a < γ_win (m + 1)
    · exact hlarge (m + 1) hgt
    · have hle_inv : γ_win (m + 1) ≤ 1 / a := le_of_not_gt hgt
      set x := γ_win (m + 1)
      have hx_pos : 0 < x := hγ_pos (m + 1) (by omega)
      have hfac : 0 ≤ 1 - a * x := by
        have h1 := (le_div_iff₀ ha).mp hle_inv
        linarith
      have h_icc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h_not_mem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hprod_eq : (1 - a * x) * (∏ j ∈ Finset.Icc 1 m, (1 - a * γ_win j)) =
          ∏ j ∈ Finset.Icc 1 (m + 1), (1 - a * γ_win j) := by
        rw [h_icc, Finset.prod_insert h_not_mem]
      have hrat := hγ_ratio (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at hrat
      have hgm_le : γ_win m ≤ (1 + (a / 2) * x) * x := (div_le_iff₀ hx_pos).mp hrat
      have hmid : (1 - a * x) * ((2 / a) * γ_win m) + x ^ 2 ≤ (2 / a) * x := by
        have hcoeff : 0 ≤ (1 - a * x) * (2 / a) := mul_nonneg hfac (by positivity)
        have h1 : (1 - a * x) * ((2 / a) * γ_win m) + x ^ 2 ≤
            (1 - a * x) * ((2 / a) * ((1 + (a / 2) * x) * x)) + x ^ 2 := by
          calc (1 - a * x) * ((2 / a) * γ_win m) + x ^ 2
              = ((1 - a * x) * (2 / a)) * γ_win m + x ^ 2 := by ring
            _ ≤ ((1 - a * x) * (2 / a)) * ((1 + (a / 2) * x) * x) + x ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left hgm_le hcoeff) le_rfl
            _ = (1 - a * x) * ((2 / a) * ((1 + (a / 2) * x) * x)) + x ^ 2 := by ring
        have halg : (1 - a * x) * ((2 / a) * ((1 + (a / 2) * x) * x)) + x ^ 2 =
            (2 / a) * x - a * x ^ 3 := by
          have ha_ne : a ≠ 0 := ha.ne'
          field_simp [ha_ne]
          ring
        have htail : 0 ≤ a * x ^ 3 := by positivity
        linarith
      have hC_mid := mul_le_mul_of_nonneg_left hmid hC
      have hmul_ih := mul_le_mul_of_nonneg_left ih hfac
      have hstep := hrec m
      calc E (m + 1)
          ≤ (1 - a * x) * E m + C * x ^ 2 := hstep
        _ ≤ (1 - a * x) * ((∏ j ∈ Finset.Icc 1 m, (1 - a * γ_win j)) * E 0 +
              (2 * C / a) * γ_win m) + C * x ^ 2 := by linarith
        _ = ((1 - a * x) * ∏ j ∈ Finset.Icc 1 m, (1 - a * γ_win j)) * E 0 +
              C * ((1 - a * x) * ((2 / a) * γ_win m) + x ^ 2) := by ring
        _ ≤ (∏ j ∈ Finset.Icc 1 (m + 1), (1 - a * γ_win j)) * E 0 +
              C * ((2 / a) * x) := by rw [hprod_eq]; linarith
        _ = (∏ j ∈ Finset.Icc 1 (m + 1), (1 - a * γ_win j)) * E 0 +
              (2 * C / a) * x := by ring

private lemma prob_integral_le_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c) (hle : ∀ ω, f ω ≤ c) :
    ∫ ω, f ω ∂P ≤ c := by
  by_cases hint : Integrable f P
  · calc ∫ ω, f ω ∂P ≤ ∫ _ω, c ∂P := integral_mono hint (integrable_const c) hle
      _ = c := by simp
  · rw [integral_undef hint]
    exact hc

/-- **Theorem 1 at Complete Window Multiples (`\label{thm:asyn-spd}`, `(eq:thm)`)**:
when `k + 1 = q * B` with `1 ≤ q`, under A1–A6, `IsAsynPDFiltration`, `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`,
$\Lambda \subseteq \mathbb{R}_+^m$, `0 < υ`, and positive non-increasing step sizes satisfying
`γ 1 ≤ 2 / (p * μ)` and `∀ s ≥ 1, γ s / γ (s + B) ≤ 1 + (p * μ / 2) * γ (s + B)`,
`𝔼[Δ^{k+1}] ≤ (∏ i ∈ Icc 1 q, (1 - p μ γ_{k + 1 - i*B + 1})) * 𝔼[Δ^0] +
(2 * 𝒞_tot / (p μ)) * γ_{k + 1 - B + 1}`. -/
theorem asynPD_convergence_window_multiple {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M : ℝ} (hυ : 0 < υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    (hp_pos : 0 < p)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ s, 1 ≤ s → 0 < γ s)
    (hγ_anti : Antitone fun s ↦ γ (s + 1))
    (hγ_top : γ 1 ≤ 2 / ((p : ℝ) * strongMonoModulus υ μ_f))
    (hγ_ratio : ∀ s : ℕ, 1 ≤ s →
      γ s / γ (s + B) ≤ 1 + ((p : ℝ) * strongMonoModulus υ μ_f / 2) * γ (s + B))
    {k q : ℕ} (hq : 1 ≤ q) (hkB : k + 1 = q * B) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let μ := strongMonoModulus υ μ_f
    let L_rep := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
    let C_tot := cTotalRep m n p B tauBar ((p : ℝ) * μ / 2) (delayStepRatio tauBar B)
      (maxVarSq σ) (maxSmooth L_f) D D_Λ M υ (consSmoothNorm L_g) L_rep
    (∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P) ≤
      (∏ i ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ (k + 1 - i * B + 1))) *
        (∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
      (2 * C_tot / ((p : ℝ) * μ)) * γ (k + 1 - B + 1) := by
  dsimp only
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  set μ := strongMonoModulus υ μ_f
  set c_step := (p : ℝ) * μ / 2
  set r_delay := delayStepRatio tauBar B
  set L_rep := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
  set C_tot := cTotalRep m n p B tauBar c_step r_delay (maxVarSq σ) (maxSmooth L_f) D D_Λ M υ
    (consSmoothNorm L_g) L_rep
  have hμ_pos : 0 < μ := strongMonoModulus_pos hn hυ fun i ↦ (hA2 i).2.1
  have ha_pos : 0 < (p : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hp_pos) hμ_pos
  have hc_step : 0 ≤ c_step := by positivity
  have hr_delay : 0 ≤ r_delay := delayStepRatio_nonneg tauBar B
  have hD_Λ : 0 ≤ D_Λ := (norm_nonneg lamStar).trans (hΛ_bd lamStar hlamStar)
  have hΛ_ne : Λ.Nonempty := ⟨lamStar, hlamStar⟩
  obtain ⟨ω₀, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem (f := ae P))
  have hpB : p ≤ B := (hA6 ω₀).2.1
  have hB1 : 1 ≤ B := Nat.le_trans hp_pos hpB
  have hγ_var : ∀ k₀ : ℕ, γ (k₀ + 1) - γ (k₀ + B) ≤ c_step * γ (k₀ + 1) ^ 2 :=
    step_window_var_of_ratio hB1 ha_pos hγ_pos hγ_anti hγ_ratio
  have hγ_del : ∀ k₀ : ℕ, γ ((k₀ - 2 * tauBar) + 1) ≤ r_delay * γ (k₀ + 1) :=
    step_delay_ratio_of_ratio hB1 tauBar ha_pos hγ_pos hγ_anti hγ_top hγ_ratio
  let E : ℕ → ℝ := fun j ↦ ∫ ω, wError (θ ω (j * B)) (lam ω (j * B)) θStar lamStar ∂P
  set E_max : ℝ := 4 * (n + 1 : ℝ) * M ^ 2 / μ ^ 2
  have hEmax_nn : 0 ≤ E_max := by positivity
  have hE0_nn : 0 ≤ E 0 := integral_nonneg fun ω ↦ wError_nonneg _ _ _ _
  have hE_bd : ∀ j, E j ≤ E_max := fun j ↦
    prob_integral_le_const hEmax_nn fun ω ↦ by
      have hθ_mem : θ ω (j * B) ∈ productSet C :=
        asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω) (j * B)
      have hlam_mem : lam ω (j * B) ∈ Λ :=
        asynPDDual_mem hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω) (j * B)
      have hpt := mul_sq_wError_le hn hυ.le hΛ_nonneg hA2 hA1 hA3 h_filt.2.2.2.2.2.2.2.2.2.2
        hθ_mem hθStar hlam_mem hlamStar
      rw [le_div_iff₀ (sq_pos_of_pos hμ_pos)]
      linarith
  have hC_dom : ((p : ℝ) * μ) ^ 2 * E_max ≤ C_tot := by
    have heq : ((p : ℝ) * μ) ^ 2 * E_max = 4 * (p : ℝ) ^ 2 * (n + 1 : ℝ) * M ^ 2 := by
      dsimp only [E_max]
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      field_simp [hμ_ne]
    rw [heq]
    exact four_mul_sq_le_cTotalRep m n hpB tauBar hc_step hr_delay (maxVarSq_nonneg σ)
      hA1.1.le hD_Λ hA1.2.1.le (consSmoothNorm_nonneg L_g) (gradMapLipRep_nonneg _ _ _ _ _ _)
  let γ_win : ℕ → ℝ := fun j ↦ γ ((j - 1) * B + 1)
  have hγ_nonneg : ∀ s, 0 ≤ γ (s + 1) := fun s ↦ (hγ_pos (s + 1) (by omega)).le
  have hγw_pos : ∀ j, 1 ≤ j → 0 < γ_win j := fun j _ ↦ hγ_pos _ (by omega)
  have hγw_anti : ∀ j l, 1 ≤ j → j ≤ l → γ_win l ≤ γ_win j := fun j l _ hjl ↦
    hγ_anti (Nat.mul_le_mul_right B (Nat.sub_le_sub_right hjl 1))
  have hγw_top : γ_win 1 ≤ 2 / ((p : ℝ) * μ) := by
    simpa only [γ_win, Nat.sub_self, Nat.zero_mul, zero_add] using hγ_top
  have hγw_rat : ∀ j, 2 ≤ j →
      γ_win (j - 1) / γ_win j ≤ 1 + ((p : ℝ) * μ / 2) * γ_win j := fun j hj ↦ by
    dsimp only [γ_win]
    have hidx : (j - 1) * B + 1 = ((j - 1 - 1) * B + 1) + B := by
      have h1 : (j - 1 - 1) * B + B = (j - 1) * B := by
        calc (j - 1 - 1) * B + B = (j - 1 - 1 + 1) * B := by ring
          _ = (j - 1) * B := by rw [show j - 1 - 1 + 1 = j - 1 by omega]
      omega
    rw [hidx]
    exact hγ_ratio ((j - 1 - 1) * B + 1) (by omega)
  have hrec : ∀ j, E (j + 1) ≤ (1 - (p : ℝ) * μ * γ_win (j + 1)) * E j +
      C_tot * γ_win (j + 1) ^ 2 := fun j ↦ by
    dsimp only [E, γ_win]
    rw [Nat.add_sub_cancel, show (j + 1) * B = j * B + B by ring]
    exact wError_window_descent hn hυ.le hc_step hr_delay hC_ne hC_cl hC_cv hΛ_cl hΛ_cv
      hΛ_nonneg hΛ_bd hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hA6 hA5 hθ₀ hlam₀
      hγ_anti hγ_nonneg (j * B) (hγ_var (j * B)) (hγ_del (j * B))
  have hunroll := window_unroll_bound_two ha_pos hE0_nn hE_bd hC_dom hγw_pos hγw_anti hγw_top
    hγw_rat hrec hq
  have hE0 : E 0 = ∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P := by
    dsimp only [E, θ, lam]
    simp only [Nat.zero_mul, asynPDPrimal_zero, asynPDDual_zero]
  have hEq : E q = ∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P := by
    dsimp only [E]; rw [hkB]
  have hprod_reindex : (∏ j ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ_win j)) =
      ∏ i ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ (k + 1 - i * B + 1)) := by
    refine Finset.prod_bij (fun j _ ↦ q + 1 - j)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h_eq ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨q + 1 - i, by simp only [Finset.mem_Icc] at hi ⊢; omega,
        by simp only [Finset.mem_Icc] at hi; omega⟩)
      (fun j hj ↦ ?_)
    simp only [Finset.mem_Icc] at hj
    have hidx : (j - 1) * B + 1 = k + 1 - (q + 1 - j) * B + 1 := by
      have h1 : (q + 1 - j) * B + (j - 1) * B = k + 1 := by
        calc (q + 1 - j) * B + (j - 1) * B = (q + 1 - j + (j - 1)) * B := by ring
          _ = q * B := by rw [show q + 1 - j + (j - 1) = q by omega]
          _ = k + 1 := hkB.symm
      omega
    dsimp only [γ_win]
    rw [hidx]
  have hlast_idx : γ_win q = γ (k + 1 - B + 1) := by
    dsimp only [γ_win]
    have h1 : (q - 1) * B + B = q * B := by
      calc (q - 1) * B + B = (q - 1 + 1) * B := by ring
        _ = q * B := by rw [Nat.sub_add_cancel hq]
    have h2 : (q - 1) * B + B = k + 1 := h1.trans hkB.symm
    congr 1
    omega
  rw [hEq, hE0, hprod_reindex, hlast_idx] at hunroll
  exact hunroll

/-- Specialization of `asynPD_convergence_window_multiple` when `0 ∈ Λ` (so `‖λ‖ ≤ D`). -/
theorem asynPD_convergence_window_multiple_of_zero_mem {n d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D M : ℝ} (hυ : 0 < υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_zero : (0 : DualVec m) ∈ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    (hp_pos : 0 < p)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ s, 1 ≤ s → 0 < γ s)
    (hγ_anti : Antitone fun s ↦ γ (s + 1))
    (hγ_top : γ 1 ≤ 2 / ((p : ℝ) * strongMonoModulus υ μ_f))
    (hγ_ratio : ∀ s : ℕ, 1 ≤ s →
      γ s / γ (s + B) ≤ 1 + ((p : ℝ) * strongMonoModulus υ μ_f / 2) * γ (s + B))
    {k q : ℕ} (hq : 1 ≤ q) (hkB : k + 1 = q * B) :
    let μ := strongMonoModulus υ μ_f
    let L_rep := gradMapLipRep m (maxSmooth L_f) M D (consSmoothNorm L_g) υ
    let C_tot := cTotalRep m n p B tauBar ((p : ℝ) * μ / 2) (delayStepRatio tauBar B)
      (maxVarSq σ) (maxSmooth L_f) D D M υ (consSmoothNorm L_g) L_rep
    (∫ ω, wError
      (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      (asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      θStar lamStar ∂P) ≤
      (∏ i ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ (k + 1 - i * B + 1))) *
        (∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
      (2 * C_tot / ((p : ℝ) * μ)) * γ (k + 1 - B + 1) :=
  asynPD_convergence_window_multiple hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg
    (fun lam hlam ↦ by simpa only [sub_zero] using hA1.2.2.2.1 lam hlam 0 hΛ_zero)
    hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hA6 hp_pos hA5 hθ₀ hlam₀
    hγ_pos hγ_anti hγ_top hγ_ratio hq hkB

/-- **Theorem 1 (`\label{thm:asyn-spd}`, general iteration `k ≥ 0`)**:
for any `k ≥ 0`, writing `q = (k + 1) / B` and `r = (k + 1) % B`, under A1–A6,
`IsAsynPDFiltration`, `∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ`, $\Lambda \subseteq \mathbb{R}_+^m$, `0 < υ`, and
positive non-increasing step sizes satisfying `γ 1 ≤ 2 / (p * μ)` and
`∀ s ≥ 1, γ s / γ (s + B) ≤ 1 + (p * μ / 2) * γ (s + B)`, `𝔼[Δ^{k+1}]` decays geometrically
across the `q` complete length-`B` windows plus an `𝒪(γ_{r + (q - 1)*B + 1})` error floor. -/
theorem asynPD_convergence {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M : ℝ} (hυ : 0 < υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    (hp_pos : 0 < p)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ s, 1 ≤ s → 0 < γ s)
    (hγ_anti : Antitone fun s ↦ γ (s + 1))
    (hγ_top : γ 1 ≤ 2 / ((p : ℝ) * strongMonoModulus υ μ_f))
    (hγ_ratio : ∀ s : ℕ, 1 ≤ s →
      γ s / γ (s + B) ≤ 1 + ((p : ℝ) * strongMonoModulus υ μ_f / 2) * γ (s + B))
    (k : ℕ) :
    let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
      (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
    let μ := strongMonoModulus υ μ_f
    let L_rep := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
    let C_tot := cTotalRep m n p B tauBar ((p : ℝ) * μ / 2) (delayStepRatio tauBar B)
      (maxVarSq σ) (maxSmooth L_f) D D_Λ M υ (consSmoothNorm L_g) L_rep
    let q := (k + 1) / B
    let r := (k + 1) % B
    let err0 := (∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
      (B : ℝ) * (2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D * γ 1 +
        (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) * γ 1 ^ 2)
    (∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P) ≤
      (∏ j ∈ Finset.Icc 1 q, |1 - (p : ℝ) * μ * γ (r + (j - 1) * B + 1)|) * err0 +
      if 1 ≤ q then (2 * C_tot / ((p : ℝ) * μ)) * γ (r + (q - 1) * B + 1) else 0 := by
  dsimp only
  let θ := fun ω t ↦ asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  let lam := fun ω t ↦ asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
    (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) t
  set μ := strongMonoModulus υ μ_f
  set c_step := (p : ℝ) * μ / 2
  set r_delay := delayStepRatio tauBar B
  set L_rep := gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ
  set C_tot := cTotalRep m n p B tauBar c_step r_delay (maxVarSq σ) (maxSmooth L_f) D D_Λ M υ
    (consSmoothNorm L_g) L_rep
  set q := (k + 1) / B
  set r := (k + 1) % B
  have hμ_pos : 0 < μ := strongMonoModulus_pos hn hυ fun i ↦ (hA2 i).2.1
  have ha_pos : 0 < (p : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hp_pos) hμ_pos
  have hc_step : 0 ≤ c_step := by positivity
  have hr_delay : 0 ≤ r_delay := delayStepRatio_nonneg tauBar B
  have hD_Λ : 0 ≤ D_Λ := (norm_nonneg lamStar).trans (hΛ_bd lamStar hlamStar)
  have hΛ_ne : Λ.Nonempty := ⟨lamStar, hlamStar⟩
  have hγ_nonneg : ∀ s, 0 ≤ γ (s + 1) := fun s ↦ (hγ_pos (s + 1) (by omega)).le
  obtain ⟨ω₀, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem (f := ae P))
  have hpB : p ≤ B := (hA6 ω₀).2.1
  have hB1 : 1 ≤ B := Nat.le_trans hp_pos hpB
  have hB_pos : 0 < B := hB1
  have hr_le : r ≤ B := le_of_lt (Nat.mod_lt _ hB_pos)
  have hpref := wError_prefix_le hn hυ.le hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd
    hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hθ₀ hlam₀ hγ_anti hγ_nonneg hr_le
  dsimp only at hpref
  by_cases hq0 : q = 0
  · have hk1_eq_r : k + 1 = r := by
      have hdiv := Nat.div_add_mod (k + 1) B
      have hmul : B * q = 0 := by rw [hq0, mul_zero]
      change B * q + r = k + 1 at hdiv
      omega
    have h_icc_empty : Finset.Icc 1 q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hk1_eq_r, h_icc_empty, Finset.prod_empty, one_mul, ite_eq_right (fun h ↦ by omega)]
    linarith
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    rw [ite_eq_left hq1]
    have hγ_var : ∀ k₀ : ℕ, γ (k₀ + 1) - γ (k₀ + B) ≤ c_step * γ (k₀ + 1) ^ 2 :=
      step_window_var_of_ratio hB1 ha_pos hγ_pos hγ_anti hγ_ratio
    have hγ_del : ∀ k₀ : ℕ, γ ((k₀ - 2 * tauBar) + 1) ≤ r_delay * γ (k₀ + 1) :=
      step_delay_ratio_of_ratio hB1 tauBar ha_pos hγ_pos hγ_anti hγ_top hγ_ratio
    let E : ℕ → ℝ := fun j ↦ ∫ ω, wError (θ ω (r + j * B)) (lam ω (r + j * B)) θStar lamStar ∂P
    set E_max : ℝ := 4 * (n + 1 : ℝ) * M ^ 2 / μ ^ 2
    have hEmax_nn : 0 ≤ E_max := by positivity
    have hE0_nn : 0 ≤ E 0 := integral_nonneg fun ω ↦ wError_nonneg _ _ _ _
    have hE_bd : ∀ j, E j ≤ E_max := fun j ↦
      prob_integral_le_const hEmax_nn fun ω ↦ by
        have hθ_mem : θ ω (r + j * B) ∈ productSet C :=
          asynPDPrimal_mem_productSet hC_ne hC_cl hC_cv (hθ₀ ω) (r + j * B)
        have hlam_mem : lam ω (r + j * B) ∈ Λ :=
          asynPDDual_mem hΛ_ne hΛ_cl hΛ_cv (hlam₀ ω) (r + j * B)
        have hpt := mul_sq_wError_le hn hυ.le hΛ_nonneg hA2 hA1 hA3 h_filt.2.2.2.2.2.2.2.2.2.2
          hθ_mem hθStar hlam_mem hlamStar
        rw [le_div_iff₀ (sq_pos_of_pos hμ_pos)]
        linarith
    have hC_dom : ((p : ℝ) * μ) ^ 2 * E_max ≤ C_tot := by
      have heq : ((p : ℝ) * μ) ^ 2 * E_max = 4 * (p : ℝ) ^ 2 * (n + 1 : ℝ) * M ^ 2 := by
        dsimp only [E_max]
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        field_simp [hμ_ne]
      rw [heq]
      exact four_mul_sq_le_cTotalRep m n hpB tauBar hc_step hr_delay (maxVarSq_nonneg σ)
        hA1.1.le hD_Λ hA1.2.1.le (consSmoothNorm_nonneg L_g) (gradMapLipRep_nonneg _ _ _ _ _ _)
    let γ_win : ℕ → ℝ := fun j ↦ γ (r + (j - 1) * B + 1)
    have hγw_pos : ∀ j, 1 ≤ j → 0 < γ_win j := fun j _ ↦ hγ_pos _ (by omega)
    have hγw_anti : ∀ j l, 1 ≤ j → j ≤ l → γ_win l ≤ γ_win j := fun j l _ hjl ↦
      hγ_anti (Nat.add_le_add_left (Nat.mul_le_mul_right B (Nat.sub_le_sub_right hjl 1)) r)
    have hγw_top : γ_win 1 ≤ 2 / ((p : ℝ) * μ) := by
      have h1 : γ_win 1 ≤ γ 1 := hγ_anti (Nat.zero_le _)
      exact h1.trans hγ_top
    have hγw_rat : ∀ j, 2 ≤ j →
        γ_win (j - 1) / γ_win j ≤ 1 + ((p : ℝ) * μ / 2) * γ_win j := fun j hj ↦ by
      dsimp only [γ_win]
      have hidx : r + (j - 1) * B + 1 = (r + (j - 1 - 1) * B + 1) + B := by
        have h1 : (j - 1 - 1) * B + B = (j - 1) * B := by
          calc (j - 1 - 1) * B + B = (j - 1 - 1 + 1) * B := by ring
            _ = (j - 1) * B := by rw [show j - 1 - 1 + 1 = j - 1 by omega]
        omega
      rw [hidx]
      exact hγ_ratio (r + (j - 1 - 1) * B + 1) (by omega)
    have hrec : ∀ j, E (j + 1) ≤ (1 - (p : ℝ) * μ * γ_win (j + 1)) * E j +
        C_tot * γ_win (j + 1) ^ 2 := fun j ↦ by
      dsimp only [E, γ_win]
      rw [Nat.add_sub_cancel, show r + (j + 1) * B = (r + j * B) + B by ring]
      exact wError_window_descent hn hυ.le hc_step hr_delay hC_ne hC_cl hC_cv hΛ_cl hΛ_cv
        hΛ_nonneg hΛ_bd hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hA6 hA5 hθ₀ hlam₀
        hγ_anti hγ_nonneg (r + j * B) (hγ_var (r + j * B)) (hγ_del (r + j * B))
    have hunroll := window_unroll_bound_two ha_pos hE0_nn hE_bd hC_dom hγw_pos hγw_anti hγw_top
      hγw_rat hrec hq1
    have hEq : E q = ∫ ω, wError (θ ω (k + 1)) (lam ω (k + 1)) θStar lamStar ∂P := by
      dsimp only [E]
      have hdiv : r + q * B = k + 1 := by
        have h := Nat.div_add_mod (k + 1) B
        have hcomm : q * B = B * q := Nat.mul_comm q B
        change B * q + r = k + 1 at h
        omega
      rw [hdiv]
    have hE0_le : E 0 ≤ (∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
        (B : ℝ) * (2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D * γ 1 +
          (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) * γ 1 ^ 2) := by
      dsimp only [E]; simpa only [Nat.zero_mul, Nat.add_zero] using hpref
    have hprod_abs : (∏ j ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ_win j)) * E 0 ≤
        (∏ j ∈ Finset.Icc 1 q, |1 - (p : ℝ) * μ * γ_win j|) *
          ((∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
            (B : ℝ) * (2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D * γ 1 +
              (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) * γ 1 ^ 2)) := by
      calc (∏ j ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ_win j)) * E 0
          ≤ |∏ j ∈ Finset.Icc 1 q, (1 - (p : ℝ) * μ * γ_win j)| * E 0 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hE0_nn
        _ = (∏ j ∈ Finset.Icc 1 q, |1 - (p : ℝ) * μ * γ_win j|) * E 0 := by
            rw [Finset.abs_prod]
        _ ≤ (∏ j ∈ Finset.Icc 1 q, |1 - (p : ℝ) * μ * γ_win j|) * _ :=
            mul_le_mul_of_nonneg_left hE0_le (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    rw [hEq] at hunroll
    linarith

/-- Specialization of `asynPD_convergence` when `0 ∈ Λ` (so `‖λ‖ ≤ D`). -/
theorem asynPD_convergence_of_zero_mem {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D M : ℝ} (hυ : 0 < υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_zero : (0 : DualVec m) ∈ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    (hp_pos : 0 < p)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    {γ : ℕ → ℝ} (hγ_pos : ∀ s, 1 ≤ s → 0 < γ s)
    (hγ_anti : Antitone fun s ↦ γ (s + 1))
    (hγ_top : γ 1 ≤ 2 / ((p : ℝ) * strongMonoModulus υ μ_f))
    (hγ_ratio : ∀ s : ℕ, 1 ≤ s →
      γ s / γ (s + B) ≤ 1 + ((p : ℝ) * strongMonoModulus υ μ_f / 2) * γ (s + B))
    (k : ℕ) :
    let μ := strongMonoModulus υ μ_f
    let L_rep := gradMapLipRep m (maxSmooth L_f) M D (consSmoothNorm L_g) υ
    let C_tot := cTotalRep m n p B tauBar ((p : ℝ) * μ / 2) (delayStepRatio tauBar B)
      (maxVarSq σ) (maxSmooth L_f) D D M υ (consSmoothNorm L_g) L_rep
    let q := (k + 1) / B
    let r := (k + 1) % B
    let err0 := (∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
      (B : ℝ) * (2 * (n * (primalGradBound m n M D + M) + 2 * M) * D * γ 1 +
        (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D + c2Rep m M D υ) * γ 1 ^ 2)
    (∫ ω, wError
      (asynPDPrimal C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      (asynPDDual C Λ υ gradℓ gradg g γ (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      θStar lamStar ∂P) ≤
      (∏ j ∈ Finset.Icc 1 q, |1 - (p : ℝ) * μ * γ (r + (j - 1) * B + 1)|) * err0 +
      if 1 ≤ q then (2 * C_tot / ((p : ℝ) * μ)) * γ (r + (q - 1) * B + 1) else 0 :=
  asynPD_convergence hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg
    (fun lam hlam ↦ by simpa only [sub_zero] using hA1.2.2.2.1 lam hlam 0 hΛ_zero)
    hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hA6 hp_pos hA5 hθ₀ hlam₀
    hγ_pos hγ_anti hγ_top hγ_ratio k

end Theorem1

/-! ### Explicit $\mathcal{O}(1/t)$ Step-Size Schedule $\gamma_t = c_0 / (c_1 + t)$ -/

section DiminishingStepSize

/-- Standard diminishing step size `γ t = c₀ / (c₁ + t)` from Section IV (`\label{sec:simu}`). -/
noncomputable def diminishingStep (c₀ c₁ : ℝ) (t : ℕ) : ℝ :=
  c₀ / (c₁ + (t : ℝ))

/-- Definitional unfolding of `diminishingStep`. -/
theorem diminishingStep_def (c₀ c₁ : ℝ) (t : ℕ) :
    diminishingStep c₀ c₁ t = c₀ / (c₁ + (t : ℝ)) := rfl

/-- Positivity of `diminishingStep c₀ c₁ t` when `0 < c₀` and `0 < c₁`. -/
theorem diminishingStep_pos {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (t : ℕ) :
    0 < diminishingStep c₀ c₁ t := by
  rw [diminishingStep_def]; positivity

/-- Antitonicity of `s ↦ diminishingStep c₀ c₁ (s + 1)` for `0 ≤ c₀` and `0 < c₁`. -/
theorem diminishingStep_antitone {c₀ c₁ : ℝ} (hc₀ : 0 ≤ c₀) (hc₁ : 0 < c₁) :
    Antitone fun s : ℕ ↦ diminishingStep c₀ c₁ (s + 1) := fun s t hst ↦ by
  dsimp only
  rw [diminishingStep_def, diminishingStep_def]
  have hst' : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hst
  push_cast
  exact div_le_div_of_nonneg_left hc₀ (by positivity) (by linarith)

/-- Verification that `γ t = c₀ / (c₁ + t)` satisfies every step-size hypothesis of Theorem 1
whenever `c₀ ≥ 4 * B / (p * μ)` and `c₁ ≥ p * μ * c₀`. -/
theorem diminishingStep_satisfies_hypotheses {p B : ℕ} {μ c₀ c₁ : ℝ}
    (hp : 0 < p) (hB : 0 < B) (hμ : 0 < μ)
    (hc₀ : 4 * (B : ℝ) / ((p : ℝ) * μ) ≤ c₀)
    (hc₁_top : (p : ℝ) * μ * c₀ ≤ c₁) :
    let γ := diminishingStep c₀ c₁
    let a := (p : ℝ) * μ
    (∀ s, 1 ≤ s → 0 < γ s) ∧
    (Antitone fun s ↦ γ (s + 1)) ∧
    γ 1 ≤ 1 / a ∧
    (∀ s : ℕ, 1 ≤ s → γ s / γ (s + B) ≤ 1 + (a / 2) * γ (s + B)) := by
  dsimp only
  have ha_pos : 0 < (p : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hp) hμ
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hc₀_pos : 0 < c₀ := lt_of_lt_of_le (by positivity) hc₀
  have hc₁_pos : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁_top
  refine ⟨fun s _ ↦ diminishingStep_pos hc₀_pos hc₁_pos s,
    diminishingStep_antitone hc₀_pos.le hc₁_pos, ?_, ?_⟩
  · rw [diminishingStep_def, Nat.cast_one, div_le_div_iff₀ (by positivity) ha_pos]
    linarith
  · intro s _
    simp only [diminishingStep_def]
    set s₁ : ℝ := c₁ + (s : ℝ)
    set s₂ : ℝ := c₁ + ((s + B : ℕ) : ℝ)
    have hs₁_pos : 0 < s₁ := by positivity
    have hs₂_pos : 0 < s₂ := by positivity
    have hdiff : s₂ - s₁ = (B : ℝ) := by
      dsimp only [s₁, s₂]; push_cast; ring
    have hdiv_eq : (c₀ / s₁) / (c₀ / s₂) = s₂ / s₁ := by
      field_simp [hc₀_pos.ne', hs₁_pos.ne', hs₂_pos.ne']
    rw [hdiv_eq]
    have h4B : 4 * (B : ℝ) ≤ (p : ℝ) * μ * c₀ := by linarith [(div_le_iff₀ ha_pos).mp hc₀]
    have hB_le_s₁ : (B : ℝ) ≤ s₁ := by
      dsimp only [s₁]
      have h0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
      linarith
    have hs₂_le_2s₁ : s₂ ≤ 2 * s₁ := by linarith
    have hrat_bound : s₂ / s₁ ≤ 1 + (2 * (B : ℝ)) / s₂ := by
      rw [div_le_iff₀ hs₁_pos]
      have hmul_le : (B : ℝ) * s₂ ≤ (2 * (B : ℝ)) * s₁ := by
        calc (B : ℝ) * s₂ ≤ (B : ℝ) * (2 * s₁) :=
              mul_le_mul_of_nonneg_left hs₂_le_2s₁ hB_pos.le
          _ = (2 * (B : ℝ)) * s₁ := by ring
      have hdiv_id : (1 + 2 * (B : ℝ) / s₂) * s₁ = s₁ + (2 * (B : ℝ) * s₁) / s₂ := by ring
      rw [hdiv_id]
      have h_need : (B : ℝ) ≤ (2 * (B : ℝ) * s₁) / s₂ := by
        rw [le_div_iff₀ hs₂_pos]
        exact hmul_le
      linarith
    have h2B_le : (2 * (B : ℝ)) / s₂ ≤ ((p : ℝ) * μ / 2) * (c₀ / s₂) := by
      calc (2 * (B : ℝ)) / s₂
          ≤ (((p : ℝ) * μ / 2) * c₀) / s₂ :=
            div_le_div_of_nonneg_right (by linarith) hs₂_pos.le
        _ = ((p : ℝ) * μ / 2) * (c₀ / s₂) := by ring
    linarith

/-- **Theorem 1 with diminishing step sizes `γ_t = c₀ / (c₁ + t)` (`main_cdc.tex` l. 595)**:
specializes `asynPD_convergence` to `γ := diminishingStep c₀ c₁` whenever
`c₀ ≥ 4 * B / (p * μ)` and `c₁ ≥ p * μ * c₀`. -/
theorem asynPD_convergence_diminishingStep {n d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D D_Λ M c₀ c₁ : ℝ} (hυ : 0 < υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_bd : ∀ lam ∈ Λ, ‖lam‖ ≤ D_Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    (hp_pos : 0 < p)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    (hc₀ : 4 * (B : ℝ) / ((p : ℝ) * strongMonoModulus υ μ_f) ≤ c₀)
    (hc₁_top : (p : ℝ) * strongMonoModulus υ μ_f * c₀ ≤ c₁)
    (k : ℕ) :
    let μ := strongMonoModulus υ μ_f
    (∫ ω, wError
      (asynPDPrimal C Λ υ gradℓ gradg g (diminishingStep c₀ c₁) (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      (asynPDDual C Λ υ gradℓ gradg g (diminishingStep c₀ c₁) (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      θStar lamStar ∂P) ≤
      (∏ j ∈ Finset.Icc 1 ((k + 1) / B),
        (1 - (p : ℝ) * μ *
          diminishingStep c₀ c₁ ((k + 1) % B + (j - 1) * B + 1))) *
        ((∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
          (B : ℝ) * (2 * (n * (primalGradBound m n M D_Λ + M) + 2 * M) * D *
            diminishingStep c₀ c₁ 1 +
            (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D_Λ + c2Rep m M D υ) *
              diminishingStep c₀ c₁ 1 ^ 2)) +
      if 1 ≤ (k + 1) / B then
        (2 * cTotalRep m n p B tauBar ((p : ℝ) * μ / 2) (delayStepRatio tauBar B)
          (maxVarSq σ) (maxSmooth L_f) D D_Λ M υ (consSmoothNorm L_g)
          (gradMapLipRep m (maxSmooth L_f) M D_Λ (consSmoothNorm L_g) υ) /
          ((p : ℝ) * μ)) *
          diminishingStep c₀ c₁ ((k + 1) % B + ((k + 1) / B - 1) * B + 1)
      else 0 := by
  dsimp only
  set μ := strongMonoModulus υ μ_f
  have hμ_pos : 0 < μ := strongMonoModulus_pos hn hυ fun i ↦ (hA2 i).2.1
  have ha_pos : 0 < (p : ℝ) * μ := mul_pos (Nat.cast_pos.mpr hp_pos) hμ_pos
  have hB_pos : 0 < B := by
    obtain ⟨ω₀, _⟩ := Filter.nonempty_of_mem (Filter.univ_mem (f := ae P))
    exact lt_of_lt_of_le hp_pos ((hA6 ω₀).2.1)
  obtain ⟨hγ_pos, hγ_anti, hγ_top1, hγ_ratio⟩ :=
    diminishingStep_satisfies_hypotheses hp_pos hB_pos hμ_pos hc₀ hc₁_top
  have hγ_top2 : diminishingStep c₀ c₁ 1 ≤ 2 / ((p : ℝ) * μ) :=
    hγ_top1.trans (by gcongr; norm_num)
  have hconv := asynPD_convergence hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg hΛ_bd
    hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hA6 hp_pos hA5 hθ₀ hlam₀
    hγ_pos hγ_anti hγ_top2 hγ_ratio k
  dsimp only at hconv
  have hprod_eq : (∏ j ∈ Finset.Icc 1 ((k + 1) / B),
      |1 - (p : ℝ) * μ * diminishingStep c₀ c₁ ((k + 1) % B + (j - 1) * B + 1)|) =
      ∏ j ∈ Finset.Icc 1 ((k + 1) / B),
        (1 - (p : ℝ) * μ * diminishingStep c₀ c₁ ((k + 1) % B + (j - 1) * B + 1)) := by
    refine Finset.prod_congr rfl fun j _ ↦ abs_of_nonneg ?_
    have hle : diminishingStep c₀ c₁ ((k + 1) % B + (j - 1) * B + 1) ≤ 1 / ((p : ℝ) * μ) :=
      (hγ_anti (Nat.zero_le _)).trans hγ_top1
    have h1 := (le_div_iff₀ ha_pos).mp hle
    linarith
  rwa [hprod_eq] at hconv

/-- Specialization of `asynPD_convergence_diminishingStep` when `0 ∈ Λ` (so `‖λ‖ ≤ D`). -/
theorem asynPD_convergence_diminishingStep_of_zero_mem {n d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω}
    {ZSpace : Fin n → Type*} [∀ i, MeasurableSpace (ZSpace i)]
    [∀ i, TopologicalSpace (ZSpace i)] [∀ i, HereditarilyLindelofSpace (ZSpace i)]
    (hn : 0 < n) {υ D M c₀ c₁ : ℝ} (hυ : 0 < υ)
    {C : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hC_ne : ∀ r, (C r).Nonempty) (hC_cl : ∀ r, IsClosed (C r)) (hC_cv : ∀ r, Convex ℝ (C r))
    {Λ : Set (DualVec m)} (hΛ_cl : IsClosed Λ) (hΛ_cv : Convex ℝ Λ)
    (hΛ_nonneg : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j) (hΛ_zero : (0 : DualVec m) ∈ Λ)
    {𝒟 : ∀ i, Measure (ZSpace i)} [∀ i, IsProbabilityMeasure (𝒟 i)]
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L_f μ_f : Fin n → ℝ}
    (hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f)
    {gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradℓ : ∀ i, EuclideanSpace ℝ (Fin d) → ZSpace i → EuclideanSpace ℝ (Fin d)}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {L_g : Fin m → ℝ}
    (hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M)
    (hA3 : IsConvexSmoothResourceCons C g gradg L_g)
    {θStar : PrimalVec n d} {lamStar : DualVec m}
    (hθStar : θStar ∈ productSet C) (hlamStar : lamStar ∈ Λ)
    (hsaddle : IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) θStar lamStar)
    {σ : Fin n → ℝ} (hA4 : IsBoundedStocGradVar 𝒟 gradℓ gradf θStar σ)
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {θ₀ : Ω → PrimalVec n d} {lam₀ : Ω → DualVec m}
    {activePrimal : Ω → ℕ → Fin n → Prop} {activeDual : Ω → ℕ → Prop}
    {τP : Ω → ℕ → Fin n → ℕ} {τS : Ω → ℕ → ℕ} {Z : Ω → ℕ → ∀ i : Fin n, ZSpace i}
    (h_filt : IsAsynPDFiltration P ℱ C 𝒟 gradℓ gradf θ₀ lam₀ activePrimal activeDual τP τS Z)
    {p B : ℕ} (hA6 : ∀ ω, IsBoundedExecWindow (activePrimal ω) (activeDual ω) p B)
    (hp_pos : 0 < p)
    {tauBar : ℕ} (hA5 : ∀ ω, IsBoundedAsynDelay (τP ω) (τS ω) tauBar)
    (hθ₀ : ∀ ω, θ₀ ω ∈ productSet C) (hlam₀ : ∀ ω, lam₀ ω ∈ Λ)
    (hc₀ : 4 * (B : ℝ) / ((p : ℝ) * strongMonoModulus υ μ_f) ≤ c₀)
    (hc₁_top : (p : ℝ) * strongMonoModulus υ μ_f * c₀ ≤ c₁)
    (k : ℕ) :
    let μ := strongMonoModulus υ μ_f
    (∫ ω, wError
      (asynPDPrimal C Λ υ gradℓ gradg g (diminishingStep c₀ c₁) (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      (asynPDDual C Λ υ gradℓ gradg g (diminishingStep c₀ c₁) (activePrimal ω) (activeDual ω)
        (τP ω) (τS ω) (Z ω) (θ₀ ω) (lam₀ ω) (k + 1))
      θStar lamStar ∂P) ≤
      (∏ j ∈ Finset.Icc 1 ((k + 1) / B),
        (1 - (p : ℝ) * μ *
          diminishingStep c₀ c₁ ((k + 1) % B + (j - 1) * B + 1))) *
        ((∫ ω, wError (θ₀ ω) (lam₀ ω) θStar lamStar ∂P) +
          (B : ℝ) * (2 * (n * (primalGradBound m n M D + M) + 2 * M) * D *
            diminishingStep c₀ c₁ 1 +
            (n * c1Rep m n (maxVarSq σ) (maxSmooth L_f) D M D + c2Rep m M D υ) *
              diminishingStep c₀ c₁ 1 ^ 2)) +
      if 1 ≤ (k + 1) / B then
        (2 * cTotalRep m n p B tauBar ((p : ℝ) * μ / 2) (delayStepRatio tauBar B)
          (maxVarSq σ) (maxSmooth L_f) D D M υ (consSmoothNorm L_g)
          (gradMapLipRep m (maxSmooth L_f) M D (consSmoothNorm L_g) υ) /
          ((p : ℝ) * μ)) *
          diminishingStep c₀ c₁ ((k + 1) % B + ((k + 1) / B - 1) * B + 1)
      else 0 :=
  asynPD_convergence_diminishingStep hn hυ hC_ne hC_cl hC_cv hΛ_cl hΛ_cv hΛ_nonneg
    (fun lam hlam ↦ by simpa only [sub_zero] using hA1.2.2.2.1 lam hlam 0 hΛ_zero)
    hA2 hA1 hA3 hθStar hlamStar hsaddle hA4 h_filt hA6 hp_pos hA5 hθ₀ hlam₀ hc₀ hc₁_top k

end DiminishingStepSize

/-! ### Intended-Domain Joint Satisfiability Benchmark (Section IV, `\label{sec:simu}`) -/

section BenchmarkJointSatisfiability

/-- **Intended-domain joint non-vacuity witness (`\label{sec:simu}`, ll. 740–748)**:
exhibits a concrete 5-worker (`n = 5`), 1-constraint (`m = 1`), 1-dimensional (`d = 1`)
distributed resource allocation system with heterogeneous quadratic objectives, constraint
`g(x̄) = x̄ - 5 ≤ 0`, feasible intervals `Cᵢ`, dual interval `Λ = [0, 10]` containing `0`,
Tikhonov regularizer `υ = 10⁻⁵`, delays `τ_i = 2, τ_s = 1`, window `(p, B) = (1, 10)`, and
diminishing step size `γ_t = c₀ / (c₁ + t)` simultaneously satisfying A1–A6, unique saddle-point
existence, and all Theorem 1 step-size conditions. -/
theorem section4_benchmark_joint_satisfiability :
    let n : ℕ := 5
    let d : ℕ := 1
    let m : ℕ := 1
    let υ : ℝ := (10 : ℝ)⁻¹ ^ 5
    let C : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
      if i.val < 3 then {x | x 0 ∈ Set.Icc 0 7} else {x | x 0 ∈ Set.Icc 0 10}
    let Λ : Set (DualVec m) := {lam | lam 0 ∈ Set.Icc 0 10}
    let 𝒟 : ∀ _i : Fin n, Measure ℝ := fun _ ↦ Measure.dirac 0
    let zBar : Fin n → ℝ := fun i ↦ if i.val < 3 then 10 else 12
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ (x 0 - zBar i) ^ 2
    let gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦
      WithLp.toLp 2 fun _ ↦ 2 * (x 0 - zBar i)
    let gradℓ : ∀ _i : Fin n, EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
      fun i x z ↦ WithLp.toLp 2 fun _ ↦ 2 * (x 0 - (zBar i + z))
    let g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ x 0 - 5
    let gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦
      WithLp.toLp 2 fun _ ↦ 1
    let L_f : Fin n → ℝ := fun _ ↦ 2
    let μ_f : Fin n → ℝ := fun _ ↦ 2
    let L_g : Fin m → ℝ := fun _ ↦ 0
    let D : ℝ := 25
    let M : ℝ := 30
    let p : ℕ := 1
    let B : ℕ := 10
    let tauBar : ℕ := 2
    let μ := strongMonoModulus υ μ_f
    let c₀ : ℝ := 4 * (B : ℝ) / ((p : ℝ) * μ)
    let c₁ : ℝ := (p : ℝ) * μ * c₀
    let γ := diminishingStep c₀ c₁
    let activePrimal : ℕ → Fin n → Prop := fun k _ ↦ k % B = 0
    let activeDual : ℕ → Prop := fun k ↦ k % B = 0
    let τP : ℕ → Fin n → ℕ := fun _ _ ↦ 2
    let τS : ℕ → ℕ := fun _ ↦ 1
    IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M ∧
    IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f ∧
    IsConvexSmoothResourceCons C g gradg L_g ∧
    IsBoundedAsynDelay τP τS tauBar ∧
    IsBoundedExecWindow activePrimal activeDual p B ∧
    (∀ s : ℕ, 1 ≤ s → γ s / γ (s + B) ≤ 1 + ((p : ℝ) * μ / 2) * γ (s + B)) ∧
    ∃! wStar : PrimalVec n d × DualVec m,
      WithLp.toLp 2 wStar ∈ primalDualSet C Λ ∧
        IsSaddlePointOn (productSet C) Λ (regLagrangian υ f g) wStar.1 wStar.2 := by
  dsimp only
  set n : ℕ := 5
  set d : ℕ := 1
  set m : ℕ := 1
  set υ : ℝ := (10 : ℝ)⁻¹ ^ 5
  set C : Fin n → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦
    if i.val < 3 then {x | x 0 ∈ Set.Icc 0 7} else {x | x 0 ∈ Set.Icc 0 10}
  set Λ : Set (DualVec m) := {lam | lam 0 ∈ Set.Icc 0 10}
  set 𝒟 : ∀ _i : Fin n, Measure ℝ := fun _ ↦ Measure.dirac 0
  set zBar : Fin n → ℝ := fun i ↦ if i.val < 3 then 10 else 12
  set f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ (x 0 - zBar i) ^ 2
  set gradf : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun i x ↦
    WithLp.toLp 2 fun _ ↦ 2 * (x 0 - zBar i)
  set gradℓ : ∀ _i : Fin n, EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) :=
    fun i x z ↦ WithLp.toLp 2 fun _ ↦ 2 * (x 0 - (zBar i + z))
  set g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ x 0 - 5
  set gradg : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ _ ↦
    WithLp.toLp 2 fun _ ↦ 1
  set L_f : Fin n → ℝ := fun _ ↦ 2
  set μ_f : Fin n → ℝ := fun _ ↦ 2
  set L_g : Fin m → ℝ := fun _ ↦ 0
  set D : ℝ := 25
  set M : ℝ := 30
  set p : ℕ := 1
  set B : ℕ := 10
  set tauBar : ℕ := 2
  have hn : 0 < n := by decide
  have hυ : 0 < υ := by positivity
  have hΛ0 : (0 : DualVec m) ∈ Λ := by
    change (0 : DualVec m) 0 ∈ Set.Icc 0 10
    simp
  have hΛ_nn : ∀ lam ∈ Λ, ∀ j, 0 ≤ lam j := fun lam hlam j ↦ by
    fin_cases j; exact hlam.1
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    dsimp only [C]; split_ifs <;> exact ⟨0, by simp⟩
  have hC_cl : ∀ i, IsClosed (C i) := fun i ↦ by
    dsimp only [C]
    split_ifs <;>
      exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0) |>.inter
        (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hC_cv : ∀ i, Convex ℝ (C i) := fun i ↦ by
    dsimp only [C]
    split_ifs <;>
      · intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul] at hx hy ⊢
        constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hΛ_cl : IsClosed Λ :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0) |>.inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  have hΛ_cv : Convex ℝ Λ := by
    intro x hx y hy a b ha hb hab
    simp only [Λ, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hC_coord : ∀ i (x : EuclideanSpace ℝ (Fin d)),
      x ∈ C i → 0 ≤ x 0 ∧ x 0 ≤ 10 := fun i x hx ↦ by
    dsimp only [C] at hx
    split_ifs at hx with hi
    · exact ⟨hx.1, hx.2.trans (by norm_num)⟩
    · exact hx
  have hA1 : IsBoundedResourceAlloc C Λ 𝒟 gradg gradℓ g υ D M := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro θ hθ θ' hθ'
      have hsq : ‖θ - θ'‖ ^ 2 ≤ D ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simp only [PiLp.sub_apply]
        have hsum : ∑ i : Fin n, ‖θ i - θ' i‖ ^ 2 ≤ 5 * 100 := by
          calc ∑ i : Fin n, ‖θ i - θ' i‖ ^ 2
              ≤ ∑ _i : Fin n, (100 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
                simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
                  Real.norm_eq_abs, sq_abs]
                have h1 := hC_coord i (θ i) (hθ i)
                have h2 := hC_coord i (θ' i) (hθ' i)
                nlinarith
            _ = 5 * 100 := by simp [n]
        linarith
      exact le_of_sq_le_sq hsq (by norm_num [D])
    · intro lam hlam lam' hlam'
      have hsq : ‖lam - lam'‖ ^ 2 ≤ D ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs,
          sq_abs]
        have h1 : 0 ≤ lam 0 ∧ lam 0 ≤ 10 := hlam
        have h2 : 0 ≤ lam' 0 ∧ lam' 0 ≤ 10 := hlam'
        nlinarith
      exact le_of_sq_le_sq hsq (by norm_num [D])
    · intro θ _ j
      fin_cases j
      rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp [gradg, M]
    · intro θ hθ lam hlam z hz
      have hz0 : ∀ i, z i = 0 := fun i ↦ by
        by_contra hne
        have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
        have hmem : z i ∈ ({0}ᶜ : Set ℝ) := Set.mem_compl_singleton_iff.mpr hne
        have hpos := (Measure.mem_support_iff_forall (z i)).mp (hz i) ({0}ᶜ) (hopen.mem_nhds hmem)
        simp [𝒟, Measure.dirac_apply' _ hopen.measurableSet] at hpos
      have havg_bd : 0 ≤ (avgPrimal θ) 0 ∧ (avgPrimal θ) 0 ≤ 10 := by
        rw [avgPrimal_def]
        simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
        have hsum1 : 0 ≤ ∑ i : Fin n, (θ i) 0 :=
          Finset.sum_nonneg fun i _ ↦ (hC_coord i (θ i) (hθ i)).1
        have hsum2 : ∑ i : Fin n, (θ i) 0 ≤ 50 := by
          calc ∑ i : Fin n, (θ i) 0 ≤ ∑ _i : Fin n, (10 : ℝ) :=
                Finset.sum_le_sum fun i _ ↦ (hC_coord i (θ i) (hθ i)).2
            _ = 50 := by norm_num [n]
        constructor <;> linarith [show (n : ℝ) = 5 by norm_num]
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [PiLp.norm_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.add_apply, PiLp.smul_apply,
          jacMul_def, WithLp.ofLp_sum, Finset.sum_apply, gradℓ, gradg, hz0 i, add_zero, smul_eq_mul,
          mul_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        have hxi := hC_coord i (θ i) (hθ i)
        have hzb : 10 ≤ zBar i ∧ zBar i ≤ 12 := by
          dsimp only [zBar]; split_ifs <;> norm_num
        have hlam0 : 0 ≤ lam 0 ∧ lam 0 ≤ 10 := hlam
        rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, abs_le]
        constructor <;> linarith [show (n : ℝ) = 5 by norm_num]
      · rw [gVec_def, PiLp.norm_eq_of_L2, Finset.univ_unique]
        simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, g, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]
        have hlam0 : 0 ≤ lam 0 ∧ lam 0 ≤ 10 := hlam
        rw [abs_le]
        norm_num [υ, M]
        constructor <;> linarith
  have hA2 : IsSmoothStronglyConvexLocalObj C f gradf L_f μ_f := fun i ↦ by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro x _
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
      refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_)
        (by simpa using (continuous_id.sub (continuous_const (y := x))).norm.tendsto x)
      have hdiff : f i y - f i x -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradf i x)) (y - x) =
          ((y - x) 0) ^ 2 := by
        simp only [f, gradf, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
          PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          RCLike.inner_apply, conj_trivial]
        ring
      rw [hdiff, Real.norm_eq_abs, abs_sq]
      have hle : ((y - x) 0) ^ 2 ≤ ‖y - x‖ ^ 2 :=
        sq_le_sq.mpr (by rw [abs_norm, ← Real.norm_eq_abs]; exact PiLp.norm_apply_le (y - x) 0)
      by_cases h0 : ‖y - x‖ = 0
      · simp [h0]
      · calc ‖y - x‖⁻¹ * ((y - x) 0) ^ 2
            ≤ ‖y - x‖⁻¹ * ‖y - x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (norm_nonneg _))
          _ = ‖y - x‖ := by field_simp [h0]
    · intro x _ y _
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, gradf,
        Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs, L_f]
      rw [show 2 * (x 0 - zBar i) - 2 * (y 0 - zBar i) = 2 * (x 0 - y 0) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    · intro x _ y _
      simp only [f, gradf, μ_f, PiLp.inner_apply, PiLp.sub_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, RCLike.inner_apply, conj_trivial]
      rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique]
      simp only [Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply, Real.norm_eq_abs,
        sq_abs]
      nlinarith
  have hA3 : IsConvexSmoothResourceCons C g gradg L_g := fun j ↦ by
    fin_cases j
    refine ⟨le_rfl, ?_, ?_, ?_⟩
    · refine ⟨convex_convexHull ℝ (⋃ i, C i), fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · intro x _
      rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
      have hzero : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x‖⁻¹ * ‖g 0 y - g 0 x -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradg 0 x)) (y - x)‖) = 0 := by
        ext y
        have hdiff : g 0 y - g 0 x -
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradg 0 x)) (y - x) = 0 := by
          simp only [g, gradg, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
            PiLp.sub_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            RCLike.inner_apply, conj_trivial]
          ring
        simp only [hdiff, norm_zero, mul_zero, Pi.zero_apply]
      rw [hzero]
      exact tendsto_const_nhds
    · intro x _ y _
      simp [gradg, L_g]
  have hA5 : IsBoundedAsynDelay (n := n) (fun _ _ ↦ 2) (fun _ ↦ 1) tauBar :=
    ⟨by dsimp [tauBar]; omega, fun _ ↦ ⟨fun _ ↦ by dsimp [tauBar]; omega, by dsimp [tauBar]; omega⟩⟩
  have hA6 : IsBoundedExecWindow (n := n) (fun k _ ↦ k % B = 0) (fun k ↦ k % B = 0) p B := by
    refine ⟨by omega, by omega, fun k ↦ ?_⟩
    have hcnt : (∑ s ∈ Finset.Ico k (k + B), @ite ℕ (s % B = 0) (Classical.propDecidable _) 1 0) =
        p := by
      have hB10 : B = 10 := rfl
      have hp1 : p = 1 := rfl
      rw [hB10, hp1]
      have hmod : (k + (10 - k % 10) % 10) ∈ Finset.Ico k (k + 10) := by
        rw [Finset.mem_Ico]; omega
      have huniq : ∀ s ∈ Finset.Ico k (k + 10),
          (s % 10 = 0) ↔ s = k + (10 - k % 10) % 10 := fun s hs ↦ by
        rw [Finset.mem_Ico] at hs; omega
      calc ∑ s ∈ Finset.Ico k (k + 10), @ite ℕ (s % 10 = 0) (Classical.propDecidable _) 1 0
          = ∑ s ∈ Finset.Ico k (k + 10),
              if s = k + (10 - k % 10) % 10 then 1 else 0 :=
            Finset.sum_congr rfl fun s hs ↦ by
              by_cases h : s % 10 = 0
              · have h' := (huniq s hs).mp h
                rw [ite_eq_left h, ite_eq_left h']
              · have h' : s ≠ k + (10 - k % 10) % 10 := fun heq ↦ h ((huniq s hs).mpr heq)
                rw [ite_eq_right (fun hp ↦ absurd hp h), ite_eq_right (fun hp ↦ absurd hp h')]
        _ = 1 := by simp [hmod]
    exact ⟨fun _ ↦ hcnt, hcnt⟩
  set μ := strongMonoModulus υ μ_f
  have hμ_pos : 0 < μ := strongMonoModulus_pos hn hυ fun _ ↦ by norm_num
  have hstep := diminishingStep_satisfies_hypotheses (p := p) (B := B)
    (by omega) (by omega) hμ_pos (c₀ := 4 * (B : ℝ) / ((p : ℝ) * μ))
    (c₁ := (p : ℝ) * μ * (4 * (B : ℝ) / ((p : ℝ) * μ))) le_rfl le_rfl
  have hsaddle := existsUnique_saddlePoint_regLagrangian hn hυ (by norm_num : (0 : ℝ) ≤ D)
    hC_ne hC_cl hC_cv ⟨0, hΛ0⟩ hΛ_cl hΛ_cv hΛ_nn
    (fun lam hlam ↦ by simpa only [sub_zero] using hA1.2.2.2.1 lam hlam 0 hΛ0) hA2 hA3 hA1
  refine ⟨hA1, hA2, hA3, hA5, hA6, hstep.2.2.2, ?_⟩
  obtain ⟨wStar, ⟨hw1, hw2, hws⟩, huniq⟩ := hsaddle
  exact ⟨wStar, ⟨⟨hw1, hw2⟩, hws⟩, fun y ⟨hy_mem, hys⟩ ↦ huniq y ⟨hy_mem.1, hy_mem.2, hys⟩⟩

end BenchmarkJointSatisfiability

end Papers.arxiv_2509_01172
