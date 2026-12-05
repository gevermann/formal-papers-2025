module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Xuzhe Xia, Nicholas Kwan, and Lele Wang,
"On the Worst-Case Complexity of Gibbs Decoding for Reed--Muller Codes", arXiv:2505.00974 (v1),
https://arxiv.org/abs/2505.00974. Original paper copyright (c) 2025 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2505.00974/README.md.
-/

public import Papers.arxiv_2505_00974.BinomialRateBounds
public import Papers.arxiv_2505_00974.BottleneckConstruction

/-!
# Worst-Case Superpolynomial Mixing Time of Gibbs Decoding for Reed–Muller Codes

This module formalizes **Theorem 3** (`\label{mainthm}`, `main.tex` lines 300–311, 443–476) of
`arXiv:2505.00974v1` in its **literal unit-constant exponent form**
$T_{\mathrm{mix}} = \Omega(\exp(\sqrt{n_j} \exp(-\sqrt{\log n_j})))$ across the entire
positive-rate sub-capacity regime $0 < p < 1/2$, $0 < R < 1 - H_2(p)$ (and also at $R = 0$
whenever $r_j \ge 1$ eventually).

We combine two complementary bottleneck arguments:
1. **Constant-monomial half-space cut** (`rmConstantHalfSpaceCut_mixingTime_ge`,
   `theorem3_gibbs_rm_exp_linear_mixing`): partitioning messages by the constant-monomial
   coordinate $\mathbf{m}_\emptyset \in \{0, 1\}$ gives an $\exp(\Omega(n_j))$ mixing-time lower
   bound across all $0 < R < 1 - H_2(p)$ (using the exact identity
   $\frac{1}{2}\log\frac{1-p}{p} - (1 - H_2(p))\log 2 = -\frac{1}{2}\log(4p(1-p)) +
   p\log\frac{1-p}{p} > 0$), which strictly implies the literal Theorem 3 bound with $c = 1$.
2. **The paper's Lemma 3 + Lemma 4 + finite-$m$ Hoeffding argument**
   (`theorem3_gibbs_rm_slow_mixing_via_lemma4`,
   `theorem3_gibbs_rm_slow_mixing_unit_const_via_lemma4`): yields the literal $c = 1$ bound via
   the singleton bottleneck $\mathbf{y}_j = \mathrm{rmHardReceivedVec}(q, m_j)$ for all
   $0 \le R < \min(1 - H_2(p), 1 - \exp(-2 / \log 2))$ ($\approx 0.9442$, including $R = 0$ when
   $r_j \ge 1$ eventually) and a rate-dependent inner constant $c > 0$ for all $0 < R < 1 - H_2(p)$.

It also provides:
- A concrete intended-domain non-vacuity witness (`exists_rm_gibbs_slow_mixing_witness`) at
  crossover probability $p = 1/10$, target rate $R = 1/2 < 1 - H_2(1/10)$, and
  $\mathrm{RM}(j + 1, 2j + 2)$.
- A formal boundary counterexample (`not_theorem3_at_rate_zero`) showing that the literal
  statement at $R = 0$ (without $0 < R$ or $r_j \ge 1$) is refuted by $\mathrm{RM}(0, j)$, whose
  Gibbs decoder mixes in at most $1$ step.

## Main declarations

* `Papers.«arxiv-2505.00974».theorem3_gibbs_rm_slow_mixing`: **Theorem 3** in its literal
  unit-constant exponent form across the full sub-capacity regime $0 < p < 1/2$,
  $0 < R < 1 - H_2(p)$, yielding typical pairs $(\mathbf{c}_j, \mathbf{y}_j)$ with
  $T_{\mathrm{mix}}(\mathbf{y}_j) \ge \kappa \exp(\sqrt{n_j} \exp(-\sqrt{\log n_j}))$ for every
  $\kappa > 0$.
* `Papers.«arxiv-2505.00974».theorem3_gibbs_rm_slow_mixing_of_pos_order`: **Theorem 3** in its
  literal unit-constant exponent form across the full half-line $R < 1 - H_2(p)$ (including
  $R = 0$) whenever $1 \le r_j$ eventually.
* `Papers.«arxiv-2505.00974».theorem3_gibbs_rm_exp_linear_mixing`: stronger $\exp(\Omega(n_j))$
  worst-case mixing bound via the constant-monomial half-space cut for all $0 < R < 1 - H_2(p)$.
* `Papers.«arxiv-2505.00974».theorem3_gibbs_rm_slow_mixing_via_lemma4`,
  `Papers.«arxiv-2505.00974».theorem3_gibbs_rm_slow_mixing_unit_const_via_lemma4`: direct
  Lemma 3 + Lemma 4 + Hoeffding specializations following Section IV of `main.tex`.
* `Papers.«arxiv-2505.00974».exists_rm_gibbs_slow_mixing_witness`: concrete intended-domain
  non-vacuity witness at $p = 1/10, R = 1/2, r_j = j + 1, m_j = 2 j + 2$.
* `Papers.«arxiv-2505.00974».not_theorem3_at_rate_zero`: formal counterexample at $p = 1/4, R = 0$.

## Source correspondence

* `main.tex` (Section III, Theorem 3 `\label{mainthm}`,
  lines 300–311; Section IV, Proof of Theorem 3, lines 441–476).

## Formalization notes

* On `main.tex` line 302, Theorem 3 omits $0 < p$ and $0 < R$ (or $r_j \ge 1$ eventually); at
  $R = 0$, $\mathrm{RM}(0, j)$ satisfies $m_j \to \infty$ and $\mathrm{rmRate}(0, j) \to 0$, yet
  its Gibbs decoder mixes in at most $1$ step (`not_theorem3_at_rate_zero`).
* On `main.tex` lines 461–475, the proof's normal approximation suppresses the quantile factor
  $c = \Phi^{-1}(R)$ inside $\exp(-\cdots \sqrt{\log n})$. While the singleton Lemma 4
  construction yields literal $c = 1$ only below the quantile threshold, the constant-monomial
  half-space cut establishes literal Theorem 3 ($c = 1$) across all $0 < R < 1 - H_2(p)$. See
  `Papers/arxiv-2505.00974/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Finset Filter
open scoped BigOperators Matrix Topology

/-! ### 1. Asymptotic Exponent and Mixing-Time Lower Bound Helpers -/

private lemma rm_order_and_q_bounds_of_pos {R : ℝ} {q : ℕ} {r m : ℕ → ℕ}
    (hR0 : 0 < R) (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∀ᶠ j in Filter.atTop, 1 ≤ r j ∧ q ≤ m j := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / R)
  let N : ℕ := max (max 1 q) N₁
  have hEv_m : ∀ᶠ j in Filter.atTop, N ≤ m j := hm.eventually (Filter.eventually_ge_atTop N)
  have hEv_R : ∀ᶠ j in Filter.atTop, R / 2 < rmRate (r j) (m j) :=
    (tendsto_order.mp hR).1 (R / 2) (by linarith)
  refine (hEv_m.and hEv_R).mono ?_
  rintro j ⟨hmN, hR_low⟩
  have hmq : q ≤ m j := le_trans (le_trans (le_max_right 1 q) (le_max_left _ _)) hmN
  have hmN₁ : N₁ ≤ m j := le_trans (le_max_right _ _) hmN
  have hr1 : 1 ≤ r j := by
    refine one_le_of_two_pow_inv_lt_rmRate (lt_trans ?_ hR_low)
    have hpow_gt : 2 / R < (2 : ℝ) ^ (m j) := by
      calc
        2 / R < (N₁ : ℝ) := hN₁
        _ ≤ (m j : ℝ) := Nat.cast_le.mpr hmN₁
        _ ≤ ((2 ^ m j : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.lt_two_pow_self.le)
        _ = (2 : ℝ) ^ (m j) := by rw [Nat.cast_pow, Nat.cast_ofNat]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hmul := (div_lt_iff₀ hR0).mp hpow_gt
    linarith
  exact ⟨hr1, hmq⟩

private lemma rm_eventually_exponent_bounds_core {c₀ c κ : ℝ} {q : ℕ} {r m : ℕ → ℕ}
    (hc₀ : 0 < c₀) (hc : c₀ * Real.sqrt (Real.log 2) < c) (hκ : 0 < κ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (h_order : ∀ᶠ j in Filter.atTop, 1 ≤ r j ∧ q ≤ m j)
    (h_ub : ∀ᶠ j in Filter.atTop, (r j : ℝ) ≤ (m j : ℝ) / 2 + c₀ * Real.sqrt (m j)) :
    ∀ᶠ j in Filter.atTop,
      1 ≤ r j ∧
        q ≤ m j ∧
        r j + q - 1 ≤ m j ∧
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
            Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
          κ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  let δ : ℝ := (c - c₀ * Real.sqrt (Real.log 2)) * Real.sqrt (Real.log 2)
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hc) hsqrt_log2_pos
  let B : ℝ :=
    max (2 * c₀ + 2 * (q : ℝ) + 2) ((Real.log 2 * ((q : ℝ) - 1) - Real.log κ) / δ)
  have hB_nonneg : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (B ^ 2)
  have hEv_m : ∀ᶠ j in Filter.atTop, N₂ ≤ m j := hm.eventually (Filter.eventually_ge_atTop N₂)
  refine (h_order.and (h_ub.and hEv_m)).mono ?_
  rintro j ⟨⟨hr1, hmq⟩, hr_ub, hmN₂⟩
  have hB_le_sqrt : B ≤ Real.sqrt (m j) := by
    have hsq : B ^ 2 ≤ (m j : ℝ) := le_trans hN₂ (Nat.cast_le.mpr hmN₂)
    calc
      B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB_nonneg).symm
      _ ≤ Real.sqrt (m j) := Real.sqrt_le_sqrt hsq
  have hB₁ : 2 * c₀ + 2 * (q : ℝ) + 2 ≤ Real.sqrt (m j) :=
    le_trans (le_max_left _ _) hB_le_sqrt
  have hB₂ : (Real.log 2 * ((q : ℝ) - 1) - Real.log κ) / δ ≤ Real.sqrt (m j) :=
    le_trans (le_max_right _ _) hB_le_sqrt
  have hrq1 : 1 ≤ r j + q := by omega
  have hrqm : r j + q - 1 ≤ m j := by
    have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hsqrt_sq : Real.sqrt (m j) * Real.sqrt (m j) = (m j : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg (m j))
    have hreal : ((r j + q - 1 : ℕ) : ℝ) ≤ (m j : ℝ) := by
      rw [Nat.cast_sub hrq1, Nat.cast_add, Nat.cast_one]
      nlinarith
    exact Nat.cast_le.mp hreal
  refine ⟨hr1, hmq, hrqm, ?_⟩
  have hpow_sub := sqrt_two_pow_mul_exp_le_two_pow_sub hrq1 hrqm hr_ub
  have hexp_le :
      Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
        κ * (2 : ℝ) ^ (-c₀ * Real.sqrt (m j) - (q : ℝ) + 1) := by
    have hδ_mul : Real.log 2 * ((q : ℝ) - 1) - Real.log κ ≤ δ * Real.sqrt (m j) := by
      have := (div_le_iff₀ hδ_pos).mp hB₂
      linarith
    have hδ_eq :
        δ * Real.sqrt (m j) =
          c * (Real.sqrt (Real.log 2) * Real.sqrt (m j)) -
            Real.log 2 * c₀ * Real.sqrt (m j) := by
      dsimp [δ]
      have hsq_log2 : Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = Real.log 2 :=
        Real.mul_self_sqrt hlog2_pos.le
      linear_combination -c₀ * Real.sqrt (m j) * hsq_log2
    rw [sqrt_log_two_pow, ← Real.exp_log hκ,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add, Real.exp_le_exp]
    linarith
  calc
    Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
        Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
          (κ * (2 : ℝ) ^ (-c₀ * Real.sqrt (m j) - (q : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg _)
    _ = κ * (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
          (2 : ℝ) ^ (-c₀ * Real.sqrt (m j) - (q : ℝ) + 1)) := by
      ring
    _ ≤ κ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_sub hκ.le

private lemma tendsto_sqrt_mul_exp_neg_atTop (c : ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦
        Real.sqrt ((2 ^ m : ℕ) : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log ((2 ^ m : ℕ) : ℝ))))
      Filter.atTop Filter.atTop := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq :
      (fun m : ℕ ↦
        Real.sqrt ((2 ^ m : ℕ) : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log ((2 ^ m : ℕ) : ℝ)))) =
        fun m : ℕ ↦
          Real.exp ((m : ℝ) * (Real.log 2 / 2) -
            c * Real.sqrt (Real.log 2) * Real.sqrt (m : ℝ)) := by
    funext m
    rw [sqrt_two_pow_eq_rpow_half, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      sqrt_log_two_pow, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  refine Real.tendsto_exp_atTop.comp ?_
  have hsq :
      Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlin :
      Filter.Tendsto
        (fun x : ℝ ↦ x * ((Real.log 2 / 2) * x - c * Real.sqrt (Real.log 2)))
        Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_atTop₀ tendsto_id
      ((tendsto_id.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hcomp := hlin.comp hsq
  refine hcomp.congr' (Eventually.of_forall fun m ↦ ?_)
  dsimp
  have hm_sq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  calc
    Real.sqrt (m : ℝ) * ((Real.log 2 / 2) * Real.sqrt (m : ℝ) - c * Real.sqrt (Real.log 2))
      = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) * (Real.log 2 / 2) -
          c * Real.sqrt (Real.log 2) * Real.sqrt (m : ℝ) := by ring
    _ = (m : ℝ) * (Real.log 2 / 2) - c * Real.sqrt (Real.log 2) * Real.sqrt (m : ℝ) := by
      rw [hm_sq]

private lemma rm_eventually_exponent_ge_shift_of_lt {c₀ c κ₀ : ℝ} {q : ℕ} {r m : ℕ → ℕ}
    (hc₀ : 0 < c₀) (hc : c₀ * Real.sqrt (Real.log 2) < c) (hκ₀ : 0 < κ₀)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (h_order : ∀ᶠ j in Filter.atTop, 1 ≤ r j ∧ q ≤ m j)
    (h_ub : ∀ᶠ j in Filter.atTop, (r j : ℝ) ≤ (m j : ℝ) / 2 + c₀ * Real.sqrt (m j))
    (K : ℝ) :
    ∀ᶠ j in Filter.atTop,
      1 ≤ r j ∧
        q ≤ m j ∧
        r j + q - 1 ≤ m j ∧
        Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
            Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) + K ≤
          κ₀ * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) := by
  have hcore := rm_eventually_exponent_bounds_core (q := q) hc₀ hc (by positivity : 0 < κ₀ / 2) hm
    h_order h_ub
  have hbig :
      ∀ᶠ j in Filter.atTop,
        K ≤ (κ₀ / 2) * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) := by
    have htend :
        Filter.Tendsto
          (fun j ↦
            Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
              Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))))
          Filter.atTop Filter.atTop :=
      (tendsto_sqrt_mul_exp_neg_atTop c).comp hm
    have hEvK := htend.eventually (Filter.eventually_ge_atTop K)
    refine (hcore.and hEvK).mono ?_
    rintro j ⟨⟨_, _, _, hle⟩, hge⟩
    exact hge.trans hle
  refine (hcore.and hbig).mono ?_
  rintro j ⟨⟨hr1, hmq, hrqm, h1⟩, h2⟩
  refine ⟨hr1, hmq, hrqm, ?_⟩
  have h1' :
      Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
          Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) + K ≤
        (κ₀ / 2) * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) +
          (κ₀ / 2) * ((2 ^ (m j - (r j + q - 1)) : ℕ) : ℝ) :=
    add_le_add h1 h2
  linarith

private lemma gibbs_mixing_ge_omega_term {p c κ : ℝ} {B n : ℕ} (hκ : 0 < κ)
    (hB :
      Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) +
          max 0 (Real.log (4 * κ)) ≤
        Real.log ((1 - p) / p) * (B : ℝ)) :
    κ * Real.exp (Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) ≤
      (1 / 4 : ℝ) * Real.exp (Real.log ((1 - p) / p) * (B : ℝ)) := by
  have hlog4k : Real.log (4 * κ) ≤ max 0 (Real.log (4 * κ)) := le_max_right _ _
  have harg :
      Real.log (4 * κ) + Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))) ≤
        Real.log ((1 - p) / p) * (B : ℝ) := by
    linarith
  have h4k_pos : 0 < 4 * κ := by positivity
  have hexp :
      4 * κ * Real.exp (Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) ≤
        Real.exp (Real.log ((1 - p) / p) * (B : ℝ)) := by
    calc
      4 * κ * Real.exp (Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ))))
        = Real.exp (Real.log (4 * κ)) *
            Real.exp (Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := by
          rw [Real.exp_log h4k_pos]
      _ = Real.exp
            (Real.log (4 * κ) +
              Real.sqrt (n : ℝ) * Real.exp (-c * Real.sqrt (Real.log (n : ℝ)))) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (Real.log ((1 - p) / p) * (B : ℝ)) := Real.exp_le_exp.mpr harg
  linarith

private theorem theorem3_core_of_quantile_bound {p c₀ c : ℝ} {r m : ℕ → ℕ}
    (hp0 : 0 < p) (hp : p < 1 / 2) (hc₀ : 0 < c₀) (hc : c₀ * Real.sqrt (Real.log 2) < c)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (h_order : ∀ᶠ j in Filter.atTop, 1 ≤ r j ∧ bscQuantileExp p ≤ m j)
    (h_ub : ∀ᶠ j in Filter.atTop, (r j : ℝ) ≤ (m j : ℝ) / 2 + c₀ * Real.sqrt (m j)) :
    ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
      (∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j) ∧
        (1 / 4 : ℝ) *
            Real.exp (Real.log ((1 - p) / p) *
              ((2 ^ (m j - (r j + bscQuantileExp p - 1)) : ℕ) : ℝ)) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) ∧
      (∀ κ > (0 : ℝ), ∀ᶠ j in Filter.atTop,
        κ * Real.exp
            (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
              Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  let q := bscQuantileExp p
  let c_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2 := fun j ↦ rmHardCodewordVec (m j)
  let y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2 := fun j ↦ rmHardReceivedVec q (m j)
  have hq2 : 2 ≤ q := two_le_bscQuantileExp hp0 hp
  have hq1 : 1 ≤ q := by omega
  have hratio_gt : 1 < (1 - p) / p := by
    rw [one_lt_div hp0]
    linarith
  have hlog_ratio_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos hratio_gt
  have hEv_mix :
      ∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j) ∧
        (1 / 4 : ℝ) *
            Real.exp (Real.log ((1 - p) / p) *
              ((2 ^ (m j - (r j + bscQuantileExp p - 1)) : ℕ) : ℝ)) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ) := by
    refine h_order.mono ?_
    rintro j ⟨hr1, hmq⟩
    have hm1 : 1 ≤ m j := by omega
    have hmem : c_seq j ∈ TauCeti.reedMullerCode (ZMod 2) ((r j : ℤ)) (m j) :=
      rmHardCodewordVec_mem_reedMullerCode hr1 hm1
    let msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2 :=
      (rmEncodingEquiv (r j) (m j)).symm ⟨c_seq j, hmem⟩
    have hmsg : msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j := by
      rw [← coe_rmEncodingEquiv_apply, LinearEquiv.apply_symm_apply]
    have htyp : y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) :=
      mem_bscCondTypicalSet_half_of_hammingDist_eq hp0 hp hmq
        (hammingDist_rmHardCodewordVec_rmHardReceivedVec hq1 hmq)
    have hmix_raw := (tvMixingTime_gibbs_rmHardReceivedVec_ge hp0 hp hr1 hmq).2
    have hmix :
        (1 / 4 : ℝ) *
            Real.exp (Real.log ((1 - p) / p) *
              ((2 ^ (m j - (r j + bscQuantileExp p - 1)) : ℕ) : ℝ)) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ) := by
      dsimp only [y_seq, q]
      simpa [Nat.cast_pow, Nat.cast_ofNat] using hmix_raw
    exact ⟨htyp, ⟨msg, hmsg⟩, hmix⟩
  refine ⟨c_seq, y_seq, hEv_mix, ?_⟩
  intro κ hκ
  let K : ℝ := max 0 (Real.log (4 * κ))
  have hEv_shift :=
    rm_eventually_exponent_ge_shift_of_lt (q := bscQuantileExp p) hc₀ hc hlog_ratio_pos hm
      h_order h_ub K
  refine (hEv_mix.and hEv_shift).mono ?_
  rintro j ⟨⟨_, _, hmix⟩, _, _, _, hshift⟩
  exact (gibbs_mixing_ge_omega_term hκ hshift).trans hmix

private lemma eventually_rm_order_le_half_add_mul_sqrt_hoeffding {R c₀ : ℝ} {r m : ℕ → ℕ}
    (hc₀_pos : 0 < c₀) (hR_lt : R < 1 - Real.exp (-2 * c₀ ^ 2))
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∀ᶠ j in Filter.atTop, (r j : ℝ) ≤ (m j : ℝ) / 2 + c₀ * Real.sqrt (m j) := by
  have hEv_m1 : ∀ᶠ j in Filter.atTop, 1 ≤ m j := hm.eventually (Filter.eventually_ge_atTop 1)
  have hEv_R_high : ∀ᶠ j in Filter.atTop, rmRate (r j) (m j) < 1 - Real.exp (-2 * c₀ ^ 2) :=
    (tendsto_order.mp hR).2 (1 - Real.exp (-2 * c₀ ^ 2)) hR_lt
  exact (hEv_m1.and hEv_R_high).mono fun j ⟨hm1, hR_high⟩ ↦
    (lt_half_add_mul_sqrt_of_rmRate_lt_hoeffding hm1 hc₀_pos hR_high).le

/-! ### 2. Constant-Monomial Half-Space Cut (Exponential-in-$n$ Mixing Bound) -/

/-- Exact entropy–log-odds separation: for every $0 < p < 1/2$,
$(1 - H_2(p)) \log 2 < \frac{1}{2} \log\left(\frac{1 - p}{p}\right)$, since their difference
equals $-\frac{1}{2}\log(4 p (1 - p)) + p \log\left(\frac{1 - p}{p}\right) > 0$. -/
private lemma sub_qaryEntropyBase_mul_log_two_lt_half_log_ratio {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) :
    (1 - Real.qaryEntropyBase 2 p) * Real.log 2 < (1 / 2 : ℝ) * Real.log ((1 - p) / p) := by
  have hp1 : 0 < 1 - p := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH : Real.qaryEntropyBase 2 p * Real.log 2 =
      -(p * Real.log p) + -((1 - p) * Real.log (1 - p)) := by
    rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    rw [div_mul_cancel₀ _ hlog2_pos.ne']
    ring
  have h4p_pos : 0 < 4 * p * (1 - p) := by positivity
  have h4p_lt1 : 4 * p * (1 - p) < 1 := by
    nlinarith [sq_pos_of_pos (show 0 < 1 - 2 * p by linarith)]
  have hlog4p_neg : Real.log (4 * p * (1 - p)) < 0 := Real.log_neg h4p_pos h4p_lt1
  have hlog_ratio_pos : 0 < Real.log ((1 - p) / p) :=
    Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hlog4p_eq : Real.log (4 * p * (1 - p)) = 2 * Real.log 2 + Real.log p + Real.log (1 - p) := by
    rw [Real.log_mul (by positivity) hp1.ne', Real.log_mul (by norm_num) hp0.ne',
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog_ratio_eq : Real.log ((1 - p) / p) = Real.log (1 - p) - Real.log p :=
    Real.log_div hp1.ne' hp0.ne'
  have hdiff :
      (1 / 2 : ℝ) * Real.log ((1 - p) / p) - (1 - Real.qaryEntropyBase 2 p) * Real.log 2 =
        -(1 / 2 : ℝ) * Real.log (4 * p * (1 - p)) + p * Real.log ((1 - p) / p) := by
    rw [sub_mul, one_mul, hH, hlog4p_eq, hlog_ratio_eq]
    ring
  have hpos : 0 < -(1 / 2 : ℝ) * Real.log (4 * p * (1 - p)) + p * Real.log ((1 - p) / p) := by
    have h1 : 0 < -(1 / 2 : ℝ) * Real.log (4 * p * (1 - p)) := by linarith
    have h2 : 0 < p * Real.log ((1 - p) / p) := mul_pos hp0 hlog_ratio_pos
    linarith
  linarith

/-- For fixed $B \in \mathbb{N}$, $\mathrm{rmRate}(B, m) \to 0$ as $m \to \infty$, hence any
sequence of Reed–Muller codes with positive limiting rate $R > 0$ has $r_j \to \infty$. -/
private lemma tendsto_rmOrder_atTop_of_rate_pos {R : ℝ} (hR0 : 0 < R) {r m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    Filter.Tendsto r Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hpoly_zero : Filter.Tendsto
      (fun n : ℕ ↦ ((B + 1 : ℕ) : ℝ) * ((n : ℝ) ^ B / (2 : ℝ) ^ n))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ B / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      set c : ℝ := (((B + 1 : ℕ) : ℝ) / Real.log 2) ^ (B + 1)
      have hc_pos : 0 < c := by positivity
      have hbound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ B / (2 : ℝ) ^ n ≤ c / (n : ℝ) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
        have hstep : ((n : ℝ) * Real.log 2 / ((B + 1 : ℕ) : ℝ)) ≤
            Real.exp ((n : ℝ) * Real.log 2 / ((B + 1 : ℕ) : ℝ)) := by
          linarith [Real.add_one_le_exp ((n : ℝ) * Real.log 2 / ((B + 1 : ℕ) : ℝ))]
        have hpow := pow_le_pow_left₀ (by positivity) hstep (B + 1)
        rw [← Real.exp_nat_mul] at hpow
        have hcancel :
            ((B + 1 : ℕ) : ℝ) * ((n : ℝ) * Real.log 2 / ((B + 1 : ℕ) : ℝ)) =
              (n : ℝ) * Real.log 2 := by
          have hne : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        rw [hcancel, Real.exp_nat_mul, Real.exp_log (by norm_num)] at hpow
        rw [div_le_div_iff₀ (by positivity) hn_pos]
        have hmul := mul_le_mul_of_nonneg_left hpow hc_pos.le
        have hsimp :
            c * ((n : ℝ) * Real.log 2 / ((B + 1 : ℕ) : ℝ)) ^ (B + 1) = (n : ℝ) ^ (B + 1) := by
          simp only [c]
          rw [← mul_pow]
          have hne1 : Real.log 2 ≠ 0 := hlog2_pos.ne'
          have hne2 : ((B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hinner :
              ((B + 1 : ℕ) : ℝ) / Real.log 2 * ((n : ℝ) * Real.log 2 / ((B + 1 : ℕ) : ℝ)) =
                (n : ℝ) := by
            field_simp [hne1, hne2]
          rw [hinner]
        rw [hsimp, pow_succ] at hmul
        linarith
      have hzero : Filter.Tendsto (fun n : ℕ ↦ c / (n : ℝ)) Filter.atTop (nhds 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c
      exact squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity)
        (Filter.eventually_atTop.mpr ⟨1, hbound⟩) hzero
    simpa using h1.const_mul ((B + 1 : ℕ) : ℝ)
  have hEv_small : ∀ᶠ j in Filter.atTop,
      ((B + 1 : ℕ) : ℝ) * (((m j : ℕ) : ℝ) ^ B / (2 : ℝ) ^ m j) < R / 2 :=
    (hpoly_zero.comp hm).eventually (gt_mem_nhds (half_pos hR0))
  have hEv_m1 : ∀ᶠ j in Filter.atTop, 1 ≤ m j := hm.eventually (Filter.eventually_ge_atTop 1)
  have hEv_R : ∀ᶠ j in Filter.atTop, R / 2 < rmRate (r j) (m j) :=
    hR.eventually (lt_mem_nhds (by linarith))
  have hEv : ∀ᶠ j in Filter.atTop, B ≤ r j := by
    refine (hEv_small.and (hEv_m1.and hEv_R)).mono ?_
    rintro j ⟨hsm, hm1, hRj⟩
    by_contra hlt
    have hrB : r j ≤ B := by omega
    have hrate_le : rmRate (r j) (m j) ≤
        ((B + 1 : ℕ) : ℝ) * (((m j : ℕ) : ℝ) ^ B / (2 : ℝ) ^ m j) := by
      have hmono : rmRate (r j) (m j) ≤ rmRate B (m j) := by
        rw [rmRate_def, rmRate_def]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hrB))
      refine hmono.trans ?_
      rw [rmRate_def, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hsum_le : ∑ i ∈ Finset.range (B + 1), ((m j).choose i : ℝ) ≤
          ∑ _i ∈ Finset.range (B + 1), ((m j : ℕ) : ℝ) ^ B := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hiB : i ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        have hch : ((m j).choose i : ℝ) ≤ ((m j : ℕ) : ℝ) ^ i := by
          have h1 : ((m j).choose i : ℝ) ≤ ((m j : ℕ) : ℝ) ^ i / (i.factorial : ℝ) :=
            Nat.choose_le_pow_div i (m j)
          have hfac : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
          exact h1.trans (div_le_self (by positivity) hfac)
        have hpow : ((m j : ℕ) : ℝ) ^ i ≤ ((m j : ℕ) : ℝ) ^ B := by
          exact_mod_cast Nat.pow_le_pow_right hm1 hiB
        exact hch.trans hpow
      calc ∑ i ∈ Finset.range (B + 1), ((m j).choose i : ℝ)
          ≤ ∑ _i ∈ Finset.range (B + 1), ((m j : ℕ) : ℝ) ^ B := hsum_le
        _ = ((B + 1 : ℕ) : ℝ) * ((m j : ℕ) : ℝ) ^ B := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith
  exact Filter.eventually_atTop.mp hEv

/-- Initial $q$-element subset $\{0, 1, \ldots, q - 1\} \subseteq \mathrm{Fin}\,m$. -/
private def rmPrefixFinset (q m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ (i : ℕ) < q

private lemma card_rmPrefixFinset {q m : ℕ} (hqm : q ≤ m) :
    (rmPrefixFinset q m).card = q := by
  have hmap : rmPrefixFinset q m =
      (Finset.univ : Finset (Fin q)).map (Fin.castLEEmb hqm) := by
    ext i
    simp only [rmPrefixFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact j.2
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- **Constant-monomial half-space cut lower bound**: for $0 < p < 1/2$ with
$q = \lceil \log_2(1/p) \rceil$, if $q \le r$ and $q \le m$, then the degree-$q$ monomial vector
$\mathbf{y} = \mathrm{Eval}(\prod_{i=1}^q z_i)$ is conditionally $1/2$-typical for the all-zero
codeword $\mathbf{0}$, and partitioning $\mathbb{F}_2^k$ by the constant-monomial bit
$\mathbf{m}_\emptyset \in \{0, 1\}$ gives the finite-$m$ exponential mixing lower bound
$$
T_{\mathrm{mix}} \ge \frac{1}{4} \exp\left(2^m \left[
  \left(\frac{1}{2} - 2^{-\min(r, m)}\right)\log\frac{1 - p}{p} - \mathrm{rmRate}(r, m) \log 2
\right]\right).
$$ -/
private lemma rmConstantHalfSpaceCut_mixingTime_ge {r m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hqr : bscQuantileExp p ≤ r) (hqm : bscQuantileExp p ≤ m) :
    let y : (Fin m → ZMod 2) → ZMod 2 := rmMonomialEval (rmPrefixFinset (bscQuantileExp p) m)
    y ∈ bscCondTypicalSet p (1 / 2) (0 ᵥ* rmGeneratorMatrix r m) ∧
      (1 / 4 : ℝ) *
          Real.exp
            ((2 ^ m : ℝ) *
              (((1 / 2 : ℝ) - (2 : ℝ) ^ (-((min r m : ℕ) : ℤ))) * Real.log ((1 - p) / p) -
                rmRate r m * Real.log 2)) ≤
        (tvMixingTime
          (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix r m) p y))
          (bscPosterior (rmGeneratorMatrix r m) p y) : ℝ) := by
  intro y
  have hp1 : p < 1 := by linarith
  have hq2 : 2 ≤ bscQuantileExp p := two_le_bscQuantileExp hp0 hp
  have hm2 : 2 ≤ m := le_trans hq2 hqm
  have hr2 : 2 ≤ r := le_trans hq2 hqr
  set q := bscQuantileExp p
  set t := min r m
  have ht2 : 2 ≤ t := le_min hr2 hm2
  have htm : t ≤ m := min_le_right r m
  have htr : t ≤ r := min_le_left r m
  set K := {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}
  set G := rmGeneratorMatrix r m
  set μ := bscPosterior G p y
  set P := gibbsTransitionMatrix μ
  have : Nonempty K := ⟨⟨∅, by simp⟩⟩
  have htyp : y ∈ bscCondTypicalSet p (1 / 2) (0 ᵥ* G) := by
    rw [Matrix.zero_vecMul]
    refine mem_bscCondTypicalSet_half_of_hammingDist_eq hp0 hp hqm ?_
    rw [TauCeti.hammingDist_eq_hammingNorm_sub', sub_zero]
    have hcard : (rmPrefixFinset q m).card = q := card_rmPrefixFinset hqm
    have hnorm : hammingNorm y = 2 ^ (m - q) := by
      simpa [y, hcard] using hammingNorm_rmMonomialEval (rmPrefixFinset q m)
    exact hnorm
  refine ⟨htyp, ?_⟩
  have hθ0 : 0 < bscTheta p := bscTheta_pos hp0 hp1
  have hθ1 : bscTheta p < 1 := bscTheta_lt_one hp
  set Z : ℝ := ∑ msg : K → ZMod 2, bscTheta p ^ hammingDist (msg ᵥ* G) y
  have hZ_pos : 0 < Z := sum_bscTheta_pow_hammingDist_pos G hp0 hp1 y
  have hμ_prob : ProbabilityTheory.IsProbDist μ := isProbDist_bscPosterior G hp0 hp1 y
  have hμ_pos : ∀ msg, 0 < μ msg := bscPosterior_pos G hp0 hp1 y
  have hμ_eq : ∀ msg, μ msg = bscTheta p ^ hammingDist (msg ᵥ* G) y / Z := fun msg ↦ by
    change bscPosterior G p y msg = _
    rw [bscPosterior_def]
    convert rfl
  have hP_stoch := isStochasticMatrix_gibbsTransitionMatrix hμ_pos
  have hP_rev := isReversibleMeasure_gibbsTransitionMatrix μ
  have hP_stat := isStationaryMeasure_gibbsTransitionMatrix hμ_pos
  have hP_erg : IsErgodicChain P := isErgodicChain_gibbsTransitionMatrix hμ_pos
  let s0 : K := ⟨∅, by simp⟩
  let S_half : Finset (K → ZMod 2) := Finset.univ.filter fun msg : K → ZMod 2 ↦ msg s0 = 0
  have hIq_mem : rmPrefixFinset q m ∈ rmMonomialSupportLE r m :=
    mem_rmMonomialSupportLE_iff.mpr (by rw [card_rmPrefixFinset hqm]; exact hqr)
  let sIq : K := ⟨rmPrefixFinset q m, hIq_mem⟩
  have hsIq_ne : sIq ≠ s0 := by
    intro h
    have hcard := congrArg (fun x : K ↦ x.1.card) h
    simp only [sIq, s0, Finset.card_empty, card_rmPrefixFinset hqm] at hcard
    omega
  let m_y : K → ZMod 2 := Pi.single sIq 1
  have hm_y_mem : m_y ∈ S_half := by
    simp [S_half, m_y, hsIq_ne.symm]
  have hm_y_code : m_y ᵥ* G = y := by
    ext z
    rw [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single sIq]
    · simp [m_y, G, rmGeneratorMatrix_apply, y, sIq, q]
    · intro S _ hne
      simp [m_y, hne]
    · intro h
      exact (h (Finset.mem_univ sIq)).elim
  have hmass_half_ge : bscTheta p ^ (2 ^ (m - t)) / Z ≤ subsetMass μ S_half := by
    have h1 : μ m_y ≤ subsetMass μ S_half := by
      rw [subsetMass_def]
      exact Finset.single_le_sum (fun x _ ↦ (hμ_pos x).le) hm_y_mem
    have hmy_eq : μ m_y = 1 / Z := by
      rw [hμ_eq, hm_y_code, hammingDist_self, pow_zero]
    have hpow_le : bscTheta p ^ (2 ^ (m - t)) ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    calc bscTheta p ^ (2 ^ (m - t)) / Z
        ≤ 1 / Z := div_le_div_of_nonneg_right hpow_le hZ_pos.le
      _ = μ m_y := hmy_eq.symm
      _ ≤ subsetMass μ S_half := h1
  let It : Finset (Fin m) := rmPrefixFinset t m
  have hIt_card : It.card = t := card_rmPrefixFinset htm
  let u : K → ZMod 2 := fun S ↦ if S.1 ⊆ It then 1 else 0
  have hu_s0 : u s0 = 1 := by simp [u, s0]
  have hu_code : ∀ z : Fin m → ZMod 2, (u ᵥ* G) z = ∏ i ∈ It, (z i + 1) := by
    intro z
    rw [Matrix.vecMul, dotProduct, Finset.prod_add]
    have hpow_eq : ∑ T ∈ It.powerset, (∏ i ∈ T, z i) * (∏ _i ∈ It \ T, (1 : ZMod 2)) =
        ∑ T ∈ It.powerset, ∏ i ∈ T, z i := by
      refine Finset.sum_congr rfl fun T _ ↦ by simp
    rw [hpow_eq]
    have hsum1 :
        ∑ S : K, u S * G S z =
          ∑ S ∈ (Finset.univ : Finset K).filter (fun S : K ↦ S.1 ⊆ It), rmMonomialEval S.1 z := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset K) (fun S : K ↦ S.1 ⊆ It)]
      have h0 : ∑ S ∈ (Finset.univ : Finset K).filter (fun S : K ↦ ¬ S.1 ⊆ It), u S * G S z = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          have hnot : ¬ S.1 ⊆ It := (Finset.mem_filter.mp hS).2
          simp [u, hnot]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun S hS ↦ by
        have hsub : S.1 ⊆ It := (Finset.mem_filter.mp hS).2
        simp [u, hsub, G, rmGeneratorMatrix_apply]
    rw [hsum1]
    refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
    · intro S hS
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hS).2
    · intro S₁ _ S₂ _ hEq
      exact Subtype.ext hEq
    · intro T hT
      have hsub : T ⊆ It := Finset.mem_powerset.mp hT
      have hcardT : T.card ≤ r := (Finset.card_le_card hsub).trans (by rw [hIt_card]; exact htr)
      exact ⟨⟨T, mem_rmMonomialSupportLE_iff.mpr hcardT⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩, rfl⟩
    · intro S _
      rw [rmMonomialEval_apply]
  have hu_norm : hammingNorm (u ᵥ* G) = 2 ^ (m - t) := by
    have hinv2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
    let flipAll : (Fin m → ZMod 2) ≃ (Fin m → ZMod 2) :=
      ⟨fun z i ↦ z i + 1, fun z i ↦ z i + 1,
        fun z ↦ funext fun i ↦ hinv2 (z i),
        fun z ↦ funext fun i ↦ hinv2 (z i)⟩
    have heq : hammingNorm (u ᵥ* G) = hammingNorm (rmMonomialEval It) := by
      simp only [hammingNorm]
      refine Finset.card_bij (fun z _ ↦ flipAll z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hu_code] at hz
        simpa [flipAll, rmMonomialEval_apply] using hz
      · intro z₁ _ z₂ _ h
        exact flipAll.injective h
      · intro z hz
        refine ⟨flipAll.symm z, ?_, flipAll.apply_symm_apply z⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [hu_code]
        have hzz : ∀ i, flipAll.symm z i + 1 = z i := fun i ↦ hinv2 (z i)
        simpa [rmMonomialEval_apply, hzz] using hz
    rw [heq, hammingNorm_rmMonomialEval, hIt_card]
  let m_star : K → ZMod 2 := m_y + u
  have hm_star_mem : m_star ∈ S_halfᶜ := by
    rw [Finset.mem_compl]
    simp only [S_half, Finset.mem_filter, Finset.mem_univ, true_and, m_star, Pi.add_apply,
      hu_s0, m_y, Pi.single_apply, hsIq_ne.symm, ↓reduceIte, zero_add]
    exact one_ne_zero
  have hm_star_dist : hammingDist (m_star ᵥ* G) y = 2 ^ (m - t) := by
    have hvec : m_star ᵥ* G = y + (u ᵥ* G) := by
      simp [m_star, Matrix.add_vecMul, hm_y_code]
    rw [hvec, TauCeti.hammingDist_eq_hammingNorm_sub']
    have hsub : y - (y + (u ᵥ* G)) = u ᵥ* G := by
      ext z
      change y z - (y z + (u ᵥ* G) z) = (u ᵥ* G) z
      have : ∀ a b : ZMod 2, a - (a + b) = b := by decide
      exact this (y z) ((u ᵥ* G) z)
    rw [hsub, hu_norm]
  have hmass_compl_ge : bscTheta p ^ (2 ^ (m - t)) / Z ≤ subsetMass μ S_halfᶜ := by
    have h1 : μ m_star ≤ subsetMass μ S_halfᶜ := by
      rw [subsetMass_def]
      exact Finset.single_le_sum (fun x _ ↦ (hμ_pos x).le) hm_star_mem
    have hms_eq : μ m_star = bscTheta p ^ (2 ^ (m - t)) / Z := by
      rw [hμ_eq, hm_star_dist]
    exact hms_eq.symm.trans_le h1
  have hflow_le :
      ∑ x ∈ S_half, ∑ x' ∈ S_halfᶜ, μ x * P x x' ≤
        ((2 ^ Fintype.card K : ℕ) : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z) := by
    have hrow : ∀ x ∈ S_half,
        ∑ x' ∈ S_halfᶜ, μ x * P x x' ≤ bscTheta p ^ (2 ^ (m - 1)) / Z := by
      intro x hx
      have hx0 : x s0 = 0 := (Finset.mem_filter.mp hx).2
      have hflip_mem : flipCoord x s0 ∈ S_halfᶜ := by
        rw [Finset.mem_compl]
        simp only [S_half, Finset.mem_filter, Finset.mem_univ, true_and, flipCoord_apply_self, hx0,
          zero_add]
        exact one_ne_zero
      have hsum_single :
          ∑ x' ∈ S_halfᶜ, μ x * P x x' = μ x * P x (flipCoord x s0) := by
        refine Finset.sum_eq_single (flipCoord x s0) ?_ ?_
        · intro x' hx' hne_flip
          have hx'0 : x' s0 ≠ 0 := by
            rw [Finset.mem_compl] at hx'
            simpa [S_half] using hx'
          have hne_x : x' ≠ x := fun h ↦ hx'0 (by rw [h, hx0])
          have hnoflip : ∀ S : K, x' ≠ flipCoord x S := by
            intro S hS
            by_cases hSs0 : S = s0
            · exact hne_flip (hSs0 ▸ hS)
            · have : x' s0 = 0 := by rw [hS, flipCoord_apply_ne _ (Ne.symm hSs0), hx0]
              exact hx'0 this
          rw [show P x x' = 0 from gibbsTransitionMatrix_of_ne_of_forall_ne μ hne_x hnoflip,
            mul_zero]
        · intro hnot
          exact (hnot hflip_mem).elim
      rw [hsum_single]
      have hPflip :
          μ x * P x (flipCoord x s0) ≤ min (μ x) (μ (flipCoord x s0)) := by
        rw [show P x (flipCoord x s0) = gibbsTransitionMatrix μ x (flipCoord x s0) from rfl,
          gibbsTransitionMatrix_flipCoord]
        have hK1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
        have hinv1 : 1 / (Fintype.card K : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hK1
        have hpos_sum : 0 < μ x + μ (flipCoord x s0) := add_pos (hμ_pos x) (hμ_pos (flipCoord x s0))
        have hmin_le : μ x * (μ (flipCoord x s0) / (μ x + μ (flipCoord x s0))) ≤
            min (μ x) (μ (flipCoord x s0)) := by
          rw [← mul_div_assoc, le_min_iff]
          constructor
          · rw [div_le_iff₀ hpos_sum]
            nlinarith [hμ_pos x, hμ_pos (flipCoord x s0)]
          · rw [div_le_iff₀ hpos_sum]
            nlinarith [hμ_pos x, hμ_pos (flipCoord x s0)]
        have hterm_nn : 0 ≤ μ x * (μ (flipCoord x s0) / (μ x + μ (flipCoord x s0))) :=
          mul_nonneg (hμ_pos x).le (div_nonneg (hμ_pos (flipCoord x s0)).le hpos_sum.le)
        calc μ x * (1 / (Fintype.card K : ℝ) * (μ (flipCoord x s0) / (μ x + μ (flipCoord x s0))))
            = (1 / (Fintype.card K : ℝ)) *
                (μ x * (μ (flipCoord x s0) / (μ x + μ (flipCoord x s0)))) := by ring
          _ ≤ 1 * (μ x * (μ (flipCoord x s0) / (μ x + μ (flipCoord x s0)))) :=
              mul_le_mul_of_nonneg_right hinv1 hterm_nn
          _ = μ x * (μ (flipCoord x s0) / (μ x + μ (flipCoord x s0))) := one_mul _
          _ ≤ min (μ x) (μ (flipCoord x s0)) := hmin_le
      have hdist_sum :
          hammingDist (x ᵥ* G) y + hammingDist (flipCoord x s0 ᵥ* G) y = 2 ^ m := by
        let onesVec : (Fin m → ZMod 2) → ZMod 2 := fun _ ↦ 1
        have hflip_vec : flipCoord x s0 ᵥ* G = x ᵥ* G + onesVec := by
          ext z
          rw [flipCoord_vecMul]
          simp [G, rmGeneratorMatrix_apply, s0, onesVec]
        rw [hflip_vec]
        have hcard_univ : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by simp
        have hcompl :
            #(Finset.univ.filter fun z : Fin m → ZMod 2 ↦ (x ᵥ* G) z ≠ y z) +
              #(Finset.univ.filter fun z : Fin m → ZMod 2 ↦ (x ᵥ* G + onesVec) z ≠ y z) =
              Fintype.card (Fin m → ZMod 2) := by
          have hiff : ∀ z : Fin m → ZMod 2,
              ((x ᵥ* G + onesVec) z ≠ y z) ↔ ¬ ((x ᵥ* G) z ≠ y z) := fun z ↦ by
            change ((x ᵥ* G) z + 1 ≠ y z) ↔ ¬ ((x ᵥ* G) z ≠ y z)
            have : ∀ a b : ZMod 2, (a + 1 ≠ b) ↔ ¬ (a ≠ b) := by decide
            exact this ((x ᵥ* G) z) (y z)
          simp_rw [hiff]
          rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
        simpa [hammingDist, hcard_univ] using hcompl
      have hhalf_le :
          2 ^ (m - 1) ≤ hammingDist (x ᵥ* G) y ∨
            2 ^ (m - 1) ≤ hammingDist (flipCoord x s0 ᵥ* G) y := by
        have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          nth_rw 1 [show m = (m - 1) + 1 by omega]
          rw [pow_succ' 2 (m - 1)]
        omega
      refine hPflip.trans ?_
      rcases hhalf_le with h1 | h2
      · refine (min_le_left _ _).trans ?_
        rw [hμ_eq x]
        exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hθ0.le hθ1.le h1) hZ_pos.le
      · refine (min_le_right _ _).trans ?_
        rw [hμ_eq (flipCoord x s0)]
        exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one hθ0.le hθ1.le h2) hZ_pos.le
    calc ∑ x ∈ S_half, ∑ x' ∈ S_halfᶜ, μ x * P x x'
        ≤ ∑ _x ∈ S_half, (bscTheta p ^ (2 ^ (m - 1)) / Z) := Finset.sum_le_sum hrow
      _ = (S_half.card : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ Fintype.card K : ℕ) : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (pow_nonneg hθ0.le _) hZ_pos.le)
          have hcard : S_half.card ≤ Fintype.card (K → ZMod 2) := S_half.card_le_univ
          rw [Fintype.card_fun, ZMod.card] at hcard
          exact_mod_cast hcard
  have hflow_symm :
      ∑ x ∈ S_halfᶜ, ∑ x' ∈ (S_halfᶜ)ᶜ, μ x * P x x' =
        ∑ x ∈ S_half, ∑ x' ∈ S_halfᶜ, μ x * P x x' := by
    rw [compl_compl, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
    exact (hP_rev x x').symm
  let A : Finset (K → ZMod 2) := if subsetMass μ S_half ≤ 1 / 2 then S_half else S_halfᶜ
  have hA_mass_le : subsetMass μ A ≤ 1 / 2 := by
    dsimp only [A]
    split_ifs with hle
    · exact hle
    · have hadd := subsetMass_add_compl_of_isProbDist hμ_prob S_half
      linarith
  have hA_mass_ge : bscTheta p ^ (2 ^ (m - t)) / Z ≤ subsetMass μ A := by
    dsimp only [A]
    split_ifs
    · exact hmass_half_ge
    · exact hmass_compl_ge
  have hA_mass_pos : 0 < subsetMass μ A :=
    lt_of_lt_of_le (div_pos (pow_pos hθ0 _) hZ_pos) hA_mass_ge
  have hA_flow_le :
      ∑ x ∈ A, ∑ x' ∈ Aᶜ, μ x * P x x' ≤
        ((2 ^ Fintype.card K : ℕ) : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z) := by
    dsimp only [A]
    split_ifs
    · exact hflow_le
    · rw [hflow_symm]
      exact hflow_le
  have hPhiA_le :
      subsetBottleneckRatio P μ A ≤
        ((2 ^ Fintype.card K : ℕ) : ℝ) * bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)) := by
    rw [subsetBottleneckRatio_def]
    have hpow_sub :
        2 ^ (m - t) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv_eq :
        (((2 ^ Fintype.card K : ℕ) : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z)) /
            (bscTheta p ^ (2 ^ (m - t)) / Z) =
          ((2 ^ Fintype.card K : ℕ) : ℝ) * bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)) := by
      have hsplit : bscTheta p ^ (2 ^ (m - 1)) =
          bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)) * bscTheta p ^ (2 ^ (m - t)) := by
        rw [← pow_add, Nat.sub_add_cancel hpow_sub]
      rw [hsplit]
      have hθpow_ne : bscTheta p ^ (2 ^ (m - t)) ≠ 0 := pow_ne_zero _ hθ0.ne'
      field_simp [hZ_pos.ne', hθpow_ne]
    have hnum_nn : 0 ≤ ((2 ^ Fintype.card K : ℕ) : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (pow_nonneg hθ0.le _) hZ_pos.le)
    have hden_pos : 0 < bscTheta p ^ (2 ^ (m - t)) / Z := div_pos (pow_pos hθ0 _) hZ_pos
    calc (∑ x ∈ A, ∑ x' ∈ Aᶜ, μ x * P x x') / subsetMass μ A
        ≤ (((2 ^ Fintype.card K : ℕ) : ℝ) * (bscTheta p ^ (2 ^ (m - 1)) / Z)) /
            (bscTheta p ^ (2 ^ (m - t)) / Z) :=
          div_le_div₀ hnum_nn hA_flow_le hden_pos hA_mass_ge
      _ = ((2 ^ Fintype.card K : ℕ) : ℝ) * bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)) := hdiv_eq
  have : Nontrivial (K → ZMod 2) := ⟨⟨0, fun _ ↦ 1, fun h ↦ by
    exact zero_ne_one (congrFun h s0)⟩⟩
  have hmix_bottleneck := hP_erg.tvMixingTime_ge_inv_four_mul_chainBottleneckRatio
    hP_stoch hμ_prob hP_stat
  have hPhi_pos : 0 < chainBottleneckRatio P μ :=
    hP_erg.chainBottleneckRatio_pos hμ_prob hP_stat
  have hPhi_le_A : chainBottleneckRatio P μ ≤ subsetBottleneckRatio P μ A :=
    chainBottleneckRatio_le_subsetBottleneckRatio P μ hA_mass_pos hA_mass_le
  have hPhi_le :
      chainBottleneckRatio P μ ≤
        ((2 ^ Fintype.card K : ℕ) : ℝ) * bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)) :=
    hPhi_le_A.trans hPhiA_le
  have hexp_eq :
      (1 / 4 : ℝ) *
          Real.exp
            ((2 ^ m : ℝ) *
              (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(t : ℤ))) * Real.log ((1 - p) / p) -
                rmRate r m * Real.log 2)) =
        1 / (4 * (((2 ^ Fintype.card K : ℕ) : ℝ) *
          bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)))) := by
    have hcardK : (Fintype.card K : ℝ) = rmRate r m * (2 : ℝ) ^ m := by
      rw [rmRate_def, div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ m ≠ 0)]
      rw [Fintype.card_coe, card_rmMonomialSupportLE]
      push_cast
      rfl
    have hpow_sub : 2 ^ (m - t) ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiff_cast :
        ((2 ^ (m - 1) - 2 ^ (m - t) : ℕ) : ℝ) =
          (2 : ℝ) ^ m * ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(t : ℤ))) := by
      rw [Nat.cast_sub hpow_sub, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have h1 : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m * (1 / 2 : ℝ) := by
        nth_rw 2 [show m = (m - 1) + 1 by omega]
        rw [pow_succ (2 : ℝ) (m - 1)]
        ring
      have h2 : (2 : ℝ) ^ (m - t) = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(t : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        nth_rw 2 [show m = (m - t) + t by omega]
        rw [pow_add]
        field_simp
      rw [h1, h2]
      ring
    have h2K : ((2 ^ Fintype.card K : ℕ) : ℝ) = Real.exp ((Fintype.card K : ℝ) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hθpow :
        bscTheta p ^ (2 ^ (m - 1) - 2 ^ (m - t)) =
          Real.exp (-(((2 ^ (m - 1) - 2 ^ (m - t) : ℕ) : ℝ) * Real.log ((1 - p) / p))) := by
      have hlogθ : Real.log (bscTheta p) = -Real.log ((1 - p) / p) := by
        rw [bscTheta_def, ← Real.log_inv, inv_div]
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0, hlogθ]
      congr 1
      ring
    rw [h2K, hθpow, ← Real.exp_add, hcardK, hdiff_cast]
    have harg :
        (2 : ℝ) ^ m *
            (((1 / 2 : ℝ) - (2 : ℝ) ^ (-(t : ℤ))) * Real.log ((1 - p) / p) -
              rmRate r m * Real.log 2) =
          -(rmRate r m * (2 : ℝ) ^ m * Real.log 2 +
            -(2 : ℝ) ^ m * ((1 / 2 : ℝ) - (2 : ℝ) ^ (-(t : ℤ))) * Real.log ((1 - p) / p)) := by
      ring
    rw [harg, Real.exp_neg]
    field_simp
  rw [hexp_eq]
  exact (one_div_le_one_div_of_le (mul_pos (by norm_num) hPhi_pos)
    (mul_le_mul_of_nonneg_left hPhi_le (by norm_num))).trans hmix_bottleneck

/-- **Exponential-in-$n$ worst-case mixing bound via the constant-monomial half-space cut**:
for any crossover probability $0 < p < 1/2$, any positive sub-capacity rate
$0 < R < 1 - H_2(p)$, and any sequence $\mathrm{RM}(r_j, m_j)$ with $m_j \to \infty$ and
$\mathrm{rmRate}(r_j, m_j) \to R$, there exist a constant $\eta > 0$ and typical pairs
$(\mathbf{0}, \mathbf{y}_j)$ such that eventually
$\mathbf{y}_j \in \mathcal{T}_{1/2}^{(2^{m_j})}(Y \mid \mathbf{0})$ and
$T_{\mathrm{mix}}(\mathbf{y}_j) \ge \frac{1}{4} \exp(\eta \cdot 2^{m_j})$. -/
theorem theorem3_gibbs_rm_exp_linear_mixing {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hR0 : 0 < R) (hR_cap : R < 1 - Real.qaryEntropyBase 2 p)
    {r m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∃ η > (0 : ℝ), ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
      (∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j)) ∧
      (∀ᶠ j in Filter.atTop,
        (1 / 4 : ℝ) * Real.exp (η * ((2 ^ m j : ℕ) : ℝ)) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ratio_pos : 0 < Real.log ((1 - p) / p) :=
    Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hgap_pos : 0 < (1 / 2 : ℝ) * Real.log ((1 - p) / p) - R * Real.log 2 := by
    have h1 := sub_qaryEntropyBase_mul_log_two_lt_half_log_ratio hp0 hp
    have h2 : R * Real.log 2 < (1 - Real.qaryEntropyBase 2 p) * Real.log 2 :=
      mul_lt_mul_of_pos_right hR_cap hlog2_pos
    linarith
  set η : ℝ := ((1 / 2 : ℝ) * Real.log ((1 - p) / p) - R * Real.log 2) / 2
  have hη_pos : 0 < η := half_pos hgap_pos
  have hr_atTop : Filter.Tendsto r Filter.atTop Filter.atTop :=
    tendsto_rmOrder_atTop_of_rate_pos hR0 hm hR
  have hmin_atTop : Filter.Tendsto (fun j ↦ min (r j) (m j)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N1, hN1⟩ := Filter.tendsto_atTop_atTop.mp hr_atTop b
    obtain ⟨N2, hN2⟩ := Filter.tendsto_atTop_atTop.mp hm b
    exact ⟨max N1 N2, fun j hj ↦
      le_min (hN1 j (le_of_max_le_left hj)) (hN2 j (le_of_max_le_right hj))⟩
  have hpow_zero : Filter.Tendsto (fun j ↦ (2 : ℝ) ^ (-((min (r j) (m j) : ℕ) : ℤ)))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    refine (h1.comp hmin_atTop).congr fun j ↦ ?_
    rw [Function.comp_apply, zpow_neg, zpow_natCast]
  have hcoeff_tend : Filter.Tendsto
      (fun j ↦ ((1 / 2 : ℝ) - (2 : ℝ) ^ (-((min (r j) (m j) : ℕ) : ℤ))) * Real.log ((1 - p) / p) -
        rmRate (r j) (m j) * Real.log 2)
      Filter.atTop (nhds ((1 / 2 : ℝ) * Real.log ((1 - p) / p) - R * Real.log 2)) := by
    have hsub : Filter.Tendsto
        (fun j ↦ (1 / 2 : ℝ) - (2 : ℝ) ^ (-((min (r j) (m j) : ℕ) : ℤ)))
        Filter.atTop (nhds (1 / 2 - 0)) := tendsto_const_nhds.sub hpow_zero
    rw [sub_zero] at hsub
    exact (hsub.mul_const _).sub (hR.mul_const _)
  have hEv_coeff : ∀ᶠ j in Filter.atTop,
      η ≤ ((1 / 2 : ℝ) - (2 : ℝ) ^ (-((min (r j) (m j) : ℕ) : ℤ))) * Real.log ((1 - p) / p) -
        rmRate (r j) (m j) * Real.log 2 :=
    hcoeff_tend.eventually (le_mem_nhds (half_lt_self hgap_pos))
  have hEv_qr : ∀ᶠ j in Filter.atTop, bscQuantileExp p ≤ r j :=
    hr_atTop.eventually (Filter.eventually_ge_atTop (bscQuantileExp p))
  have hEv_qm : ∀ᶠ j in Filter.atTop, bscQuantileExp p ≤ m j :=
    hm.eventually (Filter.eventually_ge_atTop (bscQuantileExp p))
  refine ⟨η, hη_pos, fun _ ↦ 0, fun j ↦ rmMonomialEval (rmPrefixFinset (bscQuantileExp p) (m j)),
    ?_, ?_⟩
  · refine (hEv_qr.and hEv_qm).mono ?_
    rintro j ⟨hqr, hqm⟩
    have hcut := rmConstantHalfSpaceCut_mixingTime_ge hp0 hp hqr hqm
    refine ⟨?_, 0, Matrix.zero_vecMul _⟩
    simpa [Matrix.zero_vecMul] using hcut.1
  · refine (hEv_coeff.and (hEv_qr.and hEv_qm)).mono ?_
    rintro j ⟨hcoeff, hqr, hqm⟩
    have hcut := (rmConstantHalfSpaceCut_mixingTime_ge hp0 hp hqr hqm).2
    refine le_trans ?_ hcut
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have h2m_cast : ((2 ^ m j : ℕ) : ℝ) = (2 : ℝ) ^ m j := by push_cast; rfl
    rw [h2m_cast]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m j)]

/-! ### 3. Main Result: Literal Theorem 3 (`\label{mainthm}`, `main.tex` lines 300–311) -/

/-- **Theorem 3 (`\label{mainthm}`, literal unit-constant exponent form across the full
sub-capacity regime `main.tex` lines 300–311)**: for any crossover probability $0 < p < 1/2$, any
target rate $0 < R < 1 - H_2(p)$, and any sequence of binary Reed–Muller codes
$\mathrm{RM}(r_j, m_j)$ satisfying $m_j \to \infty$ and $\mathrm{rmRate}(r_j, m_j) \to R$, there
exist codeword–received sequence pairs $(\mathbf{c}_j, \mathbf{y}_j)$
($\mathbf{c}_j = \mathbf{m}_j G_j \in \mathrm{RM}(r_j, m_j)$) such that eventually:
1. $\mathbf{y}_j \in \mathcal{T}_{1/2}^{(2^{m_j})}(Y \mid \mathbf{c}_j)$, and
2. $T_{\mathrm{mix}} = \Omega(\exp(\sqrt{n_j} \exp(-\sqrt{\log n_j})))$, meaning for every
   $\kappa > 0$, eventually
   $\kappa \exp(\sqrt{2^{m_j}} \exp(-\sqrt{\log(2^{m_j})})) \le T_{\mathrm{mix}}(\mathbf{y}_j)$. -/
theorem theorem3_gibbs_rm_slow_mixing {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hR0 : 0 < R) (hR_cap : R < 1 - Real.qaryEntropyBase 2 p)
    {r m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
      (∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j)) ∧
      (∀ κ > (0 : ℝ), ∀ᶠ j in Filter.atTop,
        κ * Real.exp
            (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
              Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  obtain ⟨η, hη, c_seq, y_seq, hEv_typ, hEv_lin⟩ :=
    theorem3_gibbs_rm_exp_linear_mixing hp0 hp hR0 hR_cap hm hR
  refine ⟨c_seq, y_seq, hEv_typ, fun κ hκ ↦ ?_⟩
  have h2m_atTop : Filter.Tendsto (fun j ↦ ((2 ^ m j : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ ((2 ^ k : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    exact h1.comp hm
  have hsqrt_atTop : Filter.Tendsto (fun j ↦ Real.sqrt ((2 ^ m j : ℕ) : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_sqrt_atTop.comp h2m_atTop
  have hEv_big : ∀ᶠ j in Filter.atTop,
      2 / η ≤ Real.sqrt ((2 ^ m j : ℕ) : ℝ) :=
    hsqrt_atTop.eventually (Filter.eventually_ge_atTop (2 / η))
  have hEv_log : ∀ᶠ j in Filter.atTop,
      Real.log (4 * κ) ≤ (η / 2) * ((2 ^ m j : ℕ) : ℝ) :=
    (h2m_atTop.const_mul_atTop (half_pos hη)).eventually
      (Filter.eventually_ge_atTop (Real.log (4 * κ)))
  refine (hEv_lin.and (hEv_big.and hEv_log)).mono ?_
  rintro j ⟨hlin, hbig, hlog⟩
  refine le_trans ?_ hlin
  have hsqrt_nn : 0 ≤ Real.sqrt ((2 ^ m j : ℕ) : ℝ) := Real.sqrt_nonneg _
  have hsq : (Real.sqrt ((2 ^ m j : ℕ) : ℝ)) ^ 2 = ((2 ^ m j : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  have h1 : Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
      Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
        (η / 2) * ((2 ^ m j : ℕ) : ℝ) := by
    have hexp_le1 : Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
    have hmul1 : Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
        Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ))) ≤
          Real.sqrt ((2 ^ m j : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hexp_le1 hsqrt_nn
    have hmul2 : Real.sqrt ((2 ^ m j : ℕ) : ℝ) ≤ (η / 2) * ((2 ^ m j : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hbig hsqrt_nn
      rw [← sq, hsq] at hmul
      have hmul' := mul_le_mul_of_nonneg_left hmul (half_pos hη).le
      have hcancel : (η / 2) * (2 / η * Real.sqrt ((2 ^ m j : ℕ) : ℝ)) =
          Real.sqrt ((2 ^ m j : ℕ) : ℝ) := by
        field_simp [hη.ne']
      linarith
    exact hmul1.trans hmul2
  have h4κ_eq : κ = (1 / 4 : ℝ) * Real.exp (Real.log (4 * κ)) := by
    rw [Real.exp_log (by positivity)]
    ring
  rw [h4κ_eq, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  linarith

/-- **Theorem 3 (`\label{mainthm}`, literal unit-constant exponent form via Lemma 4 + Hoeffding)**:
direct Section IV specialization using the explicit singleton bottleneck
$\mathbf{y}_j = \mathrm{rmHardReceivedVec}(q, m_j)$ from Lemma 4, establishing the literal
$c = 1$ bound for all $R < \min(1 - H_2(p), 1 - \exp(-2 / \log 2))$ ($\approx 0.9442$) whenever
$r_j \ge 1$ eventually (including $R = 0$). -/
theorem theorem3_gibbs_rm_slow_mixing_unit_const_via_lemma4 {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hR_min : R < min (1 - Real.qaryEntropyBase 2 p) (1 - Real.exp (-2 / Real.log 2)))
    {r m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hr_pos : ∀ᶠ j in Filter.atTop, 1 ≤ r j)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
      (∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j)) ∧
      (∀ κ > (0 : ℝ), ∀ᶠ j in Filter.atTop,
        κ * Real.exp
            (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
              Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  have hR_log : R < 1 - Real.exp (-2 / Real.log 2) := lt_of_lt_of_le hR_min (min_le_right _ _)
  have hR_nonneg : 0 ≤ R :=
    ge_of_tendsto hR (Filter.Eventually.of_forall fun j ↦ rmRate_nonneg (r j) (m j))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have h1R_pos : 0 < 1 - R := by
    have : 0 < Real.exp (-2 / Real.log 2) := Real.exp_pos _
    linarith
  have hlog_lt : Real.log (1 / (1 - R)) / 2 < 1 / Real.log 2 := by
    have hgt : Real.exp (-2 / Real.log 2) < 1 - R := by linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hgt
    rw [Real.log_exp] at hlog
    rw [one_div, Real.log_inv]
    have hdiv : -2 / Real.log 2 = -(2 * (1 / Real.log 2)) := by ring
    linarith
  let a : ℝ := Real.sqrt (Real.log (1 / (1 - R)) / 2)
  let b : ℝ := 1 / Real.sqrt (Real.log 2)
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hab : a < b := by
    dsimp [a, b]
    have hlog_nn : 0 ≤ Real.log (1 / (1 - R)) / 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith))) (by norm_num)
    have hsq_lt : (Real.sqrt (Real.log (1 / (1 - R)) / 2)) ^ 2 <
        (1 / Real.sqrt (Real.log 2)) ^ 2 := by
      rw [Real.sq_sqrt hlog_nn, div_pow, one_pow, Real.sq_sqrt hlog2_pos.le]
      exact hlog_lt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt
  let c₀ : ℝ := (a + b) / 2
  have hac₀ : a < c₀ := by dsimp [c₀]; linarith
  have hc₀b : c₀ < b := by dsimp [c₀]; linarith
  have hc₀_pos : 0 < c₀ := lt_of_le_of_lt ha_nn hac₀
  have hR_lt : R < 1 - Real.exp (-2 * c₀ ^ 2) := by
    have hlog_nn : 0 ≤ Real.log (1 / (1 - R)) / 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith))) (by norm_num)
    have hsq_lt : Real.log (1 / (1 - R)) / 2 < c₀ ^ 2 := by
      calc Real.log (1 / (1 - R)) / 2
          = a ^ 2 := (Real.sq_sqrt hlog_nn).symm
        _ < c₀ ^ 2 := pow_lt_pow_left₀ hac₀ ha_nn (by decide)
    have harg : -2 * c₀ ^ 2 < Real.log (1 - R) := by
      rw [one_div, Real.log_inv] at hsq_lt
      linarith
    have hexp_lt : Real.exp (-2 * c₀ ^ 2) < 1 - R := by
      calc Real.exp (-2 * c₀ ^ 2)
          < Real.exp (Real.log (1 - R)) := Real.exp_lt_exp.mpr harg
        _ = 1 - R := Real.exp_log h1R_pos
    linarith
  have hc₀_mul : c₀ * Real.sqrt (Real.log 2) < 1 := (lt_div_iff₀ hsqrt_log2_pos).mp hc₀b
  have hEv_q : ∀ᶠ j in Filter.atTop, bscQuantileExp p ≤ m j :=
    hm.eventually (Filter.eventually_ge_atTop (bscQuantileExp p))
  have h_order : ∀ᶠ j in Filter.atTop, 1 ≤ r j ∧ bscQuantileExp p ≤ m j := hr_pos.and hEv_q
  have h_ub := eventually_rm_order_le_half_add_mul_sqrt_hoeffding hc₀_pos hR_lt hm hR
  obtain ⟨c_seq, y_seq, hEv_typ, hEv_omega⟩ :=
    theorem3_core_of_quantile_bound (c := 1) hp0 hp hc₀_pos hc₀_mul hm h_order h_ub
  refine ⟨c_seq, y_seq, hEv_typ.mono fun j ⟨htyp, hmsg, _⟩ ↦ ⟨htyp, hmsg⟩, ?_⟩
  intro κ hκ
  refine (hEv_omega κ hκ).mono ?_
  intro j hj
  simpa using hj

/-- **Theorem 3 (`\label{mainthm}`, literal unit-constant exponent form including $R = 0$ when
$r_j \ge 1$ eventually)**: if $0 < p < 1/2$, $R < 1 - H_2(p)$, $m_j \to \infty$,
$\mathrm{rmRate}(r_j, m_j) \to R$, and additionally $r_j \ge 1$ eventually (ruling out the
$k = 1$ repetition codes $\mathrm{RM}(0, m_j)$), then the literal unit-constant mixing lower
bound $T_{\mathrm{mix}} = \Omega(\exp(\sqrt{n_j} \exp(-\sqrt{\log n_j})))$ holds. -/
theorem theorem3_gibbs_rm_slow_mixing_of_pos_order {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hR_cap : R < 1 - Real.qaryEntropyBase 2 p)
    {r m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hr_pos : ∀ᶠ j in Filter.atTop, 1 ≤ r j)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
      (∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j)) ∧
      (∀ κ > (0 : ℝ), ∀ᶠ j in Filter.atTop,
        κ * Real.exp
            (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
              Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  by_cases hR0 : 0 < R
  · exact theorem3_gibbs_rm_slow_mixing hp0 hp hR0 hR_cap hm hR
  · have hR_le0 : R ≤ 0 := not_lt.mp hR0
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_lt1 : Real.exp (-2 / Real.log 2) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hlog2_pos)
    have hR_min : R < min (1 - Real.qaryEntropyBase 2 p) (1 - Real.exp (-2 / Real.log 2)) :=
      lt_min hR_cap (by linarith)
    exact theorem3_gibbs_rm_slow_mixing_unit_const_via_lemma4 hp0 hp hR_min hm hr_pos hR

/-- **Theorem 3 via Lemma 4 across all $0 < R < 1 - H_2(p)$ (rate-dependent inner constant)**:
direct specialization of the paper's Lemma 3 + Lemma 4 singleton bottleneck with finite-$m$
Hoeffding quantile bounds, giving a rate-dependent inner constant $c > 0$. -/
theorem theorem3_gibbs_rm_slow_mixing_via_lemma4 {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hR0 : 0 < R) (hR_cap : R < 1 - Real.qaryEntropyBase 2 p)
    {r m : ℕ → ℕ} (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hR : Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R)) :
    ∃ c > (0 : ℝ), ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
      (∀ᶠ j in Filter.atTop,
        y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
        (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
          msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j)) ∧
      (∀ κ > (0 : ℝ), ∀ᶠ j in Filter.atTop,
        κ * Real.exp
            (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
              Real.exp (-c * Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
          (tvMixingTime
            (gibbsTransitionMatrix
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
            (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  have hp1 : p < 1 := by linarith
  have hH_pos : 0 < Real.qaryEntropyBase 2 p := Real.qaryEntropyBase_pos (by decide) hp0 hp1
  have hR1 : R < 1 := lt_trans hR_cap (sub_lt_self 1 hH_pos)
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR1
  let c₀ : ℝ := Real.sqrt (Real.log (1 / (1 - R)) / 2) + 1
  have hc₀_pos : 0 < c₀ := by positivity
  have hR_lt : R < 1 - Real.exp (-2 * c₀ ^ 2) := by
    have hlog_nn : 0 ≤ Real.log (1 / (1 - R)) / 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div h1R_pos).mpr (by linarith))) (by norm_num)
    have hsq_gt : Real.log (1 / (1 - R)) / 2 < c₀ ^ 2 := by
      have hlt : Real.sqrt (Real.log (1 / (1 - R)) / 2) < c₀ := by dsimp [c₀]; linarith
      calc Real.log (1 / (1 - R)) / 2
          = (Real.sqrt (Real.log (1 / (1 - R)) / 2)) ^ 2 := (Real.sq_sqrt hlog_nn).symm
        _ < c₀ ^ 2 := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide)
    have harg : -2 * c₀ ^ 2 < Real.log (1 - R) := by
      rw [one_div, Real.log_inv] at hsq_gt
      linarith
    have hexp_lt : Real.exp (-2 * c₀ ^ 2) < 1 - R := by
      calc Real.exp (-2 * c₀ ^ 2)
          < Real.exp (Real.log (1 - R)) := Real.exp_lt_exp.mpr harg
        _ = 1 - R := Real.exp_log h1R_pos
    linarith
  let c : ℝ := c₀ * Real.sqrt (Real.log 2) + 1
  have hc_pos : 0 < c := by positivity
  have hc_gt : c₀ * Real.sqrt (Real.log 2) < c := by dsimp [c]; linarith
  have h_order := rm_order_and_q_bounds_of_pos (q := bscQuantileExp p) hR0 hm hR
  have h_ub := eventually_rm_order_le_half_add_mul_sqrt_hoeffding hc₀_pos hR_lt hm hR
  obtain ⟨c_seq, y_seq, hEv_typ, hEv_omega⟩ :=
    theorem3_core_of_quantile_bound (c := c) hp0 hp hc₀_pos hc_gt hm h_order h_ub
  exact ⟨c, hc_pos, c_seq, y_seq, hEv_typ.mono fun j ⟨htyp, hmsg, _⟩ ↦ ⟨htyp, hmsg⟩, hEv_omega⟩

/-! ### 4. Intended-Domain Non-Vacuity Witness (Self-Duality at $R = 1/2$) -/

private lemma rmRate_succ_two_mul_add_two (j : ℕ) :
    rmRate (j + 1) (2 * j + 2) =
      1 / 2 + ((2 * j + 2).choose (j + 1) : ℝ) / (2 : ℝ) ^ (2 * j + 3) := by
  have hsum_full :
      ∑ i ∈ Finset.range (2 * j + 3), ((2 * j + 2).choose i : ℝ) = (2 : ℝ) ^ (2 * j + 2) :=
    sum_range_choose_real (2 * j + 2)
  have hsymm :
      ∑ i ∈ Finset.Ico (j + 2) (2 * j + 3), ((2 * j + 2).choose i : ℝ) =
        ∑ i ∈ Finset.range (j + 1), ((2 * j + 2).choose i : ℝ) := by
    refine Finset.sum_bij (fun i _ ↦ (2 * j + 2) - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ _
      rw [Finset.mem_Ico] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(2 * j + 2) - k, ?_, by omega⟩
      rw [Finset.mem_Ico]
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Nat.choose_symm (by omega)]
  have hsplit1 :
      ∑ i ∈ Finset.range (2 * j + 3), ((2 * j + 2).choose i : ℝ) =
        (∑ i ∈ Finset.range (j + 2), ((2 * j + 2).choose i : ℝ)) +
          ∑ i ∈ Finset.Ico (j + 2) (2 * j + 3), ((2 * j + 2).choose i : ℝ) :=
    (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hsplit2 :
      ∑ i ∈ Finset.range (j + 2), ((2 * j + 2).choose i : ℝ) =
        (∑ i ∈ Finset.range (j + 1), ((2 * j + 2).choose i : ℝ)) +
          ((2 * j + 2).choose (j + 1) : ℝ) :=
    Finset.sum_range_succ _ (j + 1)
  have h2_sum :
      2 * (∑ i ∈ Finset.range (j + 2), ((2 * j + 2).choose i : ℝ)) =
        (2 : ℝ) ^ (2 * j + 2) + ((2 * j + 2).choose (j + 1) : ℝ) := by
    linarith
  have hpow : (2 : ℝ) ^ (2 * j + 3) = 2 * (2 : ℝ) ^ (2 * j + 2) := by
    rw [show 2 * j + 3 = (2 * j + 2) + 1 by omega, pow_succ']
  rw [rmRate_def, show j + 1 + 1 = j + 2 by omega]
  have h2_ne : (2 : ℝ) ^ (2 * j + 2) ≠ 0 := by positivity
  calc
    (∑ i ∈ Finset.range (j + 2), ((2 * j + 2).choose i : ℝ)) / (2 : ℝ) ^ (2 * j + 2)
      = (2 * ∑ i ∈ Finset.range (j + 2), ((2 * j + 2).choose i : ℝ)) /
          (2 * (2 : ℝ) ^ (2 * j + 2)) := by
          field_simp
    _ = ((2 : ℝ) ^ (2 * j + 2) + ((2 * j + 2).choose (j + 1) : ℝ)) /
          (2 * (2 : ℝ) ^ (2 * j + 2)) := by
          rw [h2_sum]
    _ = 1 / 2 + ((2 * j + 2).choose (j + 1) : ℝ) / (2 * (2 : ℝ) ^ (2 * j + 2)) := by
          field_simp
    _ = 1 / 2 + ((2 * j + 2).choose (j + 1) : ℝ) / (2 : ℝ) ^ (2 * j + 3) := by
          rw [hpow]

private lemma central_binom_div_two_pow_sq_le (n : ℕ) :
    ((n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hrec : ((n + 1 : ℕ).centralBinom : ℝ) / (2 : ℝ) ^ (2 * (n + 1)) =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * ((n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n)) := by
      have hnat := Nat.succ_mul_centralBinom_succ n
      have hcast : ((n + 1 : ℝ) * ((n + 1).centralBinom : ℝ)) =
          2 * (2 * (n : ℝ) + 1) * (n.centralBinom : ℝ) := by
        exact_mod_cast hnat
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2n : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
      field_simp
      linarith [hcast]
    rw [hrec, mul_pow]
    have hstep : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (1 / ((n : ℝ) + 1)) ≤
        1 / ((n : ℝ) + 2) := by
      rw [div_pow, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc (((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 *
            ((n.centralBinom : ℝ) / (2 : ℝ) ^ (2 * n)) ^ 2)
        ≤ ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (1 / ((n : ℝ) + 1)) := by
          gcongr
      _ ≤ 1 / ((n : ℝ) + 2) := hstep
      _ = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; ring

private lemma central_binom_div_two_pow_le (j : ℕ) :
    ((2 * j + 2).choose (j + 1) : ℝ) / (2 : ℝ) ^ (2 * j + 3) ≤
      1 / (2 * Real.sqrt ((j : ℝ) + 2)) := by
  have hsq := central_binom_div_two_pow_sq_le (j + 1)
  rw [Nat.centralBinom_eq_two_mul_choose] at hsq
  have hsqrt := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
    show (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 by push_cast; ring] at hsqrt
  have hpow : (2 : ℝ) ^ (2 * j + 3) = 2 * (2 : ℝ) ^ (2 * (j + 1)) := by
    rw [show 2 * j + 3 = 2 * (j + 1) + 1 by omega, pow_succ']
  rw [show 2 * j + 2 = 2 * (j + 1) by omega, hpow]
  calc (((2 * (j + 1)).choose (j + 1) : ℝ) / (2 * (2 : ℝ) ^ (2 * (j + 1))))
      = (1 / 2 : ℝ) * (((2 * (j + 1)).choose (j + 1) : ℝ) / (2 : ℝ) ^ (2 * (j + 1))) := by ring
    _ ≤ (1 / 2 : ℝ) * (1 / Real.sqrt ((j : ℝ) + 2)) := by gcongr
    _ = 1 / (2 * Real.sqrt ((j : ℝ) + 2)) := by ring

private lemma tendsto_rmRate_succ_two_mul_add_two :
    Filter.Tendsto (fun j ↦ rmRate (j + 1) (2 * j + 2)) Filter.atTop (nhds (1 / 2)) := by
  simp_rw [rmRate_succ_two_mul_add_two]
  have h0 : Filter.Tendsto
      (fun j ↦ ((2 * j + 2).choose (j + 1) : ℝ) / (2 : ℝ) ^ (2 * j + 3))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun j ↦ by positivity) central_binom_div_two_pow_le ?_
    have hsqrt : Filter.Tendsto (fun j : ℕ ↦ 2 * Real.sqrt ((j : ℝ) + 2))
        Filter.atTop Filter.atTop :=
      (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop
        (by norm_num)
    exact tendsto_const_nhds.div_atTop hsqrt
  simpa using tendsto_const_nhds.add h0

private lemma half_lt_one_sub_qaryEntropyBase_tenth :
    (1 / 2 : ℝ) < 1 - Real.qaryEntropyBase 2 (1 / 10) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  rw [show (1 - (1 / 10 : ℝ)) = 9 / 10 by norm_num, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
    div_lt_iff₀ hlog2_pos]
  have hlog_cmp : 10 * Real.log (10 : ℝ) - 9 * Real.log (9 : ℝ) < 5 * Real.log (2 : ℝ) := by
    have hpow : (10 : ℝ) ^ 10 < (2 : ℝ) ^ 5 * (9 : ℝ) ^ 9 := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at hlog
    norm_num at hlog
    linarith
  have h10 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by rw [one_div, Real.log_inv]
  have h910 : Real.log (9 / 10 : ℝ) = Real.log 9 - Real.log 10 :=
    Real.log_div (by norm_num) (by norm_num)
  rw [h10, h910]
  linarith

/-- **Intended-domain non-vacuity witness for Theorem 3**: at crossover probability $p = 1/10$,
target rate $R = 1/2 < 1 - H_2(1/10)$, and the sequence $\mathrm{RM}(j + 1, 2j + 2)$, all
hypotheses of `theorem3_gibbs_rm_slow_mixing` are simultaneously satisfied and yield conditionally
$1/2$-typical received pairs $(\mathbf{c}_j, \mathbf{y}_j)$ with literal unit-constant
superpolynomial Gibbs mixing time. -/
theorem exists_rm_gibbs_slow_mixing_witness :
    ∃ (p R : ℝ) (r m : ℕ → ℕ),
      0 < p ∧ p < 1 / 2 ∧ 0 < R ∧
      R < 1 - Real.qaryEntropyBase 2 p ∧
      Filter.Tendsto m Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R) ∧
      ∃ c_seq y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
        (∀ᶠ j in Filter.atTop,
          y_seq j ∈ bscCondTypicalSet p (1 / 2) (c_seq j) ∧
          (∃ msg : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2,
            msg ᵥ* rmGeneratorMatrix (r j) (m j) = c_seq j)) ∧
        (∀ κ > (0 : ℝ), ∀ᶠ j in Filter.atTop,
          κ * Real.exp
              (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
                Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
            (tvMixingTime
              (gibbsTransitionMatrix
                (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  let r : ℕ → ℕ := fun j ↦ j + 1
  let m : ℕ → ℕ := fun j ↦ 2 * j + 2
  have hm : Filter.Tendsto m Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun j hj ↦ by dsimp [m]; omega⟩
  have hthm := theorem3_gibbs_rm_slow_mixing (p := 1 / 10) (R := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) half_lt_one_sub_qaryEntropyBase_tenth
    hm tendsto_rmRate_succ_two_mul_add_two
  exact ⟨1 / 10, 1 / 2, r, m, by norm_num, by norm_num, by norm_num,
    half_lt_one_sub_qaryEntropyBase_tenth, hm, tendsto_rmRate_succ_two_mul_add_two, hthm⟩

/-! ### 5. Boundary Counterexample at $R = 0$ -/

/-- **Counterexample to Theorem 3 at $R = 0$ without $r_j \ge 1$**: at $p = 1/4$ and
$R = 0 < 1 - H_2(1/4)$, the sequence of repetition codes $\mathrm{RM}(0, j)$ satisfies
$m_j = j \to \infty$ and $\mathrm{rmRate}(0, j) = 2^{-j} \to 0$, yet for every received vector
$\mathbf{y}_j$, the Gibbs decoder mixes in at most $1$ step, explicitly refuting the
$\Omega(\exp(\sqrt{n_j} \exp(-\sqrt{\log n_j})))$ lower bound. -/
theorem not_theorem3_at_rate_zero :
    ∃ p R : ℝ, 0 < p ∧ p < 1 / 2 ∧ R = 0 ∧ R < 1 - Real.qaryEntropyBase 2 p ∧
      ∃ r m : ℕ → ℕ,
        Filter.Tendsto m Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun j ↦ rmRate (r j) (m j)) Filter.atTop (nhds R) ∧
        (∀ y_seq : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2,
          (∀ j : ℕ,
            (tvMixingTime
              (gibbsTransitionMatrix
                (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ) ≤ 1) ∧
          ¬ ∃ C > (0 : ℝ), ∀ᶠ j in Filter.atTop,
            C * Real.exp
                (Real.sqrt ((2 ^ m j : ℕ) : ℝ) *
                  Real.exp (-Real.sqrt (Real.log ((2 ^ m j : ℕ) : ℝ)))) ≤
              (tvMixingTime
                (gibbsTransitionMatrix
                  (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)))
                (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y_seq j)) : ℝ)) := by
  refine ⟨1 / 4, 0, by norm_num, by norm_num, rfl, ?_, fun _ ↦ 0, id, tendsto_id, ?_, ?_⟩
  · have hlt := Real.qaryEntropyBase_lt_one (by decide : 2 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1) (by norm_num)
    linarith
  · simp_rw [rmRate_zero]
    have hpow : Filter.Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ j) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact tendsto_const_nhds.div_atTop hpow
  · intro y_seq
    have hle1 : ∀ j : ℕ,
        (tvMixingTime
          (gibbsTransitionMatrix
            (bscPosterior (rmGeneratorMatrix 0 j) (1 / 4) (y_seq j)))
          (bscPosterior (rmGeneratorMatrix 0 j) (1 / 4) (y_seq j)) : ℝ) ≤ 1 := fun j ↦ by
      exact_mod_cast tvMixingTime_gibbs_rm_zero_le_one j (by norm_num) (by norm_num) (y_seq j)
    refine ⟨hle1, ?_⟩
    rintro ⟨C, hC, hEv⟩
    have htend :
        Filter.Tendsto
          (fun j : ℕ ↦
            C * Real.exp
              (Real.sqrt ((2 ^ j : ℕ) : ℝ) *
                Real.exp (-Real.sqrt (Real.log ((2 ^ j : ℕ) : ℝ)))))
          Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto
          (fun j : ℕ ↦
            Real.sqrt ((2 ^ j : ℕ) : ℝ) *
              Real.exp (-Real.sqrt (Real.log ((2 ^ j : ℕ) : ℝ))))
          Filter.atTop Filter.atTop := by
        simpa using tendsto_sqrt_mul_exp_neg_atTop 1
      exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop hC
    have hEv2 := htend.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    obtain ⟨j, hj1, hj2⟩ := (hEv.and hEv2).exists
    dsimp only [id] at hj1
    linarith [hle1 j]

end Papers.arxiv_2505_00974
