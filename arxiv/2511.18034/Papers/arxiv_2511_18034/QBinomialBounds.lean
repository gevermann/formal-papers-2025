module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roberto Tauraso, "A q-analogue of the Koecher-Leshchiner generating function of odd zeta values",
arXiv:2511.18034 (2025-11-22), https://arxiv.org/abs/2511.18034. Original paper copyright (c) 2025
Roberto Tauraso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_18034.QMultipleHarmonic
public import PaperLib.Analysis.QCalculus.ClassicalLimit
public import PaperLib.Analysis.QCalculus.QBinomial

/-!
# Analytic Unit-Disk and Unit-Interval Bounds for $q$-Binomials and Multiple Harmonic $q$-Sums

Reusable combinatorial exponent bounds, unit-disk norm estimates (`‖q‖ < 1`), real unit-interval
positivity and comparison inequalities (`0 ≤ q ≤ 1`), and classical $q \uparrow 1$ limits for
$q$-integers, Gaussian $q$-binomial coefficients, and the multiple harmonic $q$-sums
$H_{q,k}(\{2\}^s)$, supporting both the $N \to \infty$ series limit over `‖q‖ < 1` and the
$q \uparrow 1$ dominated-convergence passage to the Koecher--Leshchiner generating function in
Roberto Tauraso's preprint *A $q$-analogue of the Koecher-Leshchiner generating function of odd zeta
values* (`qKLgf.tex`, `arXiv:2511.18034`).

## Main declarations

- `Papers.arxiv_2511_18034.two_pow_le_two_mul_choose`,
  `Papers.arxiv_2511_18034.choose_two_le_mul_of_le`,
  `Papers.arxiv_2511_18034.div_two_add_one_le_remainder_exp`: combinatorial bounds on central
  binomial coefficients and the remainder exponent $N k + k - \binom{k}{2}$.
- `Papers.arxiv_2511_18034.norm_qInt_ge_of_norm_lt_one`,
  `Papers.arxiv_2511_18034.norm_qInt_le_of_norm_lt_one`,
  `Papers.arxiv_2511_18034.qPochhammerInf_self_pos_of_norm_lt_one`,
  `Papers.arxiv_2511_18034.qPochhammerInf_self_le_norm_qPochhammer`,
  `Papers.arxiv_2511_18034.exists_pos_le_norm_qBinom_of_norm_lt_one`,
  `Papers.arxiv_2511_18034.qBinom_ne_zero_of_norm_lt_one`,
  `Papers.arxiv_2511_18034.norm_qHarmonicTwo_le_exp_of_norm_lt_one`,
  `Papers.arxiv_2511_18034.norm_prod_one_sub_sq_mul_qInt_sq_le_exp`: uniform norm bounds on the
  open unit disk `‖q‖ < 1` over any normed field `𝕜`.
- `Papers.arxiv_2511_18034.qInt_nonneg`, `Papers.arxiv_2511_18034.one_le_qInt_succ`,
  `Papers.arxiv_2511_18034.qBinom_nonneg`, `Papers.arxiv_2511_18034.qBinom_pos_of_le`,
  `Papers.arxiv_2511_18034.mul_sqrt_pow_le_qInt`,
  `Papers.arxiv_2511_18034.choose_mul_sqrt_pow_le_qBinom`,
  `Papers.arxiv_2511_18034.pow_div_qInt_pow_le`,
  `Papers.arxiv_2511_18034.pow_choose_div_qBinom_le`: uniform bounds on `[0, 1]` over `ℝ`.
- `Papers.arxiv_2511_18034.qHarmonicTwo_nonneg`, `Papers.arxiv_2511_18034.qHarmonicTwo_le_one`,
  `Papers.arxiv_2511_18034.sum_one_div_sq_le_two`,
  `Papers.arxiv_2511_18034.qHarmonicTwo_one_le_exp_two`,
  `Papers.arxiv_2511_18034.qHarmonicTwo_le_exp_two`,
  `Papers.arxiv_2511_18034.tendsto_qHarmonicTwo_real_nhdsLT_one`,
  `Papers.arxiv_2511_18034.tendsto_qHarmonicTwo_nhdsLT_one`: nonnegativity, uniform exponential
  dominance, and classical $q \uparrow 1$ limits of `Papers.arxiv_2511_18034.qHarmonicTwo`.
- `Papers.arxiv_2511_18034.mul_sqrt_pow_le_qInt_quarter_witness`,
  `Papers.arxiv_2511_18034.choose_mul_sqrt_pow_le_qBinom_quarter_witness`,
  `Papers.arxiv_2511_18034.pow_choose_div_qBinom_le_quarter_witness`: concrete non-vacuity checks
  at $q = 1 / 4$.

## Source correspondence

- `qKLgf.tex`, lines 67–80 (classical Koecher--Leshchiner
  identity), lines 106–125 ($q$-analogue series `\eqref{qMarkovAperyr}`), and lines 134–144,
  229–245 (finite form and $N \to \infty$ passage with remainder exponent
  $-\binom{k}{2} + N k + k$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_18034

open Finset QAnalogue

section CombinatorialHelpers

/-- Exponential lower bound $2^k \le \binom{2k}{k}$ on central binomial coefficients. -/
theorem two_pow_le_two_mul_choose (k : ℕ) : (2 : ℕ) ^ k ≤ (2 * k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      apply Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (k + 1)))
      have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ 2 * (k + 1))
      rw [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at hc1
      have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
      rw [show 2 * k - k = k by omega] at hc2
      have hf1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      have hf2 : (2 * (k + 1)).factorial =
          (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
      calc (2 * (k + 1)).choose (k + 1) * (k + 1) * (k.factorial * (k + 1).factorial)
          = (2 * (k + 1)).choose (k + 1) * (k + 1).factorial * (k + 1).factorial := by
              rw [hf1]; ring
        _ = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by rw [hc1, hf2]
        _ = 2 * (2 * k + 1) * ((2 * k).choose k * k.factorial * k.factorial) * (k + 1) := by
              rw [hc2]; ring
        _ = 2 * (2 * k + 1) * (2 * k).choose k * (k.factorial * (k + 1).factorial) := by
              rw [hf1]; ring
    have h3 : (2 : ℕ) ^ (k + 1) * (k + 1) ≤ (2 * (k + 1)).choose (k + 1) * (k + 1) := by
      rw [pow_succ]; nlinarith
    exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos k)

/-- For `k ≤ N`, the triangular number satisfies $\binom{k}{2} \le N k$. -/
theorem choose_two_le_mul_of_le {k N : ℕ} (hk : k ≤ N) : k.choose 2 ≤ N * k := by
  rw [Nat.choose_two_right]
  exact (Nat.div_le_self _ 2).trans
    ((Nat.mul_le_mul_left k ((Nat.sub_le k 1).trans hk)).trans_eq (Nat.mul_comm k N))

/-- Lower bound $N / 2 + 1 \le N k + k - \binom{k}{2}$ for the remainder exponent when
$1 \le k \le N$. -/
theorem div_two_add_one_le_remainder_exp {k N : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    N / 2 + 1 ≤ N * k + k - k.choose 2 := by
  have hch : 2 * k.choose 2 ≤ N * k := by
    rw [Nat.choose_two_right]
    have h2 : 2 * (k * (k - 1) / 2) ≤ k * (k - 1) := Nat.mul_div_le (k * (k - 1)) 2
    exact h2.trans
      ((Nat.mul_le_mul_left k ((Nat.sub_le k 1).trans hkN)).trans_eq (Nat.mul_comm k N))
  have hle : k.choose 2 ≤ N * k + k := (choose_two_le_mul_of_le hkN).trans (Nat.le_add_right _ _)
  have hNk : N ≤ N * k := Nat.le_mul_of_pos_right N hk1
  have hmul : 2 * (N / 2 + 1) ≤ 2 * (N * k + k - k.choose 2) := by omega
  omega

end CombinatorialHelpers

section UnitDiskBounds

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Uniform lower norm bound $(1 - \lVert q \rVert) / (1 + \lVert q \rVert) \le \lVert [j]_q \rVert$
for `1 ≤ j` and `‖q‖ < 1` in any normed field `𝕜`. -/
theorem norm_qInt_ge_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {j : ℕ} (hj : 1 ≤ j) :
    (1 - ‖q‖) / (1 + ‖q‖) ≤ ‖qInt q j‖ := by
  have h1q_pos : 0 < 1 + ‖q‖ := by positivity
  rw [div_le_iff₀ h1q_pos]
  have hpow : ‖q‖ ^ j ≤ ‖q‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg q) hq.le hj
  have hsub : 1 - ‖q‖ ≤ ‖(1 : 𝕜) - q ^ j‖ := by
    have hrev := norm_sub_norm_le (1 : 𝕜) (q ^ j)
    rw [norm_one, norm_pow] at hrev
    linarith
  have hmul : ‖(1 : 𝕜) - q ^ j‖ ≤ (1 + ‖q‖) * ‖qInt q j‖ := by
    rw [← one_sub_mul_qInt, norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((norm_sub_le (1 : 𝕜) q).trans_eq (by rw [norm_one])) (norm_nonneg _)
  linarith

/-- Uniform upper norm bound $\lVert [j]_q \rVert \le 1 / (1 - \lVert q \rVert)$ for `‖q‖ < 1` in
any normed field `𝕜`. -/
theorem norm_qInt_le_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) (j : ℕ) :
    ‖qInt q j‖ ≤ 1 / (1 - ‖q‖) := by
  rw [qInt_def]
  calc
    ‖∑ i ∈ range j, q ^ i‖ ≤ ∑ i ∈ range j, ‖q ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ range j, ‖q‖ ^ i := sum_congr rfl fun i _ ↦ norm_pow q i
    _ ≤ ∑' i : ℕ, ‖q‖ ^ i :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum (range j)
          fun i _ ↦ pow_nonneg (norm_nonneg q) i
    _ = 1 / (1 - ‖q‖) := by
        rw [tsum_geometric_of_lt_one (norm_nonneg q) hq, one_div]

/-- Strict positivity $0 < (\lVert q \rVert; \lVert q \rVert)_\infty$ for `‖q‖ < 1` in any normed
field `𝕜`. -/
theorem qPochhammerInf_self_pos_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) :
    0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  have hnn : 0 ≤ ‖q‖ := norm_nonneg q
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by simpa only [Real.norm_of_nonneg hnn] using hq
  have hne : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr hr
  have hge : 0 ≤ TauCeti.qPochhammerInf ‖q‖ ‖q‖ :=
    ge_of_tendsto (TauCeti.tendsto_qPochhammer hr ‖q‖)
      (Filter.Eventually.of_forall fun m ↦ (TauCeti.qPochhammer_pos hq hnn hq.le m).le)
  exact lt_of_le_of_ne hge hne.symm

/-- Uniform lower norm bound $(\lVert q \rVert; \lVert q \rVert)_\infty \le \lVert (q; q)_m \rVert$
for all $m \in \mathbb{N}$ when `‖q‖ < 1` in a normed field `𝕜`. -/
theorem qPochhammerInf_self_le_norm_qPochhammer {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q m‖ := by
  have hnn : 0 ≤ ‖q‖ := norm_nonneg q
  have hr : ‖(‖q‖ : ℝ)‖ < 1 := by simpa only [Real.norm_of_nonneg hnn] using hq
  have hanti : Antitone (TauCeti.qPochhammer ‖q‖ ‖q‖) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [TauCeti.qPochhammer_succ]
    have hfac : 1 - ‖q‖ * ‖q‖ ^ n ≤ 1 :=
      sub_le_self 1 (mul_nonneg hnn (pow_nonneg hnn n))
    exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hq hnn hq.le n).le hfac
  have hinf_le : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ TauCeti.qPochhammer ‖q‖ ‖q‖ m :=
    le_of_tendsto (TauCeti.tendsto_qPochhammer hr ‖q‖)
      ((Filter.eventually_ge_atTop m).mono fun _ hn ↦ hanti hn)
  refine hinf_le.trans ?_
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  refine prod_le_prod₀ (fun k _ ↦ ?_) fun k _ ↦ ?_
  · exact sub_nonneg.mpr ((mul_le_of_le_one_right hnn (pow_le_one₀ hnn hq.le)).trans hq.le)
  · have hrev := norm_sub_norm_le (1 : 𝕜) (q * q ^ k)
    rwa [norm_one, norm_mul, norm_pow] at hrev

/-- Existence of a uniform positive lower bound on $\lVert \binom{n}{k}_q \rVert$ across all
$k \le n$ when `‖q‖ < 1` in a normed field `𝕜`. -/
theorem exists_pos_le_norm_qBinom_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ c > (0 : ℝ), ∀ n k : ℕ, k ≤ n → c ≤ ‖qBinom q n k‖ := by
  refine ⟨TauCeti.qPochhammerInf ‖q‖ ‖q‖ / Real.exp (‖q‖ / (1 - ‖q‖)) ^ 2, ?_, ?_⟩
  · exact div_pos (qPochhammerInf_self_pos_of_norm_lt_one hq) (pow_pos (Real.exp_pos _) 2)
  · intro n k hkn
    rw [QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hkn, norm_div, norm_mul]
    have hinf_pos : 0 < TauCeti.qPochhammerInf ‖q‖ ‖q‖ := qPochhammerInf_self_pos_of_norm_lt_one hq
    have hnum : TauCeti.qPochhammerInf ‖q‖ ‖q‖ ≤ ‖TauCeti.qPochhammer q q n‖ :=
      qPochhammerInf_self_le_norm_qPochhammer hq n
    have hden1 : ‖TauCeti.qPochhammer q q k‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) :=
      QCalculus.norm_qPochhammer_le_exp q hq k
    have hden2 : ‖TauCeti.qPochhammer q q (n - k)‖ ≤ Real.exp (‖q‖ / (1 - ‖q‖)) :=
      QCalculus.norm_qPochhammer_le_exp q hq (n - k)
    have hden_pos : 0 < ‖TauCeti.qPochhammer q q k‖ * ‖TauCeti.qPochhammer q q (n - k)‖ :=
      mul_pos
        (norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k))
        (norm_pos_iff.mpr (QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (n - k)))
    have hden_le : ‖TauCeti.qPochhammer q q k‖ * ‖TauCeti.qPochhammer q q (n - k)‖ ≤
        Real.exp (‖q‖ / (1 - ‖q‖)) ^ 2 := by
      rw [sq]
      exact mul_le_mul hden1 hden2 (norm_nonneg _) (Real.exp_pos _).le
    calc
      TauCeti.qPochhammerInf ‖q‖ ‖q‖ / Real.exp (‖q‖ / (1 - ‖q‖)) ^ 2
          ≤ TauCeti.qPochhammerInf ‖q‖ ‖q‖ /
              (‖TauCeti.qPochhammer q q k‖ * ‖TauCeti.qPochhammer q q (n - k)‖) :=
            div_le_div_of_nonneg_left hinf_pos.le hden_pos hden_le
      _ ≤ ‖TauCeti.qPochhammer q q n‖ /
              (‖TauCeti.qPochhammer q q k‖ * ‖TauCeti.qPochhammer q q (n - k)‖) :=
            div_le_div_of_nonneg_right hnum hden_pos.le

/-- Nonvanishing $\binom{n}{k}_q \ne 0$ for `k ≤ n` when `‖q‖ < 1` in any normed field `𝕜`. -/
theorem qBinom_ne_zero_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) {n k : ℕ} (hkn : k ≤ n) :
    qBinom q n k ≠ 0 := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_norm_qBinom_of_norm_lt_one hq
  intro h0
  have hle0 := hle n k hkn
  rw [h0, norm_zero] at hle0
  linarith

private lemma norm_pow_div_qInt_sq_le {q : 𝕜} (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖q ^ m / qInt q m ^ 2‖ ≤ ((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 * ‖q‖ ^ m := by
  have hlb := norm_qInt_ge_of_norm_lt_one hq hm
  have h1q_pos : 0 < (1 - ‖q‖) / (1 + ‖q‖) := div_pos (sub_pos.mpr hq) (by positivity)
  rw [norm_div, norm_pow, norm_pow]
  have hsq : ((1 - ‖q‖) / (1 + ‖q‖)) ^ 2 ≤ ‖qInt q m‖ ^ 2 :=
    pow_le_pow_left₀ h1q_pos.le hlb 2
  have hdiv := div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) m) (pow_pos h1q_pos 2) hsq
  refine hdiv.trans_eq ?_
  rw [div_pow, div_div_eq_mul_div, div_pow]
  ring

private lemma sum_Icc_norm_pow_le {q : 𝕜} (hq : ‖q‖ < 1) (k : ℕ) :
    ∑ m ∈ Icc 1 k, ‖q‖ ^ m ≤ 1 / (1 - ‖q‖) := by
  calc
    ∑ m ∈ Icc 1 k, ‖q‖ ^ m ≤ ∑ m ∈ range (k + 1), ‖q‖ ^ m := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ pow_nonneg (norm_nonneg q) _
      intro m hm
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
    _ ≤ ∑' m : ℕ, ‖q‖ ^ m :=
      (summable_geometric_of_lt_one (norm_nonneg q) hq).sum_le_tsum (range (k + 1))
        fun m _ ↦ pow_nonneg (norm_nonneg q) m
    _ = 1 / (1 - ‖q‖) := by
      rw [tsum_geometric_of_lt_one (norm_nonneg q) hq, one_div]

private lemma sum_powersetCard_prod_le_exp {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) (k s : ℕ) :
    ∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, f m ≤ Real.exp (∑ m ∈ Icc 1 k, f m) := by
  calc
    ∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, f m
        ≤ ∑ S ∈ (Icc 1 k).powerset, ∏ m ∈ S, f m :=
          sum_le_sum_of_subset_of_nonneg (fun _ hS ↦ mem_powerset.mpr (mem_powersetCard.mp hS).1)
            fun _ _ _ ↦ prod_nonneg fun m _ ↦ hf m
    _ = ∏ m ∈ Icc 1 k, (1 + f m) := (prod_one_add (Icc 1 k)).symm
    _ ≤ Real.exp (∑ m ∈ Icc 1 k, f m) := Real.prod_one_add_le_exp_sum (Icc 1 k) hf

/-- Uniform exponential bound on $\lVert H_{q,k}(\{2\}^s) \rVert$ in both $k$ and $s$ for
`‖q‖ < 1` in any normed field `𝕜`. -/
theorem norm_qHarmonicTwo_le_exp_of_norm_lt_one {q : 𝕜} (hq : ‖q‖ < 1) (k s : ℕ) :
    ‖qHarmonicTwo q k s‖ ≤ Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖)) := by
  let a : ℕ → ℝ := fun m ↦ ((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 * ‖q‖ ^ m
  have ha_nn : ∀ m : ℕ, 0 ≤ a m := fun m ↦ by positivity
  rw [qHarmonicTwo_def]
  calc
    ‖∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, q ^ m / qInt q m ^ 2‖
        ≤ ∑ S ∈ (Icc 1 k).powersetCard s, ‖∏ m ∈ S, q ^ m / qInt q m ^ 2‖ := norm_sum_le _ _
    _ = ∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, ‖q ^ m / qInt q m ^ 2‖ := by
        refine sum_congr rfl fun S _ ↦ norm_prod _ _
    _ ≤ ∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, a m := by
        refine sum_le_sum fun S hS ↦ prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ ?_
        exact norm_pow_div_qInt_sq_le hq (mem_Icc.mp ((mem_powersetCard.mp hS).1 hm)).1
    _ ≤ Real.exp (∑ m ∈ Icc 1 k, a m) := sum_powersetCard_prod_le_exp ha_nn k s
    _ = Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 * ∑ m ∈ Icc 1 k, ‖q‖ ^ m) := by
        rw [← mul_sum]
    _ ≤ Real.exp (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [one_div] using sum_Icc_norm_pow_le hq k) (sq_nonneg _)

/-- Uniform exponential bound on $\bigl\lVert \prod_{m=1}^k (1 - x^2 q^m / [m]_q^2) \bigr\rVert$
across all $k \in \mathbb{N}$ and `x : 𝕜` when `‖q‖ < 1`. -/
theorem norm_prod_one_sub_sq_mul_qInt_sq_le_exp {q : 𝕜} (hq : ‖q‖ < 1) (x : 𝕜) (k : ℕ) :
    ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ m / qInt q m ^ 2)‖ ≤
      Real.exp (‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))) := by
  let b : ℕ → ℝ := fun m ↦ ‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 * ‖q‖ ^ m)
  have hb_nn : ∀ m : ℕ, 0 ≤ b m := fun m ↦ by positivity
  calc
    ‖∏ m ∈ Icc 1 k, (1 - x ^ 2 * q ^ m / qInt q m ^ 2)‖
        = ∏ m ∈ Icc 1 k, ‖1 - x ^ 2 * q ^ m / qInt q m ^ 2‖ := norm_prod _ _
    _ ≤ ∏ m ∈ Icc 1 k, (1 + b m) := by
        refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun m hm ↦ ?_
        have htri : ‖1 - x ^ 2 * q ^ m / qInt q m ^ 2‖ ≤
            1 + ‖x ^ 2 * (q ^ m / qInt q m ^ 2)‖ := by
          rw [mul_div_assoc]
          exact (norm_sub_le (1 : 𝕜) _).trans_eq (by rw [norm_one])
        refine htri.trans ?_
        rw [norm_mul, norm_pow]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_left (norm_pow_div_qInt_sq_le hq (mem_Icc.mp hm).1) (sq_nonneg _))
          1
    _ ≤ Real.exp (∑ m ∈ Icc 1 k, b m) := Real.prod_one_add_le_exp_sum (Icc 1 k) hb_nn
    _ = Real.exp (‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 * ∑ m ∈ Icc 1 k, ‖q‖ ^ m)) := by
        simp only [b, ← mul_sum]
    _ ≤ Real.exp (‖x‖ ^ 2 * (((1 + ‖q‖) / (1 - ‖q‖)) ^ 2 / (1 - ‖q‖))) := by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [one_div] using sum_Icc_norm_pow_le hq k) (sq_nonneg _)

end UnitDiskBounds

section RealUnitIntervalBounds

/-- Nonnegativity $0 \le [k]_q$ over `ℝ` for $0 \le q$. -/
theorem qInt_nonneg {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 0 ≤ qInt q k := by
  rw [qInt_def]
  exact sum_nonneg fun _ _ ↦ pow_nonneg hq _

/-- Lower bound $1 \le [k + 1]_q$ over `ℝ` for $0 \le q$. -/
theorem one_le_qInt_succ {q : ℝ} (hq : 0 ≤ q) (k : ℕ) : 1 ≤ qInt q (k + 1) := by
  rw [qInt_succ']
  linarith [mul_nonneg hq (qInt_nonneg hq k)]

/-- Nonnegativity $0 \le \binom{n}{k}_q$ over `ℝ` for $0 \le q$. -/
theorem qBinom_nonneg {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) : 0 ≤ qBinom q n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact add_nonneg (mul_nonneg (pow_nonneg hq _) (ih (k + 1))) (ih k)

/-- Strict positivity $0 < \binom{n}{k}_q$ over `ℝ` for $0 \le q$ and $k \le n$. -/
theorem qBinom_pos_of_le {q : ℝ} (hq : 0 ≤ q) {n k : ℕ} (hkn : k ≤ n) : 0 < qBinom q n k := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [qBinom_succ_succ]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (pow_nonneg hq _) (qBinom_nonneg hq n (k + 1)))
        (ih (Nat.le_of_succ_le_succ hkn))

/-- Symmetric lower bound $k (\sqrt{q})^{k - 1} \le [k]_q$ over `ℝ` for $0 \le q$ and
$1 \le k$. -/
theorem mul_sqrt_pow_le_qInt {q : ℝ} (hq : 0 ≤ q) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * Real.sqrt q ^ (k - 1) ≤ qInt q k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  set s : ℝ := Real.sqrt q
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq
  have hterm : ∀ i ∈ range (m + 1),
      2 * s ^ m ≤ (s ^ i) ^ 2 + (s ^ (m - i)) ^ 2 := fun i hi ↦ by
    have him : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpow : s ^ m = s ^ i * s ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_cancel' him]
    rw [hpow, ← mul_assoc]
    exact two_mul_le_add_sq (s ^ i) (s ^ (m - i))
  have hsum : 2 * (((m + 1 : ℕ) : ℝ) * s ^ m) ≤ 2 * qInt q (m + 1) := by
    have hrefl : ∑ i ∈ range (m + 1), (s ^ (m - i)) ^ 2 = ∑ i ∈ range (m + 1), (s ^ i) ^ 2 :=
      sum_range_reflect (fun i ↦ (s ^ i) ^ 2) (m + 1)
    have hqInt_sq : qInt q (m + 1) = ∑ i ∈ range (m + 1), (s ^ i) ^ 2 := by
      rw [qInt_def]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← hs2, ← pow_mul, mul_comm 2 i, pow_mul]
    calc
      2 * (((m + 1 : ℕ) : ℝ) * s ^ m) = ∑ _i ∈ range (m + 1), 2 * s ^ m := by
        simp only [sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ range (m + 1), ((s ^ i) ^ 2 + (s ^ (m - i)) ^ 2) := sum_le_sum hterm
      _ = (∑ i ∈ range (m + 1), (s ^ i) ^ 2) + ∑ i ∈ range (m + 1), (s ^ (m - i)) ^ 2 :=
          sum_add_distrib
      _ = 2 * qInt q (m + 1) := by rw [hrefl, ← hqInt_sq, two_mul]
  linarith

/-- Symmetric lower bound $\binom{n}{k} (\sqrt{q})^{k (n - k)} \le \binom{n}{k}_q$ over `ℝ` for
$0 \le q$. -/
theorem choose_mul_sqrt_pow_le_qBinom {q : ℝ} (hq : 0 ≤ q) (n k : ℕ) :
    (n.choose k : ℝ) * Real.sqrt q ^ (k * (n - k)) ≤ qBinom q n k := by
  set s : ℝ := Real.sqrt q
  have hs2 : s ^ 2 = q := Real.sq_sqrt hq
  have h2s : ∀ d : ℕ, 2 * s ^ d ≤ 1 + q ^ d := fun d ↦ by
    have hsq := two_mul_le_add_sq (1 : ℝ) (s ^ d)
    have hpow : (s ^ d) ^ 2 = q ^ d := by rw [← pow_mul, mul_comm d 2, pow_mul, hs2]
    linarith
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
        simp only [Nat.cast_zero, zero_mul]
        exact qBinom_nonneg hq (n + 1) (k + 1)
      · simp
      · have hrec : 2 * qBinom q (n + 1) (k + 1) =
            (1 + q ^ (k + 1)) * qBinom q n (k + 1) +
              (1 + q ^ (n - k)) * qBinom q n k := by
          have h1 := qBinom_succ_succ q n k
          have h2 := qBinom_succ_succ' q n k
          linarith
        have hleft : 2 * ((n.choose (k + 1) : ℝ) * s ^ ((k + 1) * (n - k))) ≤
            (1 + q ^ (k + 1)) * qBinom q n (k + 1) := by
          have hexp : k + 1 + (k + 1) * (n - (k + 1)) = (k + 1) * (n - k) := by
            have hsub : 1 + (n - (k + 1)) = n - k := by omega
            calc
              k + 1 + (k + 1) * (n - (k + 1)) = (k + 1) * 1 + (k + 1) * (n - (k + 1)) := by ring
              _ = (k + 1) * (1 + (n - (k + 1))) := by rw [← mul_add]
              _ = (k + 1) * (n - k) := by rw [hsub]
          have hmul := mul_le_mul (h2s (k + 1)) (ih (k + 1)) (by positivity)
            (by positivity : 0 ≤ 1 + q ^ (k + 1))
          calc
            2 * ((n.choose (k + 1) : ℝ) * s ^ ((k + 1) * (n - k)))
                = (2 * s ^ (k + 1)) *
                    ((n.choose (k + 1) : ℝ) * s ^ ((k + 1) * (n - (k + 1)))) := by
                  rw [← hexp, pow_add]; ring
            _ ≤ (1 + q ^ (k + 1)) * qBinom q n (k + 1) := hmul
        have hright : 2 * ((n.choose k : ℝ) * s ^ ((k + 1) * (n - k))) ≤
            (1 + q ^ (n - k)) * qBinom q n k := by
          have hexp : n - k + k * (n - k) = (k + 1) * (n - k) := by ring
          have hmul := mul_le_mul (h2s (n - k)) (ih k) (by positivity)
            (by positivity : 0 ≤ 1 + q ^ (n - k))
          calc
            2 * ((n.choose k : ℝ) * s ^ ((k + 1) * (n - k)))
                = (2 * s ^ (n - k)) * ((n.choose k : ℝ) * s ^ (k * (n - k))) := by
                  rw [← hexp, pow_add]; ring
            _ ≤ (1 + q ^ (n - k)) * qBinom q n k := hmul
        have hsum : (n + 1).choose (k + 1) = n.choose (k + 1) + n.choose k := by
          rw [Nat.choose_succ_succ, add_comm]
        rw [hsum, Nat.cast_add, Nat.succ_sub_succ, add_mul]
        linarith

/-- Uniform polynomial decay bound $q^k / [k]_q^p \le (2 p)^p / k^p$ for $0 \le q \le 1$,
$1 \le k$, and $1 \le p$. -/
theorem pow_div_qInt_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {k p : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) :
    q ^ k / qInt q k ^ p ≤ ((2 * p : ℝ) ^ p) / (k : ℝ) ^ p := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hqInt_ge1 : 1 ≤ qInt q k := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact one_le_qInt_succ hq0 k'
  by_cases hkp : k < p
  · have hq_le1 : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    have hqInt_p : 1 ≤ qInt q k ^ p := one_le_pow₀ hqInt_ge1
    have hkp_real : (k : ℝ) ^ p ≤ ((2 * p : ℝ) ^ p) := by
      refine pow_le_pow_left₀ hk_pos.le ?_ p
      exact_mod_cast (by omega : k ≤ 2 * p)
    calc
      q ^ k / qInt q k ^ p ≤ 1 / 1 := div_le_div₀ zero_le_one hq_le1 zero_lt_one hqInt_p
      _ = 1 := by norm_num
      _ ≤ ((2 * p : ℝ) ^ p) / (k : ℝ) ^ p := (one_le_div (pow_pos hk_pos p)).mpr hkp_real
  · have hpk : p ≤ k := Nat.le_of_not_lt hkp
    let m : ℕ := k / p
    have hm1 : 1 ≤ m := Nat.div_pos hpk hp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hmk : m ≤ k := Nat.div_le_self k p
    have hpm : p * m ≤ k := Nat.mul_div_le k p
    have hqInt_lb : (m : ℝ) * q ^ m ≤ qInt q k := by
      rw [qInt_def]
      calc
        (m : ℝ) * q ^ m = ∑ _i ∈ range m, q ^ m := by simp [sum_const]
        _ ≤ ∑ i ∈ range m, q ^ i :=
            sum_le_sum fun i hi ↦ pow_le_pow_of_le_one hq0 hq1 (mem_range.mp hi).le
        _ ≤ ∑ i ∈ range k, q ^ i :=
            sum_le_sum_of_subset_of_nonneg (range_mono hmk) fun _ _ _ ↦ pow_nonneg hq0 _
    have hqInt_p : (m : ℝ) ^ p * q ^ (p * m) ≤ qInt q k ^ p := by
      calc
        (m : ℝ) ^ p * q ^ (p * m) = ((m : ℝ) * q ^ m) ^ p := by
          rw [mul_pow, ← pow_mul, mul_comm m p]
        _ ≤ qInt q k ^ p := pow_le_pow_left₀ (by positivity) hqInt_lb p
    have hdiv_m : q ^ k / qInt q k ^ p ≤ 1 / (m : ℝ) ^ p := by
      by_cases hq_zero : q = 0
      · subst hq_zero
        rw [zero_pow (by omega : k ≠ 0), zero_div]
        positivity
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
        have hq_pm : q ^ k ≤ q ^ (p * m) := pow_le_pow_of_le_one hq0 hq1 hpm
        have hden_pos : 0 < (m : ℝ) ^ p * q ^ (p * m) :=
          mul_pos (pow_pos hm_pos p) (pow_pos hq_pos _)
        calc
          q ^ k / qInt q k ^ p ≤ q ^ (p * m) / ((m : ℝ) ^ p * q ^ (p * m)) :=
              div_le_div₀ (pow_nonneg hq0 _) hq_pm hden_pos hqInt_p
          _ = 1 / (m : ℝ) ^ p := by
              field_simp [(pow_pos hq_pos _).ne', (pow_pos hm_pos p).ne']
    have hk_le_2pm : k ≤ 2 * p * m := by
      have hdiv_rem : k = p * m + k % p := (Nat.div_add_mod k p).symm
      have hrem : k % p < p := Nat.mod_lt k hp
      have hm2 : m + 1 ≤ 2 * m := by omega
      have hlt : k < 2 * p * m := calc
        k < p * m + p := by omega
        _ = p * (m + 1) := by ring
        _ ≤ p * (2 * m) := Nat.mul_le_mul_left p hm2
        _ = 2 * p * m := by ring
      exact hlt.le
    have hk_real : (k : ℝ) ≤ (2 * p : ℝ) * (m : ℝ) := by
      exact_mod_cast hk_le_2pm
    have hk_pow : (k : ℝ) ^ p ≤ ((2 * p : ℝ) ^ p) * (m : ℝ) ^ p := by
      simpa only [mul_pow] using pow_le_pow_left₀ hk_pos.le hk_real p
    refine hdiv_m.trans ?_
    rw [one_div, div_eq_mul_inv, inv_le_iff_one_le_mul₀ (pow_pos hm_pos p)]
    calc
      (1 : ℝ) = (k : ℝ) ^ p / (k : ℝ) ^ p := (div_self (pow_pos hk_pos p).ne').symm
      _ ≤ (((2 * p : ℝ) ^ p) * (m : ℝ) ^ p) / (k : ℝ) ^ p :=
          div_le_div_of_nonneg_right hk_pow (pow_nonneg hk_pos.le p)
      _ = (2 * p : ℝ) ^ p * ((k : ℝ) ^ p)⁻¹ * (m : ℝ) ^ p := by rw [div_eq_mul_inv]; ring

/-- Uniform bound $q^{\binom{k + 1}{2}} / \binom{2k}{k}_q \le \binom{2k}{k}^{-1}$ for
$0 \le q \le 1$. -/
theorem pow_choose_div_qBinom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k : ℕ) :
    q ^ (k + 1).choose 2 / qBinom q (2 * k) k ≤ 1 / ((2 * k).choose k : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hq_zero : q = 0
    · subst hq_zero
      have hch_pos : 0 < (k + 1).choose 2 := Nat.choose_pos (by omega)
      rw [zero_pow hch_pos.ne', zero_div]
      positivity
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      set s : ℝ := Real.sqrt q
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hq_pos
      have hs_le1 : s ≤ 1 := Real.sqrt_le_one.mpr hq1
      have hs2 : s ^ 2 = q := Real.sq_sqrt hq0
      have hlow := choose_mul_sqrt_pow_le_qBinom hq0 (2 * k) k
      have hsub : 2 * k - k = k := by omega
      have hexp : k * (2 * k - k) ≤ 2 * (k + 1).choose 2 := by
        rw [hsub, Nat.choose_two_right, Nat.add_sub_cancel]
        have hrem : (k + 1) * k ≤ 2 * ((k + 1) * k / 2) + 1 := by omega
        nlinarith
      have hnum : q ^ (k + 1).choose 2 ≤ s ^ (k * (2 * k - k)) := by
        calc
          q ^ (k + 1).choose 2 = (s ^ 2) ^ (k + 1).choose 2 := by rw [hs2]
          _ = s ^ (2 * (k + 1).choose 2) := by rw [← pow_mul]
          _ ≤ s ^ (k * (2 * k - k)) := pow_le_pow_of_le_one hs_pos.le hs_le1 hexp
      have hcho_pos : (0 : ℝ) < ((2 * k).choose k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hden_pos : 0 < ((2 * k).choose k : ℝ) * s ^ (k * (2 * k - k)) :=
        mul_pos hcho_pos (pow_pos hs_pos _)
      calc
        q ^ (k + 1).choose 2 / qBinom q (2 * k) k
            ≤ s ^ (k * (2 * k - k)) / (((2 * k).choose k : ℝ) * s ^ (k * (2 * k - k))) :=
              div_le_div₀ (pow_nonneg hs_pos.le _) hnum hden_pos hlow
        _ = 1 / ((2 * k).choose k : ℝ) := by
            field_simp [hcho_pos.ne', (pow_pos hs_pos _).ne']

end RealUnitIntervalBounds

section RealQHarmonicBounds

/-- Nonnegativity $0 \le H_{q,k}(\{2\}^s)$ over `ℝ` for $0 \le q$. -/
theorem qHarmonicTwo_nonneg {q : ℝ} (hq : 0 ≤ q) (k s : ℕ) : 0 ≤ qHarmonicTwo q k s := by
  rw [qHarmonicTwo_def]
  exact sum_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ div_nonneg (pow_nonneg hq _) (sq_nonneg _)

/-- Monotonicity comparison $H_{q,k}(\{2\}^s) \le H_{1,k}(\{2\}^s)$ over `ℝ` for
$0 \le q \le 1$. -/
theorem qHarmonicTwo_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k s : ℕ) :
    qHarmonicTwo q k s ≤ qHarmonicTwo (1 : ℝ) k s := by
  rw [qHarmonicTwo_def, qHarmonicTwo_def]
  refine sum_le_sum fun S hS ↦ prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp ((mem_powersetCard.mp hS).1 hj)).1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hsqrt_le : Real.sqrt q ^ j ≤ Real.sqrt q ^ (j - 1) :=
    pow_le_pow_of_le_one (Real.sqrt_nonneg q) (Real.sqrt_le_one.mpr hq1) (Nat.sub_le j 1)
  have hlin : (j : ℝ) * Real.sqrt q ^ j ≤ qInt q j := by
    calc
      (j : ℝ) * Real.sqrt q ^ j ≤ (j : ℝ) * Real.sqrt q ^ (j - 1) :=
          mul_le_mul_of_nonneg_left hsqrt_le hj_pos.le
      _ ≤ qInt q j := mul_sqrt_pow_le_qInt hq0 hj1
  have hsq : (j : ℝ) ^ 2 * q ^ j ≤ qInt q j ^ 2 := by
    calc
      (j : ℝ) ^ 2 * q ^ j = ((j : ℝ) * Real.sqrt q ^ j) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt hq0]
      _ ≤ qInt q j ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
  have hqInt_pos : 0 < qInt q j := QCalculus.qInt_pos hq0 hj1
  have hdiv : q ^ j / qInt q j ^ 2 ≤ 1 / (j : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hqInt_pos 2) (pow_pos hj_pos 2)]
    linarith
  simpa only [one_pow, qInt_one_left] using hdiv

/-- Elementary telescoping bound $\sum_{m=1}^k \frac{1}{m^2} \le 2$. -/
theorem sum_one_div_sq_le_two (k : ℕ) : ∑ m ∈ Icc 1 k, (1 : ℝ) / m ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hstep : ∀ n : ℕ, 1 ≤ n → ∑ m ∈ Icc 1 n, (1 : ℝ) / m ^ 2 ≤ 2 - 1 / (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp only [Icc_self, sum_singleton, Nat.cast_one]; norm_num
      | succ n hn ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have h1 : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith
        have hdiff : (1 : ℝ) / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hn_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
          ring
        have hgap : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          rw [hdiff, one_div, one_div]
          exact inv_anti₀ (by positivity) h1
        push_cast at hgap ⊢
        linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (hstep k hk).trans (sub_le_self 2 (by positivity))

/-- Uniform upper bound $H_{1,k}(\{2\}^s) \le e^2$ for all $k, s \in \mathbb{N}$. -/
theorem qHarmonicTwo_one_le_exp_two (k s : ℕ) : qHarmonicTwo (1 : ℝ) k s ≤ Real.exp 2 := by
  rw [qHarmonicTwo_def]
  have hterm : ∀ m ∈ Icc 1 k, (1 : ℝ) ^ m / qInt (1 : ℝ) m ^ 2 = (1 : ℝ) / (m : ℝ) ^ 2 := by
    intro m _
    rw [one_pow, qInt_one_left]
  have hnn : ∀ m : ℕ, (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) ^ 2 := fun m ↦ by positivity
  calc
    ∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, (1 : ℝ) ^ m / qInt (1 : ℝ) m ^ 2
        = ∑ S ∈ (Icc 1 k).powersetCard s, ∏ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 := by
          refine sum_congr rfl fun S hS ↦ prod_congr rfl fun m hm ↦ ?_
          exact hterm m ((mem_powersetCard.mp hS).1 hm)
    _ ≤ Real.exp (∑ m ∈ Icc 1 k, (1 : ℝ) / (m : ℝ) ^ 2) :=
        sum_powersetCard_prod_le_exp hnn k s
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (sum_one_div_sq_le_two k)

/-- Uniform upper bound $H_{q,k}(\{2\}^s) \le e^2$ over `ℝ` for $0 \le q \le 1$ and all
$k, s \in \mathbb{N}$. -/
theorem qHarmonicTwo_le_exp_two {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (k s : ℕ) :
    qHarmonicTwo q k s ≤ Real.exp 2 :=
  (qHarmonicTwo_le_one hq0 hq1 k s).trans (qHarmonicTwo_one_le_exp_two k s)

/-- Real classical limit $H_{q,k}(\{2\}^s) \to H_{1,k}(\{2\}^s)$ as $q \uparrow 1$. -/
theorem tendsto_qHarmonicTwo_real_nhdsLT_one (k s : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ qHarmonicTwo q k s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (qHarmonicTwo (1 : ℝ) k s)) := by
  simp_rw [qHarmonicTwo_def]
  refine tendsto_finsetSum _ fun S hS ↦ ?_
  refine tendsto_finsetProd _ fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp ((mem_powersetCard.mp hS).1 hj)).1
  have hq_id : Filter.Tendsto (fun q : ℝ ↦ q) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) :=
    Filter.tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Filter.Tendsto (fun q : ℝ ↦ q ^ j) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((1 : ℝ) ^ j)) := hq_id.pow j
  have hqInt : Filter.Tendsto (fun q : ℝ ↦ qInt q j) (nhdsWithin 1 (Set.Iio 1))
      (nhds (qInt (1 : ℝ) j)) := by
    simp_rw [qInt_def]
    exact tendsto_finsetSum _ fun i _ ↦ hq_id.pow i
  have hden_ne : qInt (1 : ℝ) j ^ 2 ≠ 0 := by
    rw [qInt_one_left]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  exact hnum.div (hqInt.pow 2) hden_ne

/-- Complex classical limit $H_{q,k}(\{2\}^s) \to H_{1,k}(\{2\}^s)$ as $q \uparrow 1$ along
real $q < 1$. -/
theorem tendsto_qHarmonicTwo_nhdsLT_one (k s : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ qHarmonicTwo (q : ℂ) k s)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (qHarmonicTwo (1 : ℂ) k s)) := by
  simp_rw [qHarmonicTwo_def]
  refine tendsto_finsetSum _ fun S hS ↦ ?_
  refine tendsto_finsetProd _ fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (mem_Icc.mp ((mem_powersetCard.mp hS).1 hj)).1
  have hq_ofReal : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
  have hnum : Filter.Tendsto (fun q : ℝ ↦ (q : ℂ) ^ j)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((1 : ℂ) ^ j)) := hq_ofReal.pow j
  have hqInt : Filter.Tendsto (fun q : ℝ ↦ qInt (q : ℂ) j)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (qInt (1 : ℂ) j)) := by
    rw [qInt_one_left]
    exact QCalculus.tendsto_qInt_nhdsLT_one j
  have hden_ne : qInt (1 : ℂ) j ^ 2 ≠ 0 := by
    rw [qInt_one_left]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  exact hnum.div (hqInt.pow 2) hden_ne

end RealQHarmonicBounds

section Witnesses

/-- Concrete benchmark checking `Papers.arxiv_2511_18034.mul_sqrt_pow_le_qInt` at $q = 1 / 4$
and $k = 3$: $3 / 4 \le [3]_{1/4} = 21 / 16$. -/
theorem mul_sqrt_pow_le_qInt_quarter_witness :
    (3 : ℝ) * Real.sqrt (1 / 4 : ℝ) ^ (3 - 1) ≤ qInt (1 / 4 : ℝ) 3 ∧
      qInt (1 / 4 : ℝ) 3 = 21 / 16 := by
  refine ⟨mul_sqrt_pow_le_qInt (by norm_num) (by decide), ?_⟩
  norm_num [qInt_succ]

/-- Concrete benchmark checking `Papers.arxiv_2511_18034.choose_mul_sqrt_pow_le_qBinom` at
$q = 1 / 4$, $n = 4$, and $k = 2$: $3 / 8 \le \binom{4}{2}_{1/4} = 357 / 256$. -/
theorem choose_mul_sqrt_pow_le_qBinom_quarter_witness :
    ((4 : ℕ).choose 2 : ℝ) * Real.sqrt (1 / 4 : ℝ) ^ (2 * (4 - 2)) ≤ qBinom (1 / 4 : ℝ) 4 2 ∧
      qBinom (1 / 4 : ℝ) 4 2 = 357 / 256 := by
  refine ⟨choose_mul_sqrt_pow_le_qBinom (by norm_num) 4 2, ?_⟩
  norm_num [qBinom_succ_succ]

/-- Concrete benchmark checking `Papers.arxiv_2511_18034.pow_choose_div_qBinom_le` at
$q = 1 / 4$ and $k = 2$: $(1/4)^3 / \binom{4}{2}_{1/4} = 4 / 357 \le 1 / 6$. -/
theorem pow_choose_div_qBinom_le_quarter_witness :
    (1 / 4 : ℝ) ^ (2 + 1).choose 2 / qBinom (1 / 4 : ℝ) (2 * 2) 2 ≤ 1 / ((2 * 2).choose 2 : ℝ) ∧
      (1 / 4 : ℝ) ^ (2 + 1).choose 2 / qBinom (1 / 4 : ℝ) (2 * 2) 2 = 4 / 357 := by
  refine ⟨pow_choose_div_qBinom_le (by norm_num) (by norm_num) 2, ?_⟩
  norm_num [Nat.choose, qBinom_succ_succ]

end Witnesses

end Papers.arxiv_2511_18034
