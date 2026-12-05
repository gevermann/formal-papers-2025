module

/- Source paper attribution (adapted work): Bakir Farhi, "$q$-analogues of sums of consecutive
powers of natural numbers and extended Carlitz $q$-Bernoulli numbers and polynomials",
arXiv:2501.02499v1 (v1, submitted 2025-01-05), https://arxiv.org/abs/2501.02499.
Copyright © 2025 Bakir Farhi. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/; legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided as-is without warranties
(Section 5 disclaimer of warranties). This Lean 4 module is an AI-generated formalization adapted
from the source preprint; no endorsement by the author is implied. -/

public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Papers.arxiv_2501_02499.PowerSums
public import Papers.arxiv_2501_02499.QPartialFractions

/-!
# Series Representations and $q$-Stirling Formulas for Extended Carlitz $q$-Bernoulli Numbers

This module establishes explicit $q$-Stirling expansions for the extended Carlitz $q$-Bernoulli
numbers $\beta_n^{(r)}$ and Carlitz $q$-Bernoulli numbers $\beta_n$, classical $q \to 1$ limits to
Bernoulli numbers $B_n$ and Bernoulli polynomials $B_n(x)$ (modeled analytically along
$\{q \in \mathbb{R} \mid 0 < q \land q \neq 1\} \to 1$), convergent numerical series
representations on $|q| < 1$, adjacent-sum identities for $\beta_n + q \beta_{n + 1}$ and
$B_n + B_{n + 1}$, and the relationship with special values of the Riemann zeta function
$\zeta(1 - n)$.

## Main declarations

- `Papers.arxiv_2501_02499.extCarlitzBeta_eq_sum_varphi_tildeQStirlingSecond`,
  `Papers.arxiv_2501_02499.extCarlitzBeta_eq_sum_varphiAlt_tildeQStirlingSecond`,
  `Papers.arxiv_2501_02499.carlitzBeta_eq_sum_tildeQStirlingSecond`: expressions for
  $\beta_n^{(r)}$ ($r \ge 1$) and $\beta_n$ in terms of the Carlitz $q$-Stirling numbers of the
  second kind.
- `Papers.arxiv_2501_02499.carlitzBeta_add_mul_succ_eq_sum`: adjacent-sum formula for
  $\beta_n + q \beta_{n + 1}$ in terms of $q$-Stirling numbers of the second kind.
- `Papers.arxiv_2501_02499.tendsto_qBracket_one_left`,
  `Papers.arxiv_2501_02499.continuousAt_qBracket_one_left`,
  `Papers.arxiv_2501_02499.tendsto_extCarlitzBeta_one`,
  `Papers.arxiv_2501_02499.tendsto_carlitzBeta_one`,
  `Papers.arxiv_2501_02499.tendsto_extCarlitzBetaPoly_eval_rpow_one`,
  `Papers.arxiv_2501_02499.tendsto_carlitzBetaPoly_eval_rpow_one`: $q \to 1$ limits of $[x]_q$,
  $\beta_n^{(r)}$, $\beta_n$, $\beta_n^{(r)}(q^x)$, and $\beta_n(q^x)$ to $x$, $B_n$, and
  $B_n(x)$.
- `Papers.arxiv_2501_02499.bernoulli_add_succ_eq_sum_stirlingSecond`,
  `Papers.arxiv_2501_02499.bernoulli_add_succ_eq_sum_stirlingSecond_rat`: adjacent-sum identity
  $B_n + B_{n + 1} = \sum_{k=0}^n (-1)^k \frac{k!}{k + 2} S(n, k)$ over $\mathbb{R}$ and
  $\mathbb{Q}$.
- `Papers.arxiv_2501_02499.summable_qPow_mul_qInt_pow`,
  `Papers.arxiv_2501_02499.summable_extCarlitzSeriesTerm`,
  `Papers.arxiv_2501_02499.summable_carlitzSeriesTerm`: summability guards on $|q| < 1$.
- `Papers.arxiv_2501_02499.extCarlitzBeta_eq_tsum`, `Papers.arxiv_2501_02499.carlitzEta_eq_tsum`,
  `Papers.arxiv_2501_02499.extCarlitzBeta_eq_tsum_of_pos`,
  `Papers.arxiv_2501_02499.hasSum_extCarlitzBeta`,
  `Papers.arxiv_2501_02499.extCarlitzBeta_eq_tsum_combined`,
  `Papers.arxiv_2501_02499.hasSum_carlitzBeta`, `Papers.arxiv_2501_02499.carlitzBeta_eq_tsum`,
  `Papers.arxiv_2501_02499.tendsto_tsum_eq_bernoulli`: infinite series representations of
  $\beta_n^{(r)}$, $\eta_n$, and $\beta_n$ for $|q| < 1$, and their $q \to 1^-$ limit to $B_n$.
- `Papers.arxiv_2501_02499.bernoulli'_eq_neg_mul_riemannZeta_one_sub`,
  `Papers.arxiv_2501_02499.bernoulli_eq_neg_mul_riemannZeta_one_sub`,
  `Papers.arxiv_2501_02499.bernoulli_one_ne_neg_mul_riemannZeta_zero`: zeta-value formula
  $B_n = -n \zeta(1 - n)$ for $n \ge 2$ (and $B_n^+ = -n \zeta(1 - n)$ for all $n \ge 1$), together
  with the $n = 1$ boundary discrepancy check for $B_1 = -1 / 2$.

## Source correspondence

- `main.tex` (`arXiv:2501.02499v1`):
  - Section 1 (`\label{sec1}`): `\label{eq8}` (`carlitzBeta_eq_sum_tildeQStirlingSecond`) and
    $q \to 1$ specialization (`tendsto_carlitzBeta_one`).
  - Section 2.2.1 (`\label{subsec2}`): $q \to 1$ specialization of $\beta_n^{(r)}(X)$ and
    $\beta_n^{(r)}$ (`tendsto_extCarlitzBetaPoly_eval_rpow_one`,
    `tendsto_carlitzBetaPoly_eval_rpow_one`, `tendsto_extCarlitzBeta_one`).
  - Section 2.2.2: `\label{t6}` (`summable_qPow_mul_qInt_pow`, `extCarlitzBeta_eq_tsum`,
    `carlitzEta_eq_tsum`, `extCarlitzBeta_eq_tsum_of_pos`), `\label{rmk2}` / `\label{eq31}` /
    `\label{eq32}` (`summable_extCarlitzSeriesTerm`, `hasSum_extCarlitzBeta`,
    `extCarlitzBeta_eq_tsum_combined`, `summable_carlitzSeriesTerm`, `hasSum_carlitzBeta`,
    `carlitzBeta_eq_tsum`), `\label{c4}` (`tendsto_tsum_eq_bernoulli`), and `\label{rmk3}`
    (`bernoulli'_eq_neg_mul_riemannZeta_one_sub`, `bernoulli_eq_neg_mul_riemannZeta_one_sub`,
    `bernoulli_one_ne_neg_mul_riemannZeta_zero`).
  - Section 2.2.3: `\label{t7}` (`extCarlitzBeta_eq_sum_varphi_tildeQStirlingSecond`,
    `extCarlitzBeta_eq_sum_varphiAlt_tildeQStirlingSecond`), `\label{c6}`
    (`carlitzBeta_add_mul_succ_eq_sum`), and `\label{c7}`
    (`bernoulli_add_succ_eq_sum_stirlingSecond`, `bernoulli_add_succ_eq_sum_stirlingSecond_rat`).
-/

@[expose] public section

namespace Papers.arxiv_2501_02499

open QAnalogue

section QStirlingFormula

private lemma rpow_pow_sub_one_div_qBracket {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (m : ℕ) {x : ℝ}
    (hx : x ≠ 0) :
    ((q ^ x) ^ m - 1) / Real.qBracket q x = (q - 1) * qInt (q ^ x) m := by
  have hbr0 : Real.qBracket q x ≠ 0 := qBracket_ne_zero hq hq1 hx
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hbr_mul : (q - 1) * Real.qBracket q x = q ^ x - 1 := by
    rw [Real.qBracket_def]
    simp only [hq1, ↓reduceIte]
    field_simp [h1q]
    ring
  rw [div_eq_iff hbr0, mul_right_comm, hbr_mul, mul_comm, qInt_mul_sub_one]

private lemma tendsto_carlitzLhsPoly_div_qBracket {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (r n : ℕ) (s : ℕ → ℝ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        ((∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose k : ℝ) * s k) * Polynomial.X ^ (k + r) *
            (qBracketPoly q) ^ (n - k)) +
          Polynomial.C (s n) * (Polynomial.X ^ (n + r) - 1)).eval (q ^ x) /
          Real.qBracket q x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds ((if n = 0 then 0 else (n : ℝ) * s (n - 1)) +
        (q - 1) * ((n + r : ℕ) : ℝ) * s n)) := by
  let P : Polynomial ℝ :=
    (∑ k ∈ Finset.range n,
      Polynomial.C ((n.choose k : ℝ) * s k) * Polynomial.X ^ (k + r) *
        (qBracketPoly q) ^ (n - k)) +
      Polynomial.C (s n) * (Polynomial.X ^ (n + r) - 1)
  let G : ℝ → ℝ := fun x ↦
    (∑ k ∈ Finset.range n,
      (n.choose k : ℝ) * s k * (q ^ x) ^ (k + r) * (Real.qBracket q x) ^ (n - 1 - k)) +
      s n * ((q - 1) * qInt (q ^ x) (n + r))
  have hqx_cont : Continuous (fun x : ℝ ↦ q ^ x) :=
    continuous_const.rpow continuous_id fun _ ↦ Or.inl hq.ne'
  have hG_cont : Continuous G := by
    refine Continuous.add (continuous_finsetSum _ fun k _ ↦ ?_) ?_
    · exact ((continuous_const.mul (hqx_cont.pow (k + r))).mul
        ((Real.continuous_qBracket hq).pow (n - 1 - k)))
    · have hqInt_cont : Continuous (fun x : ℝ ↦ qInt (q ^ x) (n + r)) := by
        have hc := (polyQInt ℝ (n + r)).continuous.comp hqx_cont
        simpa only [Function.comp_def, eval_polyQInt] using hc
      exact continuous_const.mul (continuous_const.mul hqInt_cont)
  have hG0 : G 0 = (if n = 0 then 0 else (n : ℝ) * s (n - 1)) +
      (q - 1) * ((n + r : ℕ) : ℝ) * s n := by
    dsimp only [G]
    rw [Real.rpow_zero, Real.qBracket_zero, qInt_one_left]
    have hsum0 : (∑ k ∈ Finset.range n,
          (n.choose k : ℝ) * s k * (1 : ℝ) ^ (k + r) * (0 : ℝ) ^ (n - 1 - k)) =
        if n = 0 then 0 else (n : ℝ) * s (n - 1) := by
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_range_succ,
          Nat.sub_self, pow_zero, one_pow, mul_one, Nat.choose_succ_self_right]
        have hlow : ∑ k ∈ Finset.range m,
            ((m + 1).choose k : ℝ) * s k * (0 : ℝ) ^ (m - k) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hkm : m - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
            rw [zero_pow hkm, mul_zero]
        rw [hlow, zero_add]
    rw [hsum0]; ring
  change Filter.Tendsto (fun x : ℝ ↦ P.eval (q ^ x) / Real.qBracket q x) _ _
  refine ((hG_cont.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_).trans (by rw [hG0])
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hbr0 : Real.qBracket q x ≠ 0 := qBracket_ne_zero hq hq1 hx
  dsimp only [P, G]
  rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, add_div,
    Finset.sum_div, mul_div_assoc, rpow_pow_sub_one_div_qBracket hq hq1 (n + r) hx]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk ↦ ?_) rfl
  have hkn : k < n := Finset.mem_range.mp hk
  have hexp : n - k = (n - 1 - k) + 1 := by omega
  rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_pow, eval_qBracketPoly_rpow hq1 x, hexp, pow_succ,
    ← mul_assoc, mul_div_cancel_right₀ _ hbr0]

private lemma extCarlitzBeta_eq_sum_qFallingSumLimit {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {r : ℕ}
    (hr : 1 ≤ r) (n : ℕ) :
    extCarlitzBeta q r n =
      ∑ k ∈ Finset.range (n + 1), qFallingSumLimit q r k * tildeQStirlingSecond q n k := by
  have hq_sub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  let a : ℕ → ℝ := fun k ↦ (q - 1)⁻¹ * (qInt q (k + r))⁻¹
  let S : ℕ → Polynomial ℝ := carlitzSeq q a
  let s : ℕ → ℝ := fun k ↦ (S k).eval 1
  have hS_type : IsCarlitzTypeWith q S a := isCarlitzTypeWith_carlitzSeq q a
  let P_lhs : Polynomial ℝ :=
    (∑ k ∈ Finset.range n,
      Polynomial.C ((n.choose k : ℝ) * s k) * Polynomial.X ^ (k + r) *
        (qBracketPoly q) ^ (n - k)) +
      Polynomial.C (s n) * (Polynomial.X ^ (n + r) - 1)
  let P_rhs : Polynomial ℝ :=
    ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (tildeQStirlingSecond q n k) * qFallingSumPoly q r k
  have hP_lhs_eq : Polynomial.X ^ r * S n - Polynomial.C (s n) = P_lhs := by
    have hSn := (isCarlitzType_iff hq1 S).mp ⟨a, hS_type⟩ n
    rw [hSn, Finset.mul_sum, Finset.sum_range_succ]
    dsimp only [P_lhs, s]
    have hsum : ∑ k ∈ Finset.range n,
          Polynomial.X ^ r * (Polynomial.C ((n.choose k : ℝ) * (S k).eval 1) *
            Polynomial.X ^ k * (qBracketPoly q) ^ (n - k)) =
        ∑ k ∈ Finset.range n,
          Polynomial.C ((n.choose k : ℝ) * (S k).eval 1) * Polynomial.X ^ (k + r) *
            (qBracketPoly q) ^ (n - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
    rw [hsum, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one, pow_add]
    ring
  have hP_eq : P_lhs = P_rhs := by
    refine eq_of_eval_q_pow_nat hq hq1 fun N _ ↦ ?_
    have hev_lhs : P_lhs.eval (q ^ N) = qPowerSum q n r N := by
      rw [← hP_lhs_eq, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, ← pow_mul, mul_comm N r]
      exact (qPowerSum_eq_carlitzSeq hq hq1 hr n N).symm
    have hev_rhs : P_rhs.eval (q ^ N) = qPowerSum q n r N := by
      dsimp only [P_rhs]
      rw [Polynomial.eval_finsetSum, qPowerSum_def]
      calc
        ∑ k ∈ Finset.range (n + 1),
            (Polynomial.C (tildeQStirlingSecond q n k) * qFallingSumPoly q r k).eval (q ^ N)
          = ∑ k ∈ Finset.range (n + 1), tildeQStirlingSecond q n k *
              (q ^ (k.choose 2) * ∑ i ∈ Finset.range N, q ^ (i * r) * qFalling q (i : ℝ) k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Polynomial.eval_mul, Polynomial.eval_C,
                eval_qFallingSumPoly_pow_nat hq hq1 hr k N, qFallingSumFun_def]
        _ = ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range N,
              q ^ (r * i) * (q ^ (k.choose 2) * tildeQStirlingSecond q n k *
                qFalling q (i : ℝ) k) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm i r]; ring
        _ = ∑ i ∈ Finset.range N, q ^ (r * i) * ∑ k ∈ Finset.range (n + 1),
              q ^ (k.choose 2) * tildeQStirlingSecond q n k * qFalling q (i : ℝ) k := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ i ∈ Finset.range N, q ^ (r * i) * (qInt q i) ^ n :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← qInt_pow_eq_sum_tildeQStirlingSecond_qFalling hq i n]
    exact hev_lhs.trans hev_rhs.symm
  have ht_lhs : Filter.Tendsto (fun x : ℝ ↦ P_lhs.eval (q ^ x) / Real.qBracket q x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds ((if n = 0 then 0 else (n : ℝ) * s (n - 1)) +
        (q - 1) * ((n + r : ℕ) : ℝ) * s n)) :=
    tendsto_carlitzLhsPoly_div_qBracket hq hq1 r n s
  have ht_rhs : Filter.Tendsto (fun x : ℝ ↦ P_rhs.eval (q ^ x) / Real.qBracket q x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (∑ k ∈ Finset.range (n + 1),
        qFallingSumLimit q r k * tildeQStirlingSecond q n k)) := by
    have hfun : (fun x : ℝ ↦ P_rhs.eval (q ^ x) / Real.qBracket q x) =
        fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          ((qFallingSumPoly q r k).eval (q ^ x) / Real.qBracket q x) *
            tildeQStirlingSecond q n k := by
      ext x
      dsimp only [P_rhs]
      rw [Polynomial.eval_finsetSum, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
    rw [hfun]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hlim := tendsto_qFallingSumPoly_div_qBracket hq hq1 hr k
    rw [← qFallingSumLimit_eq_sum hq hq1 hr k] at hlim
    exact hlim.mul_const (tildeQStirlingSecond q n k)
  rw [hP_eq] at ht_lhs
  have heq37 : (if n = 0 then 0 else (n : ℝ) * s (n - 1)) +
      (q - 1) * ((n + r : ℕ) : ℝ) * s n =
      ∑ k ∈ Finset.range (n + 1), qFallingSumLimit q r k * tildeQStirlingSecond q n k :=
    tendsto_nhds_unique ht_lhs ht_rhs
  let T : ℕ → Polynomial ℝ := fun k ↦
    Polynomial.C ((q - 1) * (r : ℝ)) * S k +
      (if k = 0 then 0 else Polynomial.C (k : ℝ) * (S (k - 1) + Polynomial.C (q - 1) * S k))
  have hT_type : IsCarlitzTypeWith q T
      (fun k ↦ (q - 1) * (r : ℝ) * a k + (q - 1) * (k : ℝ) * a k) :=
    (hS_type.smul ((q - 1) * (r : ℝ))).add (hS_type.shift_add_mul hq1)
  have hT_coeff : (fun k ↦ (q - 1) * (r : ℝ) * a k + (q - 1) * (k : ℝ) * a k) =
      fun k ↦ carlitzCoeff q (k + r) := by
    ext k
    have hkr_pos : 0 < k + r := by omega
    have hqInt_ne : qInt q (k + r) ≠ 0 := (qInt_pos_of_pos hq hkr_pos).ne'
    dsimp only [a]
    rw [carlitzCoeff_of_pos q hkr_pos]
    field_simp [hq_sub, hqInt_ne]
    push_cast
    ring
  have hT_eq_beta : T n = extCarlitzBetaPoly q r n := by
    rw [hT_type n, hT_coeff, ← extCarlitzBetaPoly_eq_carlitzSeq hq1 r n]
  have hT_eval_one : (T n).eval 1 =
      (if n = 0 then 0 else (n : ℝ) * s (n - 1)) + (q - 1) * ((n + r : ℕ) : ℝ) * s n := by
    dsimp only [T, s]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C]
      push_cast
      ring
  rw [extCarlitzBeta_def, ← hT_eq_beta, hT_eval_one, heq37]

/-- Expression of the extended Carlitz $q$-Bernoulli number $\beta_n^{(r)}$ ($r \ge 1$) in terms of
Carlitz $q$-Stirling numbers of the second kind via `QAnalogue.varphi`, for $q > 0$, $q \neq 1$. -/
theorem extCarlitzBeta_eq_sum_varphi_tildeQStirlingSecond {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    extCarlitzBeta q r n =
      ∑ k ∈ Finset.range (n + 1), varphi q r k * tildeQStirlingSecond q n k := by
  rw [extCarlitzBeta_eq_sum_qFallingSumLimit hq hq1 hr n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [qFallingSumLimit_eq_varphi hq hq1 hr k]

/-- Expression of the extended Carlitz $q$-Bernoulli number $\beta_n^{(r)}$ ($r \ge 1$) in terms of
Carlitz $q$-Stirling numbers of the second kind via the $q \to 1$ regular form
`QAnalogue.varphiAlt`, for $q > 0$, $q \neq 1$. -/
theorem extCarlitzBeta_eq_sum_varphiAlt_tildeQStirlingSecond {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    extCarlitzBeta q r n =
      ∑ k ∈ Finset.range (n + 1), varphiAlt q r k * tildeQStirlingSecond q n k := by
  rw [extCarlitzBeta_eq_sum_varphi_tildeQStirlingSecond hq hq1 hr n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [varphi_eq_varphiAlt hq hr k]

/-- Carlitz's explicit formula expressing $\beta_n$ in terms of the $q$-Stirling numbers of the
second kind for $q > 0$, $q \neq 1$:
$\beta_n = \sum_{k=0}^n (-1)^k \frac{[k]_q!}{[k + 1]_q} \tilde{S}_q(n, k)$. -/
theorem carlitzBeta_eq_sum_tildeQStirlingSecond {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    carlitzBeta q n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (qFactorial q k / qInt q (k + 1)) * tildeQStirlingSecond q n k := by
  rw [← extCarlitzBeta_one hq1 n, extCarlitzBeta_eq_sum_varphi_tildeQStirlingSecond hq hq1 le_rfl n]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [varphi_one hq k, mul_div_assoc]

/-- Adjacent-sum formula connecting $\beta_n + q \beta_{n + 1}$ to the Carlitz $q$-Stirling numbers
of the second kind for $q > 0$, $q \neq 1$:
$\beta_n + q \beta_{n + 1} = \sum_{k=0}^n (-1)^k \frac{[k]_q!}{[k + 2]_q} \tilde{S}_q(n, k)$. -/
theorem carlitzBeta_add_mul_succ_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) :
    carlitzBeta q n + q * carlitzBeta q (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (qFactorial q k / qInt q (k + 2)) * tildeQStirlingSecond q n k := by
  have hq_sub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hrec : extCarlitzBeta q 2 n = carlitzBeta q n + (q - 1) * carlitzBeta q (n + 1) := by
    rw [extCarlitzBeta_succ hq1 1 n, extCarlitzBeta_one hq1, extCarlitzBeta_one hq1]
  have hlin : carlitzBeta q n + q * carlitzBeta q (n + 1) =
      (q * extCarlitzBeta q 2 n - extCarlitzBeta q 1 n) / (q - 1) := by
    rw [hrec, extCarlitzBeta_one hq1]
    field_simp [hq_sub]
    ring
  rw [hlin, extCarlitzBeta_eq_sum_varphiAlt_tildeQStirlingSecond hq hq1 (by decide : 1 ≤ 2) n,
    extCarlitzBeta_eq_sum_varphiAlt_tildeQStirlingSecond hq hq1 le_rfl n, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : qInt q (k + 1) ≠ 0 := (qInt_pos_of_pos hq (Nat.succ_pos k)).ne'
  have h2 : qInt q (k + 2) ≠ 0 := (qInt_pos_of_pos hq (Nat.succ_pos (k + 1))).ne'
  rw [varphiAlt_two, varphiAlt_one]
  field_simp [hq.ne', hq_sub, h1, h2]
  ring

end QStirlingFormula

section ClassicalLimit

private lemma nhdsWithin_pos_ne_one_eq :
    nhdsWithin (1 : ℝ) {q : ℝ | 0 < q ∧ q ≠ 1} = nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ := by
  refine nhdsWithin_eq_nhdsWithin (s := Set.Ioi (0 : ℝ)) one_pos isOpen_Ioi ?_
  ext q
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_compl_iff,
    Set.mem_singleton_iff]
  tauto

/-- As $q \to 1$ ($q \neq 1$), the real $q$-bracket $[x]_q$ converges to $x$. -/
theorem tendsto_qBracket_one_left (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.qBracket q x) (nhdsWithin 1 {(1 : ℝ)}ᶜ) (nhds x) := by
  have hd : HasDerivAt (fun q : ℝ ↦ q ^ x) x 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := x) (Or.inl one_ne_zero)
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq1
  rw [slope_def_field, Real.one_rpow, Real.qBracket_def]
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq1
  simp only [hq1, ↓reduceIte]
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  field_simp [h1q, hq1']
  ring

/-- Continuity of $q \mapsto [x]_q$ at $q = 1$ for every $x \in \mathbb{R}$. -/
theorem continuousAt_qBracket_one_left (x : ℝ) :
    ContinuousAt (fun q : ℝ ↦ Real.qBracket q x) 1 := by
  rw [continuousAt_iff_punctured_nhds, Real.qBracket_one_left]
  exact tendsto_qBracket_one_left x

/-- For every positive order $r \ge 1$ and $n \in \mathbb{N}$, $\beta_n^{(r)}$ converges to the
classical Bernoulli number $B_n$ as $q \to 1$ along $\{q > 0 \mid q \neq 1\}$. -/
theorem tendsto_extCarlitzBeta_one {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ extCarlitzBeta q r n)
      (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1}) (nhds ((_root_.bernoulli n : ℚ) : ℝ)) := by
  have hsum : Filter.Tendsto
      (fun q : ℝ ↦ ∑ k ∈ Finset.range (n + 1), varphiAlt q r k * tildeQStirlingSecond q n k)
      (nhds 1) (nhds ((_root_.bernoulli n : ℚ) : ℝ)) := by
    rw [bernoulli_eq_sum_stirlingSecond n]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hstirl : Continuous (fun q : ℝ ↦ tildeQStirlingSecond q n k) := by
      simpa only [eval_polyTildeQStirlingSecond] using (polyTildeQStirlingSecond ℝ n k).continuous
    have ht := (tendsto_varphiAlt_one hr k).mul (hstirl.tendsto 1)
    rwa [tildeQStirlingSecond_one_left] at ht
  refine (hsum.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (extCarlitzBeta_eq_sum_varphiAlt_tildeQStirlingSecond hq.1 hq.2 hr n).symm

/-- For every $n \in \mathbb{N}$, the Carlitz $q$-Bernoulli number $\beta_n$ converges to the
classical Bernoulli number $B_n$ as $q \to 1$ along $\{q > 0 \mid q \neq 1\}$. -/
theorem tendsto_carlitzBeta_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ carlitzBeta q n)
      (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1}) (nhds ((_root_.bernoulli n : ℚ) : ℝ)) := by
  refine (tendsto_extCarlitzBeta_one le_rfl n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact extCarlitzBeta_one hq.2 n

private lemma aeval_bernoulli_eq_sum (n : ℕ) (x : ℝ) :
    (Polynomial.bernoulli n).aeval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((_root_.bernoulli k : ℚ) : ℝ) * x ^ (n - k) := by
  rw [Polynomial.bernoulli_def, map_sum, ← Finset.sum_range_reflect]
  simp only [Nat.add_succ_sub_one, add_zero]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Polynomial.aeval_monomial, Nat.sub_sub_self hkn, Nat.choose_symm hkn, map_mul,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
    Rat.smul_one_eq_cast]
  push_cast
  ring

/-- For every positive order $r \ge 1$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$, the extended
Carlitz $q$-Bernoulli polynomial value $\beta_n^{(r)}(q^x)$ converges to the classical Bernoulli
polynomial value $B_n(x)$ as $q \to 1$ along $\{q > 0 \mid q \neq 1\}$. -/
theorem tendsto_extCarlitzBetaPoly_eval_rpow_one {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ (extCarlitzBetaPoly q r n).eval (q ^ x))
      (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1}) (nhds ((Polynomial.bernoulli n).aeval x)) := by
  rw [aeval_bernoulli_eq_sum n x]
  have hsum : Filter.Tendsto
      (fun q : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * extCarlitzBeta q r k * q ^ ((k : ℝ) * x) *
          (Real.qBracket q x) ^ (n - k))
      (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1})
      (nhds (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * ((_root_.bernoulli k : ℚ) : ℝ) * x ^ (n - k))) := by
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hrpow : Filter.Tendsto (fun q : ℝ ↦ q ^ ((k : ℝ) * x))
        (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1}) (nhds 1) := by
      have hc : ContinuousAt (fun q : ℝ ↦ q ^ ((k : ℝ) * x)) 1 :=
        continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hbr : Filter.Tendsto (fun q : ℝ ↦ (Real.qBracket q x) ^ (n - k))
        (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1}) (nhds (x ^ (n - k))) := by
      simpa [Real.qBracket_one_left] using
        ((continuousAt_qBracket_one_left x).tendsto.mono_left nhdsWithin_le_nhds).pow (n - k)
    simpa [mul_one] using
      (((tendsto_const_nhds.mul (tendsto_extCarlitzBeta_one hr k)).mul hrpow).mul hbr)
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (eval_extCarlitzBetaPoly_rpow_eq_sum hq.1 hq.2 r n x).symm

/-- For every $n \in \mathbb{N}$ and $x \in \mathbb{R}$, the Carlitz $q$-Bernoulli polynomial value
$\beta_n(q^x)$ converges to the classical Bernoulli polynomial value $B_n(x)$ as $q \to 1$ along
$\{q > 0 \mid q \neq 1\}$. -/
theorem tendsto_carlitzBetaPoly_eval_rpow_one (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ (carlitzBetaPoly q n).eval (q ^ x))
      (nhdsWithin 1 {q : ℝ | 0 < q ∧ q ≠ 1}) (nhds ((Polynomial.bernoulli n).aeval x)) := by
  refine (tendsto_extCarlitzBetaPoly_eval_rpow_one le_rfl n x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [extCarlitzBetaPoly_one hq.2 n]

/-- Real-valued adjacent-sum formula for classical Bernoulli numbers:
$B_n + B_{n + 1} = \sum_{k=0}^n (-1)^k \frac{k!}{k + 2} S(n, k)$ for all $n \in \mathbb{N}$. -/
theorem bernoulli_add_succ_eq_sum_stirlingSecond (n : ℕ) :
    (_root_.bernoulli n : ℝ) + (_root_.bernoulli (n + 1) : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((k.factorial : ℝ) / (k + 2 : ℝ)) * (Nat.stirlingSecond n k : ℝ) := by
  let F := nhdsWithin (1 : ℝ) {q : ℝ | 0 < q ∧ q ≠ 1}
  have hne : F.NeBot := by
    dsimp only [F]
    rw [nhdsWithin_pos_ne_one_eq]
    infer_instance
  have hlhs : Filter.Tendsto (fun q : ℝ ↦ carlitzBeta q n + q * carlitzBeta q (n + 1)) F
      (nhds ((_root_.bernoulli n : ℝ) + (_root_.bernoulli (n + 1) : ℝ))) := by
    have hid : Filter.Tendsto (fun q : ℝ ↦ q) F (nhds 1) :=
      (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
    simpa [one_mul] using
      (tendsto_carlitzBeta_one n).add (hid.mul (tendsto_carlitzBeta_one (n + 1)))
  have hrhs : Filter.Tendsto
      (fun q : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (qFactorial q k / qInt q (k + 2)) * tildeQStirlingSecond q n k) F
      (nhds (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * ((k.factorial : ℝ) / (k + 2 : ℝ)) * (Nat.stirlingSecond n k : ℝ))) := by
    refine (tendsto_finsetSum _ fun k _ ↦ ?_).mono_left nhdsWithin_le_nhds
    have hfac : Continuous (fun q : ℝ ↦ qFactorial q k) := by
      simpa only [eval_polyQFactorial] using (polyQFactorial ℝ k).continuous
    have hint : Continuous (fun q : ℝ ↦ qInt q (k + 2)) := by
      simpa only [eval_polyQInt] using (polyQInt ℝ (k + 2)).continuous
    have hstirl : Continuous (fun q : ℝ ↦ tildeQStirlingSecond q n k) := by
      simpa only [eval_polyTildeQStirlingSecond] using (polyTildeQStirlingSecond ℝ n k).continuous
    have hden0 : qInt (1 : ℝ) (k + 2) ≠ 0 := by
      rw [qInt_one_left]
      exact Nat.cast_ne_zero.mpr (by omega)
    have hcont : ContinuousAt
        (fun q : ℝ ↦ (-1 : ℝ) ^ k * (qFactorial q k / qInt q (k + 2)) *
          tildeQStirlingSecond q n k) 1 :=
      (continuousAt_const.mul (hfac.continuousAt.div hint.continuousAt hden0)).mul
        hstirl.continuousAt
    simpa [qFactorial_one_left, qInt_one_left, tildeQStirlingSecond_one_left] using hcont.tendsto
  have hev : (fun q : ℝ ↦ carlitzBeta q n + q * carlitzBeta q (n + 1)) =ᶠ[F]
      fun q : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (qFactorial q k / qInt q (k + 2)) * tildeQStirlingSecond q n k := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact carlitzBeta_add_mul_succ_eq_sum hq.1 hq.2 n
  exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-- Rational adjacent-sum formula for classical Bernoulli numbers:
$B_n + B_{n + 1} = \sum_{k=0}^n (-1)^k \frac{k!}{k + 2} S(n, k)$ for all $n \in \mathbb{N}$. -/
theorem bernoulli_add_succ_eq_sum_stirlingSecond_rat (n : ℕ) :
    _root_.bernoulli n + _root_.bernoulli (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ k * ((k.factorial : ℚ) / (k + 2 : ℚ)) * (Nat.stirlingSecond n k : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  simpa using bernoulli_add_succ_eq_sum_stirlingSecond n

end ClassicalLimit

section SeriesRepresentations

private lemma norm_qInt_le_inv_one_sub_abs {q : ℝ} (hq : |q| < 1) (k : ℕ) :
    ‖qInt q k‖ ≤ (1 - |q|)⁻¹ := by
  have h1q : 0 < 1 - |q| := sub_pos.mpr hq
  have habs_le : ‖qInt q k‖ ≤ qInt |q| k := by
    rw [Real.norm_eq_abs, qInt_def, qInt_def]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ abs_pow q i)
  have hbound : qInt |q| k ≤ (1 - |q|)⁻¹ := by
    rw [← mul_le_mul_iff_right₀ h1q, one_sub_mul_qInt, mul_inv_cancel₀ h1q.ne']
    linarith [pow_nonneg (abs_nonneg q) k]
  exact habs_le.trans hbound

/-- For $|q| < 1$, $s \ge 1$, and $m \in \mathbb{N}$, the series $\sum_{k=0}^\infty q^{s k} [k]_q^m$
is summable. -/
theorem summable_qPow_mul_qInt_pow {q : ℝ} (hq : |q| < 1) {s : ℕ} (hs : 1 ≤ s) (m : ℕ) :
    Summable (fun k : ℕ ↦ q ^ (s * k) * (qInt q k) ^ m) := by
  have hqs_lt : |q ^ s| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
  have hgeom : Summable (fun k : ℕ ↦ ((1 - |q|)⁻¹) ^ m * |q ^ s| ^ k) :=
    (summable_geometric_of_lt_one (abs_nonneg _) hqs_lt).mul_left (((1 - |q|)⁻¹) ^ m)
  refine Summable.of_norm_bounded hgeom fun k ↦ ?_
  rw [pow_mul, norm_mul, norm_pow (q ^ s) k, norm_pow (qInt q k) m, Real.norm_eq_abs (q ^ s),
    mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (norm_qInt_le_inv_one_sub_abs hq k) m)
    (pow_nonneg (abs_nonneg _) k)

/-- For $|q| < 1$, $r \ge 1$, and $n \in \mathbb{N}$, the combined series term
$(r q^{r k} - (n + r) q^{(r + 1) k}) [k]_q^{n - 1}$ is summable. -/
theorem summable_extCarlitzSeriesTerm {q : ℝ} (hq : |q| < 1) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Summable (fun k : ℕ ↦
      ((r : ℝ) * q ^ (r * k) - ((n + r : ℕ) : ℝ) * q ^ ((r + 1) * k)) * (qInt q k) ^ (n - 1)) := by
  have h1 := (summable_qPow_mul_qInt_pow hq hr (n - 1)).mul_left (r : ℝ)
  have h2 := (summable_qPow_mul_qInt_pow hq (by omega : 1 ≤ r + 1) (n - 1)).mul_left
    ((n + r : ℕ) : ℝ)
  exact (h1.sub h2).congr fun k ↦ by ring

/-- For $|q| < 1$ and $n \in \mathbb{N}$, the Carlitz series term
$(q^k - (n + 1) q^{2 k}) [k]_q^{n - 1}$ is summable. -/
theorem summable_carlitzSeriesTerm {q : ℝ} (hq : |q| < 1) (n : ℕ) :
    Summable (fun k : ℕ ↦ (q ^ k - ((n + 1 : ℕ) : ℝ) * q ^ (2 * k)) * (qInt q k) ^ (n - 1)) := by
  simpa [one_mul] using summable_extCarlitzSeriesTerm hq le_rfl n

private lemma tendsto_eval_extCarlitzBetaPoly_pow_nat {q : ℝ} (hq : |q| < 1) (r n : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ (extCarlitzBetaPoly q r n).eval (q ^ N))
      Filter.atTop (nhds (((1 - q) ^ n)⁻¹ * carlitzCoeff q r)) := by
  have hq1 : q ≠ 1 := (abs_lt.mp hq).2.ne
  have hfun : (fun N : ℕ ↦ (extCarlitzBetaPoly q r n).eval (q ^ N)) =
      fun N : ℕ ↦ ((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ n * carlitzCoeff q r +
        ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) * carlitzCoeff q (k + 1 + r) *
            (q ^ (k + 1)) ^ N) := by
    ext N
    rw [eval_extCarlitzBetaPoly_pow_nat hq1 r n N, Finset.sum_range_succ', add_comm]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, zero_add, zero_mul,
      pow_zero]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_mul]
  rw [hfun]
  have htail : Filter.Tendsto
      (fun N : ℕ ↦ ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) * carlitzCoeff q (k + 1 + r) *
          (q ^ (k + 1)) ^ N)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _k ∈ Finset.range n, 0 by simp]
    refine tendsto_finsetSum (Finset.range n) fun k _ ↦ ?_
    have hpow_lt : |q ^ (k + 1)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hpow_lt).const_mul
        ((-1 : ℝ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) * carlitzCoeff q (k + 1 + r))
  have hsign : ((q - 1) ^ n)⁻¹ * ((-1 : ℝ) ^ n * carlitzCoeff q r + 0) =
      ((1 - q) ^ n)⁻¹ * carlitzCoeff q r := by
    have h1 : (1 - q) ^ n = (-1 : ℝ) ^ n * (q - 1) ^ n := by
      rw [← mul_pow]
      exact congrArg (· ^ n) (by ring)
    have hneg_inv : ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_pow]; norm_num)
    rw [add_zero, h1, mul_inv, hneg_inv]
    ring
  rw [← hsign]
  exact (tendsto_const_nhds.add htail).const_mul (((q - 1) ^ n)⁻¹)

/-- Series representation of the extended Carlitz $q$-Bernoulli numbers $\beta_n^{(r)}$ for
$|q| < 1$, $r \in \mathbb{N}$, and $n \ge 1$. -/
theorem extCarlitzBeta_eq_tsum {q : ℝ} (hq : |q| < 1) (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    extCarlitzBeta q r n =
      if r = 0 then
        -(n : ℝ) * (∑' k : ℕ, q ^ k * (qInt q k) ^ (n - 1)) + ((1 - q) ^ n)⁻¹
      else
        -(n : ℝ) * (∑' k : ℕ, q ^ ((r + 1) * k) * (qInt q k) ^ (n - 1)) +
          (r : ℝ) * (1 - q) * (∑' k : ℕ, q ^ (r * k) * (qInt q k) ^ n) := by
  cases r with
  | zero =>
    simp only [↓reduceIte]
    have hsum1 : Filter.Tendsto (fun N : ℕ ↦ qPowerSum q (n - 1) (0 + 1) N) Filter.atTop
        (nhds (∑' k : ℕ, q ^ k * (qInt q k) ^ (n - 1))) := by
      simpa [qPowerSum_def, one_mul] using
        (summable_qPow_mul_qInt_pow hq le_rfl (n - 1)).hasSum.tendsto_sum_nat
    have hlhs : Filter.Tendsto
        (fun N : ℕ ↦
          (n : ℝ) * qPowerSum q (n - 1) (0 + 1) N + (q - 1) * ((0 : ℕ) : ℝ) * qPowerSum q n 0 N)
        Filter.atTop (nhds ((n : ℝ) * ∑' k : ℕ, q ^ k * (qInt q k) ^ (n - 1))) := by
      simpa using hsum1.const_mul (n : ℝ)
    have hrhs : Filter.Tendsto
        (fun N : ℕ ↦ q ^ (0 * N) * (extCarlitzBetaPoly q 0 n).eval (q ^ N) - extCarlitzBeta q 0 n)
        Filter.atTop (nhds (((1 - q) ^ n)⁻¹ - extCarlitzBeta q 0 n)) := by
      simpa [carlitzCoeff_zero] using
        (tendsto_eval_extCarlitzBetaPoly_pow_nat hq 0 n).sub_const (extCarlitzBeta q 0 n)
    have hid : (fun N : ℕ ↦
          (n : ℝ) * qPowerSum q (n - 1) (0 + 1) N + (q - 1) * ((0 : ℕ) : ℝ) * qPowerSum q n 0 N) =
        fun N : ℕ ↦
          q ^ (0 * N) * (extCarlitzBetaPoly q 0 n).eval (q ^ N) - extCarlitzBeta q 0 n :=
      funext fun N ↦ qPowerSum_eq_extCarlitzBetaPoly_of_abs_lt_one hq 0 hn N
    have heq := tendsto_nhds_unique (hid ▸ hlhs) hrhs
    linarith
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    set r := m + 1
    have hr : 1 ≤ r := Nat.succ_pos m
    have hsum1 : Filter.Tendsto (fun N : ℕ ↦ qPowerSum q (n - 1) (r + 1) N) Filter.atTop
        (nhds (∑' k : ℕ, q ^ ((r + 1) * k) * (qInt q k) ^ (n - 1))) := by
      simpa only [qPowerSum_def] using
        (summable_qPow_mul_qInt_pow hq (by omega : 1 ≤ r + 1) (n - 1)).hasSum.tendsto_sum_nat
    have hsum2 : Filter.Tendsto (fun N : ℕ ↦ qPowerSum q n r N) Filter.atTop
        (nhds (∑' k : ℕ, q ^ (r * k) * (qInt q k) ^ n)) := by
      simpa only [qPowerSum_def] using
        (summable_qPow_mul_qInt_pow hq hr n).hasSum.tendsto_sum_nat
    have hlhs : Filter.Tendsto
        (fun N : ℕ ↦ (n : ℝ) * qPowerSum q (n - 1) (r + 1) N +
          (q - 1) * (r : ℝ) * qPowerSum q n r N)
        Filter.atTop
        (nhds ((n : ℝ) * (∑' k : ℕ, q ^ ((r + 1) * k) * (qInt q k) ^ (n - 1)) +
          (q - 1) * (r : ℝ) * (∑' k : ℕ, q ^ (r * k) * (qInt q k) ^ n))) :=
      (hsum1.const_mul (n : ℝ)).add (hsum2.const_mul ((q - 1) * (r : ℝ)))
    have hqr : Filter.Tendsto (fun N : ℕ ↦ q ^ (r * N)) Filter.atTop (nhds 0) := by
      have hlt : |q ^ r| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg q) hq (by omega)
      simpa only [pow_mul] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt
    have hrhs : Filter.Tendsto
        (fun N : ℕ ↦ q ^ (r * N) * (extCarlitzBetaPoly q r n).eval (q ^ N) - extCarlitzBeta q r n)
        Filter.atTop (nhds (-extCarlitzBeta q r n)) := by
      simpa using
        (hqr.mul (tendsto_eval_extCarlitzBetaPoly_pow_nat hq r n)).sub_const (extCarlitzBeta q r n)
    have hid : (fun N : ℕ ↦ (n : ℝ) * qPowerSum q (n - 1) (r + 1) N +
          (q - 1) * (r : ℝ) * qPowerSum q n r N) =
        fun N : ℕ ↦ q ^ (r * N) * (extCarlitzBetaPoly q r n).eval (q ^ N) - extCarlitzBeta q r n :=
      funext fun N ↦ qPowerSum_eq_extCarlitzBetaPoly_of_abs_lt_one hq r hn N
    have heq := tendsto_nhds_unique (hid ▸ hlhs) hrhs
    linarith

/-- Series representation of Carlitz's $\eta_n = \beta_n^{(0)}$ for $|q| < 1$ and $n \ge 1$:
$\eta_n = -n \sum_{k=0}^\infty q^k [k]_q^{n - 1} + (1 - q)^{-n}$. -/
theorem carlitzEta_eq_tsum {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : 1 ≤ n) :
    carlitzEta q n = -(n : ℝ) * (∑' k : ℕ, q ^ k * (qInt q k) ^ (n - 1)) + ((1 - q) ^ n)⁻¹ := by
  simpa using extCarlitzBeta_eq_tsum hq 0 hn

/-- Split two-series representation of $\beta_n^{(r)}$ for $|q| < 1$, $r \ge 1$, and $n \ge 1$. -/
theorem extCarlitzBeta_eq_tsum_of_pos {q : ℝ} (hq : |q| < 1) {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    extCarlitzBeta q r n =
      -(n : ℝ) * (∑' k : ℕ, q ^ ((r + 1) * k) * (qInt q k) ^ (n - 1)) +
        (r : ℝ) * (1 - q) * (∑' k : ℕ, q ^ (r * k) * (qInt q k) ^ n) := by
  have h := extCarlitzBeta_eq_tsum hq r hn
  simpa [show r ≠ 0 by omega] using h

/-- `HasSum` series representation of $\beta_n^{(r)}$ for $|q| < 1$, $r \ge 1$, and $n \ge 1$:
$\sum_{k=0}^\infty (r q^{r k} - (n + r) q^{(r + 1) k}) [k]_q^{n - 1} = \beta_n^{(r)}$. -/
theorem hasSum_extCarlitzBeta {q : ℝ} (hq : |q| < 1) {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦
      ((r : ℝ) * q ^ (r * k) - ((n + r : ℕ) : ℝ) * q ^ ((r + 1) * k)) * (qInt q k) ^ (n - 1))
      (extCarlitzBeta q r n) := by
  have hs1 :=
    (summable_qPow_mul_qInt_pow hq (by omega : 1 ≤ r + 1) (n - 1)).hasSum.mul_left (-(n : ℝ))
  have hs2 := (summable_qPow_mul_qInt_pow hq hr n).hasSum.mul_left ((r : ℝ) * (1 - q))
  rw [extCarlitzBeta_eq_tsum_of_pos hq hr hn]
  refine (hs1.add hs2).congr_fun fun k ↦ ?_
  have hpow : (qInt q k) ^ n = qInt q k * (qInt q k) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ']
  have hqk : q ^ ((r + 1) * k) = q ^ (r * k) * q ^ k := by rw [add_mul, one_mul, pow_add]
  rw [hpow, show (r : ℝ) * (1 - q) * (q ^ (r * k) * (qInt q k * (qInt q k) ^ (n - 1))) =
      (r : ℝ) * q ^ (r * k) * ((1 - q) * qInt q k) * (qInt q k) ^ (n - 1) by ring,
    one_sub_mul_qInt, hqk]
  push_cast
  ring

/-- Combined single-series representation of $\beta_n^{(r)}$ for $|q| < 1$, $r \ge 1$, and
$n \ge 1$:
$\beta_n^{(r)} = \sum_{k=0}^\infty (r q^{r k} - (n + r) q^{(r + 1) k}) [k]_q^{n - 1}$. -/
theorem extCarlitzBeta_eq_tsum_combined {q : ℝ} (hq : |q| < 1) {r n : ℕ} (hr : 1 ≤ r)
    (hn : 1 ≤ n) :
    extCarlitzBeta q r n =
      ∑' k : ℕ,
        ((r : ℝ) * q ^ (r * k) - ((n + r : ℕ) : ℝ) * q ^ ((r + 1) * k)) * (qInt q k) ^ (n - 1) :=
  (hasSum_extCarlitzBeta hq hr hn).tsum_eq.symm

/-- `HasSum` series representation of the Carlitz $q$-Bernoulli number $\beta_n$ for $|q| < 1$ and
$n \ge 1$:
$\sum_{k=0}^\infty (q^k - (n + 1) q^{2 k}) [k]_q^{n - 1} = \beta_n$. -/
theorem hasSum_carlitzBeta {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun k : ℕ ↦ (q ^ k - ((n + 1 : ℕ) : ℝ) * q ^ (2 * k)) * (qInt q k) ^ (n - 1))
      (carlitzBeta q n) := by
  have h := hasSum_extCarlitzBeta hq le_rfl hn
  rw [extCarlitzBeta_one (abs_lt.mp hq).2.ne n] at h
  simpa [one_mul] using h

/-- Series representation of the Carlitz $q$-Bernoulli number $\beta_n$ for $|q| < 1$ and $n \ge 1$:
$\beta_n = \sum_{k=0}^\infty (q^k - (n + 1) q^{2 k}) [k]_q^{n - 1}$. -/
theorem carlitzBeta_eq_tsum {q : ℝ} (hq : |q| < 1) {n : ℕ} (hn : 1 ≤ n) :
    carlitzBeta q n =
      ∑' k : ℕ, (q ^ k - ((n + 1 : ℕ) : ℝ) * q ^ (2 * k)) * (qInt q k) ^ (n - 1) :=
  (hasSum_carlitzBeta hq hn).tsum_eq.symm

/-- Left-hand limit recovery of the classical Bernoulli number $B_n$ as $q \to 1^-$ for all
$r \ge 1$ and $n \ge 1$:
$\lim_{q \to 1^-} \sum_{k=0}^\infty (r q^{r k} - (n + r) q^{(r + 1) k}) [k]_q^{n - 1} = B_n$. -/
theorem tendsto_tsum_eq_bernoulli {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Filter.Tendsto
      (fun q : ℝ ↦ ∑' k : ℕ,
        ((r : ℝ) * q ^ (r * k) - ((n + r : ℕ) : ℝ) * q ^ ((r + 1) * k)) * (qInt q k) ^ (n - 1))
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((_root_.bernoulli n : ℚ) : ℝ)) := by
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos)) self_mem_nhdsWithin
  have hle : nhdsWithin (1 : ℝ) (Set.Iio 1) ≤ nhdsWithin (1 : ℝ) {q : ℝ | 0 < q ∧ q ≠ 1} :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIoo fun q hq ↦ ⟨hq.1, hq.2.ne⟩)
  refine ((tendsto_extCarlitzBeta_one hr n).mono_left hle).congr' ?_
  filter_upwards [hIoo] with q hq
  have habs : |q| < 1 := by rw [abs_of_pos hq.1]; exact hq.2
  exact extCarlitzBeta_eq_tsum_combined habs hr hn

/-- Exact zeta-value identity for the positive-sign Bernoulli numbers $B_n^+$ (`bernoulli'`) for
all $n \ge 1$: $(B_n^+ : \mathbb{C}) = -n \zeta(1 - n)$. -/
theorem bernoulli'_eq_neg_mul_riemannZeta_one_sub {n : ℕ} (hn : 1 ≤ n) :
    (_root_.bernoulli' n : ℂ) = -(n : ℂ) * riemannZeta (1 - (n : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have hzeta := riemannZeta_neg_nat_eq_bernoulli' k
  have harg : (1 : ℂ) - ((k + 1 : ℕ) : ℂ) = -(k : ℂ) := by push_cast; ring
  have hne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [harg, hzeta, Nat.cast_add, Nat.cast_one]
  field_simp [hne]

/-- Zeta-value formula for the classical Bernoulli numbers $B_n$ (`bernoulli`, with $B_1 = -1 / 2$)
for all $n \ge 2$: $(B_n : \mathbb{C}) = -n \zeta(1 - n)$. -/
theorem bernoulli_eq_neg_mul_riemannZeta_one_sub {n : ℕ} (hn : 2 ≤ n) :
    (_root_.bernoulli n : ℂ) = -(n : ℂ) * riemannZeta (1 - (n : ℂ)) := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  exact bernoulli'_eq_neg_mul_riemannZeta_one_sub (by omega)

/-- Boundary discrepancy check at $n = 1$: under $B_1 = -1 / 2$, one has
$-1 \cdot \zeta(1 - 1) = 1 / 2 \neq -1 / 2 = B_1$. -/
theorem bernoulli_one_ne_neg_mul_riemannZeta_zero :
    (_root_.bernoulli 1 : ℂ) ≠ -((1 : ℕ) : ℂ) * riemannZeta (1 - ((1 : ℕ) : ℂ)) := by
  rw [_root_.bernoulli_one, Nat.cast_one, sub_self, riemannZeta_zero]
  norm_num

end SeriesRepresentations

section Witnesses

/-- Concrete evaluation $\beta_1 = -2 / 3$ at $q = 1 / 2$ inside the unit disk $|q| < 1$. -/
theorem carlitzBeta_one_half_one : carlitzBeta (1 / 2 : ℝ) 1 = -(2 / 3) := by
  rw [carlitzBeta_one (by norm_num) (by norm_num)]
  norm_num

/-- Non-vacuous convergent series check at $q = 1 / 2$, $n = 1$:
$\sum_{k=0}^\infty ((1 / 2)^k - 2 (1 / 2)^{2 k}) = -2 / 3 = \beta_1$. -/
theorem hasSum_carlitzBeta_one_half_one :
    HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k - 2 * (1 / 2 : ℝ) ^ (2 * k)) (-(2 / 3)) := by
  have h := hasSum_carlitzBeta (q := (1 / 2 : ℝ)) (by norm_num) (n := 1) le_rfl
  rw [carlitzBeta_one_half_one] at h
  simpa using h

/-- Concrete intended-domain verification of the adjacent-sum $q$-Stirling identity at $q = 2$,
$n = 1$: both $\beta_1 + 2 \beta_2$ and the $q$-Stirling sum evaluate to $-1 / 7$. -/
theorem carlitzBeta_two_add_mul_succ_one :
    carlitzBeta (2 : ℝ) 1 + 2 * carlitzBeta (2 : ℝ) 2 = -(1 / 7) ∧
      (∑ k ∈ Finset.range 2,
        (-1 : ℝ) ^ k * (qFactorial (2 : ℝ) k / qInt (2 : ℝ) (k + 2)) *
          tildeQStirlingSecond (2 : ℝ) 1 k) = -(1 / 7) := by
  have hlhs : carlitzBeta (2 : ℝ) 1 + 2 * carlitzBeta (2 : ℝ) 2 = -(1 / 7) := by
    rw [carlitzBeta_two_one, carlitzBeta_two_two]
    norm_num
  have hrhs := (carlitzBeta_add_mul_succ_eq_sum (q := (2 : ℝ)) (by norm_num) (by norm_num) 1).symm
  exact ⟨hlhs, hrhs.trans hlhs⟩

end Witnesses

end Papers.arxiv_2501_02499
