module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mircea Merca,
"MacMahon-type q-series", arXiv:2512.00978 (v1), https://arxiv.org/abs/2512.00978v1.
Original paper copyright (c) 2025 Mircea Merca, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2512_00978.Inversion

/-!
# Integer Gaussian Polynomials, Hypergeometric Helper Series, and False-Theta Identities

This module formalizes the analytic and formal-power-series $q$-hypergeometric foundations for
MacMahon-type $q$-series in the namespace `Papers.arxiv_2512_00978`:

1. **Integer-indexed Gaussian polynomials and Cauchy's $q$-binomial series**: `qBinomInt` extending
   `QAnalogue.qBinom` by zero outside $0 \le k \le m$, its $q$-Pochhammer quotient formula on the
   open unit disk, and Cauchy's generating series for $n \ge 1$.
2. **Basic hypergeometric helper $H_{k,m}(q, z)$ and formal lift $H_{k,m}(X, X^2)$**: `seriesH`,
   its ${}_2\phi_1$ representation for all $k, m \in \mathbb{N}$, its Gaussian-polynomial series
   representation for $m \ge 1$, its formal lift `seriesHPowerSeries` in
   $\mathbb{Z}\llbracket X \rrbracket$ with nonnegative coefficients and uniform analytic norm
   bounds, and the $m \to \infty$ limit of $q^k H_{k,m}(q, q^2)$.
3. **False-theta evaluations and formal power series lifts**: product-to-false-theta identities over
   arbitrary complete normed fields together with their formal lifts `falseThetaVSeries` and
   `falseThetaWSeries` in $\mathbb{Z}\llbracket X \rrbracket$, $X^k$-divisibility, analytic
   `HasSum` bridges, and uniform geometric norm bounds.

## Main declarations (in `Papers.arxiv_2512_00978`)

* `qBinomInt`, `qBinomInt_def`, `qBinomInt_natCast`, `qBinomInt_eq_qPochhammer_div`,
  `qBinomInt_sub_one_add_eq_qPochhammer_div`.
* `hasSum_qBinomInt_cauchy`, `tsum_qBinomInt_cauchy`, `tsum_qBinomInt_cauchy_zero_ne`.
* `seriesH`, `seriesH_def`, `summable_norm_seriesH_term`, `summable_seriesH_term`,
  `seriesH_zero_right`, `seriesH_eq_phi21`, `seriesH_eq_tsum_qBinomInt`,
  `tsum_qBinomInt_zero_zero_ne_seriesH`.
* `seriesHPowerSeries`, `coeff_seriesHPowerSeries_nonneg`, `summable_norm_seriesHPowerSeries`,
  `hasSum_seriesHPowerSeries`, `tsum_norm_seriesHPowerSeries_le`, `tendsto_mul_seriesH_atTop`.
* `qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV`,
  `qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV_nat`,
  `qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW`,
  `qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW_nat`.
* `falseThetaVSeries`, `falseThetaWSeries`, `X_pow_dvd_falseThetaVSeries`,
  `X_pow_dvd_falseThetaWSeries`, `hasSum_falseThetaVSeries`, `hasSum_falseThetaWSeries`,
  `tsum_norm_falseThetaVSeries_le`, `tsum_norm_falseThetaWSeries_le`.

## Source correspondence

* `arXiv:2512.00978v1` (`elsarticle-template-num-names_1.tex`):
  - Section 1 (lines 289–321): integer Gaussian polynomial ${m \brack k}_q$ (`qBinomInt`,
    `qBinomInt_eq_qPochhammer_div`) and hypergeometric series $H_{k,m}(q, z)$ (`seriesH`,
    `seriesH_eq_phi21`, `seriesH_eq_tsum_qBinomInt`, `seriesHPowerSeries`,
    `tendsto_mul_seriesH_atTop`).
  - Section 2 (`\label{Cauchy}`, line 505): Cauchy's identity (`hasSum_qBinomInt_cauchy`,
    `tsum_qBinomInt_cauchy`).
  - Section 4 (`\label{Lemma1}`, lines 686–746; `\label{Lemma2}`, lines 751–777): analytic and
    formal false-theta decompositions (`qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV`,
    `qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV_nat`,
    `qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW`,
    `qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW_nat`, `falseThetaVSeries`,
    `falseThetaWSeries`; note `\label{Lemma2}` is proved with the true statement exponent
    $j(j+1) - k^2$ from line 755 rather than the line-774 proof-display misprint $n(n-1) - k^2$).

## Formalization Notes

* **Boundary convention at $m = 0$ for ${m \brack k}_q$ (`arXiv:2512.00978v1`, Section 1,
  lines 292–296, 313–314; Section 2, line 505)**: Section 1 defines
  ${m \brack k}_q = 0$ outside $0 \le k \le m$, giving ${-1 \brack 0}_q = 0$ rather than
  $\frac{(q^0; q)_0}{(q; q)_0} = 1$. Under that piecewise definition, `\label{Cauchy}` evaluates at
  $n = 0$ to $0$ on the left-hand side and $1 / (t; q)_0 = 1$ on the right-hand side
  (`tsum_qBinomInt_cauchy_zero_ne`), while holding for all $n \ge 1$ (`hasSum_qBinomInt_cauchy`).
  Similarly, at $(k, m) = (0, 0)$ the Gaussian-polynomial sum on line 313 evaluates to $0$ whereas
  the ${}_2\phi_1$ expression on line 314 evaluates to $1$ (`tsum_qBinomInt_zero_zero_ne_seriesH`),
  and `\label{T1}` at $(k, m) = (0, 0)$ requires $H_{0,0}(q, q^2) = 1$. Defining `seriesH` via its
  $q$-Pochhammer ratios makes `seriesH_eq_phi21` valid for all $k, m \in \mathbb{N}$
  (`seriesH 0 0 q z = 1`) and `seriesH_eq_tsum_qBinomInt` valid for all $k \in \mathbb{N}$ and
  $m \ge 1$.
-/

@[expose] public section

namespace Papers.arxiv_2512_00978

open scoped Polynomial PowerSeries

/-! ### Integer-indexed Gaussian polynomials and Cauchy's identity -/

section QBinomInt

/-- The integer-indexed Gaussian polynomial ${m \brack k}_q$ over a semiring `R`, equal to
`QAnalogue.qBinom q m.toNat k.toNat` when $0 \le k \le m$ and $0$ otherwise. -/
def qBinomInt {R : Type*} [Semiring R] (q : R) (m k : ℤ) : R :=
  if 0 ≤ k ∧ k ≤ m then QAnalogue.qBinom q m.toNat k.toNat else 0

lemma qBinomInt_def {R : Type*} [Semiring R] (q : R) (m k : ℤ) :
    qBinomInt q m k = if 0 ≤ k ∧ k ≤ m then QAnalogue.qBinom q m.toNat k.toNat else 0 := rfl

@[simp, grind =]
theorem qBinomInt_natCast {R : Type*} [Semiring R] (q : R) (m k : ℕ) :
    qBinomInt q (m : ℤ) (k : ℤ) = QAnalogue.qBinom q m k := by
  by_cases hkm : k ≤ m
  · have hcond : 0 ≤ (k : ℤ) ∧ (k : ℤ) ≤ (m : ℤ) := ⟨Int.natCast_nonneg k, Int.ofNat_le.mpr hkm⟩
    simp [qBinomInt_def, hcond]
  · simp [qBinomInt_def, hkm, QAnalogue.qBinom_eq_zero_of_lt q (by omega : m < k)]

/-- Vanishing of ${m \brack k}_q$ for negative lower index $k < 0$. -/
theorem qBinomInt_of_neg_right {R : Type*} [Semiring R] (q : R) (m : ℤ) {k : ℤ} (hk : k < 0) :
    qBinomInt q m k = 0 := by
  have h : ¬ (0 ≤ k ∧ k ≤ m) := by omega
  simp [qBinomInt_def, h]

/-- Vanishing of ${m \brack k}_q$ when $m < k$. -/
theorem qBinomInt_of_lt {R : Type*} [Semiring R] (q : R) {m k : ℤ} (hmk : m < k) :
    qBinomInt q m k = 0 := by
  have h : ¬ (0 ≤ k ∧ k ≤ m) := by omega
  simp [qBinomInt_def, h]

/-- Vanishing of ${m \brack k}_q$ for negative upper index $m < 0$. -/
theorem qBinomInt_of_neg_left {R : Type*} [Semiring R] (q : R) {m : ℤ} (hm : m < 0) (k : ℤ) :
    qBinomInt q m k = 0 := by
  have h : ¬ (0 ≤ k ∧ k ≤ m) := by omega
  simp [qBinomInt_def, h]

/-- Quotient representation ${m \brack k}_q = \frac{(q; q)_m}{(q; q)_k (q; q)_{m-k}}$ over a normed
field `𝕜` for $\lVert q \rVert < 1$ and $0 \le k \le m$. -/
theorem qBinomInt_eq_qPochhammer_div {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m k : ℤ} (hk : 0 ≤ k ∧ k ≤ m) :
    qBinomInt q m k =
      TauCeti.qPochhammer q q m.toNat /
        (TauCeti.qPochhammer q q k.toNat * TauCeti.qPochhammer q q (m - k).toNat) := by
  simp only [qBinomInt_def, hk, and_self, ↓reduceIte,
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Int.toNat_le_toNat hk.2),
    show m.toNat - k.toNat = (m - k).toNat by omega]

/-- For $m \ge 1$, $j \in \mathbb{N}$, and $\lVert q \rVert < 1$ in a normed field `𝕜`, the
upper-shifted Gaussian polynomial ${m - 1 + j \brack j}_q$ equals $\frac{(q^m; q)_j}{(q; q)_j}$. -/
theorem qBinomInt_sub_one_add_eq_qPochhammer_div {𝕜 : Type*} [NormedField 𝕜] {m : ℕ}
    (hm : 1 ≤ m) (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    qBinomInt q ((m : ℤ) - 1 + j) j =
      TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j := by
  have hqm1 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m - 1)
  have hqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  rw [show (m : ℤ) - 1 + (j : ℤ) = ((m - 1 + j : ℕ) : ℤ) by omega, qBinomInt_natCast,
    QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (by omega : j ≤ m - 1 + j),
    show m - 1 + j - j = m - 1 by omega, TauCeti.qPochhammer_add q q (m - 1) j,
    show q * q ^ (m - 1) = q ^ m by rw [← pow_succ', show m - 1 + 1 = m by omega]]
  field_simp [hqm1, hqj]

/-- Cauchy's $q$-binomial series (`HasSum` form) over any complete normed field `𝕜`: for $1 \le n$,
$\lVert q \rVert < 1$, and $\lVert t \rVert < 1$,
$\sum_{k=0}^\infty {n - 1 + k \brack k}_q t^k = \frac{1}{(t; q)_n}$. -/
theorem hasSum_qBinomInt_cauchy {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {n : ℕ}
    (hn : 1 ≤ n) {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    HasSum (fun k : ℕ ↦ qBinomInt q ((n : ℤ) - 1 + k) k * t ^ k)
      (1 / TauCeti.qPochhammer t q n) :=
  (QCalculus.hasSum_qBinomial_pow n hq ht).congr_fun fun k ↦ by
    rw [qBinomInt_sub_one_add_eq_qPochhammer_div hn k hq]

/-- Cauchy's $q$-binomial series (`tsum` form) over any complete normed field `𝕜`: for $1 \le n$,
$\lVert q \rVert < 1$, and $\lVert t \rVert < 1$,
$\sum_{k=0}^\infty {n - 1 + k \brack k}_q t^k = \frac{1}{(t; q)_n}$. -/
theorem tsum_qBinomInt_cauchy {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {n : ℕ}
    (hn : 1 ≤ n) {q t : 𝕜} (hq : ‖q‖ < 1) (ht : ‖t‖ < 1) :
    (∑' k : ℕ, qBinomInt q ((n : ℤ) - 1 + k) k * t ^ k) =
      1 / TauCeti.qPochhammer t q n :=
  (hasSum_qBinomInt_cauchy hn hq ht).tsum_eq

/-- Concrete $n = 0$ boundary discrepancy witness at $q = t = 1/2 \in \mathbb{R}$: under the
piecewise definition of `qBinomInt`, $\sum_{k=0}^\infty {-1 + k \brack k}_{1/2} (1/2)^k = 0$
whereas $1 / (1/2; 1/2)_0 = 1$. -/
theorem tsum_qBinomInt_cauchy_zero_ne :
    (∑' k : ℕ, qBinomInt (1 / 2 : ℝ) ((0 : ℤ) - 1 + k) k * (1 / 2 : ℝ) ^ k) = 0 ∧
      1 / TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2 : ℝ) 0 = 1 :=
  ⟨(tsum_congr fun _ ↦ by rw [qBinomInt_of_lt _ (by omega), zero_mul]).trans tsum_zero, by simp⟩

end QBinomInt

/-! ### Uniform $q$-Pochhammer and integer-cast norm helpers -/

section NormHelpers

private lemma qPochhammerInf_pos_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < TauCeti.qPochhammerInf r r := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  exact lt_of_le_of_ne
    (ge_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm r)
      (Filter.Eventually.of_forall fun n ↦ (TauCeti.qPochhammer_pos hr1 hr0 hr1.le n).le))
    (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hr_norm hr_norm).symm

private lemma qPochhammer_pow_real_bounds {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m n : ℕ) :
    0 ≤ TauCeti.qPochhammer (r ^ m) r n ∧ TauCeti.qPochhammer (r ^ m) r n ≤ 1 := by
  have hnn : ∀ k : ℕ, 0 ≤ 1 - r ^ m * r ^ k := fun k ↦ by
    have hle : r ^ m * r ^ k ≤ 1 := by rw [← pow_add]; exact pow_le_one₀ hr0 hr1.le
    linarith
  rw [TauCeti.qPochhammer_def]
  refine ⟨Finset.prod_nonneg fun k _ ↦ hnn k, ?_⟩
  calc
    (∏ k ∈ Finset.range n, (1 - r ^ m * r ^ k))
        ≤ ∏ _k ∈ Finset.range n, (1 : ℝ) := by
          gcongr with k
          · intro j _; exact hnn j
          · linarith [show 0 ≤ r ^ m * r ^ k by positivity]
    _ = 1 := Finset.prod_const_one

private lemma qPochhammerInf_le_qPochhammer_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    TauCeti.qPochhammerInf r r ≤ TauCeti.qPochhammer r r n := by
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have htail : TauCeti.qPochhammerInf (r * r ^ n) r ≤ 1 :=
    le_of_tendsto (TauCeti.tendsto_qPochhammer hr_norm (r * r ^ n))
      (Filter.Eventually.of_forall fun M ↦ by
        rw [← pow_succ']; exact (qPochhammer_pow_real_bounds hr0 hr1 (n + 1) M).2)
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hr_norm r n]
  exact mul_le_of_le_one_right (TauCeti.qPochhammer_pos hr1 hr0 hr1.le n).le htail

private lemma norm_inv_qPochhammer_le_inv_inf {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(TauCeti.qPochhammer q q n)⁻¹‖ ≤ (TauCeti.qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by
  rw [norm_inv]
  refine inv_anti₀ (qPochhammerInf_pos_real (norm_nonneg q) hq)
    ((qPochhammerInf_le_qPochhammer_real (norm_nonneg q) hq n).trans ?_)
  rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod]
  gcongr with k
  · intro j _
    linarith [show ‖q‖ * ‖q‖ ^ j ≤ 1 by rw [← pow_succ']; exact pow_le_one₀ (norm_nonneg q) hq.le]
  · simpa only [norm_one, norm_mul, norm_pow] using norm_sub_norm_le (1 : 𝕜) (q * q ^ k)

private lemma norm_qPochhammer_pow_div_self_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) (m n : ℕ) :
    ‖TauCeti.qPochhammer (q ^ m) q n / TauCeti.qPochhammer q q n‖ ≤
      Real.exp (1 / (1 - ‖q‖)) / TauCeti.qPochhammerInf ‖q‖ ‖q‖ := by
  rw [div_eq_mul_inv, norm_mul, div_eq_mul_inv]
  have hnum : ‖TauCeti.qPochhammer (q ^ m) q n‖ ≤ Real.exp (1 / (1 - ‖q‖)) :=
    (QCalculus.norm_qPochhammer_le_exp (q ^ m) hq n).trans <| Real.exp_le_exp.mpr <|
      div_le_div_of_nonneg_right (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le)
        (sub_pos.mpr hq).le
  exact mul_le_mul hnum (norm_inv_qPochhammer_le_inv_inf hq n) (norm_nonneg _) (Real.exp_pos _).le

private lemma norm_natCast_le_real {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)

private lemma norm_intCast_le_natAbs {𝕜 : Type*} [NormedField 𝕜] (z : ℤ) :
    ‖(z : 𝕜)‖ ≤ (z.natAbs : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · nth_rw 1 [h]; rw [Int.cast_natCast]; exact norm_natCast_le_real _
  · nth_rw 1 [h]; rw [Int.cast_neg, norm_neg, Int.cast_natCast]; exact norm_natCast_le_real _

private lemma norm_intCast_le_of_nonneg {𝕜 : Type*} [NormedField 𝕜] {z : ℤ} (hz : 0 ≤ z) :
    ‖(z : 𝕜)‖ ≤ (z : ℝ) := by
  have hnat : z.natAbs = z.toNat := by omega
  exact (norm_intCast_le_natAbs z).trans_eq
    (by rw [hnat, ← Int.cast_natCast, Int.toNat_of_nonneg hz])

end NormHelpers

/-! ### Basic hypergeometric helper $H_{k,m}(q, z)$, formal lift, and $m \to \infty$ limit -/

section SeriesH

/-- The basic hypergeometric helper series
$H_{k,m}(q, z) = \sum_{j=0}^\infty \frac{(q^m; q)_j}{(q; q)_j}
\frac{(q^m; q)_{k+j}}{(q; q)_{k+j}} z^j$ over a normed field `𝕜`. -/
noncomputable def seriesH {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) (q z : 𝕜) : 𝕜 :=
  ∑' j : ℕ, (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
    (TauCeti.qPochhammer (q ^ m) q (k + j) / TauCeti.qPochhammer q q (k + j)) * z ^ j

lemma seriesH_def {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) (q z : 𝕜) :
    seriesH k m q z =
      ∑' j : ℕ, (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
        (TauCeti.qPochhammer (q ^ m) q (k + j) / TauCeti.qPochhammer q q (k + j)) * z ^ j := rfl

/-- Norm summability of the defining series of $H_{k,m}(q, z)$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$ over any normed field `𝕜`. -/
theorem summable_norm_seriesH_term {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun j : ℕ ↦
      ‖(TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
        (TauCeti.qPochhammer (q ^ m) q (k + j) / TauCeti.qPochhammer q q (k + j)) * z ^ j‖ := by
  set B : ℝ := Real.exp (1 / (1 - ‖q‖)) / TauCeti.qPochhammerInf ‖q‖ ‖q‖
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (qPochhammerInf_pos_real (norm_nonneg q) hq).le
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (B * B))
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_qPochhammer_pow_div_self_le hq m j)
      (norm_qPochhammer_pow_div_self_le hq m (k + j)) (norm_nonneg _) hB)
    (pow_nonneg (norm_nonneg z) j)

/-- Summability of the defining series of $H_{k,m}(q, z)$ for $\lVert q \rVert < 1$ and
$\lVert z \rVert < 1$ over any complete normed field `𝕜`. -/
theorem summable_seriesH_term {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k m : ℕ) {q z : 𝕜}
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun j : ℕ ↦
      (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
        (TauCeti.qPochhammer (q ^ m) q (k + j) / TauCeti.qPochhammer q q (k + j)) * z ^ j :=
  (summable_norm_seriesH_term k m hq hz).of_norm

/-- Representation of $H_{k,m}(q, z)$ as a Gasper–Rahman ${}_2\phi_1$ series for all
$k, m \in \mathbb{N}$ and $\lVert q \rVert < 1$:
$H_{k,m}(q, z) = \frac{(q^m; q)_k}{(q; q)_k}\,{}_2\phi_1(q^m, q^{m+k}; q^{k+1}; q, z)$. -/
theorem seriesH_eq_phi21 {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) :
    seriesH k m q z =
      (TauCeti.qPochhammer (q ^ m) q k / TauCeti.qPochhammer q q k) *
        QCalculus.phi21 (q ^ m) (q ^ (m + k)) (q ^ (k + 1)) q z := by
  rw [seriesH_def, QCalculus.phi21_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hqk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  have hqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
  have hadd2 : TauCeti.qPochhammer q q (k + j) =
      TauCeti.qPochhammer q q k * TauCeti.qPochhammer (q ^ (k + 1)) q j := by
    rw [TauCeti.qPochhammer_add, ← pow_succ']
  have hqk1j := right_ne_zero_of_mul
    (hadd2 ▸ QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k + j))
  rw [TauCeti.qPochhammer_add (q ^ m) q k j, ← pow_add, hadd2]
  field_simp [hqk, hqj, hqk1j]

/-- Evaluation of $H_{k, 0}(q, z)$ at $m = 0$ for $\lVert q \rVert < 1$:
$H_{0, 0}(q, z) = 1$ and $H_{k, 0}(q, z) = 0$ for $k \ge 1$. -/
theorem seriesH_zero_right {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) :
    seriesH k 0 q z = if k = 0 then 1 else 0 := by
  rw [seriesH_eq_phi21 k 0 hq]
  rcases k with _ | k
  · simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, one_mul, zero_add, ↓reduceIte,
      QCalculus.phi21_eq_tsum]
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp [TauCeti.qPochhammer_one_left_succ]
  · simp [TauCeti.qPochhammer_one_left_succ]

/-- Gaussian-polynomial series formula for $H_{k,m}(q, z)$ for all $k \in \mathbb{N}$,
$1 \le m$, and $\lVert q \rVert < 1$:
$H_{k,m}(q, z) = \sum_{j=0}^\infty {m - 1 + j \brack j}_q {m - 1 + k + j \brack k + j}_q z^j$. -/
theorem seriesH_eq_tsum_qBinomInt {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    {q z : 𝕜} (hq : ‖q‖ < 1) :
    seriesH k m q z =
      ∑' j : ℕ, qBinomInt q ((m : ℤ) - 1 + j) j *
        qBinomInt q ((m : ℤ) - 1 + k + j) (k + j) * z ^ j := by
  rw [seriesH_def]
  refine tsum_congr fun j ↦ ?_
  rw [← qBinomInt_sub_one_add_eq_qPochhammer_div hm j hq,
    ← qBinomInt_sub_one_add_eq_qPochhammer_div hm (k + j) hq,
    show (m : ℤ) - 1 + (k : ℤ) + (j : ℤ) = (m : ℤ) - 1 + ((k + j : ℕ) : ℤ) by push_cast; ring,
    Nat.cast_add]

/-- Concrete $(k, m) = (0, 0)$ boundary discrepancy witness at $(q, z) = (1/2, 1/4) \in
\mathbb{R}^2$: the Gaussian-polynomial series with `qBinomInt` evaluates to $0$, whereas
`seriesH 0 0 (1/2) (1/4)` evaluates to $1$. -/
theorem tsum_qBinomInt_zero_zero_ne_seriesH :
    (∑' j : ℕ, qBinomInt (1 / 2 : ℝ) ((0 : ℤ) - 1 + j) j *
        qBinomInt (1 / 2 : ℝ) ((0 : ℤ) - 1 + 0 + j) (0 + j) * (1 / 4 : ℝ) ^ j) = 0 ∧
      seriesH 0 0 (1 / 2 : ℝ) (1 / 4 : ℝ) = 1 :=
  ⟨(tsum_congr fun _ ↦ by rw [qBinomInt_of_lt _ (by omega), zero_mul, zero_mul]).trans tsum_zero,
    by simpa using seriesH_zero_right 0 (q := (1 / 2 : ℝ)) (z := (1 / 4 : ℝ)) (by norm_num)⟩

/-- Formal power series $H_{k,m}(X, X^2) \in \mathbb{Z}\llbracket X \rrbracket$, equal to
$\delta_{k,0}$ when $m = 0$ and $\sum_{j=0}^\infty \binom{m-1+j}{j}_X \binom{m-1+k+j}{k+j}_X
X^{2j}$ when $m \ge 1$. -/
noncomputable def seriesHPowerSeries (k m : ℕ) : ℤ⟦X⟧ :=
  if m = 0 then (if k = 0 then 1 else 0)
  else PowerSeries.mk fun n ↦
    ∑ j ∈ Finset.range (n + 1),
      (QAnalogue.polyQBinom ℤ (m - 1 + j) j *
        QAnalogue.polyQBinom ℤ (m - 1 + k + j) (k + j) *
        (Polynomial.X : ℤ[X]) ^ (2 * j)).coeff n

lemma seriesHPowerSeries_def (k m : ℕ) :
    seriesHPowerSeries k m =
      if m = 0 then (if k = 0 then 1 else 0)
      else PowerSeries.mk fun n ↦
        ∑ j ∈ Finset.range (n + 1),
          (QAnalogue.polyQBinom ℤ (m - 1 + j) j *
            QAnalogue.polyQBinom ℤ (m - 1 + k + j) (k + j) *
            (Polynomial.X : ℤ[X]) ^ (2 * j)).coeff n := rfl

@[simp, grind =]
theorem seriesHPowerSeries_zero_right (k : ℕ) :
    seriesHPowerSeries k 0 = if k = 0 then 1 else 0 := by simp [seriesHPowerSeries_def]

private noncomputable def seriesHTermPoly (k m j : ℕ) : ℤ[X] :=
  QAnalogue.polyQBinom ℤ (m - 1 + j) j *
    QAnalogue.polyQBinom ℤ (m - 1 + k + j) (k + j) *
    (Polynomial.X : ℤ[X]) ^ (2 * j)

private lemma coeff_seriesHTermPoly_nonneg (k m j n : ℕ) :
    0 ≤ (seriesHTermPoly k m j).coeff n := by
  have hmap : seriesHTermPoly k m j =
      (QAnalogue.polyQBinom ℕ (m - 1 + j) j *
        QAnalogue.polyQBinom ℕ (m - 1 + k + j) (k + j) *
        (Polynomial.X : ℕ[X]) ^ (2 * j)).map (Int.ofNatHom : ℕ →+* ℤ) := by
    dsimp only [seriesHTermPoly]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      QAnalogue.map_polyQBinom, QAnalogue.map_polyQBinom]
  rw [hmap, Polynomial.coeff_map]
  exact Int.natCast_nonneg _

/-- Every coefficient of the formal power series $H_{k,m}(X, X^2) \in \mathbb{Z}\llbracket X
\rrbracket$ is nonnegative. -/
theorem coeff_seriesHPowerSeries_nonneg (k m n : ℕ) :
    0 ≤ (seriesHPowerSeries k m).coeff n := by
  rw [seriesHPowerSeries_def]
  rcases eq_or_ne m 0 with rfl | hm
  · rcases eq_or_ne k 0 with rfl | hk
    · rcases n with _ | n <;> simp
    · simp [hk]
  · simp only [hm, ↓reduceIte, PowerSeries.coeff_mk]
    exact Finset.sum_nonneg fun j _ ↦ coeff_seriesHTermPoly_nonneg k m j n

private lemma hasSum_eval_intPoly {𝕜 : Type*} [NormedField 𝕜] (p : ℤ[X]) (q : 𝕜) :
    HasSum (fun n : ℕ ↦ (p.coeff n : 𝕜) * q ^ n) (Polynomial.aeval q p) := by
  have hfin : HasSum (fun n : ℕ ↦ (p.coeff n : 𝕜) * q ^ n)
      (∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : 𝕜) * q ^ n) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, zero_mul]
  have heval : Polynomial.aeval q p =
      ∑ n ∈ Finset.range (p.natDegree + 1), (p.coeff n : 𝕜) * q ^ n := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun n _ ↦ by simp
  rwa [heval]

private lemma tsum_eval_seriesHTermPoly {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (j : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((seriesHTermPoly k m j).coeff n : 𝕜) * q ^ n) =
      (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
        (TauCeti.qPochhammer (q ^ m) q (k + j) / TauCeti.qPochhammer q q (k + j)) *
        (q ^ 2) ^ j := by
  rw [(hasSum_eval_intPoly (seriesHTermPoly k m j) q).tsum_eq]
  dsimp only [seriesHTermPoly]
  rw [map_mul, map_mul, map_pow, Polynomial.aeval_X, QAnalogue.aeval_polyQBinom,
    QAnalogue.aeval_polyQBinom]
  have h1 := qBinomInt_sub_one_add_eq_qPochhammer_div hm j hq
  have h2 := qBinomInt_sub_one_add_eq_qPochhammer_div hm (k + j) hq
  rw [show (m : ℤ) - 1 + (j : ℤ) = ((m - 1 + j : ℕ) : ℤ) by omega, qBinomInt_natCast] at h1
  rw [show (m : ℤ) - 1 + ((k + j : ℕ) : ℤ) = ((m - 1 + k + j : ℕ) : ℤ) by omega,
    qBinomInt_natCast] at h2
  rw [h1, h2, pow_mul]

/-- Analytic evaluation of `seriesHPowerSeries k m` at $q$ (`HasSum` form) over any complete normed
field `𝕜` with $\lVert q \rVert < 1$:
$\sum_{n=0}^\infty ([X^n] H_{k,m}(X, X^2)) q^n = H_{k,m}(q, q^2)$. -/
theorem hasSum_seriesHPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k m : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n)
      (seriesH k m q (q ^ 2)) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [seriesHPowerSeries_zero_right, seriesH_zero_right k hq]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte]
      have hs := hasSum_single (f := fun n : ℕ ↦ (((1 : ℤ⟦X⟧).coeff n : 𝕜) * q ^ n)) (0 : ℕ)
        fun n hn ↦ by
          rcases n with _ | n
          · exact absurd rfl hn
          · simp
      simpa using hs
    · simp [hk0, hasSum_zero]
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let f : ℕ → ℤ⟦X⟧ := fun j ↦ (seriesHTermPoly k m j : ℤ⟦X⟧)
    have hfg : ∀ n : ℕ, ∃ B : ℕ,
        (∀ j, B ≤ j → (f j).coeff n = 0) ∧
          (∑ j ∈ Finset.range B, (f j).coeff n) = (seriesHPowerSeries k m).coeff n := fun n ↦ by
      refine ⟨n + 1, fun j hj ↦ ?_, ?_⟩
      · dsimp only [f]
        rw [Polynomial.coeff_coe]
        dsimp only [seriesHTermPoly]
        have hnot : ¬ 2 * j ≤ n := by omega
        simp [Polynomial.coeff_mul_X_pow', hnot]
      · rw [seriesHPowerSeries_def]
        simp only [hm0, ↓reduceIte, PowerSeries.coeff_mk, f, Polynomial.coeff_coe]
        rfl
    have hsum : Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖ := by
      have hr0 : 0 ≤ ‖q‖ := norm_nonneg q
      have hr_norm : ‖‖q‖‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hq
      have hr2_norm : ‖‖q‖ ^ 2‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hr_norm two_ne_zero
      have hnn : ∀ p : ℕ × ℕ, 0 ≤ ((seriesHTermPoly k m p.1).coeff p.2 : ℝ) * ‖q‖ ^ p.2 :=
        fun p ↦ mul_nonneg (by exact_mod_cast coeff_seriesHTermPoly_nonneg k m p.1 p.2)
          (pow_nonneg hr0 p.2)
      have hreal : Summable fun p : ℕ × ℕ ↦
          ((seriesHTermPoly k m p.1).coeff p.2 : ℝ) * ‖q‖ ^ p.2 :=
        (summable_prod_of_nonneg hnn).mpr
          ⟨fun j ↦ (hasSum_eval_intPoly (seriesHTermPoly k m j) ‖q‖).summable,
            (summable_seriesH_term k m hr_norm hr2_norm).congr fun j ↦
              (tsum_eval_seriesHTermPoly k hm j hr_norm).symm⟩
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hreal
      dsimp only [f]
      rw [Polynomial.coeff_coe, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right
        (norm_intCast_le_of_nonneg (coeff_seriesHTermPoly_nonneg k m p.1 p.2)) (pow_nonneg hr0 p.2)
    obtain ⟨_, hg_sum, hrow⟩ := hasSum_eval_intPowerSeries hfg hsum
    have hrow' : HasSum
        (fun j : ℕ ↦ (TauCeti.qPochhammer (q ^ m) q j / TauCeti.qPochhammer q q j) *
          (TauCeti.qPochhammer (q ^ m) q (k + j) / TauCeti.qPochhammer q q (k + j)) *
          (q ^ 2) ^ j)
        (∑' n : ℕ, ((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n) :=
      hrow.congr_fun fun j ↦ by
        simpa only [f, Polynomial.coeff_coe] using (tsum_eval_seriesHTermPoly k hm j hq).symm
    have heq : (∑' n : ℕ, ((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n) =
        seriesH k m q (q ^ 2) := by rw [seriesH_def, hrow'.tsum_eq]
    exact heq ▸ hg_sum.hasSum

/-- Norm summability of the power-series evaluation of `seriesHPowerSeries k m` at $q$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_seriesHPowerSeries {𝕜 : Type*} [NormedField 𝕜] (k m : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n‖ := by
  have hr_norm : ‖‖q‖‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hasSum_seriesHPowerSeries k m hr_norm).summable
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (norm_intCast_le_of_nonneg (coeff_seriesHPowerSeries_nonneg k m n))
    (pow_nonneg (norm_nonneg q) n)

/-- Analytic `tsum` evaluation of `seriesHPowerSeries k m` at $q$ for $\lVert q \rVert < 1$ over
any complete normed field `𝕜`. -/
theorem tsum_seriesHPowerSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k m : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, ((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n) = seriesH k m q (q ^ 2) :=
  (hasSum_seriesHPowerSeries k m hq).tsum_eq

/-- Uniform absolute-norm bound on the power-series evaluation of `seriesHPowerSeries k m` at $q$
across all $k, m \in \mathbb{N}$ whenever $\lVert q \rVert < 1$. -/
theorem tsum_norm_seriesHPowerSeries_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ k m : ℕ,
      (∑' n : ℕ, ‖((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n‖) ≤ C := by
  set r : ℝ := ‖q‖
  have hr0 : 0 ≤ r := norm_nonneg q
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ hr0 hq two_ne_zero
  have hr_norm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hr2_norm : ‖r ^ 2‖ < 1 := by rw [Real.norm_of_nonneg (sq_nonneg r)]; exact hr2
  have hinf_pos : 0 < TauCeti.qPochhammerInf r r := qPochhammerInf_pos_real hr0 hq
  refine ⟨(TauCeti.qPochhammerInf r r ^ 2 * (1 - r ^ 2))⁻¹, by positivity, fun k m ↦ ?_⟩
  have hreal := hasSum_seriesHPowerSeries k m hr_norm
  have hle_term : ∀ n : ℕ, ‖((seriesHPowerSeries k m).coeff n : 𝕜) * q ^ n‖ ≤
      ((seriesHPowerSeries k m).coeff n : ℝ) * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right
      (norm_intCast_le_of_nonneg (coeff_seriesHPowerSeries_nonneg k m n)) (pow_nonneg hr0 n)
  refine ((summable_norm_seriesHPowerSeries k m hq).tsum_le_tsum hle_term hreal.summable).trans ?_
  rw [hreal.tsum_eq, seriesH_def, mul_inv, ← tsum_geometric_of_lt_one (sq_nonneg r) hr2,
    ← tsum_mul_left]
  refine (summable_seriesH_term k m hr_norm hr2_norm).tsum_le_tsum (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (sq_nonneg r) hr2).mul_left _)
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sq_nonneg r) j)
  have hbound : ∀ t : ℕ, 0 ≤ TauCeti.qPochhammer (r ^ m) r t / TauCeti.qPochhammer r r t ∧
      TauCeti.qPochhammer (r ^ m) r t / TauCeti.qPochhammer r r t ≤
        (TauCeti.qPochhammerInf r r)⁻¹ := fun t ↦ by
    have hb := qPochhammer_pow_real_bounds hr0 hq m t
    have hd := qPochhammerInf_le_qPochhammer_real hr0 hq t
    refine ⟨div_nonneg hb.1 (hinf_pos.le.trans hd), ?_⟩
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (hinf_pos.le.trans hd)) hb.2).trans
      (inv_anti₀ hinf_pos hd)
  calc
    (TauCeti.qPochhammer (r ^ m) r j / TauCeti.qPochhammer r r j) *
        (TauCeti.qPochhammer (r ^ m) r (k + j) / TauCeti.qPochhammer r r (k + j))
        ≤ (TauCeti.qPochhammerInf r r)⁻¹ * (TauCeti.qPochhammerInf r r)⁻¹ :=
          mul_le_mul (hbound j).2 (hbound (k + j)).2 (hbound (k + j)).1
            (inv_nonneg.mpr hinf_pos.le)
    _ = (TauCeti.qPochhammerInf r r ^ 2)⁻¹ := by rw [sq, mul_inv]

/-- Limit as $m \to \infty$ of $q^k H_{k,m}(q, q^2)$ over any complete normed field `𝕜` with
$\lVert q \rVert < 1$:
$\lim_{m \to \infty} q^k H_{k,m}(q, q^2) = \sum_{j=0}^\infty
\frac{q^{2j+k}}{(q; q)_j (q; q)_{j+k}}$. -/
theorem tendsto_mul_seriesH_atTop {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Filter.Tendsto (fun m : ℕ ↦ q ^ k * seriesH k m q (q ^ 2)) Filter.atTop
      (nhds (∑' j : ℕ, q ^ (2 * j + k) /
        (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k)))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  set B : ℝ := Real.exp (1 / (1 - ‖q‖)) / TauCeti.qPochhammerInf ‖q‖ ‖q‖
  have hB : 0 ≤ B := div_nonneg (Real.exp_pos _).le (qPochhammerInf_pos_real (norm_nonneg q) hq).le
  have hp1 : ∀ n : ℕ, Filter.Tendsto (fun m : ℕ ↦ TauCeti.qPochhammer (q ^ m) q n)
      Filter.atTop (nhds 1) := fun n ↦ by
    have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have hp := tendsto_finsetProd (Finset.range n) fun r _ ↦ by
      simpa using (tendsto_const_nhds (x := (1 : 𝕜))).sub (hpow.mul_const (q ^ r))
    rw [Finset.prod_const_one] at hp
    simpa only [TauCeti.qPochhammer_def] using hp
  simp_rw [seriesH_def, ← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun j : ℕ ↦ ‖q ^ k‖ * (B * B * ‖q ^ 2‖ ^ j))
    (((summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) hq2).mul_left (B * B)).mul_left ‖q ^ k‖)
    (fun j ↦ ?_) (Filter.Eventually.of_forall fun m j ↦ ?_)
  · have hlim := tendsto_const_nhds (x := q ^ k).mul
      ((((hp1 j).div_const (TauCeti.qPochhammer q q j)).mul
        ((hp1 (k + j)).div_const (TauCeti.qPochhammer q q (k + j)))).mul_const ((q ^ 2) ^ j))
    have hqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq j
    have hqjk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (j + k)
    have halg : q ^ k * ((1 / TauCeti.qPochhammer q q j *
          (1 / TauCeti.qPochhammer q q (k + j))) * (q ^ 2) ^ j) =
        q ^ (2 * j + k) / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k)) := by
      rw [← pow_mul, add_comm k j]
      field_simp [hqj, hqjk]
      rw [← pow_add, add_comm k (2 * j)]
    rwa [halg] at hlim
  · rw [norm_mul (q ^ k), norm_mul, norm_mul, norm_pow (q ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (norm_qPochhammer_pow_div_self_le hq m j)
        (norm_qPochhammer_pow_div_self_le hq m (k + j)) (norm_nonneg _) hB)
      (pow_nonneg (norm_nonneg _) j)

end SeriesH

/-! ### Analytic false-theta identities -/

section AnalyticFalseTheta

private def equivSubtypeGe (k : ℕ) : ℕ ≃ {j : ℕ // k ≤ j} where
  toFun n := ⟨n + k, Nat.le_add_left k n⟩
  invFun j := (j : ℕ) - k
  left_inv n := Nat.add_sub_cancel n k
  right_inv j := Subtype.ext (Nat.sub_add_cancel j.2)

private lemma triShift_eq (k n : ℕ) :
    (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2 = n * (n + 1) / 2 + n * k := by
  have he1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have he2 := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have he3 := Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + k)).two_dvd
  have hexp : (n + k) * (n + k + 1) = n * (n + 1) + 2 * (n * k) + k * (k + 1) := by ring
  omega

private lemma choose_two_add_mul_eq_triShift (k n : ℕ) :
    n.choose 2 + (k + 1) * n = (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2 := by
  rw [triShift_eq, Nat.choose_two_right]
  have he0 := Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have he1 := Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel] at he0 ⊢
    have hmul : (m + 1) * m + 2 * ((k + 1) * (m + 1)) =
        (m + 1) * (m + 1 + 1) + 2 * ((m + 1) * k) := by ring
    omega

private lemma triShift_succ (k n : ℕ) :
    ((n + 1) + k) * ((n + 1) + k + 1) / 2 - k * (k + 1) / 2 =
      ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2) + (n + 1) + k := by
  rw [triShift_eq k (n + 1), triShift_eq k n]
  have he1 : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd
  have he2 : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 2) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
  have hmul : (n + 1) * (n + 2) + 2 * ((n + 1) * k) =
      n * (n + 1) + 2 * (n * k) + 2 * (n + 1) + 2 * k := by ring
  omega

private lemma le_triShift (k n : ℕ) :
    n ≤ (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2 := by
  rw [triShift_eq]
  rcases n with _ | m
  · simp
  · have he1 : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 2) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hle : 2 * (m + 1) ≤ (m + 1) * (m + 2) := by nlinarith
    omega

private lemma strictMono_triShift (k : ℕ) :
    StrictMono (fun n : ℕ ↦ (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [triShift_succ]; omega

private lemma pronicShift_eq (k n : ℕ) :
    (n + k) * (n + k + 1) - k ^ 2 = n * (n + 1) + 2 * n * k + k := by
  have hexp : (n + k) * (n + k + 1) = (n * (n + 1) + 2 * n * k + k) + k ^ 2 := by ring
  omega

private lemma two_mul_choose_two_add_eq_pronicShift (k n : ℕ) :
    2 * n.choose 2 + (k + 2 * (k + 1) * n) = (n + k) * (n + k + 1) - k ^ 2 := by
  rw [pronicShift_eq, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]; ring

private lemma strictMono_pronicShift (k : ℕ) :
    StrictMono (fun n : ℕ ↦ (n + k) * (n + k + 1) - k ^ 2) :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [pronicShift_eq k n, pronicShift_eq k (n + 1)]; nlinarith

private lemma summable_norm_pow_div_qPochhammer_mul_gen {𝕜 : Type*} [NormedField 𝕜]
    (k : ℕ) {Q z : 𝕜} (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun j : ℕ ↦
      ‖z ^ j / (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer Q Q (j + k))‖ := by
  set I : ℝ := (TauCeti.qPochhammerInf ‖Q‖ ‖Q‖)⁻¹
  have hI : 0 ≤ I := inv_nonneg.mpr (qPochhammerInf_pos_real (norm_nonneg Q) hQ).le
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (I * I))
  rw [div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_pow, mul_comm (‖z‖ ^ j)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (norm_inv_qPochhammer_le_inv_inf hQ j)
      (norm_inv_qPochhammer_le_inv_inf hQ (j + k)) (norm_nonneg _) hI)
    (pow_nonneg (norm_nonneg z) j)

private lemma qPochhammerInf_sq_mul_tsum_pow_div {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (k : ℕ) {Q z : 𝕜} (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    TauCeti.qPochhammerInf Q Q ^ 2 *
        (∑' j : ℕ, z ^ j / (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer Q Q (j + k))) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * Q ^ (n.choose 2 + (k + 1) * n) * TauCeti.qPochhammerInf Q Q /
        (TauCeti.qPochhammer Q Q n * TauCeti.qPochhammerInf (z * Q ^ n) Q) := by
  let F : ℕ × ℕ → 𝕜 := fun p ↦
    (z ^ p.1 / TauCeti.qPochhammer Q Q p.1) *
      ((-1 : 𝕜) ^ p.2 * Q ^ (p.2.choose 2) * (Q ^ (p.1 + k + 1)) ^ p.2 /
        TauCeti.qPochhammer Q Q p.2)
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    let g₁ : ℕ → ℝ := fun j ↦ ‖z ^ j / TauCeti.qPochhammer Q Q j‖
    let g₂ : ℕ → ℝ := fun n ↦
      ‖(-1 : 𝕜) ^ n * Q ^ (n.choose 2) * (Q ^ (k + 1)) ^ n / TauCeti.qPochhammer Q Q n‖
    have hg₁ : Summable g₁ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
        dsimp only [g₁]
        rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm (‖z‖ ^ j)]
        exact mul_le_mul_of_nonneg_right (norm_inv_qPochhammer_le_inv_inf hQ j)
          (pow_nonneg (norm_nonneg z) j))
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left
          (TauCeti.qPochhammerInf ‖Q‖ ‖Q‖)⁻¹)
    have hg₂ : Summable g₂ := QCalculus.summable_norm_euler_qPochhammerInf hQ (Q ^ (k + 1))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (Summable.mul_of_nonneg hg₁ hg₂ (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
    dsimp only [F, g₁, g₂]
    have hsplit : (Q ^ (p.1 + k + 1)) ^ p.2 = Q ^ (p.1 * p.2) * (Q ^ (k + 1)) ^ p.2 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, show p.1 * p.2 + (k + 1) * p.2 =
        (p.1 + k + 1) * p.2 by ring]
    rw [hsplit, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [show (-1 : 𝕜) ^ p.2 * Q ^ p.2.choose 2 * (Q ^ (p.1 * p.2) * (Q ^ (k + 1)) ^ p.2) /
          TauCeti.qPochhammer Q Q p.2 =
        Q ^ (p.1 * p.2) * ((-1 : 𝕜) ^ p.2 * Q ^ p.2.choose 2 * (Q ^ (k + 1)) ^ p.2 /
          TauCeti.qPochhammer Q Q p.2) by ring, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg Q) hQ.le)
  have hstep1 : TauCeti.qPochhammerInf Q Q ^ 2 *
        (∑' j : ℕ, z ^ j / (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer Q Q (j + k))) =
      TauCeti.qPochhammerInf Q Q * ∑' j : ℕ, ∑' n : ℕ, F (j, n) := by
    rw [sq, mul_assoc, ← tsum_mul_left]
    refine congrArg (TauCeti.qPochhammerInf Q Q * ·) (tsum_congr fun j ↦ ?_)
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hQ Q (j + k)
    rw [← pow_succ'] at hfac
    have hqjk := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hQ (j + k)
    have hqj := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hQ j
    have hlhs : TauCeti.qPochhammerInf Q Q *
        (z ^ j / (TauCeti.qPochhammer Q Q j * TauCeti.qPochhammer Q Q (j + k))) =
        (z ^ j / TauCeti.qPochhammer Q Q j) * TauCeti.qPochhammerInf (Q ^ (j + k + 1)) Q := by
      rw [hfac]; field_simp [hqj, hqjk]
    dsimp only [F]
    rw [hlhs, ← QCalculus.tsum_euler_qPochhammerInf hQ (Q ^ (j + k + 1)), tsum_mul_left]
  rw [hstep1, (Summable.tsum_comm (f := fun j n ↦ F (j, n)) hF_norm.of_norm).symm,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hzQn : ‖z * Q ^ n‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hz
  have hinner : (∑' j : ℕ, F (j, n)) =
      ((-1 : 𝕜) ^ n * Q ^ (n.choose 2 + (k + 1) * n) / TauCeti.qPochhammer Q Q n) *
        ∑' j : ℕ, (z * Q ^ n) ^ j / TauCeti.qPochhammer Q Q j := by
    rw [← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [F]
    have hpow : z ^ j * (Q ^ (j + k + 1)) ^ n = Q ^ ((k + 1) * n) * (z * Q ^ n) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_left_comm (Q ^ ((k + 1) * n)), ← pow_add,
        show (k + 1) * n + n * j = (j + k + 1) * n by ring]
    rw [pow_add Q (n.choose 2) ((k + 1) * n)]
    calc
      z ^ j / TauCeti.qPochhammer Q Q j *
          ((-1 : 𝕜) ^ n * Q ^ n.choose 2 * (Q ^ (j + k + 1)) ^ n / TauCeti.qPochhammer Q Q n)
          = (-1 : 𝕜) ^ n * Q ^ n.choose 2 * (z ^ j * (Q ^ (j + k + 1)) ^ n) /
              (TauCeti.qPochhammer Q Q n * TauCeti.qPochhammer Q Q j) := by ring
      _ = (-1 : 𝕜) ^ n * (Q ^ n.choose 2 * Q ^ ((k + 1) * n)) / TauCeti.qPochhammer Q Q n *
            ((z * Q ^ n) ^ j / TauCeti.qPochhammer Q Q j) := by rw [hpow]; ring
  rw [hinner, QCalculus.tsum_inv_qPochhammer_mul_pow hQ hzQn]
  ring

section NormedFieldSummability

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Norm summability of $\sum_{j=0}^\infty \frac{q^{2j+k}}{(q; q)_j (q; q)_{j+k}}$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_pow_div_qPochhammer_mul (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦
      ‖q ^ (2 * j + k) / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine ((summable_norm_pow_div_qPochhammer_mul_gen k hq hq2).mul_left ‖q ^ k‖).congr fun j ↦ ?_
  rw [← norm_mul, pow_add q (2 * j) k, pow_mul q 2 j]; congr 1; ring

/-- Norm summability of $\sum_{n=0}^\infty (-1)^n q^{(n+k)(n+k+1)/2 - k(k+1)/2}$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_falseThetaV_nat (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦
      ‖(-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_triShift k n)

/-- Norm summability of $\sum_{j \ge k} (-1)^{j-k} q^{j(j+1)/2 - k(k+1)/2}$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_falseThetaV_subtype (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : {j : ℕ // k ≤ j} ↦
      ‖(-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2)‖ := by
  rw [← (equivSubtypeGe k).summable_iff]
  exact (summable_norm_falseThetaV_nat k hq).congr fun _ ↦ by simp [equivSubtypeGe]

/-- Norm summability of $\sum_{j=0}^\infty \frac{q^{2j+k}}{(q^2; q^2)_j (q^2; q^2)_{j+k}}$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_pow_div_qPochhammer_sq_mul (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦
      ‖q ^ (2 * j + k) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k))‖ := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  refine ((summable_norm_pow_div_qPochhammer_mul_gen k hq2 hq2).mul_left ‖q ^ k‖).congr fun j ↦ ?_
  rw [← norm_mul, pow_add q (2 * j) k, pow_mul q 2 j]; congr 1; ring

/-- Norm summability of $\sum_{n=0}^\infty (-1)^n q^{(n+k)(n+k+1) - k^2}$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_falseThetaW_nat (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) - k ^ 2)‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by rw [pronicShift_eq]; nlinarith)

/-- Norm summability of $\sum_{j \ge k} (-1)^{j-k} q^{j(j+1) - k^2}$ for $\lVert q \rVert < 1$. -/
theorem summable_norm_falseThetaW_subtype (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : {j : ℕ // k ≤ j} ↦
      ‖(-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2)‖ := by
  rw [← (equivSubtypeGe k).summable_iff]
  exact (summable_norm_falseThetaW_nat k hq).congr fun _ ↦ by simp [equivSubtypeGe]

end NormedFieldSummability

section CompleteNormedFieldIdentities

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Summability of $\sum_{j=0}^\infty \frac{q^{2j+k}}{(q; q)_j (q; q)_{j+k}}$ over any complete
normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem summable_pow_div_qPochhammer_mul (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦
      q ^ (2 * j + k) / (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k)) :=
  (summable_norm_pow_div_qPochhammer_mul k hq).of_norm

/-- Summability of $\sum_{n=0}^\infty (-1)^n q^{(n+k)(n+k+1)/2 - k(k+1)/2}$ over any complete
normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem summable_falseThetaV_nat (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2) :=
  (summable_norm_falseThetaV_nat k hq).of_norm

/-- Summability of $\sum_{j \ge k} (-1)^{j-k} q^{j(j+1)/2 - k(k+1)/2}$ over any complete normed
field `𝕜` with $\lVert q \rVert < 1$. -/
theorem summable_falseThetaV_subtype (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : {j : ℕ // k ≤ j} ↦
      (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2) :=
  (summable_norm_falseThetaV_subtype k hq).of_norm

/-- Summability of $\sum_{j=0}^\infty \frac{q^{2j+k}}{(q^2; q^2)_j (q^2; q^2)_{j+k}}$ over any
complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem summable_pow_div_qPochhammer_sq_mul (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦
      q ^ (2 * j + k) /
        (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
          TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k)) :=
  (summable_norm_pow_div_qPochhammer_sq_mul k hq).of_norm

/-- Summability of $\sum_{n=0}^\infty (-1)^n q^{(n+k)(n+k+1) - k^2}$ over any complete normed
field `𝕜` with $\lVert q \rVert < 1$. -/
theorem summable_falseThetaW_nat (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) - k ^ 2) :=
  (summable_norm_falseThetaW_nat k hq).of_norm

/-- Summability of $\sum_{j \ge k} (-1)^{j-k} q^{j(j+1) - k^2}$ over any complete normed field `𝕜`
with $\lVert q \rVert < 1$. -/
theorem summable_falseThetaW_subtype (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable fun j : {j : ℕ // k ≤ j} ↦
      (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2) :=
  (summable_norm_falseThetaW_subtype k hq).of_norm

/-- Shifted $\mathbb{N}$-indexed first false-theta identity over any complete normed field `𝕜`:
for $k \in \mathbb{N}$ and $\lVert q \rVert < 1$,
$(q; q)_\infty^2 \sum_{j=0}^\infty \frac{q^{2j+k}}{(q; q)_j (q; q)_{j+k}} =
-1 + (1 + q^k) \sum_{n=0}^\infty (-1)^n q^{(n+k)(n+k+1)/2 - k(k+1)/2}$. -/
theorem qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV_nat (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ^ 2 *
        (∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k))) =
      -1 + (1 + q ^ k) *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  let a : ℕ → 𝕜 := fun n ↦ (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2)
  have ha : Summable a := summable_falseThetaV_nat k hq
  have ha_succ : Summable fun n : ℕ ↦ a (n + 1) := ha.comp_injective Nat.succ_injective
  have hlhs : TauCeti.qPochhammerInf q q ^ 2 *
        (∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k))) =
      q ^ k * (TauCeti.qPochhammerInf q q ^ 2 *
        ∑' j : ℕ, (q ^ 2) ^ j /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k))) := by
    rw [← mul_assoc, mul_comm (q ^ k), mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_add q (2 * j) k, pow_mul q 2 j]; ring
  rw [hlhs, qPochhammerInf_sq_mul_tsum_pow_div k hq hq2, ← tsum_mul_left]
  have hterm : ∀ n : ℕ,
      q ^ k * ((-1 : 𝕜) ^ n * q ^ (n.choose 2 + (k + 1) * n) * TauCeti.qPochhammerInf q q /
          (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ 2 * q ^ n) q)) =
        q ^ k * a n + a (n + 1) := by
    intro n
    have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (n + 1)
    rw [show q * q ^ (n + 1) = q ^ 2 * q ^ n by rw [pow_succ']; ring,
      TauCeti.qPochhammer_succ q q n, ← pow_succ' q n] at hfac
    have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
    have hq2n : ‖q ^ 2 * q ^ n‖ < 1 := by
      rw [← pow_add, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq2n
    have hcancel : TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammer q q n * TauCeti.qPochhammerInf (q ^ 2 * q ^ n) q) =
        1 - q ^ (n + 1) := by rw [hfac]; field_simp [hqn, hinf_ne]
    rw [mul_div_assoc, hcancel, choose_two_add_mul_eq_triShift]
    simp only [a, triShift_succ, pow_add, pow_succ]
    ring
  simp_rw [hterm]
  rw [(ha.mul_left (q ^ k)).tsum_add ha_succ, tsum_mul_left]
  have htail := ha.tsum_eq_zero_add
  have ha0 : a 0 = 1 := by simp [a]
  rw [ha0] at htail
  change q ^ k * ∑' n : ℕ, a n + ∑' n : ℕ, a (n + 1) = -1 + (1 + q ^ k) * ∑' n : ℕ, a n
  linear_combination -htail

/-- First false-theta identity over any complete normed field `𝕜`: for $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$,
$(q; q)_\infty^2 \sum_{j=0}^\infty \frac{q^{2j+k}}{(q; q)_j (q; q)_{j+k}} =
-1 + (1 + q^k) \sum_{j=k}^\infty (-1)^{j-k} q^{j(j+1)/2 - k(k+1)/2}$. -/
theorem qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q ^ 2 *
        (∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer q q j * TauCeti.qPochhammer q q (j + k))) =
      -1 + (1 + q ^ k) *
        ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2) := by
  rw [qPochhammerInf_sq_mul_tsum_div_eq_falseThetaV_nat k hq, ← (equivSubtypeGe k).tsum_eq]
  simp [equivSubtypeGe]

/-- Shifted $\mathbb{N}$-indexed second false-theta identity over any complete normed field `𝕜`:
for $k \in \mathbb{N}$ and $\lVert q \rVert < 1$,
$(q^2; q^2)_\infty^2 \sum_{j=0}^\infty \frac{q^{2j+k}}{(q^2; q^2)_j (q^2; q^2)_{j+k}} =
\sum_{n=0}^\infty (-1)^n q^{(n+k)(n+k+1) - k^2}$. -/
theorem qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW_nat (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
        (∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k))) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) - k ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hlhs : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
        (∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k))) =
      q ^ k * (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
        ∑' j : ℕ, (q ^ 2) ^ j /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k))) := by
    rw [← mul_assoc, mul_comm (q ^ k), mul_assoc]
    congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun j ↦ by rw [pow_add q (2 * j) k, pow_mul q 2 j]; ring
  rw [hlhs, qPochhammerInf_sq_mul_tsum_pow_div k hq2 hq2, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hfac := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) n
  have hqn := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq2 n
  have hq2n : ‖q ^ 2 * (q ^ 2) ^ n‖ < 1 := by
    rw [← pow_succ', norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq2 (Nat.succ_ne_zero n)
  have hinf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2n
  have hcancel : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) /
      (TauCeti.qPochhammer (q ^ 2) (q ^ 2) n *
        TauCeti.qPochhammerInf (q ^ 2 * (q ^ 2) ^ n) (q ^ 2)) = 1 := by
    rw [hfac]; exact div_self (mul_ne_zero hqn hinf_ne)
  rw [mul_div_assoc, hcancel, mul_one, ← pow_mul q 2 (n.choose 2 + (k + 1) * n),
    mul_left_comm (q ^ k), ← pow_add,
    show k + 2 * (n.choose 2 + (k + 1) * n) = 2 * n.choose 2 + (k + 2 * (k + 1) * n) by ring,
    two_mul_choose_two_add_eq_pronicShift]

/-- Second false-theta identity over any complete normed field `𝕜`: for $k \in \mathbb{N}$ and
$\lVert q \rVert < 1$,
$(q^2; q^2)_\infty^2 \sum_{j=0}^\infty \frac{q^{2j+k}}{(q^2; q^2)_j (q^2; q^2)_{j+k}} =
\sum_{j=k}^\infty (-1)^{j-k} q^{j(j+1) - k^2}$. -/
theorem qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW (k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
        (∑' j : ℕ, q ^ (2 * j + k) /
          (TauCeti.qPochhammer (q ^ 2) (q ^ 2) j *
            TauCeti.qPochhammer (q ^ 2) (q ^ 2) (j + k))) =
      ∑' j : {j : ℕ // k ≤ j},
        (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2) := by
  rw [qPochhammerInf_sq_sq_mul_tsum_div_eq_falseThetaW_nat k hq, ← (equivSubtypeGe k).tsum_eq]
  simp [equivSubtypeGe]

end CompleteNormedFieldIdentities

end AnalyticFalseTheta

/-! ### Formal power series false-theta lifts in $\mathbb{Z}\llbracket X \rrbracket$ -/

section FormalFalseTheta

private def falseThetaVCore (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1),
      if (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2 = m then (-1 : ℤ) ^ n else 0

/-- Formal power series $-1 + (1 + X^k) \sum_{j=k}^\infty (-1)^{j-k} X^{j(j+1)/2 - k(k+1)/2}
\in \mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def falseThetaVSeries (k : ℕ) : ℤ⟦X⟧ :=
  -1 + (1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) *
    PowerSeries.mk fun m ↦
      ∑ n ∈ Finset.range (m + 1),
        if (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2 = m then (-1 : ℤ) ^ n else 0

lemma falseThetaVSeries_def (k : ℕ) :
    falseThetaVSeries k =
      -1 + (1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) *
        PowerSeries.mk fun m ↦
          ∑ n ∈ Finset.range (m + 1),
            if (n + k) * (n + k + 1) / 2 - k * (k + 1) / 2 = m then (-1 : ℤ) ^ n else 0 := rfl

/-- Formal power series $\sum_{j=k}^\infty (-1)^{j-k} X^{j(j+1) - k^2} \in
\mathbb{Z}\llbracket X \rrbracket$. -/
noncomputable def falseThetaWSeries (k : ℕ) : ℤ⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.range (m + 1),
      if (n + k) * (n + k + 1) - k ^ 2 = m then (-1 : ℤ) ^ n else 0

lemma falseThetaWSeries_def (k : ℕ) :
    falseThetaWSeries k =
      PowerSeries.mk fun m ↦
        ∑ n ∈ Finset.range (m + 1),
          if (n + k) * (n + k + 1) - k ^ 2 = m then (-1 : ℤ) ^ n else 0 := rfl

private lemma coeff_alternating_strictMono_natAbs_le_one {e : ℕ → ℕ} (he : StrictMono e) (m : ℕ) :
    (∑ n ∈ Finset.range (m + 1), if e n = m then (-1 : ℤ) ^ n else 0).natAbs ≤ 1 := by
  by_cases hex : ∃ n ∈ Finset.range (m + 1), e n = m
  · obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := hex
    have huniq : (∑ n ∈ Finset.range (m + 1), if e n = m then (-1 : ℤ) ^ n else 0) =
        (-1 : ℤ) ^ n₀ := by
      rw [Finset.sum_eq_single n₀]
      · simp [hn₀_eq]
      · intro n _ hne
        have hne' : e n ≠ m := hn₀_eq ▸ he.injective.ne hne
        simp [hne']
      · exact fun hn₀_not ↦ absurd hn₀_mem hn₀_not
    rw [huniq, Int.natAbs_pow]; simp
  · push Not at hex
    rw [Finset.sum_eq_zero fun n hn ↦ by simp [hex n hn]]; simp

private lemma coeff_falseThetaVCore_zero (k : ℕ) : (falseThetaVCore k).coeff 0 = 1 := by
  simp [falseThetaVCore, triShift_eq]

private lemma falseThetaVSeries_eq_add_mul_core (k : ℕ) :
    falseThetaVSeries k =
      (falseThetaVCore k - 1) + (PowerSeries.X : ℤ⟦X⟧) ^ k * falseThetaVCore k := by
  rw [falseThetaVSeries_def]
  change -1 + (1 + (PowerSeries.X : ℤ⟦X⟧) ^ k) * falseThetaVCore k = _
  ring

/-- Divisibility $X^k \mid \mathrm{falseThetaVSeries}\;k$ in $\mathbb{Z}\llbracket X \rrbracket$
for every $k \in \mathbb{N}$. -/
theorem X_pow_dvd_falseThetaVSeries (k : ℕ) :
    (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ falseThetaVSeries k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hmk
  have hnot : ¬ k ≤ m := by omega
  rw [falseThetaVSeries_eq_add_mul_core, map_add, map_sub, PowerSeries.coeff_X_pow_mul']
  simp only [hnot, ↓reduceIte, add_zero]
  rcases m with _ | m
  · simp [coeff_falseThetaVCore_zero]
  · have h1 : (1 : ℤ⟦X⟧).coeff (m + 1) = 0 := by simp
    rw [h1, sub_zero]
    simp only [falseThetaVCore, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [triShift_eq]
    rcases n with _ | n
    · simp
    · have hev : 2 * ((n + 1) * (n + 1 + 1) / 2) = (n + 1) * (n + 2) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (n + 1)).two_dvd
      have hpos : 1 ≤ (n + 1) * (n + 1 + 1) / 2 := by nlinarith
      have hkle : k ≤ (n + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos n)
      have hne : (n + 1) * (n + 1 + 1) / 2 + (n + 1) * k ≠ m + 1 := by omega
      simp [hne]

/-- Divisibility $X^k \mid \mathrm{falseThetaWSeries}\;k$ in $\mathbb{Z}\llbracket X \rrbracket$
for every $k \in \mathbb{N}$. -/
theorem X_pow_dvd_falseThetaWSeries (k : ℕ) :
    (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ falseThetaWSeries k := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hmk
  rw [falseThetaWSeries_def, PowerSeries.coeff_mk]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hgt : m < (n + k) * (n + k + 1) - k ^ 2 := by rw [pronicShift_eq]; nlinarith
  simp [hgt.ne']

private lemma coeff_falseThetaVSeries_natAbs_le (k m : ℕ) :
    ((falseThetaVSeries k).coeff m).natAbs ≤ 2 := by
  rw [falseThetaVSeries_eq_add_mul_core, map_add]
  have hcore : ∀ r : ℕ, ((falseThetaVCore k).coeff r).natAbs ≤ 1 := fun r ↦ by
    dsimp only [falseThetaVCore]; rw [PowerSeries.coeff_mk]
    exact coeff_alternating_strictMono_natAbs_le_one (strictMono_triShift k) r
  have h1 : ((falseThetaVCore k - 1).coeff m).natAbs ≤ 1 := by
    rw [map_sub]
    rcases m with _ | m
    · simp [coeff_falseThetaVCore_zero]
    · simpa using hcore (m + 1)
  have h2 : (((PowerSeries.X : ℤ⟦X⟧) ^ k * falseThetaVCore k).coeff m).natAbs ≤ 1 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact hcore (m - k)
    · simp
  exact (Int.natAbs_add_le _ _).trans (by omega)

private lemma coeff_falseThetaWSeries_natAbs_le (k m : ℕ) :
    ((falseThetaWSeries k).coeff m).natAbs ≤ 1 := by
  rw [falseThetaWSeries_def, PowerSeries.coeff_mk]
  exact coeff_alternating_strictMono_natAbs_le_one (strictMono_pronicShift k) m

private lemma summable_and_tsum_norm_le_of_dvd {𝕜 : Type*} [NormedField 𝕜] {F : ℤ⟦X⟧} {k B : ℕ}
    (hdvd : (PowerSeries.X : ℤ⟦X⟧) ^ k ∣ F) (hbdd : ∀ m, (F.coeff m).natAbs ≤ B)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖) ∧
      (∑' n : ℕ, ‖(F.coeff n : 𝕜) * q ^ n‖) ≤ (B * (1 - ‖q‖)⁻¹) * ‖q‖ ^ k := by
  have hc : ∀ m : ℕ, ‖(F.coeff m : 𝕜)‖ ≤ B := fun m ↦
    (norm_intCast_le_natAbs _).trans (by exact_mod_cast hbdd m)
  have hs : Summable fun n : ℕ ↦ ‖(F.coeff n : 𝕜) * q ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (B : ℝ))
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  refine ⟨hs, ?_⟩
  have hinit : (∑ i ∈ Finset.range k, ‖(F.coeff i : 𝕜) * q ^ i‖) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [PowerSeries.X_pow_dvd_iff.mp hdvd i (Finset.mem_range.mp hi),
        Int.cast_zero, zero_mul, norm_zero]
  rw [← hs.sum_add_tsum_nat_add k, hinit, zero_add]
  calc
    (∑' d : ℕ, ‖(F.coeff (d + k) : 𝕜) * q ^ (d + k)‖)
        ≤ ∑' d : ℕ, (B * ‖q‖ ^ k) * ‖q‖ ^ d :=
          (hs.comp_injective (add_left_injective k)).tsum_le_tsum
            (fun d ↦ by
              rw [norm_mul, norm_pow, pow_add]
              calc ‖(F.coeff (d + k) : 𝕜)‖ * (‖q‖ ^ d * ‖q‖ ^ k)
                  = ‖(F.coeff (d + k) : 𝕜)‖ * (‖q‖ ^ k * ‖q‖ ^ d) := by ring
                _ ≤ B * (‖q‖ ^ k * ‖q‖ ^ d) := mul_le_mul_of_nonneg_right (hc _) (by positivity)
                _ = (B * ‖q‖ ^ k) * ‖q‖ ^ d := by ring)
            ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left _)
    _ = (B * (1 - ‖q‖)⁻¹) * ‖q‖ ^ k := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]; ring

/-- Norm summability of the power-series evaluation of `falseThetaVSeries k` at $q$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_falseThetaVSeries {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((falseThetaVSeries k).coeff n : 𝕜) * q ^ n‖ :=
  (summable_and_tsum_norm_le_of_dvd (X_pow_dvd_falseThetaVSeries k)
    (coeff_falseThetaVSeries_natAbs_le k) hq).1

/-- Norm summability of the power-series evaluation of `falseThetaWSeries k` at $q$ for
$\lVert q \rVert < 1$. -/
theorem summable_norm_falseThetaWSeries {𝕜 : Type*} [NormedField 𝕜] (k : ℕ) {q : 𝕜}
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖((falseThetaWSeries k).coeff n : 𝕜) * q ^ n‖ :=
  (summable_and_tsum_norm_le_of_dvd (X_pow_dvd_falseThetaWSeries k)
    (coeff_falseThetaWSeries_natAbs_le k) hq).1

/-- Uniform geometric norm bound $\sum_{n=0}^\infty \lVert ([X^n] \mathrm{falseThetaVSeries}\;k)
q^n \rVert \le C \lVert q \rVert^k$ across all $k \in \mathbb{N}$ for $\lVert q \rVert < 1$. -/
theorem tsum_norm_falseThetaVSeries_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ,
      (∑' n : ℕ, ‖((falseThetaVSeries k).coeff n : 𝕜) * q ^ n‖) ≤ C * ‖q‖ ^ k :=
  ⟨(2 : ℕ) * (1 - ‖q‖)⁻¹, by positivity, fun k ↦
    (summable_and_tsum_norm_le_of_dvd (X_pow_dvd_falseThetaVSeries k)
      (coeff_falseThetaVSeries_natAbs_le k) hq).2⟩

/-- Uniform geometric norm bound $\sum_{n=0}^\infty \lVert ([X^n] \mathrm{falseThetaWSeries}\;k)
q^n \rVert \le C \lVert q \rVert^k$ across all $k \in \mathbb{N}$ for $\lVert q \rVert < 1$. -/
theorem tsum_norm_falseThetaWSeries_le {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1) :
    ∃ C ≥ (0 : ℝ), ∀ k : ℕ,
      (∑' n : ℕ, ‖((falseThetaWSeries k).coeff n : 𝕜) * q ^ n‖) ≤ C * ‖q‖ ^ k :=
  ⟨(1 : ℕ) * (1 - ‖q‖)⁻¹, by positivity, fun k ↦
    (summable_and_tsum_norm_le_of_dvd (X_pow_dvd_falseThetaWSeries k)
      (coeff_falseThetaWSeries_natAbs_le k) hq).2⟩

private lemma hasSum_monomial_alternating {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {e : ℕ → ℕ} (he_le : ∀ n, n ≤ e n) {q : 𝕜} (hq : ‖q‖ < 1) :
    let G : ℤ⟦X⟧ := PowerSeries.mk fun m ↦
      ∑ n ∈ Finset.range (m + 1), if e n = m then (-1 : ℤ) ^ n else 0
    HasSum (fun m : ℕ ↦ (G.coeff m : 𝕜) * q ^ m) (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ e n) := by
  intro G
  let f : ℕ → ℤ⟦X⟧ := fun n ↦ (-1 : ℤ⟦X⟧) ^ n * (PowerSeries.X : ℤ⟦X⟧) ^ e n
  have hcoeff_f : ∀ n m : ℕ, (f n).coeff m = if e n = m then (-1 : ℤ) ^ n else 0 := by
    intro n m
    dsimp only [f]
    have hc : PowerSeries.C ((-1 : ℤ) ^ n) = (-1 : ℤ⟦X⟧) ^ n := by simp
    rw [← hc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : e n = m
    · subst h; simp
    · have hm : m ≠ e n := Ne.symm h
      simp [h, hm]
  have hfg : ∀ m : ℕ, ∃ B : ℕ,
      (∀ n, B ≤ n → (f n).coeff m = 0) ∧
        (∑ n ∈ Finset.range B, (f n).coeff m) = G.coeff m := fun m ↦ by
    refine ⟨m + 1, fun n hn ↦ ?_, ?_⟩
    · have hne : e n ≠ m := by linarith [he_le n]
      simp [hcoeff_f, hne]
    · simp only [G, PowerSeries.coeff_mk]
      exact Finset.sum_congr rfl fun n _ ↦ hcoeff_f n m
  have hrow_eval : ∀ n : ℕ, HasSum (fun m : ℕ ↦ ((f n).coeff m : 𝕜) * q ^ m)
      ((-1 : 𝕜) ^ n * q ^ e n) := fun n ↦ by
    have hs := hasSum_single (f := fun m : ℕ ↦ ((f n).coeff m : 𝕜) * q ^ m) (e n) fun m hm ↦ by
      have hne : e n ≠ m := Ne.symm hm
      simp [hcoeff_f, hne]
    simpa [hcoeff_f] using hs
  have hsum : Summable fun p : ℕ × ℕ ↦ ‖((f p.1).coeff p.2 : 𝕜) * q ^ p.2‖ := by
    have hrow_norm : ∀ n : ℕ, HasSum (fun m : ℕ ↦ ‖((f n).coeff m : 𝕜) * q ^ m‖)
        (‖q‖ ^ e n) := fun n ↦ by
      have hs := hasSum_single (f := fun m : ℕ ↦ ‖((f n).coeff m : 𝕜) * q ^ m‖) (e n) fun m hm ↦ by
        have hne : e n ≠ m := Ne.symm hm
        simp [hcoeff_f, hne]
      simpa [hcoeff_f] using hs
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun n ↦ (hrow_norm n).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n ↦ by rw [(hrow_norm n).tsum_eq]; positivity)
      (fun n ↦ ?_) (summable_geometric_of_lt_one (norm_nonneg q) hq)
    rw [(hrow_norm n).tsum_eq]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he_le n)
  obtain ⟨_, hg_sum, hrow⟩ := hasSum_eval_intPowerSeries hfg hsum
  have hrow' : HasSum (fun n : ℕ ↦ (-1 : 𝕜) ^ n * q ^ e n)
      (∑' m : ℕ, (G.coeff m : 𝕜) * q ^ m) :=
    hrow.congr_fun fun n ↦ (hrow_eval n).tsum_eq.symm
  have heq : (∑' m : ℕ, (G.coeff m : 𝕜) * q ^ m) = ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ e n :=
    hrow'.tsum_eq.symm
  exact heq ▸ hg_sum.hasSum

/-- Analytic `HasSum` evaluation of `falseThetaVSeries k` at $q$ (`\mathbb{N}`-indexed form) over
any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_falseThetaVSeries_nat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((falseThetaVSeries k).coeff n : 𝕜) * q ^ n)
      (-1 + (1 + q ^ k) *
        ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2)) := by
  set S : 𝕜 := ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2)
  have hcore : HasSum (fun n : ℕ ↦ ((falseThetaVCore k).coeff n : 𝕜) * q ^ n) S :=
    hasSum_monomial_alternating (le_triShift k) hq
  have hone : HasSum (fun n : ℕ ↦ (((1 : ℤ⟦X⟧).coeff n : 𝕜) * q ^ n)) (1 : 𝕜) := by
    have hs := hasSum_single (f := fun n : ℕ ↦ (((1 : ℤ⟦X⟧).coeff n : 𝕜) * q ^ n)) (0 : ℕ)
      fun n hn ↦ by
        rcases n with _ | n
        · exact absurd rfl hn
        · simp
    simpa using hs
  have hsub : HasSum (fun n : ℕ ↦ (((falseThetaVCore k - 1).coeff n : 𝕜) * q ^ n)) (S - 1) :=
    (hcore.sub hone).congr_fun fun n ↦ by rw [map_sub, Int.cast_sub, sub_mul]
  have hshift : HasSum
      (fun n : ℕ ↦ ((((PowerSeries.X : ℤ⟦X⟧) ^ k * falseThetaVCore k).coeff n : 𝕜) * q ^ n))
      (q ^ k * S) := by
    rw [← hasSum_nat_add_iff' k]
    have hinit : (∑ i ∈ Finset.range k,
        ((((PowerSeries.X : ℤ⟦X⟧) ^ k * falseThetaVCore k).coeff i : 𝕜) * q ^ i)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot : ¬ k ≤ i := not_le.mpr (Finset.mem_range.mp hi)
        simp [PowerSeries.coeff_X_pow_mul', hnot]
    rw [hinit, sub_zero]
    refine (hcore.mul_left (q ^ k)).congr_fun fun d ↦ ?_
    simp only [PowerSeries.coeff_X_pow_mul', Nat.le_add_left k d, ↓reduceIte, Nat.add_sub_cancel,
      pow_add]
    ring
  have htot : HasSum (fun n : ℕ ↦ ((falseThetaVSeries k).coeff n : 𝕜) * q ^ n)
      ((S - 1) + q ^ k * S) :=
    (hsub.add hshift).congr_fun fun n ↦ by
      rw [falseThetaVSeries_eq_add_mul_core, map_add, Int.cast_add, add_mul]
  rwa [show (S - 1) + q ^ k * S = -1 + (1 + q ^ k) * S by ring] at htot

/-- Analytic `HasSum` evaluation of `falseThetaVSeries k` at $q$ over any complete normed field `𝕜`
with $\lVert q \rVert < 1$, evaluating to the subtype-indexed false-theta series. -/
theorem hasSum_falseThetaVSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((falseThetaVSeries k).coeff n : 𝕜) * q ^ n)
      (-1 + (1 + q ^ k) *
        ∑' j : {j : ℕ // k ≤ j},
          (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) / 2 - k * (k + 1) / 2)) := by
  have h := hasSum_falseThetaVSeries_nat k hq
  rwa [← (equivSubtypeGe k).tsum_eq, show (∑' n : ℕ,
      (-1 : 𝕜) ^ ((equivSubtypeGe k n : ℕ) - k) *
        q ^ ((equivSubtypeGe k n : ℕ) * ((equivSubtypeGe k n : ℕ) + 1) / 2 - k * (k + 1) / 2)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) / 2 - k * (k + 1) / 2) by
    simp [equivSubtypeGe]]

/-- Analytic `HasSum` evaluation of `falseThetaWSeries k` at $q$ (`\mathbb{N}`-indexed form) over
any complete normed field `𝕜` with $\lVert q \rVert < 1$. -/
theorem hasSum_falseThetaWSeries_nat {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((falseThetaWSeries k).coeff n : 𝕜) * q ^ n)
      (∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) - k ^ 2)) :=
  hasSum_monomial_alternating (fun n ↦ by rw [pronicShift_eq]; nlinarith) hq

/-- Analytic `HasSum` evaluation of `falseThetaWSeries k` at $q$ over any complete normed field `𝕜`
with $\lVert q \rVert < 1$, evaluating to the subtype-indexed false-theta series. -/
theorem hasSum_falseThetaWSeries {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (k : ℕ)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ ((falseThetaWSeries k).coeff n : 𝕜) * q ^ n)
      (∑' j : {j : ℕ // k ≤ j},
        (-1 : 𝕜) ^ ((j : ℕ) - k) * q ^ ((j : ℕ) * ((j : ℕ) + 1) - k ^ 2)) := by
  have h := hasSum_falseThetaWSeries_nat k hq
  rwa [← (equivSubtypeGe k).tsum_eq, show (∑' n : ℕ,
      (-1 : 𝕜) ^ ((equivSubtypeGe k n : ℕ) - k) *
        q ^ ((equivSubtypeGe k n : ℕ) * ((equivSubtypeGe k n : ℕ) + 1) - k ^ 2)) =
      ∑' n : ℕ, (-1 : 𝕜) ^ n * q ^ ((n + k) * (n + k + 1) - k ^ 2) by
    simp [equivSubtypeGe]]

end FormalFalseTheta

end Papers.arxiv_2512_00978
