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

public import Papers.arxiv_2505_00974.GibbsDecoder

/-!
# Conditionally Typical BSC Sequences, Lemma 3, and Lemma 4 Bottleneck Construction

This module formalizes Section III (conditionally $\varepsilon$-typical received sequences
$\mathcal{T}_\varepsilon^{(n)}(Y \mid \mathbf{x})$ for $\mathrm{BSC}(p)$) and Section IV
(`\label{sec:pf_main}`, **Lemma 3** `\label{lem3}`, **Lemma 4** `\label{lem4}`, and their
finite-$m$ slow-mixing combination) of `arXiv:2505.00974v1`, together with formal counterexamples
showing why Lemma 4 requires $r \ge 1$.

## Main declarations

* `Papers.«arxiv-2505.00974».bscCondTypicalSet`,
  `Papers.«arxiv-2505.00974».bscQuantileExp`,
  `Papers.«arxiv-2505.00974».mem_bscCondTypicalSet_half_of_hammingDist_eq`: conditionally
  $\varepsilon$-typical sets, $q = \lceil \log_2(1/p) \rceil$, and dyadic sandwich.
* `Papers.«arxiv-2505.00974».gibbsHammingDelta`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbs_bscPosterior_ge_of_delta_ge`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbs_bscPosterior_ge_exp_of_delta_ge`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbs_rm_ge_of_delta_ge`,
  `Papers.«arxiv-2505.00974».lemma3_gibbs_rm_asymptotic_mixing`,
  `Papers.«arxiv-2505.00974».lemma3_gibbs_rm_literal_of_ge_one`: **Lemma 3** (exact finite-$m$,
  repaired asymptotic $\exp(\Omega(f(n)))$, and literal $\Omega(e^{f(n)})$ under
  $c \log((1 - p)/p) \ge 1$).
* `Papers.«arxiv-2505.00974».rmInitialFinset`,
  `Papers.«arxiv-2505.00974».rmHardReceivedVec`,
  `Papers.«arxiv-2505.00974».rmHardCodewordVec`,
  `Papers.«arxiv-2505.00974».hammingDist_rmHardCodewordVec_rmHardReceivedVec`,
  `Papers.«arxiv-2505.00974».bscPosterior_rmHardReceivedVec_zero_le_half`,
  `Papers.«arxiv-2505.00974».hammingNorm_add_two_pow_le_hammingNorm_rmHardReceivedVec_add_row`,
  `Papers.«arxiv-2505.00974».hammingMinDist_div_two_pow_eq`,
  `Papers.«arxiv-2505.00974».lemma4_rm_bottleneck_sequence`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbs_rmHardReceivedVec_ge`: **Lemma 4** and the
  finite-$m$ slow-mixing lower bound.
* `Papers.«arxiv-2505.00974».not_lemma3_literal`,
  `Papers.«arxiv-2505.00974».not_exists_rm_zero_bottleneck`,
  `Papers.«arxiv-2505.00974».tvMixingTime_gibbs_rm_zero_le_one`: formal counterexamples to literal
  Lemma 3 and to Lemma 4 at $r = 0$.

## Source correspondence

* `main.tex` (Section III, lines 295–298; Section IV
  `\label{sec:pf_main}`, Lemma 3 `\label{lem3}`, Lemma 4 `\label{lem4}`, lines 319–455).

## Formalization notes

* Lemma 3 (`\label{lem3}`, `main.tex` lines 327–334) states $\delta_i(\mathbf{m}) = \Omega(f(n))
  \implies T_{\mathrm{mix}} = \Omega(e^{f(n)})$, which is false as stated because scaling $f$
  preserves $\Omega(f)$ while changing the exponent (`not_lemma3_literal`); the true conclusion is
  $T_{\mathrm{mix}} = \exp(\Omega(f(n)))$ (`lemma3_gibbs_rm_asymptotic_mixing`), recovering literal
  $\Omega(e^{f(n)})$ when $c \log((1 - p)/p) \ge 1$ (`lemma3_gibbs_rm_literal_of_ge_one`).
* Lemma 4 (`\label{lem4}`, `main.tex` line 338) omits the hypothesis $r \ge 1$ used in the proof
  (`main.tex` line 396); for $r = 0$, conclusions (2) and (3) are mutually inconsistent
  (`not_exists_rm_zero_bottleneck`) and $T_{\mathrm{mix}} \le 1$
  (`tvMixingTime_gibbs_rm_zero_le_one`). See `Papers/arxiv-2505.00974/README.md`
  (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00974

open Filter Finset Matrix ProbabilityTheory TauCeti
open scoped BigOperators

/-! ### 1. Conditionally $\varepsilon$-Typical Set and BSC Quantile Exponent $q$ -/

section BSCTypicalSet

/-- The set $\mathcal{T}_\varepsilon^{(n)}(Y \mid \mathbf{x})$ of conditionally
$\varepsilon$-typical received sequences $\mathbf{y} \in \mathbb{F}_2^N$ for a Binary Symmetric
Channel $\mathrm{BSC}(p)$ given transmitted sequence $\mathbf{x} \in \mathbb{F}_2^N$:
$\mathcal{T}_\varepsilon^{(n)}(Y \mid \mathbf{x}) =
\{\mathbf{y} : |N| p (1 - \varepsilon) \le d_H(\mathbf{x}, \mathbf{y})
\le |N| p (1 + \varepsilon)\}$. -/
def bscCondTypicalSet {N : Type*} [Fintype N] (p ε : ℝ) (x : N → ZMod 2) : Set (N → ZMod 2) :=
  {y | (Fintype.card N : ℝ) * p * (1 - ε) ≤ (hammingDist x y : ℝ) ∧
    (hammingDist x y : ℝ) ≤ (Fintype.card N : ℝ) * p * (1 + ε)}

/-- Definitional formula for `bscCondTypicalSet`. -/
theorem bscCondTypicalSet_def {N : Type*} [Fintype N] (p ε : ℝ) (x : N → ZMod 2) :
    bscCondTypicalSet p ε x =
      {y | (Fintype.card N : ℝ) * p * (1 - ε) ≤ (hammingDist x y : ℝ) ∧
        (hammingDist x y : ℝ) ≤ (Fintype.card N : ℝ) * p * (1 + ε)} :=
  by rfl

/-- Membership characterization for `bscCondTypicalSet`. -/
@[simp, grind =]
theorem mem_bscCondTypicalSet_iff {N : Type*} [Fintype N] {p ε : ℝ} {x y : N → ZMod 2} :
    y ∈ bscCondTypicalSet p ε x ↔
      (Fintype.card N : ℝ) * p * (1 - ε) ≤ (hammingDist x y : ℝ) ∧
        (hammingDist x y : ℝ) ≤ (Fintype.card N : ℝ) * p * (1 + ε) :=
  by exact Iff.rfl

/-- The Binary Symmetric Channel quantile exponent $q = \lceil \log_2(1 / p) \rceil$. -/
def bscQuantileExp (p : ℝ) : ℕ :=
  ⌈Real.logb 2 (1 / p)⌉₊

/-- Definitional formula for `bscQuantileExp`. -/
theorem bscQuantileExp_def (p : ℝ) :
    bscQuantileExp p = ⌈Real.logb 2 (1 / p)⌉₊ :=
  by rfl

/-- For crossover probability $0 < p < 1/2$, $\log_2(1 / p) > 1$. -/
theorem one_lt_logb_two_one_div {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    1 < Real.logb 2 (1 / p) := by
  have h2 : (2 : ℝ) < 1 / p := by
    rw [lt_div_iff₀ hp0]
    linarith
  have hself : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  calc (1 : ℝ) = Real.logb 2 2 := hself.symm
    _ < Real.logb 2 (1 / p) := Real.logb_lt_logb (by norm_num) (by norm_num) h2

/-- For crossover probability $0 < p < 1/2$, the quantile exponent
$q = \lceil \log_2(1 / p) \rceil$ satisfies $q \ge 2$. -/
theorem two_le_bscQuantileExp {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    2 ≤ bscQuantileExp p := by
  rw [bscQuantileExp_def]
  have hlt : (1 : ℕ) < ⌈Real.logb 2 (1 / p)⌉₊ := by
    rw [Nat.lt_ceil]
    exact_mod_cast one_lt_logb_two_one_div hp0 hp
  omega

/-- Lower dyadic sandwich bound (`main.tex` line 446): for $0 < p < 1/2$,
$\frac{1}{2} p \le 2^{-\lceil \log_2(1 / p) \rceil}$. -/
theorem half_mul_le_one_div_two_pow_bscQuantileExp {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    (1 / 2 : ℝ) * p ≤ 1 / (2 : ℝ) ^ bscQuantileExp p := by
  have hlog_pos : 0 < Real.logb 2 (1 / p) :=
    zero_lt_one.trans (one_lt_logb_two_one_div hp0 hp)
  have hceil_lt : (bscQuantileExp p : ℝ) < Real.logb 2 (1 / p) + 1 := by
    rw [bscQuantileExp_def]
    exact Nat.ceil_lt_add_one hlog_pos.le
  have hrpow : (2 : ℝ) ^ bscQuantileExp p ≤ 2 / p := by
    calc (2 : ℝ) ^ bscQuantileExp p
        = (2 : ℝ) ^ (bscQuantileExp p : ℝ) := (Real.rpow_natCast 2 _).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 (1 / p) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_lt.le
      _ = (2 : ℝ) ^ Real.logb 2 (1 / p) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add (by norm_num) _ _
      _ = (1 / p) * 2 := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hp0), Real.rpow_one]
      _ = 2 / p := by ring
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ bscQuantileExp p := by positivity
  rw [le_div_iff₀ hpow_pos]
  have hmul := mul_le_mul_of_nonneg_left hrpow (show (0 : ℝ) ≤ (1 / 2 : ℝ) * p by positivity)
  calc (1 / 2 : ℝ) * p * (2 : ℝ) ^ bscQuantileExp p
      ≤ (1 / 2 : ℝ) * p * (2 / p) := hmul
    _ = 1 := by field_simp

/-- Upper dyadic bound: for $0 < p$, $2^{-\lceil \log_2(1 / p) \rceil} \le p$. -/
theorem one_div_two_pow_bscQuantileExp_le_self {p : ℝ} (hp0 : 0 < p) :
    1 / (2 : ℝ) ^ bscQuantileExp p ≤ p := by
  have hle : Real.logb 2 (1 / p) ≤ (bscQuantileExp p : ℝ) := by
    rw [bscQuantileExp_def]
    exact Nat.le_ceil _
  have hrpow : 1 / p ≤ (2 : ℝ) ^ bscQuantileExp p := by
    calc 1 / p
        = (2 : ℝ) ^ Real.logb 2 (1 / p) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hp0)).symm
      _ ≤ (2 : ℝ) ^ (bscQuantileExp p : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      _ = (2 : ℝ) ^ bscQuantileExp p := Real.rpow_natCast 2 _
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ bscQuantileExp p := by positivity
  rw [div_le_iff₀ hpow_pos]
  have hmul := mul_le_mul_of_nonneg_left hrpow hp0.le
  calc 1 = p * (1 / p) := (mul_one_div_cancel hp0.ne').symm
    _ ≤ p * (2 : ℝ) ^ bscQuantileExp p := hmul

/-- Upper dyadic sandwich bound (`main.tex` line 446): for $0 < p$,
$2^{-\lceil \log_2(1 / p) \rceil} \le \frac{3}{2} p$. -/
theorem one_div_two_pow_bscQuantileExp_le_three_halves_mul {p : ℝ} (hp0 : 0 < p) :
    1 / (2 : ℝ) ^ bscQuantileExp p ≤ (3 / 2 : ℝ) * p :=
  (one_div_two_pow_bscQuantileExp_le_self hp0).trans (by linarith)

/-- If $0 < p < 1/2$, $q = \lceil \log_2(1 / p) \rceil \le m$, and
$d_H(\mathbf{c}, \mathbf{y}) = 2^{m - q}$ on $\mathbb{F}_2^m$, then
$\mathbf{y} \in \mathcal{T}_{1/2}^{(2^m)}(Y \mid \mathbf{c})$ (`main.tex` lines 446–448). -/
theorem mem_bscCondTypicalSet_half_of_hammingDist_eq {m : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) (hqm : bscQuantileExp p ≤ m) {c y : (Fin m → ZMod 2) → ZMod 2}
    (hd : hammingDist c y = 2 ^ (m - bscQuantileExp p)) :
    y ∈ bscCondTypicalSet p (1 / 2) c := by
  rw [mem_bscCondTypicalSet_iff, hd, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_split :
      ((2 : ℝ) ^ (m - bscQuantileExp p)) =
        (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ bscQuantileExp p) := by
    have hq_ne : (2 : ℝ) ^ bscQuantileExp p ≠ 0 := by positivity
    rw [mul_one_div, eq_div_iff hq_ne, ← pow_add, Nat.sub_add_cancel hqm]
  rw [hpow_split]
  have hlow := half_mul_le_one_div_two_pow_bscQuantileExp hp0 hp
  have hhigh := one_div_two_pow_bscQuantileExp_le_three_halves_mul hp0
  have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  constructor
  · calc (2 : ℝ) ^ m * p * (1 - 1 / 2)
        = (2 : ℝ) ^ m * ((1 / 2 : ℝ) * p) := by ring
      _ ≤ (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ bscQuantileExp p) :=
          mul_le_mul_of_nonneg_left hlow h2m
  · calc (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ bscQuantileExp p)
        ≤ (2 : ℝ) ^ m * ((3 / 2 : ℝ) * p) :=
          mul_le_mul_of_nonneg_left hhigh h2m
      _ = (2 : ℝ) ^ m * p * (1 + 1 / 2) := by ring

end BSCTypicalSet

/-! ### 2. Lemma 3: Single-Flip Hamming Increment and Bottleneck Mixing Bound -/

section Lemma3

variable {K N : Type*} [Fintype K] [DecidableEq K] [Fintype N]

/-- The single-coordinate flip Hamming distance increment
$\delta_i(\mathbf{m}) := d_H(\mathbf{m}^{\oplus i} G, \mathbf{y}) - d_H(\mathbf{m} G, \mathbf{y})$
(`main.tex` line 331). -/
def gibbsHammingDelta (G : Matrix K N (ZMod 2)) (y : N → ZMod 2) (msg : K → ZMod 2)
    (i : K) : ℤ :=
  (hammingDist (flipCoord msg i ᵥ* G) y : ℤ) - (hammingDist (msg ᵥ* G) y : ℤ)

/-- Definitional formula for `gibbsHammingDelta`. -/
theorem gibbsHammingDelta_def (G : Matrix K N (ZMod 2)) (y : N → ZMod 2) (msg : K → ZMod 2)
    (i : K) :
    gibbsHammingDelta G y msg i =
      (hammingDist (flipCoord msg i ᵥ* G) y : ℤ) - (hammingDist (msg ᵥ* G) y : ℤ) :=
  by rfl

/-- Over $\mathbb{F}_2$, the Hamming distance from the zero vector to $\mathbf{y}$ equals the
Hamming weight `hammingNorm y`. -/
private lemma hammingDist_zero_left_zmod_two (y : N → ZMod 2) :
    hammingDist (0 : N → ZMod 2) y = hammingNorm y := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub', sub_zero]

/-- Over $\mathbb{F}_2$, the Hamming distance $d_H(\mathbf{x}, \mathbf{y})$ equals the Hamming
weight $\mathrm{wt}(\mathbf{y} + \mathbf{x})$. -/
private lemma hammingDist_eq_hammingNorm_add_zmod_two (x y : N → ZMod 2) :
    hammingDist x y = hammingNorm (y + x) := by
  rw [TauCeti.hammingDist_eq_hammingNorm_sub']
  have hchar : ∀ a b : ZMod 2, b - a = b + a := by decide
  have hsub : y - x = y + x := by
    ext j
    exact hchar (x j) (y j)
  rw [hsub]

/-- At the all-zero message $\mathbf{0}$, the Hamming distance increment
$\delta_i(\mathbf{0})$ equals $\mathrm{wt}(\mathbf{y} + \mathbf{g}_i) - \mathrm{wt}(\mathbf{y})$,
where $\mathbf{g}_i$ is the $i$-th row of $G$. -/
theorem gibbsHammingDelta_zero (G : Matrix K N (ZMod 2)) (y : N → ZMod 2) (i : K) :
    gibbsHammingDelta G y 0 i =
      (hammingNorm (y + G.row i) : ℤ) - (hammingNorm y : ℤ) := by
  rw [gibbsHammingDelta_def, flipCoord_vecMul, zero_vecMul, zero_add,
    hammingDist_eq_hammingNorm_add_zmod_two, hammingDist_zero_left_zmod_two]
  rfl

/-- Posterior ratio under a single-coordinate bit flip (`main.tex` line 369): for $0 < p < 1$,
$\frac{\mu(\mathbf{m}^{\oplus i})}{\mu(\mathbf{m})} = \theta^{\delta_i(\mathbf{m})}$. -/
theorem bscPosterior_flipCoord_div_self (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (y : N → ZMod 2) (msg : K → ZMod 2) (i : K) :
    bscPosterior G p y (flipCoord msg i) / bscPosterior G p y msg =
      bscTheta p ^ gibbsHammingDelta G y msg i :=
  bscPosterior_div_bscPosterior G hp0 hp1 y (flipCoord msg i) msg

/-- Escape probability bound for the Gibbs decoder on the BSC posterior (`main.tex` line 371):
$1 - P(\mathbf{m} \to \mathbf{m}) \le
\frac{1}{|K|} \sum_{i \in K} \theta^{\delta_i(\mathbf{m})}$. -/
theorem one_sub_gibbsTransitionMatrix_bscPosterior_self_le (G : Matrix K N (ZMod 2)) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (y : N → ZMod 2) (msg : K → ZMod 2) :
    1 - gibbsTransitionMatrix (bscPosterior G p y) msg msg ≤
      (1 / (Fintype.card K : ℝ)) * ∑ i : K, bscTheta p ^ gibbsHammingDelta G y msg i := by
  refine (one_sub_gibbsTransitionMatrix_self_le (bscPosterior_pos G hp0 hp1 y) msg).trans ?_
  simp_rw [bscPosterior_flipCoord_div_self G hp0 hp1 y msg]
  exact le_rfl

/-- If $0 < p < 1/2$ and $\delta_i(\mathbf{m}) \ge B$ for every coordinate $i \in K$, then the
escape probability from $\mathbf{m}$ under the Gibbs decoder is at most $\theta^B$. -/
theorem one_sub_gibbsTransitionMatrix_bscPosterior_self_le_zpow [Nonempty K]
    (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (y : N → ZMod 2) (msg : K → ZMod 2) {B : ℤ}
    (hB : ∀ i : K, B ≤ gibbsHammingDelta G y msg i) :
    1 - gibbsTransitionMatrix (bscPosterior G p y) msg msg ≤ bscTheta p ^ B := by
  have hp1 : p < 1 := by linarith
  have hθ0 : 0 < bscTheta p := bscTheta_pos hp0 hp1
  have hθ1 : bscTheta p ≤ 1 := (bscTheta_lt_one hp).le
  have hcard : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 1 - gibbsTransitionMatrix (bscPosterior G p y) msg msg
      ≤ (1 / (Fintype.card K : ℝ)) * ∑ i : K, bscTheta p ^ gibbsHammingDelta G y msg i :=
        one_sub_gibbsTransitionMatrix_bscPosterior_self_le G hp0 hp1 y msg
    _ ≤ (1 / (Fintype.card K : ℝ)) * ∑ _i : K, bscTheta p ^ B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact zpow_le_zpow_right_of_le_one₀ hθ0 hθ1 (hB i)
    _ = bscTheta p ^ B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
           one_div_mul_cancel hcard, one_mul]

/-- **Lemma 3 (`\label{lem3}`, integer exponent form)**: for any binary linear code with generator
matrix $G$, received vector $\mathbf{y} \in \mathbb{F}_2^N$, crossover probability $0 < p < 1/2$,
and message $\mathbf{m} \in \mathbb{F}_2^K$ with posterior probability $\mu(\mathbf{m}) \le 1/2$
and $\delta_i(\mathbf{m}) \ge B$ for all $i \in K$, the mixing time of the Gibbs decoder satisfies
$T_{\mathrm{mix}} \ge \frac{1}{4} \theta^{-B}$. -/
theorem tvMixingTime_gibbs_bscPosterior_ge_of_delta_ge [Nonempty K]
    (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (y : N → ZMod 2) {msg : K → ZMod 2} (hmsg : bscPosterior G p y msg ≤ 1 / 2)
    {B : ℤ} (hB : ∀ i : K, B ≤ gibbsHammingDelta G y msg i) :
    (1 / 4 : ℝ) * bscTheta p ^ (-B) ≤
      (tvMixingTime (gibbsTransitionMatrix (bscPosterior G p y)) (bscPosterior G p y) : ℝ) := by
  have hp1 : p < 1 := by linarith
  set μ := bscPosterior G p y
  have hμ_prob : IsProbDist μ := isProbDist_bscPosterior G hp0 hp1 y
  have hμ_pos : ∀ m, 0 < μ m := bscPosterior_pos G hp0 hp1 y
  have hmix := tvMixingTime_gibbsTransitionMatrix_ge_of_le_half hμ_prob hμ_pos hmsg
  have hesc_le := one_sub_gibbsTransitionMatrix_bscPosterior_self_le_zpow G hp0 hp y msg hB
  have hesc_pos : 0 < 1 - gibbsTransitionMatrix μ msg msg := by
    rw [gibbsTransitionMatrix_self, sub_sub_cancel]
    exact Finset.sum_pos (fun i _ ↦ gibbsTransitionMatrix_flipCoord_pos hμ_pos msg i)
      Finset.univ_nonempty
  have hθ_pos : 0 < bscTheta p := bscTheta_pos hp0 hp1
  calc (1 / 4 : ℝ) * bscTheta p ^ (-B)
      = 1 / (4 * bscTheta p ^ B) := by
        rw [_root_.zpow_neg, inv_eq_one_div, one_div_mul_one_div]
    _ ≤ 1 / (4 * (1 - gibbsTransitionMatrix μ msg msg)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ (tvMixingTime (gibbsTransitionMatrix μ) μ : ℝ) := hmix

/-- **Lemma 3 (`\label{lem3}`, exponential form)**: if $0 < p < 1/2$, $\mu(\mathbf{m}) \le 1/2$,
and $\delta_i(\mathbf{m}) \ge B$ for all $i \in K$ with $B \in \mathbb{N}$, then the Gibbs decoder
mixing time satisfies
$T_{\mathrm{mix}} \ge \frac{1}{4} (\frac{1 - p}{p})^B =
\frac{1}{4} \exp(\log(\frac{1 - p}{p}) \cdot B)$. -/
theorem tvMixingTime_gibbs_bscPosterior_ge_exp_of_delta_ge [Nonempty K]
    (G : Matrix K N (ZMod 2)) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (y : N → ZMod 2) {msg : K → ZMod 2} (hmsg : bscPosterior G p y msg ≤ 1 / 2)
    {B : ℕ} (hB : ∀ i : K, (B : ℤ) ≤ gibbsHammingDelta G y msg i) :
    (1 / 4 : ℝ) * ((1 - p) / p) ^ B ≤
        (tvMixingTime (gibbsTransitionMatrix (bscPosterior G p y)) (bscPosterior G p y) : ℝ) ∧
      (1 / 4 : ℝ) * Real.exp (Real.log ((1 - p) / p) * (B : ℝ)) ≤
        (tvMixingTime (gibbsTransitionMatrix (bscPosterior G p y)) (bscPosterior G p y) : ℝ) := by
  have h1 := tvMixingTime_gibbs_bscPosterior_ge_of_delta_ge G hp0 hp y hmsg hB
  have hpow : bscTheta p ^ (-(B : ℤ)) = ((1 - p) / p) ^ B := by
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, bscTheta_def, inv_div]
  rw [hpow] at h1
  have hratio_pos : 0 < (1 - p) / p := div_pos (by linarith) hp0
  have hexp : Real.exp (Real.log ((1 - p) / p) * (B : ℝ)) = ((1 - p) / p) ^ B := by
    rw [← Real.rpow_def_of_pos hratio_pos, Real.rpow_natCast]
  exact ⟨h1, by rwa [hexp]⟩

/-- **Lemma 3 specialized to Reed–Muller codes $\mathrm{RM}(r, m)$ (`\label{lem3}`,
`main.tex` lines 327–334)**: for `G = rmGeneratorMatrix r m`, any received word
$\mathbf{y} \in \mathbb{F}_2^{2^m}$, $0 < p < 1/2$, and message $\mathbf{m}$ with
$\mu(\mathbf{m}) \le 1/2$ and $\delta_S(\mathbf{m}) \ge B$ for every monomial row $S$,
$T_{\mathrm{mix}} \ge \frac{1}{4} (\frac{1 - p}{p})^B =
\frac{1}{4} \exp(\log(\frac{1 - p}{p}) \cdot B)$. -/
theorem tvMixingTime_gibbs_rm_ge_of_delta_ge (r m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (y : (Fin m → ZMod 2) → ZMod 2)
    {msg : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} → ZMod 2}
    (hmsg : bscPosterior (rmGeneratorMatrix r m) p y msg ≤ 1 / 2) {B : ℕ}
    (hB : ∀ S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m},
      (B : ℤ) ≤ gibbsHammingDelta (rmGeneratorMatrix r m) y msg S) :
    (1 / 4 : ℝ) * ((1 - p) / p) ^ B ≤
        (tvMixingTime
          (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix r m) p y))
          (bscPosterior (rmGeneratorMatrix r m) p y) : ℝ) ∧
      (1 / 4 : ℝ) * Real.exp (Real.log ((1 - p) / p) * (B : ℝ)) ≤
        (tvMixingTime
          (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix r m) p y))
          (bscPosterior (rmGeneratorMatrix r m) p y) : ℝ) := by
  have : Nonempty {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} := ⟨⟨∅, by simp⟩⟩
  exact tvMixingTime_gibbs_bscPosterior_ge_exp_of_delta_ge
    (rmGeneratorMatrix r m) hp0 hp y hmsg hB

/-- **Asymptotic form of Lemma 3 (`\label{lem3}`, `main.tex` lines 327–334)**: for a sequence of
Reed–Muller codes $\mathrm{RM}(r_j, m_j)$, received words $\mathbf{y}_j$, messages $\mathbf{m}_j$,
and a real barrier function $f(n)$ with $f(2^{m_j}) \ge 0$, if eventually $\mu_j(\mathbf{m}_j) \le
1/2$ and $\delta_S(\mathbf{m}_j) \ge c \cdot f(2^{m_j})$ for all rows $S$ with $c > 0$, then
eventually $T_{\mathrm{mix}} \ge \frac{1}{4} \exp(c \log(\frac{1 - p}{p}) \cdot f(2^{m_j}))$
(and hence $T_{\mathrm{mix}} \ge \frac{1}{4} \exp(f(2^{m_j}))$ whenever
$c \log(\frac{1 - p}{p}) \ge 1$). -/
theorem lemma3_gibbs_rm_asymptotic_mixing {p c : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (r m : ℕ → ℕ) (f : ℕ → ℝ)
    (y : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2)
    (msg : (j : ℕ) → {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2)
    (hmsg : ∀ᶠ j in Filter.atTop,
      bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j) (msg j) ≤ 1 / 2)
    (hdelta : ∀ᶠ j in Filter.atTop,
      ∀ S : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)},
        c * f (2 ^ m j) ≤ (gibbsHammingDelta (rmGeneratorMatrix (r j) (m j)) (y j) (msg j) S : ℝ)) :
    ∀ᶠ j in Filter.atTop,
      (1 / 4 : ℝ) * Real.exp (Real.log ((1 - p) / p) * (c * f (2 ^ m j))) ≤
        (tvMixingTime
          (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j)))
          (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j)) : ℝ) := by
  have hp1 : p < 1 := by linarith
  have hθ0 : 0 < bscTheta p := bscTheta_pos hp0 hp1
  have hθ1 : bscTheta p < 1 := bscTheta_lt_one hp
  have hlog_pos : 0 < Real.log ((1 - p) / p) := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  refine (hmsg.and hdelta).mono ?_
  rintro j ⟨hmj, hdj⟩
  have : Nonempty {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} :=
    ⟨⟨∅, by simp⟩⟩
  set G := rmGeneratorMatrix (r j) (m j)
  set μ := bscPosterior G p (y j)
  have hμ_prob : IsProbDist μ := isProbDist_bscPosterior G hp0 hp1 (y j)
  have hμ_pos : ∀ x, 0 < μ x := bscPosterior_pos G hp0 hp1 (y j)
  have hmix := tvMixingTime_gibbsTransitionMatrix_ge_of_le_half hμ_prob hμ_pos hmj
  have hesc_pos : 0 < 1 - gibbsTransitionMatrix μ (msg j) (msg j) := by
    rw [gibbsTransitionMatrix_self, sub_sub_cancel]
    exact Finset.sum_pos (fun S _ ↦ gibbsTransitionMatrix_flipCoord_pos hμ_pos (msg j) S)
      Finset.univ_nonempty
  have hcard :
      (Fintype.card {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htheta_eq : Real.log (bscTheta p) = -Real.log ((1 - p) / p) := by
    rw [bscTheta_def, ← Real.log_inv, inv_div]
  have hesc_le :
      1 - gibbsTransitionMatrix μ (msg j) (msg j) ≤
        Real.exp (-(Real.log ((1 - p) / p) * (c * f (2 ^ m j)))) := by
    calc 1 - gibbsTransitionMatrix μ (msg j) (msg j)
        ≤ (1 / (Fintype.card {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} : ℝ)) *
            ∑ S, bscTheta p ^ gibbsHammingDelta G (y j) (msg j) S :=
          one_sub_gibbsTransitionMatrix_bscPosterior_self_le G hp0 hp1 (y j) (msg j)
      _ ≤ (1 / (Fintype.card {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} : ℝ)) *
            ∑ _S, Real.exp (-(Real.log ((1 - p) / p) * (c * f (2 ^ m j)))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ ?_) (by positivity)
          rw [← Real.rpow_intCast, Real.rpow_def_of_pos hθ0, htheta_eq]
          refine Real.exp_le_exp.mpr ?_
          have hS := hdj S
          nlinarith
      _ = Real.exp (-(Real.log ((1 - p) / p) * (c * f (2 ^ m j)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hcard, one_mul]
  calc (1 / 4 : ℝ) * Real.exp (Real.log ((1 - p) / p) * (c * f (2 ^ m j)))
      = 1 / (4 * Real.exp (-(Real.log ((1 - p) / p) * (c * f (2 ^ m j))))) := by
        rw [Real.exp_neg]
        field_simp
    _ ≤ 1 / (4 * (1 - gibbsTransitionMatrix μ (msg j) (msg j))) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
    _ ≤ (tvMixingTime (gibbsTransitionMatrix μ) μ : ℝ) := hmix

/-- **Lemma 3 literal $\Omega(e^{f(n)})$ regime**: when $c \log((1 - p) / p) \ge 1$ and $f \ge 0$
eventually, `lemma3_gibbs_rm_asymptotic_mixing` yields the literal bound
$T_{\mathrm{mix}} \ge \frac{1}{4} e^{f(n)}$. -/
theorem lemma3_gibbs_rm_literal_of_ge_one {p c : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hc : 1 ≤ c * Real.log ((1 - p) / p))
    (r m : ℕ → ℕ) (f : ℕ → ℝ) (hf : ∀ᶠ j in Filter.atTop, 0 ≤ f (2 ^ m j))
    (y : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2)
    (msg : (j : ℕ) → {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2)
    (hmsg : ∀ᶠ j in Filter.atTop,
      bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j) (msg j) ≤ 1 / 2)
    (hdelta : ∀ᶠ j in Filter.atTop,
      ∀ S : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)},
        c * f (2 ^ m j) ≤ (gibbsHammingDelta (rmGeneratorMatrix (r j) (m j)) (y j) (msg j) S : ℝ)) :
    ∀ᶠ j in Filter.atTop,
      (1 / 4 : ℝ) * Real.exp (f (2 ^ m j)) ≤
        (tvMixingTime
          (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j)))
          (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j)) : ℝ) := by
  have hbase := lemma3_gibbs_rm_asymptotic_mixing hp0 hp r m f y msg hmsg hdelta
  refine (hbase.and hf).mono ?_
  rintro j ⟨hmix, hfj⟩
  refine le_trans ?_ hmix
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  nlinarith

end Lemma3

/-! ### 3. Lemma 4: Explicit Reed–Muller Bottleneck Received Vector Construction -/

section Lemma4

/-- The initial coordinate subset $\{0, 1, \ldots, q - 2\} \subseteq \mathrm{Fin}\,m$ (corresponding
to variables $z_1, \ldots, z_{q-1}$ in $1$-indexed notation in `main.tex` line 392). -/
def rmInitialFinset (q m : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ i.1 < q - 1

/-- Definitional formula for `rmInitialFinset`. -/
theorem rmInitialFinset_def (q m : ℕ) :
    rmInitialFinset q m = Finset.univ.filter fun i : Fin m ↦ i.1 < q - 1 :=
  by rfl

/-- Membership characterization for `rmInitialFinset`. -/
@[simp, grind =]
theorem mem_rmInitialFinset_iff {q m : ℕ} {i : Fin m} :
    i ∈ rmInitialFinset q m ↔ i.1 < q - 1 := by
  simp [rmInitialFinset]

/-- For $1 \le q \le m$, `rmInitialFinset q m` has cardinality $q - 1$. -/
theorem card_rmInitialFinset {q m : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    #(rmInitialFinset q m) = q - 1 := by
  have hle : q - 1 ≤ m := by omega
  have hmap :
      rmInitialFinset q m =
        (Finset.univ : Finset (Fin (q - 1))).map (Fin.castLEEmb hle) := by
    ext i
    simp only [mem_rmInitialFinset_iff, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castLEEmb_apply]
    refine ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact j.2
  rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For $q \le m$ and $1 \le m$, the last coordinate index $m - 1 \in \mathrm{Fin}\,m$ does not
belong to `rmInitialFinset q m`. -/
theorem last_notMem_rmInitialFinset {q m : ℕ} (hm : 1 ≤ m) (hqm : q ≤ m) :
    (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ rmInitialFinset q m := by
  simp only [mem_rmInitialFinset_iff]
  omega

/-- The bottleneck received vector
$\mathbf{y} = \mathrm{Eval}(f_{\mathbf{y}}) \in \mathbb{F}_2^{2^m}$ constructed in Lemma 4
(`main.tex` lines 391–394), where
$f_{\mathbf{y}}(z_1, \ldots, z_m) = (\prod_{i=1}^{q-1} z_i + 1)(z_m + 1)$. -/
def rmHardReceivedVec (q m : ℕ) : (Fin m → ZMod 2) → ZMod 2 :=
  fun z ↦
    (∏ i ∈ rmInitialFinset q m, z i + 1) *
      (if h : 1 ≤ m then z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 0)

/-- Definitional formula for `rmHardReceivedVec`. -/
theorem rmHardReceivedVec_def (q m : ℕ) :
    rmHardReceivedVec q m =
      fun z ↦
        (∏ i ∈ rmInitialFinset q m, z i + 1) *
          (if h : 1 ≤ m then z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 0) := by
  rfl

/-- Pointwise evaluation of `rmHardReceivedVec`. -/
@[simp, grind =]
theorem rmHardReceivedVec_apply (q m : ℕ) (z : Fin m → ZMod 2) :
    rmHardReceivedVec q m z =
      (∏ i ∈ rmInitialFinset q m, z i + 1) *
        (if h : 1 ≤ m then z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 0) := by
  rfl

/-- The companion degree-$1$ Reed–Muller codeword $\mathbf{c} = \mathrm{Eval}(z_m + 1)$ used in the
proof of Lemma 4 (`main.tex` line 396). -/
def rmHardCodewordVec (m : ℕ) : (Fin m → ZMod 2) → ZMod 2 :=
  fun z ↦ if h : 1 ≤ m then z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 0

/-- Definitional formula for `rmHardCodewordVec`. -/
theorem rmHardCodewordVec_def (m : ℕ) :
    rmHardCodewordVec m =
      fun z ↦ if h : 1 ≤ m then z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 0 := by
  rfl

/-- Pointwise evaluation of `rmHardCodewordVec`. -/
@[simp, grind =]
theorem rmHardCodewordVec_apply (m : ℕ) (z : Fin m → ZMod 2) :
    rmHardCodewordVec m z =
      if h : 1 ≤ m then z ⟨m - 1, Nat.sub_lt h Nat.one_pos⟩ + 1 else 0 := by
  rfl

/-- For $1 \le m$, `rmHardCodewordVec m` decomposes as the sum of the degree-$1$ monomial
evaluation vector `rmMonomialEval {⟨m - 1, _⟩}` and the constant-$1$ evaluation vector
`rmMonomialEval ∅`. -/
theorem rmHardCodewordVec_eq_add_rmMonomialEval {m : ℕ} (hm : 1 ≤ m) :
    rmHardCodewordVec m =
      rmMonomialEval ({⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩} : Finset (Fin m)) +
        rmMonomialEval (∅ : Finset (Fin m)) := by
  ext z
  simp [rmHardCodewordVec_apply, hm, rmMonomialEval_apply]

/-- For $1 \le r$ and $1 \le m$, `rmHardCodewordVec m` is a codeword of the binary Reed–Muller code
$\mathrm{RM}(r, m)$ (`main.tex` line 396). -/
theorem rmHardCodewordVec_mem_reedMullerCode {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    rmHardCodewordVec m ∈ reedMullerCode (ZMod 2) (r : ℤ) m := by
  rw [rmHardCodewordVec_eq_add_rmMonomialEval hm]
  refine Submodule.add_mem _ (rmMonomialEval_mem_reedMullerCode ?_)
    (rmMonomialEval_mem_reedMullerCode (by simp))
  simpa using hr

/-- For $2 \le q \le m$, `rmHardReceivedVec q m` evaluates to $1$ at $\mathbf{z} = \mathbf{0}$
(`main.tex` line 394). -/
theorem rmHardReceivedVec_apply_zero {q m : ℕ} (hq : 2 ≤ q) (hqm : q ≤ m) :
    rmHardReceivedVec q m 0 = 1 := by
  have hm : 1 ≤ m := by omega
  rw [rmHardReceivedVec_apply, dite_eq_left hm]
  have hmem : (⟨0, by omega⟩ : Fin m) ∈ rmInitialFinset q m := by
    simp only [mem_rmInitialFinset_iff]
    omega
  have hprod : (∏ i ∈ rmInitialFinset q m, (0 : Fin m → ZMod 2) i) = 0 :=
    Finset.prod_eq_zero hmem rfl
  rw [hprod]
  rfl

/-- For $2 \le q \le m$, the bottleneck received vector `rmHardReceivedVec q m` is nonzero
(`main.tex` line 394). -/
theorem rmHardReceivedVec_ne_zero {q m : ℕ} (hq : 2 ≤ q) (hqm : q ≤ m) :
    rmHardReceivedVec q m ≠ 0 := by
  intro h0
  have h := congrFun h0 0
  rw [rmHardReceivedVec_apply_zero hq hqm] at h
  exact one_ne_zero h

private lemma zmod_two_ne_zero_iff_eq_one_bot (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  revert x; decide

/-- Counting points $z \in \mathbb{F}_2^m$ where $z_i = 1$ for all $i \in T$ and $z_{m-1} = 0$,
when the last coordinate $m - 1 \notin T$. -/
theorem card_filter_forall_eq_one_and_last_eq_zero {m : ℕ} (hm : 1 ≤ m)
    {T : Finset (Fin m)} (hT : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ T) :
    #(Finset.univ.filter fun z : Fin m → ZMod 2 ↦
        (∀ i ∈ T, z i = 1) ∧ z ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = 0) =
      2 ^ (m - (T.card + 1)) := by
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hbij :
      #(Finset.univ.filter fun z : Fin m → ZMod 2 ↦ (∀ i ∈ T, z i = 1) ∧ z last = 0) =
        #(Finset.univ.filter fun w : Fin m → ZMod 2 ↦
          rmMonomialEval (insert last T) w ≠ 0) := by
    refine Finset.card_bij (fun z _ ↦ flipCoord z last) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [zmod_two_ne_zero_iff_eq_one_bot, rmMonomialEval_eq_one_iff]
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · rw [flipCoord_apply_self, hz.2, zero_add]
      · have hne : i ≠ last := fun h ↦ hT (h ▸ hiT)
        rw [flipCoord_apply_ne z hne]
        exact hz.1 i hiT
    · intro z₁ _ z₂ _ hEq
      have h := congrArg (fun w ↦ flipCoord w last) hEq
      simpa using h
    · intro w hw
      refine ⟨flipCoord w last, ?_, flipCoord_flipCoord w last⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [zmod_two_ne_zero_iff_eq_one_bot, rmMonomialEval_eq_one_iff] at hw
      refine ⟨fun i hiT ↦ ?_, ?_⟩
      · have hne : i ≠ last := fun h ↦ hT (h ▸ hiT)
        rw [flipCoord_apply_ne w hne]
        exact hw i (Finset.mem_insert_of_mem hiT)
      · rw [flipCoord_apply_self, hw last (Finset.mem_insert_self last T)]
        rfl
  rw [hbij, ← hammingNorm, hammingNorm_rmMonomialEval, Finset.card_insert_of_notMem hT]

/-- **Lemma 4(1) (`\label{lem4}`, `main.tex` lines 340, 396)**: for $1 \le q \le m$, the Hamming
distance between the degree-$1$ codeword $\mathbf{c} = \mathrm{Eval}(z_m + 1)$ and the bottleneck
received vector $\mathbf{y} = \mathrm{Eval}(f_{\mathbf{y}})$ is $2^{m - q}$. -/
theorem hammingDist_rmHardCodewordVec_rmHardReceivedVec {q m : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    hammingDist (rmHardCodewordVec m) (rmHardReceivedVec q m) = 2 ^ (m - q) := by
  have hm : 1 ≤ m := by omega
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  rw [hammingDist_eq_hammingNorm_add_zmod_two, hammingNorm]
  have hfilter :
      (Finset.univ.filter fun z : Fin m → ZMod 2 ↦
          (rmHardReceivedVec q m + rmHardCodewordVec m) z ≠ 0) =
        Finset.univ.filter fun z : Fin m → ZMod 2 ↦
          (∀ i ∈ rmInitialFinset q m, z i = 1) ∧ z last = 0 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
      rmHardReceivedVec_apply, rmHardCodewordVec_apply, dite_eq_left hm]
    have halg : ∀ a b : ZMod 2, (a + 1) * (b + 1) + (b + 1) ≠ 0 ↔ a = 1 ∧ b = 0 := by
      decide
    rw [halg (∏ i ∈ rmInitialFinset q m, z i) (z last), ← rmMonomialEval_apply,
      rmMonomialEval_eq_one_iff]
  rw [hfilter, card_filter_forall_eq_one_and_last_eq_zero hm (last_notMem_rmInitialFinset hm hqm),
    card_rmInitialFinset hq hqm, Nat.sub_add_cancel hq]

/-- For $1 \le m$ and any variable subset $T \subseteq \mathrm{Fin}\,m$ not containing the last
coordinate $m - 1$, the number of points $z \in \mathbb{F}_2^m$ where both
$\mathrm{Eval}(\prod_{i \in T} z_i)(z) = 1$ and $f_{\mathbf{y}}(z) = 1$ is
$2^{m - (|T| + 1)} - 2^{m - (|T \cup [q - 1]| + 1)}$. -/
theorem card_filter_rmMonomialEval_and_rmHardReceivedVec {q m : ℕ} (hm : 1 ≤ m) (hqm : q ≤ m)
    {T : Finset (Fin m)} (hT : (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ : Fin m) ∉ T) :
    #(Finset.univ.filter fun z : Fin m → ZMod 2 ↦
        rmMonomialEval T z = 1 ∧ rmHardReceivedVec q m z = 1) =
      2 ^ (m - (T.card + 1)) - 2 ^ (m - ((T ∪ rmInitialFinset q m).card + 1)) := by
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  set A := Finset.univ.filter fun z : Fin m → ZMod 2 ↦
    (∀ i ∈ T, z i = 1) ∧ z last = 0
  set B := Finset.univ.filter fun z : Fin m → ZMod 2 ↦
    (∀ i ∈ T ∪ rmInitialFinset q m, z i = 1) ∧ z last = 0
  have hBA : B ⊆ A := by
    intro z hz
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨fun i hi ↦ hz.1 i (Finset.mem_union_left _ hi), hz.2⟩
  have hEq :
      (Finset.univ.filter fun z : Fin m → ZMod 2 ↦
          rmMonomialEval T z = 1 ∧ rmHardReceivedVec q m z = 1) = A \ B := by
    ext z
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      rmMonomialEval_eq_one_iff, rmHardReceivedVec_apply, dite_eq_left hm]
    have hmul : ∀ a b : ZMod 2, (a + 1) * (b + 1) = 1 ↔ a ≠ 1 ∧ b = 0 := by decide
    rw [hmul (∏ i ∈ rmInitialFinset q m, z i) (z last), ← rmMonomialEval_apply,
      ne_eq, rmMonomialEval_eq_one_iff]
    constructor
    · rintro ⟨hTz, hnotI, hlast⟩
      refine ⟨⟨hTz, hlast⟩, fun ⟨hU, _⟩ ↦ hnotI fun i hi ↦ hU i (Finset.mem_union_right _ hi)⟩
    · rintro ⟨⟨hTz, hlast⟩, hnotB⟩
      refine ⟨hTz, fun hIz ↦ hnotB ⟨fun i hi ↦ ?_, hlast⟩, hlast⟩
      rcases Finset.mem_union.mp hi with hiT | hiI
      · exact hTz i hiT
      · exact hIz i hiI
  have hlastU : last ∉ T ∪ rmInitialFinset q m := by
    rw [Finset.mem_union, not_or]
    exact ⟨hT, last_notMem_rmInitialFinset hm hqm⟩
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hBA,
    card_filter_forall_eq_one_and_last_eq_zero hm hT,
    card_filter_forall_eq_one_and_last_eq_zero hm hlastU]

/-- Exact Hamming weight of the bottleneck received vector (`main.tex` line 400): for
$1 \le q \le m$, $\mathrm{wt}(\mathbf{y}) = 2^{m - 1} - 2^{m - q}$. -/
theorem hammingNorm_rmHardReceivedVec {q m : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m) :
    hammingNorm (rmHardReceivedVec q m) = 2 ^ (m - 1) - 2 ^ (m - q) := by
  have hm : 1 ≤ m := by omega
  rw [hammingNorm]
  have hfilter :
      (Finset.univ.filter fun z : Fin m → ZMod 2 ↦ rmHardReceivedVec q m z ≠ 0) =
        Finset.univ.filter fun z : Fin m → ZMod 2 ↦
          rmMonomialEval (∅ : Finset (Fin m)) z = 1 ∧ rmHardReceivedVec q m z = 1 := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rmMonomialEval_empty,
      Pi.one_apply, zmod_two_ne_zero_iff_eq_one_bot]
  rw [hfilter,
    card_filter_rmMonomialEval_and_rmHardReceivedVec hm hqm (Finset.notMem_empty _),
    Finset.card_empty, zero_add, Finset.empty_union, card_rmInitialFinset hq hqm,
    Nat.sub_add_cancel hq]

/-- For $1 \le m$, the degree-$1$ codeword `rmHardCodewordVec m` is nonzero. -/
theorem rmHardCodewordVec_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    rmHardCodewordVec m ≠ 0 := by
  intro h0
  have h := congrFun h0 0
  simp [rmHardCodewordVec_apply, hm] at h

/-- **Lemma 4(2) (`\label{lem4}`, `main.tex` lines 341, 398–402)**: for $0 < p < 1/2$,
$q \ge 2$, $q \le m$, and $r \ge 1$, the BSC posterior probability of the all-zero message
$\mathbf{0}$ given $\mathbf{y} = \mathrm{rmHardReceivedVec}\,q\,m$ satisfies
$\mu(\mathbf{0}) \le 1/2$. -/
theorem bscPosterior_rmHardReceivedVec_zero_le_half {r q m : ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / 2) (hr : 1 ≤ r) (hq : 2 ≤ q) (hqm : q ≤ m) :
    bscPosterior (rmGeneratorMatrix r m) p (rmHardReceivedVec q m) 0 ≤ 1 / 2 := by
  have hm : 1 ≤ m := by omega
  have hq1 : 1 ≤ q := by omega
  have hp1 : p < 1 := by linarith
  set G := rmGeneratorMatrix r m
  set y := rmHardReceivedVec q m
  set μ := bscPosterior G p y
  let cSub : reedMullerCode (ZMod 2) (r : ℤ) m :=
    ⟨rmHardCodewordVec m, rmHardCodewordVec_mem_reedMullerCode hr hm⟩
  let u : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m} → ZMod 2 :=
    (rmEncodingEquiv r m).symm cSub
  have huG : u ᵥ* G = rmHardCodewordVec m := by
    rw [← coe_rmEncodingEquiv_apply, LinearEquiv.apply_symm_apply]
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply rmHardCodewordVec_ne_zero hm
    rw [← huG, hu0, zero_vecMul]
  have hd_u : hammingDist (u ᵥ* G) y = 2 ^ (m - q) := by
    rw [huG]
    exact hammingDist_rmHardCodewordVec_rmHardReceivedVec hq1 hqm
  have hd_0 : hammingDist ((0 : {S // S ∈ rmMonomialSupportLE r m} → ZMod 2) ᵥ* G) y =
      2 ^ (m - 1) - 2 ^ (m - q) := by
    rw [zero_vecMul, hammingDist_zero_left_zmod_two]
    exact hammingNorm_rmHardReceivedVec hq1 hqm
  have hd_le : hammingDist (u ᵥ* G) y ≤
      hammingDist ((0 : {S // S ∈ rmMonomialSupportLE r m} → ZMod 2) ᵥ* G) y := by
    rw [hd_u, hd_0]
    have hsub : m - 1 = (m - q) + (q - 1) := by omega
    have hpow : 2 * 2 ^ (m - q) ≤ 2 ^ (m - 1) := by
      rw [hsub, pow_add, mul_comm (2 ^ (m - q))]
      refine Nat.mul_le_mul_right (2 ^ (m - q)) ?_
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hμ_le : μ 0 ≤ μ u := by
    have hratio := bscPosterior_div_bscPosterior G hp0 hp1 y 0 u
    have hexp_nonneg :
        (0 : ℤ) ≤ (hammingDist ((0 : {S // S ∈ rmMonomialSupportLE r m} → ZMod 2) ᵥ* G) y : ℤ) -
          (hammingDist (u ᵥ* G) y : ℤ) :=
      sub_nonneg.mpr (Int.ofNat_le.mpr hd_le)
    have hpow_le :
        bscTheta p ^
          ((hammingDist ((0 : {S // S ∈ rmMonomialSupportLE r m} → ZMod 2) ᵥ* G) y : ℤ) -
            (hammingDist (u ᵥ* G) y : ℤ)) ≤ 1 := by
      simpa using zpow_le_zpow_right_of_le_one₀
        (bscTheta_pos hp0 hp1) (bscTheta_lt_one hp).le hexp_nonneg
    have hdiv_le : μ 0 / μ u ≤ 1 := hratio.trans_le hpow_le
    exact (div_le_one (bscPosterior_pos G hp0 hp1 y u)).mp hdiv_le
  have hsum_le : μ 0 + μ u ≤ 1 := by
    have hprob := isProbDist_bscPosterior G hp0 hp1 y
    have hpair : μ 0 + μ u = ∑ m ∈ ({0, u} : Finset _), μ m :=
      (Finset.sum_pair hu_ne.symm).symm
    rw [hpair, ← hprob.sum_eq_one]
    exact Finset.sum_le_univ_sum_of_nonneg hprob.nonneg
  linarith

/-- Binary vector weight inclusion-exclusion identity (`main.tex` lines 413, 435). -/
theorem hammingNorm_add_add_two_mul_card_inter {N : Type*} [Fintype N] (y g : N → ZMod 2) :
    hammingNorm (y + g) + 2 * #(Finset.univ.filter fun z : N ↦ g z = 1 ∧ y z = 1) =
      hammingNorm g + hammingNorm y := by
  simp only [hammingNorm, Finset.card_filter]
  have h2 : 2 * ∑ z : N, (if g z = 1 ∧ y z = 1 then 1 else 0) =
      ∑ z : N, 2 * (if g z = 1 ∧ y z = 1 then 1 else 0) :=
    Finset.mul_sum _ _ _
  rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hpt : ∀ a b : ZMod 2,
      (if a + b ≠ 0 then 1 else 0) + 2 * (if b = 1 ∧ a = 1 then 1 else 0) =
        (if b ≠ 0 then 1 else 0) + (if a ≠ 0 then 1 else 0) := by
    decide
  refine Finset.sum_congr rfl fun z _ ↦ hpt (y z) (g z)

/-- Exact weight formula in Case 1 and Case 2 of the proof of Lemma 4(3)
(`main.tex` lines 407–437). -/
theorem hammingNorm_rmHardReceivedVec_add_rmMonomialEval {q m : ℕ} (hq : 1 ≤ q) (hqm : q ≤ m)
    (S : Finset (Fin m)) :
    hammingNorm (rmHardReceivedVec q m + rmMonomialEval S) =
      hammingNorm (rmHardReceivedVec q m) +
        if (⟨m - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin m) ∈ S then
          2 ^ (m - S.card)
        else
          2 ^ (m - (S ∪ rmInitialFinset q m).card) := by
  have hm : 1 ≤ m := by omega
  set last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have hIE := hammingNorm_add_add_two_mul_card_inter (rmHardReceivedVec q m) (rmMonomialEval S)
  rw [hammingNorm_rmMonomialEval] at hIE
  split_ifs with hlast
  · have hinter0 :
        #(Finset.univ.filter fun z : Fin m → ZMod 2 ↦
            rmMonomialEval S z = 1 ∧ rmHardReceivedVec q m z = 1) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z _
      rintro ⟨hS1, hy1⟩
      have hz_last : z last = 1 := (rmMonomialEval_eq_one_iff S z).mp hS1 last hlast
      rw [rmHardReceivedVec_apply, dite_eq_left hm, hz_last,
        show (1 : ZMod 2) + 1 = 0 from rfl, mul_zero] at hy1
      exact zero_ne_one hy1
    rw [hinter0, mul_zero, add_zero] at hIE
    omega
  · have hinter := card_filter_rmMonomialEval_and_rmHardReceivedVec hm hqm hlast
    rw [hinter] at hIE
    have hlastU : last ∉ S ∪ rmInitialFinset q m := by
      rw [Finset.mem_union, not_or]
      exact ⟨hlast, last_notMem_rmInitialFinset hm hqm⟩
    have hU_sub : S ∪ rmInitialFinset q m ⊆ Finset.univ.erase last := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨fun h ↦ hlastU (h ▸ hi), Finset.mem_univ i⟩
    have hU_card : (S ∪ rmInitialFinset q m).card + 1 ≤ m := by
      have h1 := Finset.card_le_card hU_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ last), Finset.card_univ,
        Fintype.card_fin] at h1
      omega
    have hS_le_U : S.card ≤ (S ∪ rmInitialFinset q m).card :=
      Finset.card_le_card Finset.subset_union_left
    have hS_card : S.card + 1 ≤ m := by omega
    have hpowS : 2 * 2 ^ (m - (S.card + 1)) = 2 ^ (m - S.card) := by
      rw [← pow_succ', show m - (S.card + 1) + 1 = m - S.card by omega]
    have hpowU :
        2 * 2 ^ (m - ((S ∪ rmInitialFinset q m).card + 1)) =
          2 ^ (m - (S ∪ rmInitialFinset q m).card) := by
      rw [← pow_succ',
        show m - ((S ∪ rmInitialFinset q m).card + 1) + 1 =
          m - (S ∪ rmInitialFinset q m).card by omega]
    have hpow_le :
        2 ^ (m - (S ∪ rmInitialFinset q m).card) ≤ 2 ^ (m - S.card) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mul_sub, hpowS, hpowU] at hIE
    omega

/-- **Lemma 4(3) (`\label{lem4}`, natural number form, `main.tex` lines 342–345)**: for
$1 \le q \le m$ and every row $\mathbf{g}_S$ of `rmGeneratorMatrix r m`,
$\mathrm{wt}(\mathbf{y}) + 2^{m - (r + q - 1)} \le \mathrm{wt}(\mathbf{y} + \mathbf{g}_S)$. -/
theorem hammingNorm_add_two_pow_le_hammingNorm_rmHardReceivedVec_add_row {r q m : ℕ}
    (hq : 1 ≤ q) (hqm : q ≤ m)
    (S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}) :
    hammingNorm (rmHardReceivedVec q m) + 2 ^ (m - (r + q - 1)) ≤
      hammingNorm (rmHardReceivedVec q m + (rmGeneratorMatrix r m).row S) := by
  have hScard : S.1.card ≤ r := mem_rmMonomialSupportLE_iff.mp S.2
  rw [row_rmGeneratorMatrix, hammingNorm_rmHardReceivedVec_add_rmMonomialEval hq hqm S.1]
  refine Nat.add_le_add_left ?_ _
  split_ifs
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · have hU : (S.1 ∪ rmInitialFinset q m).card ≤ r + q - 1 := by
      calc (S.1 ∪ rmInitialFinset q m).card
          ≤ S.1.card + (rmInitialFinset q m).card := Finset.card_union_le _ _
        _ = S.1.card + (q - 1) := by rw [card_rmInitialFinset hq hqm]
        _ ≤ r + q - 1 := by omega
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Exact identity matching `main.tex` line 344: when $1 \le q$ and $r + q - 1 \le m$,
$\frac{d}{2^{q - 1}} = 2^{m - (r + q - 1)}$ where $d = 2^{m - r}$ is the minimum Hamming distance
of $\mathrm{RM}(r, m)$. -/
theorem hammingMinDist_div_two_pow_eq {r q m : ℕ} (hq : 1 ≤ q) (hrm : r + q - 1 ≤ m) :
    (Set.hammingMinDist (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)) : ℝ) /
        (2 : ℝ) ^ (q - 1) =
      ((2 ^ (m - (r + q - 1)) : ℕ) : ℝ) := by
  have hr : r ≤ m := by omega
  rw [hammingMinDist_reedMullerCode_zmod_two hr, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity : (2 : ℝ) ^ (q - 1) ≠ 0), ← pow_add]
  congr 1
  omega

/-- **Lemma 4(3) (`\label{lem4}`, integer Hamming increment form, `main.tex` lines 344, 452–454)**:
for $1 \le q \le m$ and every row index $S$ of `rmGeneratorMatrix r m`,
$2^{m - (r + q - 1)} \le \delta_S(\mathbf{0}) =
\mathrm{wt}(\mathbf{y} + \mathbf{g}_S) - \mathrm{wt}(\mathbf{y})$. -/
theorem two_pow_le_gibbsHammingDelta_rmHardReceivedVec_zero {r q m : ℕ}
    (hq : 1 ≤ q) (hqm : q ≤ m)
    (S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m}) :
    ((2 ^ (m - (r + q - 1)) : ℕ) : ℤ) ≤
      gibbsHammingDelta (rmGeneratorMatrix r m) (rmHardReceivedVec q m) 0 S := by
  rw [gibbsHammingDelta_zero, le_sub_iff_add_le, add_comm]
  exact_mod_cast hammingNorm_add_two_pow_le_hammingNorm_rmHardReceivedVec_add_row hq hqm S

/-- **Lemma 4 (`\label{lem4}`, `main.tex` lines 336–347, 444–448)**: given crossover probability
$0 < p < 1/2$ and quantile exponent $q = \lceil \log_2(1 / p) \rceil$, for any binary Reed–Muller
code $\mathrm{RM}(r, m)$ with $r \ge 1$ and $m \ge q$, there exists a nonzero vector
$\mathbf{y} \in \mathbb{F}_2^{2^m}$ such that:
1. There exists a codeword $\mathbf{c} \in \mathrm{RM}(r, m)$ with
   $d_H(\mathbf{c}, \mathbf{y}) = 2^{m - q}$ and
   $\mathbf{y} \in \mathcal{T}_{1/2}^{(2^m)}(Y \mid \mathbf{c})$;
2. The posterior probability of the all-zero message satisfies $\mu(\mathbf{0}) \le 1/2$; and
3. Adding any row $\mathbf{g}_S$ of the standard monomial generator matrix $G$ of
   $\mathrm{RM}(r, m)$ to $\mathbf{y}$ increases its weight by at least $2^{m - (r + q - 1)}$
   (and hence by at least $d / 2^{q - 1}$ when $r \le m$). -/
theorem lemma4_rm_bottleneck_sequence {r m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hr : 1 ≤ r) (hqm : bscQuantileExp p ≤ m) :
    ∃ y : (Fin m → ZMod 2) → ZMod 2,
      y ≠ 0 ∧
      (∃ c ∈ reedMullerCode (ZMod 2) (r : ℤ) m,
        hammingDist c y = 2 ^ (m - bscQuantileExp p) ∧
        y ∈ bscCondTypicalSet p (1 / 2) c) ∧
      bscPosterior (rmGeneratorMatrix r m) p y 0 ≤ 1 / 2 ∧
      ∀ S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE r m},
        (2 ^ (m - (r + bscQuantileExp p - 1)) : ℤ) ≤
          (hammingNorm (y + (rmGeneratorMatrix r m).row S) : ℤ) - (hammingNorm y : ℤ) := by
  have hq : 2 ≤ bscQuantileExp p := two_le_bscQuantileExp hp0 hp
  have hq1 : 1 ≤ bscQuantileExp p := by omega
  have hm : 1 ≤ m := by omega
  refine ⟨rmHardReceivedVec (bscQuantileExp p) m,
    rmHardReceivedVec_ne_zero hq hqm,
    ⟨rmHardCodewordVec m, rmHardCodewordVec_mem_reedMullerCode hr hm,
      hammingDist_rmHardCodewordVec_rmHardReceivedVec hq1 hqm,
      mem_bscCondTypicalSet_half_of_hammingDist_eq hp0 hp hqm
        (hammingDist_rmHardCodewordVec_rmHardReceivedVec hq1 hqm)⟩,
    bscPosterior_rmHardReceivedVec_zero_le_half hp0 hp hr hq hqm,
    fun S ↦ ?_⟩
  have hdelta := two_pow_le_gibbsHammingDelta_rmHardReceivedVec_zero (r := r) hq1 hqm S
  rwa [gibbsHammingDelta_zero, Nat.cast_pow, Nat.cast_ofNat] at hdelta

/-- **Finite-$m$ slow mixing of the Gibbs decoder on $\mathrm{RM}(r, m)$ (`main.tex` lines
443–455)**: for $0 < p < 1/2$, $r \ge 1$, and $m \ge q = \lceil \log_2(1 / p) \rceil$, the Gibbs
decoder on $\mathbf{y} = \mathrm{rmHardReceivedVec}\,q\,m$ has total variation mixing time at least
$\frac{1}{4} (\frac{1 - p}{p})^{2^{m - (r + q - 1)}} =
\frac{1}{4} \exp(\log(\frac{1 - p}{p}) \cdot 2^{m - (r + q - 1)})$. -/
theorem tvMixingTime_gibbs_rmHardReceivedVec_ge {r m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (hr : 1 ≤ r) (hqm : bscQuantileExp p ≤ m) :
    (1 / 4 : ℝ) * ((1 - p) / p) ^ (2 ^ (m - (r + bscQuantileExp p - 1))) ≤
        (tvMixingTime
          (gibbsTransitionMatrix
            (bscPosterior (rmGeneratorMatrix r m) p (rmHardReceivedVec (bscQuantileExp p) m)))
          (bscPosterior (rmGeneratorMatrix r m) p
            (rmHardReceivedVec (bscQuantileExp p) m)) : ℝ) ∧
      (1 / 4 : ℝ) *
          Real.exp (Real.log ((1 - p) / p) * (2 ^ (m - (r + bscQuantileExp p - 1)) : ℝ)) ≤
        (tvMixingTime
          (gibbsTransitionMatrix
            (bscPosterior (rmGeneratorMatrix r m) p (rmHardReceivedVec (bscQuantileExp p) m)))
          (bscPosterior (rmGeneratorMatrix r m) p
            (rmHardReceivedVec (bscQuantileExp p) m)) : ℝ) := by
  have hq : 2 ≤ bscQuantileExp p := two_le_bscQuantileExp hp0 hp
  have hq1 : 1 ≤ bscQuantileExp p := by omega
  have h := tvMixingTime_gibbs_rm_ge_of_delta_ge r m hp0 hp
    (rmHardReceivedVec (bscQuantileExp p) m)
    (bscPosterior_rmHardReceivedVec_zero_le_half hp0 hp hr hq hqm)
    (fun S ↦ two_pow_le_gibbsHammingDelta_rmHardReceivedVec_zero hq1 hqm S)
  simpa using h

end Lemma4

/-! ### 4. Formal Counterexamples for $r = 0$ -/

section OrderZeroCounterexamples

/-- For $r = 0$, the monomial support index type `{S // S ∈ rmMonomialSupportLE 0 m}` has
cardinality $1$ (consisting solely of the empty monomial $\emptyset$). -/
theorem card_subtype_rmMonomialSupportLE_zero (m : ℕ) :
    Fintype.card {S : Finset (Fin m) // S ∈ rmMonomialSupportLE 0 m} = 1 := by
  rw [Fintype.card_coe, card_rmMonomialSupportLE, Finset.sum_range_one, Nat.choose_zero_right]

/-- **Counterexample to Lemma 4 for $r = 0$**: for any $0 < p < 1/2$, there is no received vector
$\mathbf{y} \in \mathbb{F}_2^{2^m}$ satisfying both conclusions (2) and (3) of Lemma 4 for
$\mathrm{RM}(0, m)$. -/
theorem not_exists_rm_zero_bottleneck {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    ¬ ∃ y : (Fin m → ZMod 2) → ZMod 2,
      bscPosterior (rmGeneratorMatrix 0 m) p y 0 ≤ 1 / 2 ∧
      ∀ S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE 0 m},
        (2 ^ (m - (bscQuantileExp p - 1)) : ℤ) ≤
          (hammingNorm (y + (rmGeneratorMatrix 0 m).row S) : ℤ) - (hammingNorm y : ℤ) := by
  rintro ⟨y, hy_half, hy_delta⟩
  have hp1 : p < 1 := by linarith
  set G := rmGeneratorMatrix 0 m
  set μ := bscPosterior G p y
  let S₀ : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE 0 m} := ⟨∅, by simp⟩
  have hS_eq : ∀ S : {S : Finset (Fin m) // S ∈ rmMonomialSupportLE 0 m}, S = S₀ := by
    intro S
    ext i
    have h0 : S.1 = ∅ := Finset.card_eq_zero.mp
      (Nat.le_zero.mp (mem_rmMonomialSupportLE_iff.mp S.2))
    simp [S₀, h0]
  have huniv_msg :
      (Finset.univ : Finset ({S : Finset (Fin m) // S ∈ rmMonomialSupportLE 0 m} → ZMod 2)) =
        {0, flipCoord 0 S₀} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (x S₀) with h0 | h1
    · left
      ext S
      rw [hS_eq S, h0]
      rfl
    · right
      ext S
      rw [hS_eq S, h1, flipCoord_apply_self]
      rfl
  have hsum_one : μ 0 + μ (flipCoord 0 S₀) = 1 := by
    have h1 := (isProbDist_bscPosterior G hp0 hp1 y).sum_eq_one
    rw [huniv_msg, Finset.sum_pair (flipCoord_ne_self 0 S₀).symm] at h1
    exact h1
  have hle_flip : μ 0 ≤ μ (flipCoord 0 S₀) := by linarith
  have hone_le_div : 1 ≤ μ (flipCoord 0 S₀) / μ 0 :=
    (one_le_div (bscPosterior_pos G hp0 hp1 y 0)).mpr hle_flip
  rw [bscPosterior_flipCoord_div_self G hp0 hp1 y 0 S₀] at hone_le_div
  have hdelta_ge_one : (1 : ℤ) ≤ gibbsHammingDelta G y 0 S₀ := by
    have h1 : (1 : ℤ) ≤ (2 ^ (m - (bscQuantileExp p - 1)) : ℤ) := by
      exact_mod_cast Nat.one_le_two_pow
    refine h1.trans ?_
    rw [gibbsHammingDelta_zero]
    exact hy_delta S₀
  have hpow_le_theta : bscTheta p ^ gibbsHammingDelta G y 0 S₀ ≤ bscTheta p := by
    simpa using zpow_le_zpow_right_of_le_one₀
      (bscTheta_pos hp0 hp1) (bscTheta_lt_one hp).le hdelta_ge_one
  have htheta_lt : bscTheta p < 1 := bscTheta_lt_one hp
  linarith

/-- **Counterexample to superpolynomial mixing for $r = 0$**: for the repetition code
$\mathrm{RM}(0, m)$, any crossover probability $0 < p < 1$, and any received word
$\mathbf{y} \in \mathbb{F}_2^{2^m}$, the Gibbs decoder mixes in at most $1$ step. -/
theorem tvMixingTime_gibbs_rm_zero_le_one (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (y : (Fin m → ZMod 2) → ZMod 2) :
    tvMixingTime
      (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix 0 m) p y))
      (bscPosterior (rmGeneratorMatrix 0 m) p y) ≤ 1 :=
  tvMixingTime_gibbsTransitionMatrix_of_card_eq_one
    (card_subtype_rmMonomialSupportLE_zero m)
    (isProbDist_bscPosterior (rmGeneratorMatrix 0 m) hp0 hp1 y)

end OrderZeroCounterexamples

/-! ### 5. Counterexample to Literal Lemma 3 ($\delta_i = \Omega(f(n)) \not\Rightarrow
T_{\mathrm{mix}} = \Omega(e^{f(n)})$) -/

section Lemma3Counterexample

/-- **Counterexample to literal Lemma 3 (`main.tex` lines 327–334)**: on the genuine Reed–Muller
sequence $\mathrm{RM}(1, j + 2)$ with crossover probability $p = 1/3 \in (0, 1/2)$,
$\mathbf{y}_j = \mathrm{rmHardReceivedVec}(2, j + 2)$, $\mathbf{m}_j = \mathbf{0}$, and
$f(n) = 3 n$ ($f(n_j) \to \infty$), we have $\mu_j(\mathbf{0}) \le 1/2$ and
$\delta_S(\mathbf{0}) \ge \frac{1}{12} f(n_j)$ for every row $S$, yet $T_{\mathrm{mix}}$ is
bounded above by $131072 \exp(\frac{5}{2} n_j) = o(e^{f(n_j)})$, refuting the literal conclusion
$T_{\mathrm{mix}} = \Omega(e^{f(n)})$. -/
theorem not_lemma3_literal :
    ∃ (p : ℝ) (r m : ℕ → ℕ) (f : ℕ → ℝ)
      (y : (j : ℕ) → (Fin (m j) → ZMod 2) → ZMod 2)
      (msg : (j : ℕ) → {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)} → ZMod 2),
      0 < p ∧ p < 1 / 2 ∧
      Filter.Tendsto m Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun j ↦ f (2 ^ m j)) Filter.atTop Filter.atTop ∧
      (∀ j, bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j) (msg j) ≤ 1 / 2) ∧
      (∃ c > 0, ∀ j,
        ∀ S : {S : Finset (Fin (m j)) // S ∈ rmMonomialSupportLE (r j) (m j)},
          c * f (2 ^ m j) ≤
            (gibbsHammingDelta (rmGeneratorMatrix (r j) (m j)) (y j) (msg j) S : ℝ)) ∧
      ¬ ∃ C > 0, ∀ᶠ j in Filter.atTop,
          C * Real.exp (f (2 ^ m j)) ≤
            (tvMixingTime
              (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j)))
              (bscPosterior (rmGeneratorMatrix (r j) (m j)) p (y j)) : ℝ) := by
  refine ⟨(1 / 3 : ℝ), fun _ ↦ 1, fun j ↦ j + 2, fun n ↦ 3 * (n : ℝ),
    fun j ↦ rmHardReceivedVec 2 (j + 2), fun _ ↦ 0,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact Filter.tendsto_add_atTop_nat 2
  · have hpow : Filter.Tendsto (fun j : ℕ ↦ ((2 ^ (j + 2) : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun j : ℕ ↦ ((2 ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      exact h1.comp (Filter.tendsto_add_atTop_nat 2)
    exact hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
  · intro j
    exact bscPosterior_rmHardReceivedVec_zero_le_half (r := 1) (q := 2) (m := j + 2)
      (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
  · refine ⟨(1 / 12 : ℝ), by norm_num, fun j S ↦ ?_⟩
    have hdelta := hammingNorm_add_two_pow_le_hammingNorm_rmHardReceivedVec_add_row
      (r := 1) (q := 2) (m := j + 2) (by omega) (by omega) S
    have hge : (2 ^ j : ℤ) ≤ gibbsHammingDelta (rmGeneratorMatrix 1 (j + 2))
        (rmHardReceivedVec 2 (j + 2)) 0 S := by
      rw [gibbsHammingDelta_zero]
      have hsub : j + 2 - (1 + 2 - 1) = j := by omega
      rw [hsub] at hdelta
      linarith
    have hge_real : ((2 ^ j : ℕ) : ℝ) ≤
        (gibbsHammingDelta (rmGeneratorMatrix 1 (j + 2))
          (rmHardReceivedVec 2 (j + 2)) 0 S : ℝ) := by
      exact_mod_cast hge
    have hmul_eq : (1 / 12 : ℝ) * (3 * ((2 ^ (j + 2) : ℕ) : ℝ)) = ((2 ^ j : ℕ) : ℝ) := by
      push_cast
      rw [pow_add]
      ring
    linarith
  · rintro ⟨C, hC, hEv⟩
    have hmix_le : ∀ j : ℕ,
        (tvMixingTime
          (gibbsTransitionMatrix (bscPosterior (rmGeneratorMatrix 1 (j + 2)) (1 / 3)
            (rmHardReceivedVec 2 (j + 2))))
          (bscPosterior (rmGeneratorMatrix 1 (j + 2)) (1 / 3)
            (rmHardReceivedVec 2 (j + 2))) : ℝ) ≤
          131072 * Real.exp ((5 / 2 : ℝ) * ((2 ^ (j + 2) : ℕ) : ℝ)) := by
      intro j
      set G := rmGeneratorMatrix 1 (j + 2)
      set yj := rmHardReceivedVec 2 (j + 2)
      set μ := bscPosterior G (1 / 3) yj
      set n : ℕ := 2 ^ (j + 2)
      have : Nonempty {S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} :=
        ⟨⟨∅, by simp⟩⟩
      have hμ_prob : IsProbDist μ := isProbDist_bscPosterior G (by norm_num) (by norm_num) yj
      have hμ_pos : ∀ x, 0 < μ x := bscPosterior_pos G (by norm_num) (by norm_num) yj
      have hcardK :
          Fintype.card {S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} = j + 3 := by
        rw [Fintype.card_coe, card_rmMonomialSupportLE, Finset.sum_range_succ,
          Finset.sum_range_one, Nat.choose_zero_right, Nat.choose_one_right]
        omega
      have htheta : bscTheta (1 / 3 : ℝ) = 1 / 2 := by
        rw [bscTheta_def]
        norm_num
      have hcardN : Fintype.card (Fin (j + 2) → ZMod 2) = n := by
        simp [n]
      have hμ_ge : ∀ x, ((1 / 2 : ℝ) ^ n) / (2 : ℝ) ^ (j + 3) ≤ μ x := by
        intro x
        have hnum : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ hammingDist (x ᵥ* G) yj := by
          have hd : hammingDist (x ᵥ* G) yj ≤ n := by
            rw [← hcardN]
            exact hammingDist_le_card_fintype
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
        have hden_pos :
            0 < ∑ x' : ({S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} → ZMod 2),
              (1 / 2 : ℝ) ^ hammingDist (x' ᵥ* G) yj :=
          Finset.sum_pos (fun _ _ ↦ by positivity) Finset.univ_nonempty
        have hden_le :
            ∑ x' : ({S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} → ZMod 2),
              (1 / 2 : ℝ) ^ hammingDist (x' ᵥ* G) yj ≤ (2 : ℝ) ^ (j + 3) := by
          calc ∑ x' : ({S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} → ZMod 2),
                (1 / 2 : ℝ) ^ hammingDist (x' ᵥ* G) yj
              ≤ ∑ _x', (1 : ℝ) :=
                Finset.sum_le_sum fun x' _ ↦ pow_le_one₀ (by norm_num) (by norm_num)
            _ = (2 : ℝ) ^ (j + 3) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                  Fintype.card_fun, ZMod.card, hcardK, Nat.cast_pow, Nat.cast_ofNat]
        have hμ_eq :
            μ x = (1 / 2 : ℝ) ^ hammingDist (x ᵥ* G) yj /
              ∑ x' : ({S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} → ZMod 2),
                (1 / 2 : ℝ) ^ hammingDist (x' ᵥ* G) yj := by
          change bscPosterior G (1 / 3) yj x = _
          rw [bscPosterior_def, htheta]
          convert rfl
        rw [hμ_eq]
        calc ((1 / 2 : ℝ) ^ n) / (2 : ℝ) ^ (j + 3)
            ≤ (1 / 2 : ℝ) ^ hammingDist (x ᵥ* G) yj / (2 : ℝ) ^ (j + 3) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ ≤ (1 / 2 : ℝ) ^ hammingDist (x ᵥ* G) yj /
                ∑ x', (1 / 2 : ℝ) ^ hammingDist (x' ᵥ* G) yj :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      set μmin : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
      have hμmin_pos : 0 < μmin :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun x _ ↦ hμ_pos x
      have hμmin_ge : ((1 / 2 : ℝ) ^ n) / (2 : ℝ) ^ (j + 3) ≤ μmin :=
        (Finset.le_inf'_iff Finset.univ_nonempty (f := μ)).mpr fun x _ ↦ hμ_ge x
      have hinv_le : 1 / μmin ≤ (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ n := by
        rw [div_le_iff₀ hμmin_pos]
        have hmul := mul_le_mul_of_nonneg_left hμmin_ge
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ n)
        have hsimp :
            (2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ n * (((1 / 2 : ℝ) ^ n) / (2 : ℝ) ^ (j + 3)) = 1 := by
          rw [one_div, inv_pow]
          field_simp
        rw [hsimp] at hmul
        exact hmul
      have hupper := tvMixingTime_gibbsTransitionMatrix_le hμ_prob hμ_pos
      have hlog_le : Real.log (4 / μmin) ≤ 4 / μmin := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) hμmin_pos)
        linarith
      have hk_le_n : ((j + 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hnat : ∀ k : ℕ, k + 3 ≤ 2 ^ (k + 2) := by
          intro k
          induction k with
          | zero => decide
          | succ k ih =>
            calc k + 1 + 3 = (k + 3) + 1 := by omega
              _ ≤ 2 ^ (k + 2) + 2 ^ (k + 2) := Nat.add_le_add ih Nat.one_le_two_pow
              _ = 2 ^ (k + 1 + 2) := by
                rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ 2 (k + 2), mul_two]
        exact_mod_cast hnat j
      have hpow_j3 : (2 : ℝ) ^ (j + 3) = 2 * (n : ℝ) := by
        simp only [n, Nat.cast_pow, Nat.cast_ofNat]
        rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]
        ring
      have hsq_inv :
          (1 / μmin) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n := by
        have h1 : (1 / μmin) ^ 2 ≤ ((2 : ℝ) ^ (j + 3) * (2 : ℝ) ^ n) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv_le 2
        refine h1.trans_eq ?_
        rw [hpow_j3, mul_pow, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
        norm_num
      have h4_le_exp : (4 : ℝ) ^ n ≤ Real.exp (2 * (n : ℝ)) := by
        have h4eq : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
          rw [← Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.exp_log (by positivity)]
          norm_num
        rw [h4eq, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        have hlog2 : Real.log 2 ≤ 1 := by
          have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2
          (by norm_num : (0 : ℝ) ≤ 2)) (Nat.cast_nonneg (α := ℝ) n)
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      have hn4_le_exp : (n : ℝ) ^ 4 ≤ 4096 * Real.exp ((1 / 2 : ℝ) * (n : ℝ)) := by
        have hexp : (n : ℝ) / 8 ≤ Real.exp ((n : ℝ) / 8) := by
          have h := Real.add_one_le_exp ((n : ℝ) / 8)
          linarith
        have hpow4 := pow_le_pow_left₀ (by positivity) hexp 4
        rw [div_pow, ← Real.exp_nat_mul] at hpow4
        have h4 : ((4 : ℕ) : ℝ) * ((n : ℝ) / 8) = (1 / 2 : ℝ) * (n : ℝ) := by ring
        rw [h4] at hpow4
        have hmul := mul_le_mul_of_nonneg_left hpow4 (by norm_num : (0 : ℝ) ≤ 4096)
        have h8 : (4096 : ℝ) * ((n : ℝ) ^ 4 / (8 : ℝ) ^ 4) = (n : ℝ) ^ 4 := by ring
        rwa [h8] at hmul
      have hstep :
          (2 * (Fintype.card
              {S : Finset (Fin (j + 2)) // S ∈ rmMonomialSupportLE 1 (j + 2)} : ℝ) ^ 2 / μmin) *
            Real.log (4 / μmin) ≤ 131072 * Real.exp ((5 / 2 : ℝ) * (n : ℝ)) := by
        have h1 :
            (2 * ((j + 3 : ℕ) : ℝ) ^ 2 / μmin) * Real.log (4 / μmin) ≤
              8 * ((j + 3 : ℕ) : ℝ) ^ 2 * (1 / μmin) ^ 2 := by
          calc (2 * ((j + 3 : ℕ) : ℝ) ^ 2 / μmin) * Real.log (4 / μmin)
              ≤ (2 * ((j + 3 : ℕ) : ℝ) ^ 2 / μmin) * (4 / μmin) :=
                mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = 8 * ((j + 3 : ℕ) : ℝ) ^ 2 * (1 / μmin) ^ 2 := by ring
        rw [hcardK]
        calc (2 * ((j + 3 : ℕ) : ℝ) ^ 2 / μmin) * Real.log (4 / μmin)
            ≤ 8 * ((j + 3 : ℕ) : ℝ) ^ 2 * (1 / μmin) ^ 2 := h1
          _ ≤ 8 * (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 2 * (4 : ℝ) ^ n) := by
              refine mul_le_mul ?_ hsq_inv (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hk_le_n 2) (by norm_num)
          _ = 32 * (n : ℝ) ^ 4 * (4 : ℝ) ^ n := by ring
          _ ≤ 32 * (4096 * Real.exp ((1 / 2 : ℝ) * (n : ℝ))) * Real.exp (2 * (n : ℝ)) := by
              refine mul_le_mul ?_ h4_le_exp (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hn4_le_exp (by norm_num)
          _ = 131072 * Real.exp ((5 / 2 : ℝ) * (n : ℝ)) := by
              rw [mul_assoc, mul_assoc (4096 : ℝ), ← Real.exp_add]
              have hexp_eq :
                  (1 / 2 : ℝ) * (n : ℝ) + 2 * (n : ℝ) = (5 / 2 : ℝ) * (n : ℝ) := by ring
              rw [hexp_eq]
              ring
      exact hupper.trans hstep
    have hgrow : Filter.Tendsto
        (fun j : ℕ ↦ C * Real.exp ((1 / 2 : ℝ) * ((2 ^ (j + 2) : ℕ) : ℝ)))
        Filter.atTop Filter.atTop := by
      have hpow : Filter.Tendsto
          (fun j : ℕ ↦ ((2 ^ (j + 2) : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        have h1 : Filter.Tendsto (fun j : ℕ ↦ ((2 ^ j : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
        exact h1.comp (Filter.tendsto_add_atTop_nat 2)
      exact (Real.tendsto_exp_atTop.comp (hpow.const_mul_atTop (by norm_num))).const_mul_atTop hC
    have hEv2 := hgrow.eventually (Filter.eventually_gt_atTop (131072 : ℝ))
    obtain ⟨j, hj1, hj2⟩ := (hEv.and hEv2).exists
    have hle := hmix_le j
    have hcomb : C * Real.exp (3 * ((2 ^ (j + 2) : ℕ) : ℝ)) ≤
        131072 * Real.exp ((5 / 2 : ℝ) * ((2 ^ (j + 2) : ℕ) : ℝ)) := hj1.trans hle
    have hsplit :
        C * Real.exp (3 * ((2 ^ (j + 2) : ℕ) : ℝ)) =
          (C * Real.exp ((1 / 2 : ℝ) * ((2 ^ (j + 2) : ℕ) : ℝ))) *
            Real.exp ((5 / 2 : ℝ) * ((2 ^ (j + 2) : ℕ) : ℝ)) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hsplit] at hcomb
    have hlt := le_of_mul_le_mul_right hcomb (Real.exp_pos _)
    exact not_lt.mpr hlt hj2

end Lemma3Counterexample

end Papers.arxiv_2505_00974
