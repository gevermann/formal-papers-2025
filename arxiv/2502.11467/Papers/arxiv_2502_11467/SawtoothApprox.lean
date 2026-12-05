module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoki Takeshita, Masaaki Imaizumi,
   "Approximation of Permutation Invariant Polynomials by Transformers: Efficient Construction
   in Column-Size", arXiv:2502.11467 (v1), https://arxiv.org/abs/2502.11467. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2502_11467.FNNToTransformer

/-!
# Sawtooth Functions, Deep Quadratic / Product ReLU FNNs, and Lemma 5 Realization

This module formalizes the sawtooth functions $T_1, T_k$, the quadratic approximation
$\tilde{f}_k(x) = x - \sum_{i=1}^k T_i(x)/4^i$, the polarized product approximations
$\tilde{g}_{Lk}(x, y)$ and $\tilde{h}_{Lk}(x, y) = \mathrm{ReLU}(\tilde{g}_{Lk}(x, y))$, the
faithful depth-$L$ ReLU FNN constructions of Figures 5 and 6 (`approxSqFNN` of width
$2^{k+1}-1 < 2N$ and `approxMulRawFNN` of width $3(2^{k+1}-1) < 6N$, where
$k = \lfloor \log_2 N \rfloor$), and the resulting width-$12N$, depth-$L$ Transformer via Lemma 5
(`arXiv:2502.11467v1`, Sections 5.1–5.2 and Appendix B).

## Main declarations

- Sawtooth functions and dyadic self-similarity (Section 5.1 & Appendix B):
  - `sawtoothOne`, `sawtooth`, `sawtooth_add`, `sawtoothOne_eq_relu`, `sawtooth_mem_Icc`
  - `sawtooth_eq_sawtoothOne_shift` (Lemma 4, `\label{lm4}`), `exists_dyadic_interval`
  - `unitTent`, `sawtooth_eq_sum_unitTent`, `sawtooth_eq_sum_relu`, `sawtooth_eq_sum_fi_relu`
- Quadratic approximation and midpoint convexity (Section 5.1–5.2 & Appendix B):
  - `approxSq`, `approxSq_sub_sq_eq`, `approxSq_sub_sq_bounds` (Lemma 7, `\label{lm7}`)
  - `approxSq_mem_Icc`, `approxSq_midpoint_le`
- Product approximations and error bounds (Sections 5.1–5.2):
  - `approxMulRaw`, `approxMul`, `approxMulRaw_le_one`, `approxMul_mem_Icc`
  - `abs_approxMulRaw_sub_mul_le`, `abs_approxMulRaw_sub_mul_lt`,
    `abs_approxMul_sub_mul_lt`, `abs_approxMul_sub_mul_le`
- Reusable depth-$L$ sawtooth-state algebra (Figures 5 and 6):
  - `SqIdx`, `sqWidth`, `sqIdxEquiv`, `sqState`, `sawtoothReadout`, `approxSqReadout`,
    `sqTransW`, `sqInitScale`, `sqBias`, `mulWidth`, `MulIdx`, `mulIdxEquiv`,
    `mulCopyCoeff`, `mulOutWeight`
- Standalone ReLU FNNs and Lemma 5 Transformer realization:
  - `approxSqFNN`, `approxSqFNN_width_lt`, `approxSqFNN_eval` (Figure 5)
  - `approxMulRawFNN`, `approxMulRawFNN_width_lt`, `approxMulRawFNN_eval` (Figure 6)
  - `exists_approxMulRaw_transformerNetwork_width_twelve_mul` (Lemma 5 applied to Figure 6)
- Width extension of pure-feed-forward Transformers:
  - `truncateVec`, `FeedForwardLayer.extendWidth`, `TransformerBlock.extendWidth`,
    `TransformerNetwork.extendWidth`, `TransformerNetwork.extendWidth_hasBoundedHiddenDim`

## Source correspondence

- Section 5.1 (`\label{sec4.1}`), Figures 3–6, Lemma 7 (`\label{lm7}`), and Lemma 5
  (`\label{lm5}`), lines 466–528 of `main.tex`.
- Section 5.2 (`\label{sec4.2}`), lines 530–547 of `main.tex`.
- Appendix B (`\label{sec9.2}`), Lemma 4 (`\label{lm4}`) and proof of Lemma 7 (`\label{lm7}`),
  lines 916–986 of `main.tex`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_11467

open scoped BigOperators

/-! ## Section 5.1 & Appendix B: Sawtooth Functions and Dyadic Shift Identity (Lemma 4) -/

/-- The base sawtooth function $T_1(x)$ on $[0, 1]$, defined by $2x$ for $x \le 1/2$ and
$2(1 - x)$ for $x > 1/2$. -/
def sawtoothOne (x : ℝ) : ℝ := if x ≤ (1 / 2 : ℝ) then 2 * x else 2 * (1 - x)

/-- The $k$-th iterated sawtooth function $T_k(x)$, defined recursively by $T_0(x) = x$ and
$T_{k+1}(x) = T_1(T_k(x))$. -/
def sawtooth : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => sawtoothOne (sawtooth k x)

theorem sawtoothOne_def (x : ℝ) :
    sawtoothOne x = if x ≤ (1 / 2 : ℝ) then 2 * x else 2 * (1 - x) := by rfl

@[simp] theorem sawtooth_zero (x : ℝ) : sawtooth 0 x = x := by rfl
@[simp] theorem sawtooth_succ (k : ℕ) (x : ℝ) :
    sawtooth (k + 1) x = sawtoothOne (sawtooth k x) := by rfl
theorem sawtooth_one (x : ℝ) : sawtooth 1 x = sawtoothOne x := by rfl

/-- The recurrence $T_{k+1} = T_k \circ T_1$ agrees with $T_{k+1} = T_1 \circ T_k$. -/
theorem sawtooth_succ_right (k : ℕ) (x : ℝ) :
    sawtooth (k + 1) x = sawtooth k (sawtoothOne x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sawtooth_succ (k + 1), ih, sawtooth_succ]

/-- Semigroup property $T_a(T_b(x)) = T_{a+b}(x)$ of iterated sawtooth functions. -/
theorem sawtooth_add (a b : ℕ) (x : ℝ) :
    sawtooth a (sawtooth b x) = sawtooth (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sawtooth_succ, ih, Nat.succ_add, sawtooth_succ]

theorem sawtoothOne_of_le_half {x : ℝ} (hx : x ≤ 1 / 2) : sawtoothOne x = 2 * x := by
  unfold sawtoothOne; split_ifs with h
  · rfl
  · exact False.elim (h hx)

theorem sawtoothOne_of_half_le {x : ℝ} (hx : 1 / 2 ≤ x) : sawtoothOne x = 2 * (1 - x) := by
  unfold sawtoothOne; split_ifs with h
  · linarith
  · rfl

/-- Reflection symmetry $T_1(1 - x) = T_1(x)$ of the base sawtooth function. -/
theorem sawtoothOne_one_sub (x : ℝ) : sawtoothOne (1 - x) = sawtoothOne x := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [sawtoothOne_of_le_half hx, sawtoothOne_of_half_le (by linarith)]; ring
  · rw [sawtoothOne_of_half_le hx, sawtoothOne_of_le_half (by linarith)]

@[simp] theorem sawtoothOne_zero : sawtoothOne 0 = 0 := by
  rw [sawtoothOne_of_le_half (by norm_num), mul_zero]
@[simp] theorem sawtoothOne_one : sawtoothOne 1 = 0 := by
  rw [sawtoothOne_of_half_le (by norm_num), sub_self, mul_zero]
@[simp] theorem sawtooth_zero_right (k : ℕ) : sawtooth k 0 = 0 := by
  induction k with | zero => rfl | succ k ih => simp [ih]

/-- Representation of $T_1(x)$ on $[0, \infty)$ using two ReLU units:
$T_1(x) = \mathrm{ReLU}(2x) - 2\mathrm{ReLU}(2x - 1)$. -/
theorem sawtoothOne_eq_relu {x : ℝ} (hx0 : 0 ≤ x) :
    sawtoothOne x = relu (2 * x) - 2 * relu (2 * x - 1) := by
  rw [relu_of_nonneg (by linarith)]
  rcases le_total x (1 / 2) with hx | hx
  · rw [sawtoothOne_of_le_half hx, relu_of_nonpos (by linarith)]; ring
  · rw [sawtoothOne_of_half_le hx, relu_of_nonneg (by linarith)]; ring

/-- The base sawtooth function maps $[0, 1]$ into $[0, 1]$. -/
theorem sawtoothOne_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ sawtoothOne x ∧ sawtoothOne x ≤ 1 := by
  rcases le_total x (1 / 2) with hx | hx
  · rw [sawtoothOne_of_le_half hx]; exact ⟨by linarith, by linarith⟩
  · rw [sawtoothOne_of_half_le hx]; exact ⟨by linarith, by linarith⟩

/-- Every iterated sawtooth function $T_k$ maps $[0, 1]$ into $[0, 1]$. -/
theorem sawtooth_mem_Icc (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ sawtooth k x ∧ sawtooth k x ≤ 1 := by
  induction k with
  | zero => exact ⟨hx0, hx1⟩
  | succ k ih => exact sawtoothOne_mem_Icc ih.1 ih.2

private theorem dyadic_succ_step {m i : ℕ} (hi : i < 2 ^ (m + 1)) {x : ℝ}
    (hx_lo : (i : ℝ) / (2 : ℝ) ^ (m + 1) ≤ x) (hx_hi : x ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ (m + 1)) :
    i / 2 < 2 ^ m ∧ ((i / 2 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ x ∧
      x ≤ (((i / 2 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ m ∧
      ((i = 2 * (i / 2) ∧ (2 : ℝ) ^ m * (x - ((i / 2 : ℕ) : ℝ) / (2 : ℝ) ^ m) ≤ 1 / 2) ∨
        (i = 2 * (i / 2) + 1 ∧
          1 / 2 ≤ (2 : ℝ) ^ m * (x - ((i / 2 : ℕ) : ℝ) / (2 : ℝ) ^ m))) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  let q := i / 2
  have hq_lt : q < 2 ^ m := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hi
  have h2q_le : 2 * q ≤ i := Nat.mul_div_le i 2
  have hi_le : i + 1 ≤ 2 * (q + 1) := by omega
  have hq_lo : (q : ℝ) / (2 : ℝ) ^ m ≤ x := by
    have h1 : (q : ℝ) / (2 : ℝ) ^ m = ((2 * q : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; field_simp
    have h2 : ((2 * q : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ (i : ℝ) / (2 : ℝ) ^ (m + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2q_le) (le_of_lt hpow1_pos)
    exact le_trans (h1.trans_le h2) hx_lo
  have hq_hi : x ≤ ((q : ℝ) + 1) / (2 : ℝ) ^ m := by
    have h1 : ((q : ℝ) + 1) / (2 : ℝ) ^ m = ((2 * (q + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]; field_simp
    have h2 : ((i : ℝ) + 1) / (2 : ℝ) ^ (m + 1) ≤ ((2 * (q + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi_le) (le_of_lt hpow1_pos)
    exact le_trans hx_hi (h2.trans_eq h1.symm)
  have hrel : (2 : ℝ) ^ m * (x - (q : ℝ) / (2 : ℝ) ^ m) =
      (x * (2 : ℝ) ^ (m + 1) - 2 * (q : ℝ)) / 2 := by rw [pow_succ]; field_simp
  refine ⟨hq_lt, hq_lo, hq_hi, ?_⟩
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
  · have hi_eq : i = 2 * q := by omega
    have hx' : x * (2 : ℝ) ^ (m + 1) ≤ (i : ℝ) + 1 := (le_div_iff₀ hpow1_pos).mp hx_hi
    have hi_cast : (i : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hi_eq
    exact Or.inl ⟨hi_eq, by linarith⟩
  · have hi_eq : i = 2 * q + 1 := by omega
    have hx' : (i : ℝ) ≤ x * (2 : ℝ) ^ (m + 1) := (div_le_iff₀ hpow1_pos).mp hx_lo
    have hi_cast : (i : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hi_eq
    exact Or.inr ⟨hi_eq, by linarith⟩

private theorem sawtooth_succ_eq_sawtoothOne_shift {m i : ℕ} (hi : i < 2 ^ m)
    {x : ℝ} (hx_lo : (i : ℝ) / (2 : ℝ) ^ m ≤ x) (hx_hi : x ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ m) :
    sawtooth (m + 1) x = sawtoothOne ((2 : ℝ) ^ m * (x - (i : ℝ) / (2 : ℝ) ^ m)) := by
  induction m generalizing i with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp
  | succ m ih =>
    have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    obtain ⟨hq_lt, hq_lo, hq_hi, hcases⟩ := dyadic_succ_step hi hx_lo hx_hi
    rw [sawtooth_succ (m + 1), ih hq_lt hq_lo hq_hi]
    rcases hcases with ⟨hi_eq, hz_le⟩ | ⟨hi_eq, hz_ge⟩
    · rw [sawtoothOne_of_le_half hz_le]; congr 1
      have hi_cast : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) := by exact_mod_cast hi_eq
      rw [pow_succ, hi_cast]; field_simp
    · rw [sawtoothOne_of_half_le hz_ge, ← sawtoothOne_one_sub]; congr 1
      have hi_cast : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hi_eq
      rw [pow_succ, hi_cast]; field_simp; ring

/-- On each dyadic subinterval $[i / 2^{k-1}, (i + 1) / 2^{k-1}]$ ($0 \le i < 2^{k-1}$, $k \ge 1$),
$T_k(x)$ is a rescaled and shifted copy of $T_1$:
$T_k(x) = T_1(2^{k-1}(x - i / 2^{k-1}))$. -/
theorem sawtooth_eq_sawtoothOne_shift {k i : ℕ} (hk : 1 ≤ k) (hi : i < 2 ^ (k - 1))
    {x : ℝ} (hx_lo : (i : ℝ) / (2 : ℝ) ^ (k - 1) ≤ x)
    (hx_hi : x ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ (k - 1)) :
    sawtooth k x =
      sawtoothOne ((2 : ℝ) ^ (k - 1) * (x - (i : ℝ) / (2 : ℝ) ^ (k - 1))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using sawtooth_succ_eq_sawtoothOne_shift hi hx_lo hx_hi

/-- Every $x \in [0, 1]$ lies in a dyadic interval $[i / 2^n, (i + 1) / 2^n]$ for some
$i < 2^n$. -/
theorem exists_dyadic_interval (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∃ i : ℕ, i < 2 ^ n ∧ (i : ℝ) / (2 : ℝ) ^ n ≤ x ∧ x ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ n := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  let y := (2 : ℝ) ^ n * x
  have hy0 : 0 ≤ y := mul_nonneg (le_of_lt hpow_pos) hx0
  have hy1 : y ≤ ((2 ^ n : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith
  by_cases hlt : y < ((2 ^ n : ℕ) : ℝ)
  · refine ⟨Nat.floor y, (Nat.floor_lt hy0).mpr hlt, ?_, ?_⟩
    · rw [div_le_iff₀ hpow_pos, mul_comm]; exact Nat.floor_le hy0
    · rw [le_div_iff₀ hpow_pos, mul_comm]; exact le_of_lt (Nat.lt_floor_add_one y)
  · push Not at hlt
    have hy_eq : (2 : ℝ) ^ n * x = (2 : ℝ) ^ n := by
      have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by simp
      dsimp [y] at hlt hy1; linarith
    have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    refine ⟨2 ^ n - 1, Nat.sub_lt h2n_pos Nat.one_pos, ?_, ?_⟩
    · rw [div_le_iff₀ hpow_pos, mul_comm, hy_eq, Nat.cast_sub h2n_pos, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]; linarith
    · rw [le_div_iff₀ hpow_pos, mul_comm, hy_eq, Nat.cast_sub h2n_pos, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one]; linarith

/-- The compactly-supported unit tent function on $[0, 1]$, expressed as a linear combination of
three ReLU units: $\mathrm{ReLU}(2z) - 2\mathrm{ReLU}(2z - 1) + \mathrm{ReLU}(2z - 2)$. -/
def unitTent (z : ℝ) : ℝ := relu (2 * z) - 2 * relu (2 * z - 1) + relu (2 * z - 2)

theorem unitTent_def (z : ℝ) :
    unitTent z = relu (2 * z) - 2 * relu (2 * z - 1) + relu (2 * z - 2) := by rfl

theorem unitTent_of_le_zero {z : ℝ} (hz : z ≤ 0) : unitTent z = 0 := by
  rw [unitTent, relu_of_nonpos (by linarith), relu_of_nonpos (by linarith),
    relu_of_nonpos (by linarith)]; ring

theorem unitTent_of_one_le {z : ℝ} (hz : 1 ≤ z) : unitTent z = 0 := by
  rw [unitTent, relu_of_nonneg (by linarith), relu_of_nonneg (by linarith),
    relu_of_nonneg (by linarith)]; ring

theorem unitTent_eq_sawtoothOne {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    unitTent z = sawtoothOne z := by
  rw [unitTent, relu_of_nonpos (by linarith : 2 * z - 2 ≤ 0), add_zero, ← sawtoothOne_eq_relu hz0]

/-- Decomposition of $T_m(x)$ on $[0, 1]$ ($m \ge 1$) as a sum of $2^{m-1}$ translated unit tent
functions. -/
theorem sawtooth_eq_sum_unitTent {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    sawtooth m x =
      ∑ i ∈ Finset.range (2 ^ (m - 1)), unitTent ((2 : ℝ) ^ (m - 1) * x - (i : ℝ)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  obtain ⟨i₀, hi₀, hx_lo, hx_hi⟩ := exists_dyadic_interval (m - 1) hx0 hx1
  rw [Finset.sum_eq_single i₀]
  · rw [sawtooth_eq_sawtoothOne_shift hm hi₀ hx_lo hx_hi]
    have hshift : (2 : ℝ) ^ (m - 1) * (x - (i₀ : ℝ) / (2 : ℝ) ^ (m - 1)) =
        (2 : ℝ) ^ (m - 1) * x - (i₀ : ℝ) := by field_simp
    rw [hshift]
    have h1 := (div_le_iff₀ hpow_pos).mp hx_lo
    have h2 := (le_div_iff₀ hpow_pos).mp hx_hi
    exact (unitTent_eq_sawtoothOne (by linarith) (by linarith)).symm
  · intro i hi hne
    rw [Finset.mem_range] at hi
    have h1 := (div_le_iff₀ hpow_pos).mp hx_lo
    have h2 := (le_div_iff₀ hpow_pos).mp hx_hi
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (i₀ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ i₀)
      exact unitTent_of_one_le (by linarith)
    · have hle : (i₀ : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : i₀ + 1 ≤ i)
      exact unitTent_of_le_zero (by linarith)
  · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hi₀))

private theorem sum_unitTent_succ_eq_sum_relu (K : ℕ) (y : ℝ) :
    (∑ i ∈ Finset.range (K + 1),
      (relu (y - (2 * (i : ℝ))) - 2 * relu (y - (2 * (i : ℝ) + 1)) +
        relu (y - (2 * ((i : ℝ) + 1))))) =
    relu y +
      (∑ j ∈ Finset.Icc (1 : ℕ) (2 * (K + 1) - 1), (-1 : ℝ) ^ j * 2 * relu (y - (j : ℝ))) +
      relu (y - (2 * ((K : ℝ) + 1))) := by
  induction K with
  | zero => simp; ring
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc (1 : ℕ) (2 * (K + 2) - 1) =
        insert (2 * (K + 1) + 1)
          (insert (2 * (K + 1)) (Finset.Icc (1 : ℕ) (2 * (K + 1) - 1))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : 2 * (K + 1) + 1 ∉
        insert (2 * (K + 1)) (Finset.Icc (1 : ℕ) (2 * (K + 1) - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : 2 * (K + 1) ∉ Finset.Icc (1 : ℕ) (2 * (K + 1) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have heven : (-1 : ℝ) ^ (2 * (K + 1)) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have hodd : (-1 : ℝ) ^ (2 * (K + 1) + 1) = -1 := by rw [pow_succ, heven, one_mul]
    rw [heven, hodd]; push_cast; ring

/-- Explicit 1-layer ReLU decomposition of $T_m(x)$ on $[0, 1]$ ($m \ge 1$) with $2^m$ ReLU units:
$T_m(x) = \mathrm{ReLU}(2^m x) + \sum_{j=1}^{2^m - 1} (-1)^j \cdot 2\mathrm{ReLU}(2^m x - j)$. -/
theorem sawtooth_eq_sum_relu {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    sawtooth m x =
      relu ((2 : ℝ) ^ m * x) +
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
          (-1 : ℝ) ^ j * 2 * relu ((2 : ℝ) ^ m * x - (j : ℝ)) := by
  rw [sawtooth_eq_sum_unitTent hm hx0 hx1]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le' h2n_pos
  have hsum :
      (∑ i ∈ Finset.range (2 ^ n), unitTent ((2 : ℝ) ^ n * x - (i : ℝ))) =
      ∑ i ∈ Finset.range (K + 1),
        (relu ((2 : ℝ) ^ (n + 1) * x - (2 * (i : ℝ))) -
          2 * relu ((2 : ℝ) ^ (n + 1) * x - (2 * (i : ℝ) + 1)) +
          relu ((2 : ℝ) ^ (n + 1) * x - (2 * ((i : ℝ) + 1)))) := by
    rw [hK]; refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have h1 : 2 * ((2 : ℝ) ^ n * x - (i : ℝ)) = (2 : ℝ) ^ (n + 1) * x - 2 * (i : ℝ) := by
      rw [pow_succ]; ring
    have h2 : 2 * ((2 : ℝ) ^ n * x - (i : ℝ)) - 1 =
        (2 : ℝ) ^ (n + 1) * x - (2 * (i : ℝ) + 1) := by rw [pow_succ]; ring
    have h3 : 2 * ((2 : ℝ) ^ n * x - (i : ℝ)) - 2 =
        (2 : ℝ) ^ (n + 1) * x - 2 * ((i : ℝ) + 1) := by rw [pow_succ]; ring
    rw [unitTent, h2, h3, h1]
  rw [hsum, sum_unitTent_succ_eq_sum_relu, ← hK]
  have h2succ : 2 * 2 ^ n = 2 ^ (n + 1) := by ring
  rw [h2succ]
  have hlast : relu ((2 : ℝ) ^ (n + 1) * x - (2 * (((K : ℝ) + 1)))) = 0 := by
    have hK_cast : (K : ℝ) + 1 = (2 : ℝ) ^ n := by
      have : ((K + 1 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by rw [hK]
      simpa using this
    rw [hK_cast]
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
    have h1 : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by ring
    exact relu_of_nonpos (by nlinarith)
  rw [hlast, add_zero]

/-- ReLU sum identity for $T_n(z)$ ($n \ge 1$) indexed over `Fin (2 ^ n)`. -/
theorem sawtooth_eq_sum_fi_relu {n : ℕ} (hn : 1 ≤ n) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    sawtooth n z =
      ∑ j : Fin (2 ^ n),
        (if j.1 = 0 then (1 : ℝ) else (-1 : ℝ) ^ j.1 * 2) *
          relu ((2 : ℝ) ^ n * z - (j.1 : ℝ)) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    (if j = 0 then (1 : ℝ) else (-1 : ℝ) ^ j * 2) * relu ((2 : ℝ) ^ n * z - (j : ℝ))) (2 ^ n)]
  rw [sawtooth_eq_sum_relu hn hz0 hz1]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hrange : Finset.range (2 ^ n) = insert 0 (Finset.Icc (1 : ℕ) (2 ^ n - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hnot : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) (2 ^ n - 1) := by simp [Finset.mem_Icc]
  rw [hrange, Finset.sum_insert hnot]
  simp only [↓reduceIte, Nat.cast_zero, sub_zero, one_mul]; congr 1
  refine Finset.sum_congr rfl (fun j hj ↦ ?_)
  rw [Finset.mem_Icc] at hj; have hj0 : j ≠ 0 := by omega
  simp [hj0]

/-! ## Section 5.1, Section 5.2 & Appendix B: Quadratic Approximation (Lemma 7) -/

/-- The degree-$k$ sawtooth quadratic approximation
$\tilde{f}_k(x) = x - \sum_{i=1}^k T_i(x) / 4^i$ to $x \mapsto x^2$ on $[0, 1]$. -/
def approxSq (k : ℕ) (x : ℝ) : ℝ :=
  x - ∑ i ∈ Finset.Icc 1 k, sawtooth i x / (4 : ℝ) ^ i

theorem approxSq_def (k : ℕ) (x : ℝ) :
    approxSq k x = x - ∑ i ∈ Finset.Icc 1 k, sawtooth i x / (4 : ℝ) ^ i := by rfl

@[simp] theorem approxSq_zero (x : ℝ) : approxSq 0 x = x := by simp [approxSq]

theorem approxSq_succ (k : ℕ) (x : ℝ) :
    approxSq (k + 1) x = approxSq k x - sawtooth (k + 1) x / (4 : ℝ) ^ (k + 1) := by
  simp only [approxSq, Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]; ring

@[simp] theorem approxSq_zero_right (k : ℕ) : approxSq k 0 = 0 := by simp [approxSq]

/-- Exact piecewise quadratic error identity for $\tilde{f}_k(x) - x^2$ on each dyadic interval
$[i / 2^k, (i + 1) / 2^k]$ ($0 \le i < 2^k$). -/
theorem approxSq_sub_sq_eq {k i : ℕ} (hi : i < 2 ^ k) {x : ℝ}
    (hx_lo : (i : ℝ) / (2 : ℝ) ^ k ≤ x) (hx_hi : x ≤ ((i : ℝ) + 1) / (2 : ℝ) ^ k) :
    approxSq k x - x ^ 2 =
      - (x - (i : ℝ) / (2 : ℝ) ^ k) * (x - ((i : ℝ) + 1) / (2 : ℝ) ^ k) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp; ring
  | succ k ih =>
    have hpow_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpow1_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    obtain ⟨hq_lt, hq_lo, hq_hi, hcases⟩ := dyadic_succ_step hi hx_lo hx_hi
    have hsplit : approxSq (k + 1) x - x ^ 2 =
        (approxSq k x - x ^ 2) - sawtooth (k + 1) x / (4 : ℝ) ^ (k + 1) := by
      rw [approxSq_succ]; ring
    rw [hsplit, ih hq_lt hq_lo hq_hi, sawtooth_succ_eq_sawtoothOne_shift hq_lt hq_lo hq_hi]
    have h4pow : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
      have : (4 : ℝ) = 2 * 2 := by norm_num
      rw [this, mul_pow]
    rcases hcases with ⟨hi_eq, hz_le⟩ | ⟨hi_eq, hz_ge⟩
    · rw [sawtoothOne_of_le_half hz_le, h4pow]
      have hi_cast : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) := by exact_mod_cast hi_eq
      rw [hi_cast, pow_succ]; field_simp; ring
    · rw [sawtoothOne_of_half_le hz_ge, h4pow]
      have hi_cast : (i : ℝ) = 2 * ((i / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hi_eq
      rw [hi_cast, pow_succ]; field_simp; ring

/-- Uniform error bounds $0 \le \tilde{f}_k(x) - x^2 \le 1 / 4^{k+1}$ for all $x \in [0, 1]$. -/
theorem approxSq_sub_sq_bounds (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ approxSq k x - x ^ 2 ∧ approxSq k x - x ^ 2 ≤ 1 / (4 : ℝ) ^ (k + 1) := by
  obtain ⟨i, hi, hx_lo, hx_hi⟩ := exists_dyadic_interval k hx0 hx1
  rw [approxSq_sub_sq_eq hi hx_lo hx_hi]
  let a := (i : ℝ) / (2 : ℝ) ^ k
  let b := ((i : ℝ) + 1) / (2 : ℝ) ^ k
  have hba : b - a = 1 / (2 : ℝ) ^ k := by dsimp [a, b]; ring
  have h4pow : 1 / (4 : ℝ) ^ (k + 1) = ((b - a) / 2) ^ 2 := by
    rw [hba]
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have hpow_pos : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [h4, ← pow_mul, pow_succ]; field_simp; ring
  refine ⟨?_, ?_⟩
  · have hprod : - (x - a) * (x - b) = (x - a) * (b - x) := by ring
    rw [hprod]; exact mul_nonneg (sub_nonneg.mpr hx_lo) (sub_nonneg.mpr hx_hi)
  · rw [h4pow]; linarith [sq_nonneg (x - (a + b) / 2)]

/-- The quadratic approximation $\tilde{f}_k$ maps $[0, 1]$ into $[0, 1]$. -/
theorem approxSq_mem_Icc (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ approxSq k x ∧ approxSq k x ≤ 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  obtain ⟨i, hi, hx_lo, hx_hi⟩ := exists_dyadic_interval k hx0 hx1
  have hEq := approxSq_sub_sq_eq hi hx_lo hx_hi
  let a := (i : ℝ) / (2 : ℝ) ^ k
  let b := ((i : ℝ) + 1) / (2 : ℝ) ^ k
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hb1 : b ≤ 1 := by
    dsimp [b]; rw [div_le_one hpow_pos]
    have hi1 : i + 1 ≤ 2 ^ k := hi
    exact_mod_cast hi1
  have hlo : a ^ 2 ≤ approxSq k x := by
    have : approxSq k x - a ^ 2 = (a + b) * (x - a) := by linarith
    nlinarith [sq_nonneg a]
  have hhi : approxSq k x ≤ b ^ 2 := by
    have : b ^ 2 - approxSq k x = (a + b) * (b - x) := by linarith
    nlinarith
  exact ⟨le_trans (sq_nonneg a) hlo, le_trans hhi (by nlinarith)⟩

private theorem affine_le_approxSq (k j : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (((j : ℝ) / (2 : ℝ) ^ k + ((j : ℝ) + 1) / (2 : ℝ) ^ k) * u -
      ((j : ℝ) / (2 : ℝ) ^ k) * (((j : ℝ) + 1) / (2 : ℝ) ^ k)) ≤ approxSq k u := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let a := (j : ℝ) / (2 : ℝ) ^ k
  let b := ((j : ℝ) + 1) / (2 : ℝ) ^ k
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hpow_pos
  have hid : (a + b) * u - a * b = u ^ 2 - (u - a) * (u - b) := by ring
  rw [hid]
  have hsq_le : u ^ 2 ≤ approxSq k u := by linarith [(approxSq_sub_sq_bounds k hu0 hu1).1]
  rcases le_or_gt u a with hua | hau
  · have hub : u ≤ b := le_trans hua (le_of_lt hab)
    have hprod := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hua) (sub_nonpos.mpr hub)
    linarith
  · rcases le_or_gt b u with hbu | hub
    · have hua' : a ≤ u := le_trans (le_of_lt hab) hbu
      have hprod := mul_nonneg (sub_nonneg.mpr hua') (sub_nonneg.mpr hbu)
      linarith
    · have hj_lt : j < 2 ^ k := by
        have hj_cast : (j : ℝ) < (2 : ℝ) ^ k :=
          (div_lt_one hpow_pos).mp (lt_of_lt_of_le hau hu1)
        exact_mod_cast hj_cast
      have hEq := approxSq_sub_sq_eq hj_lt (le_of_lt hau) (le_of_lt hub)
      linarith

/-- Midpoint convexity of the quadratic approximation $\tilde{f}_k$ on $[0, 1]$:
$\tilde{f}_k((x + y) / 2) \le (\tilde{f}_k(x) + \tilde{f}_k(y)) / 2$. -/
theorem approxSq_midpoint_le (k : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    approxSq k ((x + y) / 2) ≤ (approxSq k x + approxSq k y) / 2 := by
  obtain ⟨j, hj, hm_lo, hm_hi⟩ :=
    exists_dyadic_interval k (by linarith : 0 ≤ (x + y) / 2) (by linarith : (x + y) / 2 ≤ 1)
  have hmid := approxSq_sub_sq_eq hj hm_lo hm_hi
  have hx_le := affine_le_approxSq k j hx0 hx1
  have hy_le := affine_le_approxSq k j hy0 hy1
  linarith

/-! ## Sections 5.1–5.2: Polarized Product Approximations and Error Bounds -/

/-- The raw polarized product approximation
$\tilde{g}_{Lk}(x, y) = 2\tilde{f}_{Lk}((x + y)/2) - \frac{1}{2}\tilde{f}_{Lk}(x) -
\frac{1}{2}\tilde{f}_{Lk}(y)$, where $k = \lfloor \log_2 N \rfloor$. -/
def approxMulRaw (N L : ℕ) (x y : ℝ) : ℝ :=
  2 * approxSq (L * Nat.log 2 N) ((x + y) / 2) -
    (1 / 2 : ℝ) * approxSq (L * Nat.log 2 N) x - (1 / 2 : ℝ) * approxSq (L * Nat.log 2 N) y

/-- The ReLU-clamped product approximation
$\tilde{h}_{Lk}(x, y) = \mathrm{ReLU}(\tilde{g}_{Lk}(x, y))$. -/
def approxMul (N L : ℕ) (x y : ℝ) : ℝ := relu (approxMulRaw N L x y)

theorem approxMulRaw_def (N L : ℕ) (x y : ℝ) :
    approxMulRaw N L x y =
      2 * approxSq (L * Nat.log 2 N) ((x + y) / 2) -
        (1 / 2 : ℝ) * approxSq (L * Nat.log 2 N) x -
        (1 / 2 : ℝ) * approxSq (L * Nat.log 2 N) y := by rfl

theorem approxMul_def (N L : ℕ) (x y : ℝ) :
    approxMul N L x y = relu (approxMulRaw N L x y) := by rfl

@[simp] theorem approxMulRaw_zero (N L : ℕ) : approxMulRaw N L 0 0 = 0 := by simp [approxMulRaw]

@[simp] theorem approxMul_zero (N L : ℕ) : approxMul N L 0 0 = 0 := by simp [approxMul]

/-- By midpoint convexity and the upper bound $\tilde{f}_{Lk} \le 1$, $\tilde{g}_{Lk}(x, y) \le 1$
for all $x, y \in [0, 1]$. -/
theorem approxMulRaw_le_one (N L : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    approxMulRaw N L x y ≤ 1 := by
  have hconv := approxSq_midpoint_le (L * Nat.log 2 N) hx0 hx1 hy0 hy1
  have hmid1 := (approxSq_mem_Icc (L * Nat.log 2 N) (by linarith : 0 ≤ (x + y) / 2)
    (by linarith : (x + y) / 2 ≤ 1)).2
  unfold approxMulRaw; linarith

/-- The ReLU-clamped product approximation $\tilde{h}_{Lk}$ maps $[0, 1]^2$ into $[0, 1]$. -/
theorem approxMul_mem_Icc (N L : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ approxMul N L x y ∧ approxMul N L x y ≤ 1 := by
  refine ⟨relu_nonneg _, ?_⟩
  rw [approxMul, relu_def]
  exact max_le zero_le_one (approxMulRaw_le_one N L hx0 hx1 hy0 hy1)

/-- Explicit dyadic error bound $|\tilde{g}_{Lk}(x, y) - xy| \le 1 / 2^{2Lk + 1}$ for
$x, y \in [0, 1]$. -/
theorem abs_approxMulRaw_sub_mul_le (N L : ℕ) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |approxMulRaw N L x y - x * y| ≤ 1 / (2 : ℝ) ^ (2 * (L * Nat.log 2 N) + 1) := by
  let m := L * Nat.log 2 N
  have hmid := approxSq_sub_sq_bounds m (by linarith : 0 ≤ (x + y) / 2)
    (by linarith : (x + y) / 2 ≤ 1)
  have hx := approxSq_sub_sq_bounds m hx0 hx1
  have hy := approxSq_sub_sq_bounds m hy0 hy1
  have hpol : approxMulRaw N L x y - x * y =
      2 * (approxSq m ((x + y) / 2) - ((x + y) / 2) ^ 2) -
        (1 / 2 : ℝ) * (approxSq m x - x ^ 2) - (1 / 2 : ℝ) * (approxSq m y - y ^ 2) := by
    dsimp [approxMulRaw, m]; ring
  have hpow : 2 * (1 / (4 : ℝ) ^ (m + 1)) = 1 / (2 : ℝ) ^ (2 * m + 1) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h4, ← pow_mul, h1, pow_succ]; field_simp
  have hpos : (0 : ℝ) ≤ 1 / (4 : ℝ) ^ (m + 1) := by positivity
  rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith

private theorem pow_lt_two_pow_log {N L : ℕ} (hN : 0 < N) (hL : 0 < L) :
    N ^ L < 2 ^ (2 * (L * Nat.log 2 N) + 1) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | hN2
  · simp
  · have hk1 : 1 ≤ Nat.log 2 N := Nat.log_pos (by decide) hN2
    have hN_lt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by decide) N
    have hN_lt' : N < 2 ^ (2 * Nat.log 2 N) :=
      lt_of_lt_of_le hN_lt (Nat.pow_le_pow_right (by decide) (by omega))
    calc
      N ^ L < (2 ^ (2 * Nat.log 2 N)) ^ L := Nat.pow_lt_pow_left hN_lt' (Nat.ne_of_gt hL)
      _ = 2 ^ (2 * (L * Nat.log 2 N)) := by rw [← pow_mul]; congr 1; ring
      _ < 2 ^ (2 * (L * Nat.log 2 N) + 1) :=
        Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

/-- Strict error bound $|\tilde{g}_{Lk}(x, y) - xy| < N^{-L}$ for $N, L \ge 1$ and
$x, y \in [0, 1]$. -/
theorem abs_approxMulRaw_sub_mul_lt {N L : ℕ} (hN : 0 < N) (hL : 0 < L) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |approxMulRaw N L x y - x * y| < ((N : ℝ) ^ L)⁻¹ := by
  refine lt_of_le_of_lt (abs_approxMulRaw_sub_mul_le N L hx0 hx1 hy0 hy1) ?_
  rw [one_div]
  have hpow_lt : ((N : ℝ) ^ L) < (2 : ℝ) ^ (2 * (L * Nat.log 2 N) + 1) := by
    exact_mod_cast pow_lt_two_pow_log hN hL
  exact inv_strictAnti₀ (by positivity) hpow_lt

/-- Strict error bound $|\tilde{h}_{Lk}(x, y) - xy| < N^{-L}$ for $N, L \ge 1$ and
$x, y \in [0, 1]$. -/
theorem abs_approxMul_sub_mul_lt {N L : ℕ} (hN : 0 < N) (hL : 0 < L) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |approxMul N L x y - x * y| < ((N : ℝ) ^ L)⁻¹ :=
  lt_of_le_of_lt (abs_relu_sub_le (mul_nonneg hx0 hy0))
    (abs_approxMulRaw_sub_mul_lt hN hL hx0 hx1 hy0 hy1)

/-- Error bound $|\tilde{h}_{Lk}(x, y) - xy| \le N^{-L}$ for $N, L \ge 1$ and
$x, y \in [0, 1]$. -/
theorem abs_approxMul_sub_mul_le {N L : ℕ} (hN : 0 < N) (hL : 0 < L) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |approxMul N L x y - x * y| ≤ ((N : ℝ) ^ L)⁻¹ :=
  le_of_lt (abs_approxMul_sub_mul_lt hN hL hx0 hx1 hy0 hy1)

/-! ## Section 5.1 (Figures 5 & 6): Depth-$L$ Sawtooth State Algebra -/

/-- Hidden neuron index type for one depth-$L$ copy of $\tilde{f}_{Lk}$ (Figure 5):
`Sum.inl ()` stores the running accumulator $\tilde{f}_{(t-1)k}(z)$, while `Sum.inr ⟨m, j⟩`
($0 \le m < k$, $0 \le j < 2^{m+1}$) stores the ReLU unit
$\mathrm{ReLU}(2^{m+1} T_{(t-1)k}(z) - j)$. -/
abbrev SqIdx (k : ℕ) : Type := Unit ⊕ (Σ m : Fin k, Fin (2 ^ (m.1 + 1)))

/-- Width $2^{k+1} - 1$ of one depth-$L$ quadratic approximation block (Figure 5). -/
def sqWidth (k : ℕ) : ℕ := 2 ^ (k + 1) - 1

theorem sqWidth_def (k : ℕ) : sqWidth k = 2 ^ (k + 1) - 1 := by rfl

theorem sqWidth_pos (k : ℕ) : 0 < sqWidth k := by
  rw [sqWidth_def]
  have h : 2 ≤ 2 ^ (k + 1) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega
  omega

/-- For every $N \ge 1$ and $k = \lfloor \log_2 N \rfloor$, the Figure-5 width satisfies
$2^{k+1} - 1 < 2N$. -/
theorem sqWidth_lt_two_mul {N : ℕ} (hN : 0 < N) : sqWidth (Nat.log 2 N) < 2 * N := by
  rw [sqWidth_def]
  have hlog : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (Nat.ne_of_gt hN)
  have hpow : 2 ^ (Nat.log 2 N + 1) = 2 * 2 ^ Nat.log 2 N := by rw [pow_succ]; ring
  omega

/-- Exact cardinality $|{\rm SqIdx}(k)| = 2^{k+1} - 1$. -/
theorem card_sqIdx (k : ℕ) : Fintype.card (SqIdx k) = sqWidth k := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, sqWidth_def]
  simp only [Fintype.card_fin]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ]; ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Bijection between `Fin (sqWidth k)` and `SqIdx k`. -/
def sqIdxEquiv (k : ℕ) : Fin (sqWidth k) ≃ SqIdx k :=
  (Fintype.equivFinOfCardEq (card_sqIdx k)).symm

/-- Hidden state vector after layer $t \ge 1$ of the Figure-5 network on $z \in [0, 1]$. -/
def sqState (k t : ℕ) (z : ℝ) : SqIdx k → ℝ
  | Sum.inl () => approxSq ((t - 1) * k) z
  | Sum.inr ⟨m, j⟩ => relu ((2 : ℝ) ^ (m.1 + 1) * sawtooth ((t - 1) * k) z - (j.1 : ℝ))

/-- Linear readout weights recovering $T_{tk}(z)$ from `sqState k t z`. -/
def sawtoothReadout (k : ℕ) : SqIdx k → ℝ
  | Sum.inl () => if k = 0 then 1 else 0
  | Sum.inr ⟨m, j⟩ =>
      if m.1 + 1 = k then (if j.1 = 0 then 1 else (-1 : ℝ) ^ j.1 * 2) else 0

/-- Linear readout weights recovering $\tilde{f}_{tk}(z)$ from `sqState k t z` for $t \ge 1$. -/
def approxSqReadout (k t : ℕ) : SqIdx k → ℝ
  | Sum.inl () => 1
  | Sum.inr ⟨m, j⟩ =>
      - ((if j.1 = 0 then (1 : ℝ) else (-1 : ℝ) ^ j.1 * 2) /
          (4 : ℝ) ^ ((t - 1) * k + (m.1 + 1)))

/-- Inter-stage linear transition matrix mapping `sqState k t z` to the pre-activations of
`sqState k (t + 1) z`. -/
def sqTransW (k t : ℕ) : SqIdx k → SqIdx k → ℝ
  | Sum.inl (), q => approxSqReadout k t q
  | Sum.inr ⟨m, _⟩, q => (2 : ℝ) ^ (m.1 + 1) * sawtoothReadout k q

/-- First-layer input weights mapping scalar $z \in [0, 1]$ to pre-activations of
`sqState k 1 z`. -/
def sqInitScale (k : ℕ) : SqIdx k → ℝ
  | Sum.inl () => 1
  | Sum.inr ⟨m, _⟩ => (2 : ℝ) ^ (m.1 + 1)

/-- Bias vector of each hidden layer in the Figure-5 network (every entry is $\le 0$). -/
def sqBias (k : ℕ) : SqIdx k → ℝ
  | Sum.inl () => 0
  | Sum.inr ⟨_, j⟩ => - (j.1 : ℝ)

theorem sqBias_nonpos (k : ℕ) (p : SqIdx k) : sqBias k p ≤ 0 := by
  cases p with
  | inl u => exact le_rfl
  | inr mj => exact neg_nonpos.mpr (Nat.cast_nonneg _)

theorem sqState_nonneg (k t : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (q : SqIdx k) :
    0 ≤ sqState k t z q := by
  cases q with
  | inl u => exact (approxSq_mem_Icc ((t - 1) * k) hz0 hz1).1
  | inr mj => exact relu_nonneg _

@[simp]
theorem sqState_zero (k t : ℕ) (q : SqIdx k) : sqState k t 0 q = 0 := by
  cases q with
  | inl u => simp [sqState]
  | inr mj =>
    simp only [sqState, sawtooth_zero_right, mul_zero, zero_sub]
    exact relu_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- Reading `sqState k t z` with `sawtoothReadout k` recovers $T_{tk}(z)$ for all $t \ge 1$ and
$z \in [0, 1]$. -/
theorem sum_sawtoothReadout_mul_sqState (k t : ℕ) (ht : 1 ≤ t) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ q : SqIdx k, sawtoothReadout k q * sqState k t z q) = sawtooth (t * k) z := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Fintype.sum_unique, sawtoothReadout, sqState]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simp only [hk0, ↓reduceIte, zero_mul, zero_add]
    let m₀ : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    rw [Finset.sum_eq_single m₀]
    · have hm₀ : m₀.1 + 1 = k := Nat.sub_add_cancel hk
      have hsawIcc := sawtooth_mem_Icc ((t - 1) * k) hz0 hz1
      have hre := sawtooth_eq_sum_fi_relu (n := m₀.1 + 1) (Nat.succ_pos m₀.1) hsawIcc.1 hsawIcc.2
      trans (∑ y : Fin (2 ^ (m₀.1 + 1)),
          (if y.1 = 0 then 1 else (-1 : ℝ) ^ y.1 * 2) *
            relu ((2 : ℝ) ^ (m₀.1 + 1) * sawtooth ((t - 1) * k) z - (y.1 : ℝ)))
      · refine Finset.sum_congr rfl (fun y _ ↦ ?_)
        simp [hm₀]
      · rw [← hre, sawtooth_add, hm₀]
        congr 1
        have : k + (t - 1) * k = (1 + (t - 1)) * k := by ring
        rw [this, Nat.add_sub_of_le ht]
    · intro m _ hne
      have hmne : m.1 + 1 ≠ k := by
        intro heq; apply hne; ext; dsimp [m₀]; omega
      exact Finset.sum_eq_zero (fun j _ ↦ by simp [hmne])
    · intro hnot; exact False.elim (hnot (Finset.mem_univ m₀))

private theorem sum_fin_offset_eq_sum_Icc (a k : ℕ) (f : ℕ → ℝ) :
    (∑ m : Fin k, f (a + (m.1 + 1))) = ∑ i ∈ Finset.Icc (a + 1) (a + k), f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have htop : a + (k + 1) = (a + k) + 1 := by omega
    rw [htop, Finset.sum_Icc_succ_top (by omega)]

/-- Reading `sqState k t z` with `approxSqReadout k t` recovers $\tilde{f}_{tk}(z)$ for all
$t \ge 1$ and $z \in [0, 1]$. -/
theorem sum_approxSqReadout_mul_sqState (k t : ℕ) (ht : 1 ≤ t) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (∑ q : SqIdx k, approxSqReadout k t q * sqState k t z q) = approxSq (t * k) z := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Fintype.sum_unique, approxSqReadout, sqState, one_mul]
  have hsawIcc := sawtooth_mem_Icc ((t - 1) * k) hz0 hz1
  have hinner :
      (∑ m : Fin k, ∑ j : Fin (2 ^ (m.1 + 1)),
        -((if j.1 = 0 then (1 : ℝ) else (-1 : ℝ) ^ j.1 * 2) /
            (4 : ℝ) ^ ((t - 1) * k + (m.1 + 1))) *
          relu ((2 : ℝ) ^ (m.1 + 1) * sawtooth ((t - 1) * k) z - (j.1 : ℝ))) =
      - ∑ m : Fin k,
          sawtooth ((t - 1) * k + (m.1 + 1)) z / (4 : ℝ) ^ ((t - 1) * k + (m.1 + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    have hre := sawtooth_eq_sum_fi_relu (n := m.1 + 1) (Nat.succ_pos m.1) hsawIcc.1 hsawIcc.2
    have hadd : sawtooth (m.1 + 1) (sawtooth ((t - 1) * k) z) =
        sawtooth ((t - 1) * k + (m.1 + 1)) z := by
      rw [sawtooth_add, Nat.add_comm]
    rw [← hadd, hre, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ ↦ by ring)
  rw [hinner, sum_fin_offset_eq_sum_Icc ((t - 1) * k) k (fun i ↦ sawtooth i z / (4 : ℝ) ^ i)]
  rw [approxSq_def, approxSq_def]
  have htk : (t - 1) * k + k = t * k := by
    have : (t - 1) * k + k = (t - 1 + 1) * k := by ring
    rw [this, Nat.sub_add_cancel ht]
  have hsplit :
      (∑ i ∈ Finset.Icc 1 (t * k), sawtooth i z / (4 : ℝ) ^ i) =
      (∑ i ∈ Finset.Icc 1 ((t - 1) * k), sawtooth i z / (4 : ℝ) ^ i) +
        (∑ i ∈ Finset.Icc ((t - 1) * k + 1) ((t - 1) * k + k), sawtooth i z / (4 : ℝ) ^ i) := by
    rw [← htk, ← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    · rw [Finset.disjoint_left]; intro i hi1 hi2
      simp only [Finset.mem_Icc] at hi1 hi2; omega
  rw [hsplit]; ring

/-- First ReLU layer computes `sqState k 1 z` from $z \ge 0$. -/
theorem relu_sqInitScale_eq_sqState_one (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (p : SqIdx k) :
    relu (sqInitScale k p * z + sqBias k p) = sqState k 1 z p := by
  cases p with
  | inl u =>
    simp [sqInitScale, sqBias, sqState, relu_of_nonneg hz0]
  | inr mj =>
    simp [sqInitScale, sqBias, sqState, sub_eq_add_neg]

/-- Inter-stage ReLU layer maps `sqState k t z` to `sqState k (t + 1) z` for $t \ge 1$ and
$z \in [0, 1]$. -/
theorem relu_sum_sqTransW_eq_sqState_succ (k t : ℕ) (ht : 1 ≤ t) {z : ℝ}
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (p : SqIdx k) :
    relu ((∑ q : SqIdx k, sqTransW k t p q * sqState k t z q) + sqBias k p) =
      sqState k (t + 1) z p := by
  cases p with
  | inl u =>
    dsimp only [sqTransW, sqBias]
    rw [add_zero, sum_approxSqReadout_mul_sqState k t ht hz0 hz1]
    change relu (approxSq (t * k) z) = approxSq ((t + 1 - 1) * k) z
    rw [Nat.add_sub_cancel]
    exact relu_of_nonneg (approxSq_mem_Icc (t * k) hz0 hz1).1
  | inr mj =>
    rcases mj with ⟨m, j⟩
    dsimp only [sqTransW, sqBias]
    have hmul :
        (∑ q : SqIdx k, (2 : ℝ) ^ (m.1 + 1) * sawtoothReadout k q * sqState k t z q) =
          (2 : ℝ) ^ (m.1 + 1) * ∑ q : SqIdx k, sawtoothReadout k q * sqState k t z q := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ ↦ by ring)
    rw [hmul, sum_sawtoothReadout_mul_sqState k t ht hz0 hz1]
    change relu ((2 : ℝ) ^ (m.1 + 1) * sawtooth (t * k) z + -(j.1 : ℝ)) =
      relu ((2 : ℝ) ^ (m.1 + 1) * sawtooth ((t + 1 - 1) * k) z - (j.1 : ℝ))
    rw [Nat.add_sub_cancel, sub_eq_add_neg]

/-! ## Section 5.1 (Figures 5 & 6): Standalone ReLU FNNs -/

/-- Hidden neuron index type for the Figure-6 product network: 3 parallel copies of `SqIdx k`
applied to $(x + y)/2$, $x$, and $y$. -/
abbrev MulIdx (k : ℕ) : Type := Fin 3 × SqIdx k

/-- Width $3(2^{k+1} - 1)$ of the Figure-6 product network. -/
def mulWidth (k : ℕ) : ℕ := 3 * sqWidth k

theorem mulWidth_def (k : ℕ) : mulWidth k = 3 * sqWidth k := by rfl

theorem mulWidth_lt_six_mul {N : ℕ} (hN : 0 < N) : mulWidth (Nat.log 2 N) < 6 * N := by
  have h := sqWidth_lt_two_mul hN
  rw [mulWidth_def]; omega

/-- Bijection between `Fin (mulWidth k)` and `MulIdx k`. -/
def mulIdxEquiv (k : ℕ) : Fin (mulWidth k) ≃ MulIdx k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl (Fin 3)) (sqIdxEquiv k))

/-- Input linear combination weights for the 3 parallel copies of $\tilde{f}_{Lk}$ in Figure 6:
copy $0$ takes $(a + b)/2$, copy $1$ takes $a$, copy $2$ takes $b$. -/
def mulCopyCoeff : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1 / 2
  | ⟨0, _⟩, ⟨1, _⟩ => 1 / 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨2, _⟩, ⟨0, _⟩ => 0
  | ⟨2, _⟩, ⟨1, _⟩ => 1

/-- Output polarization weights $(2, -1/2, -1/2)$ for the 3 parallel copies in Figure 6. -/
def mulOutWeight : Fin 3 → ℝ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -(1 / 2)
  | ⟨2, _⟩ => -(1 / 2)

/-- Input scalar fed to copy $c \in \{0, 1, 2\}$ of the polarized product approximation. -/
def mulCopyInput (c : Fin 3) (x y : ℝ) : ℝ :=
  mulCopyCoeff c 0 * x + mulCopyCoeff c 1 * y

theorem mulCopyInput_mem_Icc (c : Fin 3) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ mulCopyInput c x y ∧ mulCopyInput c x y ≤ 1 := by
  fin_cases c <;> dsimp [mulCopyInput, mulCopyCoeff] <;> constructor <;> linarith

theorem sum_mulOutWeight_approxSq (k L : ℕ) (x y : ℝ) :
    (∑ c : Fin 3, mulOutWeight c * approxSq (L * k) (mulCopyInput c x y)) =
      2 * approxSq (L * k) ((x + y) / 2) -
        (1 / 2 : ℝ) * approxSq (L * k) x - (1 / 2 : ℝ) * approxSq (L * k) y := by
  rw [Fin.sum_univ_three]
  dsimp [mulOutWeight, mulCopyInput, mulCopyCoeff]
  have h0 : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [h0]; simp; ring

private def approxSqFNNDims (N L : ℕ) : ℕ → ℕ :=
  fun i ↦ if i = 0 then 1 else if i = L + 1 then 1 else sqWidth (Nat.log 2 N)

private theorem approxSqFNNDims_eq {N L i : ℕ} (hi0 : i ≠ 0) (hiL1 : i ≠ L + 1) :
    approxSqFNNDims N L i = sqWidth (Nat.log 2 N) := by
  simp [approxSqFNNDims, hi0, hiL1]

/-- Depth-$L$ ReLU FNN realizing $\tilde{f}_{Lk}(x)$ on $[0, 1]$ with width
$2^{k+1} - 1 < 2N$ (Figure 5, `main.tex` lines 489–510). -/
def approxSqFNN (N L : ℕ) : ReLUFNN 1 L where
  dims := approxSqFNNDims N L
  dims_zero := rfl
  dims_last := by simp [approxSqFNNDims]
  W := fun i p q ↦
    let k := Nat.log 2 N
    if i = 0 then
      if hp : p.1 < sqWidth k then sqInitScale k (sqIdxEquiv k ⟨p.1, hp⟩) else 0
    else if i = L then
      if hq : q.1 < sqWidth k then approxSqReadout k L (sqIdxEquiv k ⟨q.1, hq⟩) else 0
    else
      if hp : p.1 < sqWidth k then
        if hq : q.1 < sqWidth k then
          sqTransW k i (sqIdxEquiv k ⟨p.1, hp⟩) (sqIdxEquiv k ⟨q.1, hq⟩)
        else 0
      else 0
  b := fun i p ↦
    let k := Nat.log 2 N
    if i = L then 0
    else if hp : p.1 < sqWidth k then sqBias k (sqIdxEquiv k ⟨p.1, hp⟩) else 0

/-- The Figure-5 ReLU FNN `approxSqFNN N L` has width strictly less than $2N$. -/
theorem approxSqFNN_width_lt {N L : ℕ} (hN : 0 < N) :
    (approxSqFNN N L).width < 2 * N := by
  refine lt_of_le_of_lt ?_ (sqWidth_lt_two_mul hN)
  rw [ReLUFNN.width_le_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact le_of_eq (approxSqFNNDims_eq (by omega) (by omega))

/-- The Figure-5 ReLU FNN `approxSqFNN N L` computes $\tilde{f}_{Lk}(x)$ exactly for all
$x \in [0, 1]$ and $L \ge 1$. -/
theorem approxSqFNN_eval {N L : ℕ} (hL : 0 < L) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (approxSqFNN N L).eval (fun _ : Fin 1 ↦ x) = approxSq (L * Nat.log 2 N) x := by
  let k := Nat.log 2 N
  have hhidden : ∀ t : ℕ, 1 ≤ t → t ≤ L →
      ∀ (p : Fin ((approxSqFNN N L).dims t)) (hp : p.1 < sqWidth k),
        (approxSqFNN N L).hiddenLayer (fun _ : Fin 1 ↦ x) t p =
          sqState k t x (sqIdxEquiv k ⟨p.1, hp⟩) := by
    intro t ht1 htL
    induction t with
    | zero => omega
    | succ t ih =>
      intro p hp
      rw [ReLUFNN.hiddenLayer_succ, ReLUFNN.preActivation_def, vecRelu_apply, Pi.add_apply]
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · have h0L : (0 : ℕ) ≠ L := Nat.ne_of_lt hL
        have hW : Matrix.mulVec ((approxSqFNN N L).W 0)
            ((approxSqFNN N L).hiddenLayer (fun _ : Fin 1 ↦ x) 0) p =
            sqInitScale k (sqIdxEquiv k ⟨p.1, hp⟩) * x := by
          simp only [Matrix.mulVec, dotProduct]
          have hdim0 : (approxSqFNN N L).dims 0 = 1 := rfl
          let j₀ : Fin ((approxSqFNN N L).dims 0) := ⟨0, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · rw [ReLUFNN.hiddenLayer_zero]; simp [approxSqFNN, hp, k]
          · intro j _ hj; exfalso; apply hj; ext; omega
          · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
        have hb : (approxSqFNN N L).b 0 p = sqBias k (sqIdxEquiv k ⟨p.1, hp⟩) := by
          simp [approxSqFNN, h0L, hp, k]
        rw [hW, hb]
        exact relu_sqInitScale_eq_sqState_one k hx0 _
      · have ht0 : t ≠ 0 := Nat.ne_of_gt htpos
        have htL' : t ≠ L := by omega
        have hdimt : (approxSqFNN N L).dims t = sqWidth k :=
          approxSqFNNDims_eq ht0 (by omega)
        have hW : Matrix.mulVec ((approxSqFNN N L).W t)
            ((approxSqFNN N L).hiddenLayer (fun _ : Fin 1 ↦ x) t) p =
            ∑ q : SqIdx k, sqTransW k t (sqIdxEquiv k ⟨p.1, hp⟩) q * sqState k t x q := by
          simp only [Matrix.mulVec, dotProduct]
          rw [← (sqIdxEquiv k).sum_comp]
          refine Finset.sum_bij (fun (j : Fin ((approxSqFNN N L).dims t)) _ ↦
              (⟨j.1, by rw [← hdimt]; exact j.2⟩ : Fin (sqWidth k)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun j _ ↦ ⟨⟨j.1, by rw [hdimt]; exact j.2⟩, Finset.mem_univ _, rfl⟩)
            (fun j _ ↦ ?_)
          have hj : j.1 < sqWidth k := by rw [← hdimt]; exact j.2
          rw [ih htpos (by omega) j hj]
          simp [approxSqFNN, ht0, htL', hp, hj, k]
        have hb : (approxSqFNN N L).b t p = sqBias k (sqIdxEquiv k ⟨p.1, hp⟩) := by
          simp [approxSqFNN, htL', hp, k]
        rw [hW, hb]
        exact relu_sum_sqTransW_eq_sqState_succ k t htpos hx0 hx1 _
  rw [ReLUFNN.eval_def, ReLUFNN.preActivation_def, Pi.add_apply]
  have hL0 : L ≠ 0 := Nat.ne_of_gt hL
  have hdimL : (approxSqFNN N L).dims L = sqWidth k := approxSqFNNDims_eq hL0 (by omega)
  have hbL : (approxSqFNN N L).b L (Fin.cast (approxSqFNN N L).dims_last.symm 0) = 0 := by
    simp [approxSqFNN]
  rw [hbL, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : Fin ((approxSqFNN N L).dims L),
        (approxSqFNN N L).W L (Fin.cast (approxSqFNN N L).dims_last.symm 0) j *
          (approxSqFNN N L).hiddenLayer (fun _ : Fin 1 ↦ x) L j) =
      ∑ q : SqIdx k, approxSqReadout k L q * sqState k L x q := by
    rw [← (sqIdxEquiv k).sum_comp]
    refine Finset.sum_bij (fun (j : Fin ((approxSqFNN N L).dims L)) _ ↦
        (⟨j.1, by rw [← hdimL]; exact j.2⟩ : Fin (sqWidth k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by rw [hdimL]; exact j.2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    have hj : j.1 < sqWidth k := by rw [← hdimL]; exact j.2
    rw [hhidden L hL le_rfl j hj]
    simp [approxSqFNN, hL0, hj, k]
  rw [hsum]
  exact sum_approxSqReadout_mul_sqState k L hL hx0 hx1

private def approxMulRawFNNDims (N L : ℕ) : ℕ → ℕ :=
  fun i ↦ if i = 0 then 2 else if i = L + 1 then 1 else mulWidth (Nat.log 2 N)

private theorem approxMulRawFNNDims_eq {N L i : ℕ} (hi0 : i ≠ 0) (hiL1 : i ≠ L + 1) :
    approxMulRawFNNDims N L i = mulWidth (Nat.log 2 N) := by
  simp [approxMulRawFNNDims, hi0, hiL1]

/-- Depth-$L$ ReLU FNN realizing the polarized product approximation $\tilde{g}_{Lk}(x, y)$ on
$[0, 1]^2$ with width $3(2^{k+1} - 1) < 6N$ (Figure 6, `main.tex` lines 511–524). -/
def approxMulRawFNN (N L : ℕ) : ReLUFNN 2 L where
  dims := approxMulRawFNNDims N L
  dims_zero := rfl
  dims_last := by simp [approxMulRawFNNDims]
  W := fun i p q ↦
    let k := Nat.log 2 N
    if i = 0 then
      if hp : p.1 < mulWidth k then
        if hq : q.1 < 2 then
          let ⟨c, idx⟩ := mulIdxEquiv k ⟨p.1, hp⟩
          sqInitScale k idx * mulCopyCoeff c ⟨q.1, hq⟩
        else 0
      else 0
    else if i = L then
      if hq : q.1 < mulWidth k then
        let ⟨c, idx⟩ := mulIdxEquiv k ⟨q.1, hq⟩
        mulOutWeight c * approxSqReadout k L idx
      else 0
    else
      if hp : p.1 < mulWidth k then
        if hq : q.1 < mulWidth k then
          let ⟨c₁, idx₁⟩ := mulIdxEquiv k ⟨p.1, hp⟩
          let ⟨c₂, idx₂⟩ := mulIdxEquiv k ⟨q.1, hq⟩
          if c₁ = c₂ then sqTransW k i idx₁ idx₂ else 0
        else 0
      else 0
  b := fun i p ↦
    let k := Nat.log 2 N
    if i = L then 0
    else if hp : p.1 < mulWidth k then sqBias k (mulIdxEquiv k ⟨p.1, hp⟩).2 else 0

/-- The Figure-6 ReLU FNN `approxMulRawFNN N L` has width strictly less than $6N$. -/
theorem approxMulRawFNN_width_lt {N L : ℕ} (hN : 0 < N) :
    (approxMulRawFNN N L).width < 6 * N := by
  refine lt_of_le_of_lt ?_ (mulWidth_lt_six_mul hN)
  rw [ReLUFNN.width_le_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  exact le_of_eq (approxMulRawFNNDims_eq (by omega) (by omega))

/-- The Figure-6 ReLU FNN `approxMulRawFNN N L` computes $\tilde{g}_{Lk}(x, y)$ exactly for all
$x, y \in [0, 1]$ and $L \ge 1$. -/
theorem approxMulRawFNN_eval {N L : ℕ} (hL : 0 < L) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (approxMulRawFNN N L).eval ![x, y] = approxMulRaw N L x y := by
  let k := Nat.log 2 N
  have hhidden : ∀ t : ℕ, 1 ≤ t → t ≤ L →
      ∀ (p : Fin ((approxMulRawFNN N L).dims t)) (hp : p.1 < mulWidth k),
        (approxMulRawFNN N L).hiddenLayer ![x, y] t p =
          sqState k t (mulCopyInput (mulIdxEquiv k ⟨p.1, hp⟩).1 x y)
            (mulIdxEquiv k ⟨p.1, hp⟩).2 := by
    intro t ht1 htL
    induction t with
    | zero => omega
    | succ t ih =>
      intro p hp
      rw [ReLUFNN.hiddenLayer_succ, ReLUFNN.preActivation_def, vecRelu_apply, Pi.add_apply]
      set c := (mulIdxEquiv k ⟨p.1, hp⟩).1
      set idx := (mulIdxEquiv k ⟨p.1, hp⟩).2
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · have h0L : (0 : ℕ) ≠ L := Nat.ne_of_lt hL
        have hW : Matrix.mulVec ((approxMulRawFNN N L).W 0)
            ((approxMulRawFNN N L).hiddenLayer ![x, y] 0) p =
            sqInitScale k idx * mulCopyInput c x y := by
          simp only [Matrix.mulVec, dotProduct]
          have hdim0 : (approxMulRawFNN N L).dims 0 = 2 := rfl
          have h2 :
              (∑ j : Fin ((approxMulRawFNN N L).dims 0),
                (approxMulRawFNN N L).W 0 p j * (approxMulRawFNN N L).hiddenLayer ![x, y] 0 j) =
              ∑ j : Fin 2,
                (approxMulRawFNN N L).W 0 p ⟨j.1, by omega⟩ *
                  (approxMulRawFNN N L).hiddenLayer ![x, y] 0 ⟨j.1, by omega⟩ := by
            refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
          rw [h2, Fin.sum_univ_two]
          simp only [approxMulRawFNN, hp, ↓reduceIte, ↓reduceDIte, ReLUFNN.hiddenLayer_zero,
            mulCopyInput, Fin.val_zero, Fin.val_one, Nat.zero_lt_two, Nat.one_lt_two, k]
          change sqInitScale k idx * mulCopyCoeff c 0 * (![x, y] 0) +
              sqInitScale k idx * mulCopyCoeff c 1 * (![x, y] 1) =
            sqInitScale k idx * (mulCopyCoeff c 0 * x + mulCopyCoeff c 1 * y)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        have hb : (approxMulRawFNN N L).b 0 p = sqBias k idx := by
          simp [approxMulRawFNN, h0L, hp, k, idx]
        rw [hW, hb]
        exact relu_sqInitScale_eq_sqState_one k (mulCopyInput_mem_Icc c hx0 hx1 hy0 hy1).1 idx
      · have ht0 : t ≠ 0 := Nat.ne_of_gt htpos
        have htL' : t ≠ L := by omega
        have hdimt : (approxMulRawFNN N L).dims t = mulWidth k :=
          approxMulRawFNNDims_eq ht0 (by omega)
        have hW : Matrix.mulVec ((approxMulRawFNN N L).W t)
            ((approxMulRawFNN N L).hiddenLayer ![x, y] t) p =
            ∑ q : SqIdx k, sqTransW k t idx q * sqState k t (mulCopyInput c x y) q := by
          simp only [Matrix.mulVec, dotProduct]
          have hsum_all :
              (∑ j : Fin ((approxMulRawFNN N L).dims t),
                (approxMulRawFNN N L).W t p j *
                  (approxMulRawFNN N L).hiddenLayer ![x, y] t j) =
              ∑ c₂ : Fin 3, ∑ q : SqIdx k,
                (if c = c₂ then sqTransW k t idx q else 0) *
                  sqState k t (mulCopyInput c₂ x y) q := by
            rw [← Fintype.sum_prod_type', ← (mulIdxEquiv k).sum_comp]
            refine Finset.sum_bij (fun (j : Fin ((approxMulRawFNN N L).dims t)) _ ↦
                (⟨j.1, by rw [← hdimt]; exact j.2⟩ : Fin (mulWidth k)))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j _ ↦ ⟨⟨j.1, by rw [hdimt]; exact j.2⟩, Finset.mem_univ _, rfl⟩)
              (fun j _ ↦ ?_)
            have hj : j.1 < mulWidth k := by rw [← hdimt]; exact j.2
            rw [ih htpos (by omega) j hj]
            simp [approxMulRawFNN, ht0, htL', hp, hj, k, c, idx]
          rw [hsum_all, Finset.sum_eq_single c]
          · simp
          · intro c₂ _ hne; exact Finset.sum_eq_zero (fun q _ ↦ by simp [hne.symm])
          · intro hnot; exact False.elim (hnot (Finset.mem_univ c))
        have hb : (approxMulRawFNN N L).b t p = sqBias k idx := by
          simp [approxMulRawFNN, htL', hp, k, idx]
        rw [hW, hb]
        have hcIcc := mulCopyInput_mem_Icc c hx0 hx1 hy0 hy1
        exact relu_sum_sqTransW_eq_sqState_succ k t htpos hcIcc.1 hcIcc.2 idx
  rw [ReLUFNN.eval_def, ReLUFNN.preActivation_def, Pi.add_apply]
  have hL0 : L ≠ 0 := Nat.ne_of_gt hL
  have hdimL : (approxMulRawFNN N L).dims L = mulWidth k := approxMulRawFNNDims_eq hL0 (by omega)
  have hbL : (approxMulRawFNN N L).b L (Fin.cast (approxMulRawFNN N L).dims_last.symm 0) = 0 := by
    simp [approxMulRawFNN]
  rw [hbL, add_zero]
  simp only [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : Fin ((approxMulRawFNN N L).dims L),
        (approxMulRawFNN N L).W L (Fin.cast (approxMulRawFNN N L).dims_last.symm 0) j *
          (approxMulRawFNN N L).hiddenLayer ![x, y] L j) =
      ∑ c : Fin 3, mulOutWeight c *
        ∑ q : SqIdx k, approxSqReadout k L q * sqState k L (mulCopyInput c x y) q := by
    have hsplit :
        (∑ c : Fin 3, mulOutWeight c *
          ∑ q : SqIdx k, approxSqReadout k L q * sqState k L (mulCopyInput c x y) q) =
        ∑ c : Fin 3, ∑ q : SqIdx k,
          (mulOutWeight c * approxSqReadout k L q) * sqState k L (mulCopyInput c x y) q := by
      refine Finset.sum_congr rfl (fun c _ ↦ ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ ↦ by ring)
    rw [hsplit, ← Fintype.sum_prod_type', ← (mulIdxEquiv k).sum_comp]
    refine Finset.sum_bij (fun (j : Fin ((approxMulRawFNN N L).dims L)) _ ↦
        (⟨j.1, by rw [← hdimL]; exact j.2⟩ : Fin (mulWidth k)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨⟨j.1, by rw [hdimL]; exact j.2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ ?_)
    have hj : j.1 < mulWidth k := by rw [← hdimL]; exact j.2
    rw [hhidden L hL le_rfl j hj]
    simp [approxMulRawFNN, hL0, hj, k]
  rw [hsum]
  have heval_c :
      (∑ c : Fin 3, mulOutWeight c *
        ∑ q : SqIdx k, approxSqReadout k L q * sqState k L (mulCopyInput c x y) q) =
      ∑ c : Fin 3, mulOutWeight c * approxSq (L * k) (mulCopyInput c x y) := by
    refine Finset.sum_congr rfl (fun c _ ↦ ?_)
    have hcIcc := mulCopyInput_mem_Icc c hx0 hx1 hy0 hy1
    rw [sum_approxSqReadout_mul_sqState k L hL hcIcc.1 hcIcc.2]
  rw [heval_c, sum_mulOutWeight_approxSq k L x y, approxMulRaw_def]

/-! ## Width Extension of Pure-Feed-Forward Transformers -/

/-- Truncation of a vector $y \in \mathbb{R}^D$ to its first $d \le D$ coordinates. -/
def truncateVec {d D : ℕ} (hd : d ≤ D) (y : Fin D → ℝ) : Fin d → ℝ :=
  fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩

@[simp] theorem truncateVec_apply {d D : ℕ} (hd : d ≤ D) (y : Fin D → ℝ) (i : Fin d) :
    truncateVec hd y i = y ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩ := by rfl

@[simp] theorem truncateVec_padVec {d D : ℕ} (hd : d ≤ D) (x : Fin d → ℝ) :
    truncateVec hd (padVec D x) = x := by ext i; simp [truncateVec, i.2]

private theorem sum_fin_dite_lt {m N : ℕ} (hm : m ≤ N) (f : Fin m → ℝ) :
    (∑ j : Fin N, if h : j.1 < m then f ⟨j.1, h⟩ else 0) = ∑ j : Fin m, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < m)]
  have hzero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < m),
        if h : j.1 < m then f ⟨j.1, h⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero (fun j hj ↦ ?_); rw [Finset.mem_filter] at hj; simp [hj.2]
  rw [hzero, add_zero]; symm
  refine Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ : Fin N))
    ?_ ?_ ?_ ?_
  · intro i _; simp [i.2]
  · intro i₁ _ i₂ _ hEq; ext; exact congr_arg (fun x : Fin N ↦ x.1) hEq
  · intro j hj; rw [Finset.mem_filter] at hj; exact ⟨⟨j.1, hj.2⟩, Finset.mem_univ _, rfl⟩
  · intro i _; simp [i.2]

/-- Width extension of a feed-forward layer from width $d$ to width $D \ge d$, acting on the top
$d$ coordinates and leaving coordinates $\ge d$ unchanged. -/
def FeedForwardLayer.extendWidth {d D : ℕ} (_hd : d ≤ D) (ff : FeedForwardLayer d) :
    FeedForwardLayer D where
  r := ff.r
  W1 := fun i j ↦ if h : j.1 < d then ff.W1 i ⟨j.1, h⟩ else 0
  W2 := fun i j ↦ if h : i.1 < d then ff.W2 ⟨i.1, h⟩ j else 0
  b1 := ff.b1
  b2 := padVec D ff.b2

@[simp]
theorem FeedForwardLayer.extendWidth_r {d D : ℕ} (hd : d ≤ D) (ff : FeedForwardLayer d) :
    (ff.extendWidth hd).r = ff.r := by rfl

theorem FeedForwardLayer.extendWidth_evalCol_lt {d D : ℕ} (hd : d ≤ D)
    (ff : FeedForwardLayer d) (y : Fin D → ℝ) (i : Fin D) (hi : i.1 < d) :
    (ff.extendWidth hd).evalCol y i = ff.evalCol (truncateVec hd y) ⟨i.1, hi⟩ := by
  dsimp only [FeedForwardLayer.extendWidth]
  rw [FeedForwardLayer.evalCol_def, FeedForwardLayer.evalCol_def]; simp only [Pi.add_apply]
  have hW1 :
      Matrix.mulVec (fun (k : Fin ff.r) (j : Fin D) ↦
        if h : j.1 < d then ff.W1 k ⟨j.1, h⟩ else 0) y =
      Matrix.mulVec ff.W1 (truncateVec hd y) := by
    ext k; simp only [Matrix.mulVec, dotProduct]
    have hcongr :
        (∑ j : Fin D, (if h : j.1 < d then ff.W1 k ⟨j.1, h⟩ else 0) * y j) =
          ∑ j : Fin D, if h : j.1 < d then
            ff.W1 k ⟨j.1, h⟩ * truncateVec hd y ⟨j.1, h⟩ else 0 := by
      refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      by_cases hj : j.1 < d <;> simp [hj, truncateVec]
    rw [hcongr, sum_fin_dite_lt hd (fun j : Fin d ↦ ff.W1 k j * truncateVec hd y j)]
  rw [hW1, padVec_apply_lt D ff.b2 i hi]; congr 2
  simp [Matrix.mulVec, dotProduct, hi]

theorem FeedForwardLayer.extendWidth_evalCol_ge {d D : ℕ} (hd : d ≤ D)
    (ff : FeedForwardLayer d) (y : Fin D → ℝ) (i : Fin D) (hi : d ≤ i.1) :
    (ff.extendWidth hd).evalCol y i = y i := by
  have hnot : ¬ (i.1 < d) := Nat.not_lt.mpr hi
  dsimp only [FeedForwardLayer.extendWidth]; rw [FeedForwardLayer.evalCol_def]
  simp [Pi.add_apply, Matrix.mulVec, dotProduct, hnot, hi]

theorem FeedForwardLayer.truncateVec_extendWidth_evalCol {d D : ℕ} (hd : d ≤ D)
    (ff : FeedForwardLayer d) (y : Fin D → ℝ) :
    truncateVec hd ((ff.extendWidth hd).evalCol y) = ff.evalCol (truncateVec hd y) := by
  ext i; exact ff.extendWidth_evalCol_lt hd y ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩ i.2

/-- Width extension of a pure-feed-forward Transformer block from width $d$ to width $D \ge d$. -/
def TransformerBlock.extendWidth {d D : ℕ} (hd : d ≤ D) (tb : TransformerBlock d) :
    TransformerBlock D := TransformerBlock.ofFF (tb.ff.extendWidth hd)

/-- Width extension of a pure-feed-forward Transformer network from width $d$ to width $D \ge d$. -/
def TransformerNetwork.extendWidth {d D : ℕ} (hd : d ≤ D) (tf : TransformerNetwork d) :
    TransformerNetwork D where
  blocks := tf.blocks.map (TransformerBlock.extendWidth hd)

@[simp] theorem TransformerNetwork.extendWidth_width {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) : (tf.extendWidth hd).width = D :=
  TransformerNetwork.width_def _

@[simp] theorem TransformerNetwork.extendWidth_depth {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) : (tf.extendWidth hd).depth = tf.depth := by
  simp [TransformerNetwork.extendWidth, TransformerNetwork.depth_def]

theorem TransformerNetwork.extendWidth_isPureFF {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) : (tf.extendWidth hd).IsPureFF := by
  rw [TransformerNetwork.isPureFF_def]; intro tb htb
  rw [TransformerNetwork.extendWidth, List.mem_map] at htb
  rcases htb with ⟨b, _, rfl⟩; simp [TransformerBlock.extendWidth]

theorem TransformerNetwork.extendWidth_isSingleHead {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) : (tf.extendWidth hd).IsSingleHead :=
  (tf.extendWidth_isPureFF hd).isSingleHead

theorem TransformerNetwork.extendWidth_hasBoundedHiddenDim {d D : ℕ} (hd : d ≤ D)
    {tf : TransformerNetwork d} (hDim : tf.HasBoundedHiddenDim) :
    (tf.extendWidth hd).HasBoundedHiddenDim := by
  rw [TransformerNetwork.hasBoundedHiddenDim_def] at hDim ⊢
  intro tb htb
  rw [TransformerNetwork.extendWidth, List.mem_map] at htb
  rcases htb with ⟨b, hb, rfl⟩
  simp only [TransformerBlock.extendWidth, TransformerBlock.ofFF_ff, TransformerBlock.ofFF_attn,
    FeedForwardLayer.extendWidth_r]
  exact ⟨le_trans (hDim b hb).1 hd, AttentionLayer.id_m_le D⟩

theorem TransformerNetwork.truncateVec_extendWidth_evalCol {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) (y : Fin D → ℝ) :
    truncateVec hd ((tf.extendWidth hd).evalCol y) = tf.evalCol (truncateVec hd y) := by
  obtain ⟨blocks⟩ := tf
  induction blocks generalizing y with
  | nil => simp [TransformerNetwork.extendWidth]
  | cons tb tbs ih =>
    simp only [TransformerNetwork.extendWidth] at ih ⊢
    simp only [List.map_cons, TransformerNetwork.evalCol_cons,
      TransformerBlock.extendWidth, TransformerBlock.ofFF_ff]
    rw [ih ((tb.ff.extendWidth hd).evalCol y), FeedForwardLayer.truncateVec_extendWidth_evalCol]

theorem TransformerNetwork.extendWidth_evalCol_lt {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) (y : Fin D → ℝ) (i : Fin D) (hi : i.1 < d) :
    (tf.extendWidth hd).evalCol y i = tf.evalCol (truncateVec hd y) ⟨i.1, hi⟩ := by
  simpa [truncateVec] using congr_fun (tf.truncateVec_extendWidth_evalCol hd y) ⟨i.1, hi⟩

theorem TransformerNetwork.extendWidth_evalCol_ge {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) (y : Fin D → ℝ) (i : Fin D) (hi : d ≤ i.1) :
    (tf.extendWidth hd).evalCol y i = y i := by
  obtain ⟨blocks⟩ := tf
  induction blocks generalizing y with
  | nil => simp [TransformerNetwork.extendWidth]
  | cons tb tbs ih =>
    simp only [TransformerNetwork.extendWidth] at ih ⊢
    simp only [List.map_cons, TransformerNetwork.evalCol_cons,
      TransformerBlock.extendWidth, TransformerBlock.ofFF_ff]
    rw [ih ((tb.ff.extendWidth hd).evalCol y),
      FeedForwardLayer.extendWidth_evalCol_ge hd tb.ff y i hi]

@[simp] theorem TransformerNetwork.extendWidth_evalCol_padVec {d D : ℕ} (hd : d ≤ D)
    (tf : TransformerNetwork d) (x : Fin d → ℝ) :
    (tf.extendWidth hd).evalCol (padVec D x) = padVec D (tf.evalCol x) := by
  ext i
  by_cases hi : i.1 < d
  · rw [tf.extendWidth_evalCol_lt hd (padVec D x) i hi, truncateVec_padVec,
      padVec_apply_lt D (tf.evalCol x) i hi]
  · have hge : d ≤ i.1 := Nat.not_lt.mp hi
    rw [tf.extendWidth_evalCol_ge hd (padVec D x) i hge, padVec_apply_ge D x i hge,
      padVec_apply_ge D (tf.evalCol x) i hge]

/-- Lemma 5 applied directly to the Figure-6 ReLU FNN (`approxMulRawFNN N L`): for any
$N, L \ge 1$, there exists a single-head pure-feed-forward Transformer network of width $12N$,
depth $L$, and bounded hidden dimensions ($r \le 12N$, $m \le 12N$) realizing
$\tilde{g}_{Lk}(x, y)$ on $[0, 1]^2$ with error $< N^{-L}$. -/
theorem exists_approxMulRaw_transformerNetwork_width_twelve_mul {N L : ℕ}
    (hN : 0 < N) (hL : 0 < L) :
    ∃ tf : TransformerNetwork (12 * N),
      tf.width = 12 * N ∧ tf.depth = L ∧ tf.IsSingleHead ∧ tf.IsPureFF ∧
      tf.HasBoundedHiddenDim ∧ tf.HasAtMostOneAttnLayer ∧
      ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
        tf.evalCol (padVec (12 * N) ![x, y]) ⟨0, by omega⟩ = approxMulRaw N L x y ∧
        |tf.evalCol (padVec (12 * N) ![x, y]) ⟨0, by omega⟩ - x * y| < ((N : ℝ) ^ L)⁻¹ := by
  have h2 : 2 ≤ 6 * N := by omega
  have hW : (approxMulRawFNN N L).width ≤ 6 * N := le_of_lt (approxMulRawFNN_width_lt hN)
  obtain ⟨tf₀, _, hdepth, _, _, hDim₀, _, hEval₀⟩ :=
    exists_transformerNetwork_of_reluFNN_width_le (approxMulRawFNN N L) hL h2 hW
  have hle : 2 * (6 * N) ≤ 12 * N := by omega
  let tf : TransformerNetwork (12 * N) := tf₀.extendWidth hle
  have hPure : tf.IsPureFF := tf₀.extendWidth_isPureFF hle
  refine ⟨tf, tf₀.extendWidth_width hle, by rw [tf₀.extendWidth_depth hle, hdepth],
    hPure.isSingleHead, hPure, tf₀.extendWidth_hasBoundedHiddenDim hle hDim₀,
    hPure.hasAtMostOneAttnLayer, ?_⟩
  intro x y hx0 hx1 hy0 hy1
  have hnn : VecNonneg (![x, y] : Fin 2 → ℝ) := (vecNonneg_def _).mpr (fun i ↦ by
    fin_cases i
    · exact hx0
    · exact hy0)
  have hpad : padVec (12 * N) (![x, y] : Fin 2 → ℝ) =
      padVec (12 * N) (padVec (2 * (6 * N)) (![x, y] : Fin 2 → ℝ)) := by
    ext i
    by_cases h2i : i.1 < 2
    · rw [padVec_apply_lt (12 * N) _ i h2i, padVec_apply_lt (12 * N) _ i (by omega)]
      exact (padVec_apply_lt (2 * (6 * N)) _ ⟨i.1, by omega⟩ h2i).symm
    · have h2ge : 2 ≤ i.1 := Nat.not_lt.mp h2i
      rw [padVec_apply_ge _ _ i h2ge]
      by_cases h12i : i.1 < 2 * (6 * N)
      · rw [padVec_apply_lt _ _ i h12i, padVec_apply_ge _ _ ⟨i.1, h12i⟩ h2ge]
      · rw [padVec_apply_ge _ _ i (Nat.not_lt.mp h12i)]
  have heq : tf.evalCol (padVec (12 * N) ![x, y]) ⟨0, by omega⟩ = approxMulRaw N L x y := by
    rw [hpad, tf₀.extendWidth_evalCol_padVec hle, padVec_apply_lt _ _ ⟨0, by omega⟩ (by omega),
      hEval₀ ![x, y] hnn (by omega), approxMulRawFNN_eval hL hx0 hx1 hy0 hy1]
  exact ⟨heq, by rw [heq]; exact abs_approxMulRaw_sub_mul_lt hN hL hx0 hx1 hy0 hy1⟩

end Papers.arxiv_2502_11467

end
