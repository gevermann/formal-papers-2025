module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Jorge Martínez Martín,
   Sergio Muñiz Subiñas, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Prime Factorization Equation from a Tensor Network Perspective", arXiv:2508.00907,
   https://arxiv.org/abs/2508.00907. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Popcount
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Arithmetic Background and Tensor-Network Performance Metrics

This module formalizes the number-theoretic background, composite divisor register bounds, and
approximate tensor-train evaluation metrics used in the tensor-network factorization framework of
Mata Ali et al. (`arXiv:2508.00907`).

## Main declarations

* Fermat factorization and parity reduction:
  `fermat_factorization_sq_sub`, `fermat_factorization_sq_sub_nat`,
  `fermat_semiprime_identity_int`, `fermat_semiprime_identity`, `even_nontrivial_divisor`.
* Composite divisor and register bounds:
  `exists_nontrivial_divisor_le_sqrt`, `three_le_of_composite_lt_two_pow`,
  `nontrivial_divisor_lt_two_pow_sub_one`, `exists_divisor_lt_two_pow_ceil_half`.
* Exact bond dimensions and compression factor:
  `exactBondDimBottomUp`, `exactBondDimBottomUp_pos`,
  `exactBondDimLeftRight`, `exactBondDimLeftRight_pos`, `exactBondDimLeftRight_even`,
  `exactBondDimLeftRight_le_bottomUp`,
  `compressionFactor`, `compressionFactor_pos`, `compressionFactor_mul_eq`.
* Bit counts, zero-bit proportion, and bit-flip error:
  `oneBitCount`, `zeroBitCount`, `oneBitCount_add_zeroBitCount`, `oneBitCount_eq_popcount`,
  `zeroBitCount_eq_sub_popcount`, `zeroBitProportion`, `zeroBitProportion_nonneg`,
  `zeroBitProportion_le_one`, `zeroBitProportion_eq_div_add`,
  `bitFlipError`, `bitFlipError_eq_oneBitCount_div`, `bitFlipError_eq_bitHammingDist_div`,
  `bitFlipError_nonneg`, `bitFlipError_le_one`, `bitFlipError_eq_zero_iff`,
  `bitFlipError_eq_zero_iff_eq`, `bitFlipError_comm`, `bitFlipError_self`.

## Source correspondence

* `templateArxiv.tex`:
  * Section 2 ("Background"), Eqs. (1)–(2): `fermat_factorization_sq_sub`,
    `fermat_factorization_sq_sub_nat`, `fermat_semiprime_identity_int`,
    `fermat_semiprime_identity`, `even_nontrivial_divisor`.
  * Section 3.1.3 ("Binary multiplication of two numbers") & Section 3.2
    ("Tensor Network equation"): `exists_nontrivial_divisor_le_sqrt`,
    `three_le_of_composite_lt_two_pow`, `nontrivial_divisor_lt_two_pow_sub_one`,
    `exists_divisor_lt_two_pow_ceil_half`.
  * Section 4.2 ("Approximated case"), Eqs. (24)–(27): `exactBondDimBottomUp`,
    `exactBondDimLeftRight`, `compressionFactor`, `oneBitCount`, `zeroBitCount`,
    `zeroBitProportion`, `bitFlipError`, and their algebraic/analytic properties.
-/

@[expose] public section

namespace Papers.arxiv_2508_00907

/-! ### Fermat factorization identities and parity reduction -/

/-- Difference-of-squares algebraic identity on `ℤ`: `(a + b) * (a - b) = a ^ 2 - b ^ 2`. -/
theorem fermat_factorization_sq_sub (a b : ℤ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

/-- Difference-of-squares algebraic identity on `ℕ` for `b ≤ a`. -/
theorem fermat_factorization_sq_sub_nat {a b : ℕ} (hba : b ≤ a) :
    (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  have hsq : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba 2
  zify [hba, hsq]
  ring

/-- Fermat's semiprime identity on `ℤ` for odd factors `p` and `q`, without requiring `q ≤ p`. -/
theorem fermat_semiprime_identity_int {N p q : ℤ} (hN : N = p * q) (hp : Odd p) (hq : Odd q) :
    ((p + q) / 2) ^ 2 - ((p - q) / 2) ^ 2 = N := by
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨m, rfl⟩ := hq
  have h1 : (2 * k + 1 + (2 * m + 1)) / 2 = k + m + 1 := by omega
  have h2 : (2 * k + 1 - (2 * m + 1)) / 2 = k - m := by omega
  rw [h1, h2, hN]
  ring

/-- Fermat's semiprime identity on `ℕ`: for odd `p, q` with `q ≤ p` and `N = p * q`,
`((p + q) / 2) ^ 2 - ((p - q) / 2) ^ 2 = N`. -/
theorem fermat_semiprime_identity {N p q : ℕ} (hN : N = p * q) (hp : Odd p) (hq : Odd q)
    (hqp : q ≤ p) : ((p + q) / 2) ^ 2 - ((p - q) / 2) ^ 2 = N := by
  have hle : (p - q) / 2 ≤ (p + q) / 2 := Nat.div_le_div_right (by omega)
  have hsq : ((p - q) / 2) ^ 2 ≤ ((p + q) / 2) ^ 2 := Nat.pow_le_pow_left hle 2
  zify [hqp, hsq]
  have hpz : Odd (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp
    exact ⟨k, by omega⟩
  have hqz : Odd (q : ℤ) := by
    obtain ⟨m, hm⟩ := hq
    exact ⟨m, by omega⟩
  exact fermat_semiprime_identity_int (N := (N : ℤ)) (p := p) (q := q)
    (by exact_mod_cast hN) hpz hqz

/-- Every even integer strictly greater than `2` has `2` as a nontrivial divisor. -/
theorem even_nontrivial_divisor {N : ℕ} (hN2 : 2 < N) (heven : Even N) :
    1 < 2 ∧ 2 < N ∧ 2 ∣ N :=
  ⟨by decide, hN2, even_iff_two_dvd.mp heven⟩

/-! ### Composite divisor and reduced register bounds -/

private theorem four_le_of_composite {N : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N) : 4 ≤ N := by
  by_contra hlt
  have hle : N ≤ 3 := by omega
  interval_cases N
  · exact hcomp Nat.prime_two
  · exact hcomp Nat.prime_three

/-- Every composite integer `N > 1` has a nontrivial divisor `d` satisfying `d * d ≤ N`. -/
theorem exists_nontrivial_divisor_le_sqrt {N : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N) :
    ∃ d, 1 < d ∧ d < N ∧ d ∣ N ∧ d * d ≤ N := by
  refine ⟨N.minFac, ?_, ?_, N.minFac_dvd, ?_⟩
  · exact (Nat.minFac_prime (by omega)).one_lt
  · have hdvd : N.minFac ∣ N := N.minFac_dvd
    have hle : N.minFac ≤ N := Nat.le_of_dvd (by omega) hdvd
    have hne : N.minFac ≠ N := by
      intro heq
      exact hcomp (heq ▸ Nat.minFac_prime (by omega))
    omega
  · simpa [sq] using Nat.minFac_sq_le_self (by omega) hcomp

/-- An `n`-bit composite integer (`1 < N < 2 ^ n`) satisfies `3 ≤ n`. -/
theorem three_le_of_composite_lt_two_pow {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) : 3 ≤ n := by
  have h4 : 4 ≤ N := four_le_of_composite h1 hcomp
  by_contra hlt
  have hn : n ≤ 2 := by omega
  have hpow : 2 ^ n ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hn
  omega

/-- Every nontrivial divisor `d` of an `n`-bit integer `N < 2 ^ n` fits in `n - 1` bits, i.e.,
`d < 2 ^ (n - 1)`. -/
theorem nontrivial_divisor_lt_two_pow_sub_one {N n d : ℕ} (hN : N < 2 ^ n) (h1 : 1 < d)
    (hdN : d < N) (hdvd : d ∣ N) : d < 2 ^ (n - 1) := by
  have hq_pos : 0 < N / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hq_ne : N / d ≠ 1 := by
    intro hq1
    have hmul := Nat.mul_div_cancel' hdvd
    rw [hq1, mul_one] at hmul
    omega
  have hq2 : 2 ≤ N / d := by omega
  have h2d : 2 * d ≤ N := by
    calc
      2 * d ≤ (N / d) * d := Nat.mul_le_mul_right d hq2
      _ = d * (N / d) := Nat.mul_comm _ _
      _ = N := Nat.mul_div_cancel' hdvd
  have h4 : 4 ≤ N := by omega
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    rw [hn_eq, pow_zero] at hN
    omega
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [pow_succ']
  omega

/-- For every `n`-bit composite integer `N < 2 ^ n`, there exists a nontrivial divisor `d ∣ N`
representable in `⌈n / 2⌉ = (n + 1) / 2` bits while its complementary cofactor `N / d` fits in
`n - 1` bits. -/
theorem exists_divisor_lt_two_pow_ceil_half {N n : ℕ} (h1 : 1 < N) (hcomp : ¬ Nat.Prime N)
    (hN : N < 2 ^ n) :
    ∃ d, 1 < d ∧ d < N ∧ d ∣ N ∧ d < 2 ^ ((n + 1) / 2) ∧ N / d < 2 ^ (n - 1) := by
  obtain ⟨d, hd1, hdN, hdvd, hdsq⟩ := exists_nontrivial_divisor_le_sqrt h1 hcomp
  refine ⟨d, hd1, hdN, hdvd, ?_, ?_⟩
  · have hle : n ≤ 2 * ((n + 1) / 2) := by omega
    have hpow : 2 ^ n ≤ 2 ^ (2 * ((n + 1) / 2)) := Nat.pow_le_pow_right (by omega) hle
    have hsq : d * d < 2 ^ ((n + 1) / 2) * 2 ^ ((n + 1) / 2) := by
      calc
        d * d ≤ N := hdsq
        _ < 2 ^ n := hN
        _ ≤ 2 ^ (2 * ((n + 1) / 2)) := hpow
        _ = 2 ^ ((n + 1) / 2) * 2 ^ ((n + 1) / 2) := by
          rw [mul_comm, pow_mul, sq]
    by_contra hge
    have hle_d : 2 ^ ((n + 1) / 2) ≤ d := by omega
    have hmul : 2 ^ ((n + 1) / 2) * 2 ^ ((n + 1) / 2) ≤ d * d := Nat.mul_le_mul hle_d hle_d
    omega
  · have hq1 : 1 < N / d := by
      have hmul := Nat.mul_div_cancel' hdvd
      by_contra hle1
      have hq_le : N / d ≤ 1 := by omega
      interval_cases hq : N / d
      · omega
      · omega
    have hqN : N / d < N := Nat.div_lt_self (by omega) hd1
    have hqdvd : N / d ∣ N := Nat.div_dvd_of_dvd hdvd
    exact nontrivial_divisor_lt_two_pow_sub_one hN hq1 hqN hqdvd

/-! ### Exact bond dimensions, compression factor, and bit metrics -/

/-- Exact uncompressed maximum bond dimension `r_max = √(6 ^ (n / 2))` for bottom-up
contraction on an `n`-bit instance. -/
noncomputable def exactBondDimBottomUp (n : ℕ) : ℝ :=
  Real.sqrt ((6 : ℝ) ^ ((n : ℝ) / 2))

/-- Definitional expansion of `exactBondDimBottomUp`. -/
theorem exactBondDimBottomUp_def (n : ℕ) :
    exactBondDimBottomUp n = Real.sqrt ((6 : ℝ) ^ ((n : ℝ) / 2)) := rfl

/-- The bottom-up exact bond dimension is strictly positive for all `n`. -/
theorem exactBondDimBottomUp_pos (n : ℕ) : 0 < exactBondDimBottomUp n := by
  rw [exactBondDimBottomUp_def]
  positivity

/-- Exact uncompressed maximum bond dimension `r_max = √(4 ^ (n / 2))` for left-to-right
contraction on an `n`-bit instance. -/
noncomputable def exactBondDimLeftRight (n : ℕ) : ℝ :=
  Real.sqrt ((4 : ℝ) ^ ((n : ℝ) / 2))

/-- Definitional expansion of `exactBondDimLeftRight`. -/
theorem exactBondDimLeftRight_def (n : ℕ) :
    exactBondDimLeftRight n = Real.sqrt ((4 : ℝ) ^ ((n : ℝ) / 2)) := rfl

/-- The left-to-right exact bond dimension is strictly positive for all `n`. -/
theorem exactBondDimLeftRight_pos (n : ℕ) : 0 < exactBondDimLeftRight n := by
  rw [exactBondDimLeftRight_def]
  positivity

/-- For even bit-length `n = 2 * k`, the left-to-right exact bond dimension simplifies to
`2 ^ k`. -/
@[simp]
theorem exactBondDimLeftRight_even (k : ℕ) : exactBondDimLeftRight (2 * k) = (2 : ℝ) ^ k := by
  rw [exactBondDimLeftRight_def]
  have hexp : (((2 * k : ℕ) : ℝ) / 2) = (k : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_natCast]
  have hfour : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  rw [hfour, Real.sqrt_sq (by positivity)]

/-- The left-to-right exact bond dimension never exceeds the bottom-up exact bond dimension. -/
theorem exactBondDimLeftRight_le_bottomUp (n : ℕ) :
    exactBondDimLeftRight n ≤ exactBondDimBottomUp n := by
  rw [exactBondDimLeftRight_def, exactBondDimBottomUp_def]
  apply Real.sqrt_le_sqrt
  exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)

/-- Compression factor `C_max = r_max / χ_min` comparing the exact uncompressed bond dimension
`rMax` to the minimal successful tensor-train bond dimension `chiMin`. -/
noncomputable def compressionFactor (rMax chiMin : ℝ) : ℝ := rMax / chiMin

/-- Definitional expansion of `compressionFactor`. -/
theorem compressionFactor_def (rMax chiMin : ℝ) :
    compressionFactor rMax chiMin = rMax / chiMin := rfl

/-- The compression factor is strictly positive whenever `0 < rMax` and `0 < chiMin`. -/
theorem compressionFactor_pos {rMax chiMin : ℝ} (hr : 0 < rMax) (hc : 0 < chiMin) :
    0 < compressionFactor rMax chiMin := by
  rw [compressionFactor_def]
  exact div_pos hr hc

/-- Multiplying the compression factor by `chiMin` recovers `rMax` whenever `0 < chiMin`. -/
theorem compressionFactor_mul_eq {rMax chiMin : ℝ} (hc : 0 < chiMin) :
    compressionFactor rMax chiMin * chiMin = rMax := by
  rw [compressionFactor_def]
  exact div_mul_cancel₀ rMax hc.ne'

/-- Number of `1`-bits of `x` within bit indices `0, ..., n - 1`. -/
def oneBitCount (n x : ℕ) : ℕ :=
  ((Finset.range n).filter fun i ↦ x.testBit i = true).card

/-- Definitional expansion of `oneBitCount`. -/
theorem oneBitCount_def (n x : ℕ) :
    oneBitCount n x = ((Finset.range n).filter fun i ↦ x.testBit i = true).card := rfl

/-- Number of `0`-bits of `x` within bit indices `0, ..., n - 1`. -/
def zeroBitCount (n x : ℕ) : ℕ :=
  ((Finset.range n).filter fun i ↦ x.testBit i = false).card

/-- Definitional expansion of `zeroBitCount`. -/
theorem zeroBitCount_def (n x : ℕ) :
    zeroBitCount n x = ((Finset.range n).filter fun i ↦ x.testBit i = false).card := rfl

@[simp]
theorem oneBitCount_zero_left (x : ℕ) : oneBitCount 0 x = 0 := by
  simp [oneBitCount_def]

@[simp]
theorem zeroBitCount_zero_left (x : ℕ) : zeroBitCount 0 x = 0 := by
  simp [zeroBitCount_def]

/-- In an `n`-bit window, the counts of `1`-bits and `0`-bits of `x` partition `n`. -/
theorem oneBitCount_add_zeroBitCount (n x : ℕ) : oneBitCount n x + zeroBitCount n x = n := by
  rw [oneBitCount_def, zeroBitCount_def]
  have hcongr : (Finset.range n).filter (fun i ↦ x.testBit i = false) =
      (Finset.range n).filter (fun i ↦ ¬ x.testBit i = true) := by
    ext i
    simp only [Finset.mem_filter, Bool.not_eq_true]
  rw [hcongr, Finset.card_filter_add_card_filter_not, Finset.card_range]

/-- The `1`-bit count in an `n`-bit window is at most `n`. -/
theorem oneBitCount_le (n x : ℕ) : oneBitCount n x ≤ n := by
  have h := oneBitCount_add_zeroBitCount n x
  omega

/-- The `0`-bit count in an `n`-bit window is at most `n`. -/
theorem zeroBitCount_le (n x : ℕ) : zeroBitCount n x ≤ n := by
  have h := oneBitCount_add_zeroBitCount n x
  omega

/-- Whenever `x < 2 ^ n`, its `1`-bit count over `0, ..., n - 1` equals `x.popcount`. -/
theorem oneBitCount_eq_popcount {n x : ℕ} (hx : x < 2 ^ n) : oneBitCount n x = x.popcount := by
  rw [oneBitCount_def, Nat.popcount_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.equivBitIndices_apply,
    List.mem_toFinset, Nat.mem_bitIndices]
  constructor
  · intro hi
    exact hi.2
  · intro hi
    refine ⟨?_, hi⟩
    have h2i : 2 ^ i ≤ x := Nat.ge_two_pow_of_testBit hi
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (h2i.trans_lt hx)

/-- Whenever `x < 2 ^ n`, its `0`-bit count over `0, ..., n - 1` equals `n - x.popcount`. -/
theorem zeroBitCount_eq_sub_popcount {n x : ℕ} (hx : x < 2 ^ n) :
    zeroBitCount n x = n - x.popcount := by
  have hsum := oneBitCount_add_zeroBitCount n x
  rw [oneBitCount_eq_popcount hx] at hsum
  omega

/-- Proportion of zero bits `n_0 = zeroBitCount n x / n` in an `n`-bit representation of `x`. -/
noncomputable def zeroBitProportion (n x : ℕ) : ℝ :=
  (zeroBitCount n x : ℝ) / (n : ℝ)

/-- Definitional expansion of `zeroBitProportion`. -/
theorem zeroBitProportion_def (n x : ℕ) :
    zeroBitProportion n x = (zeroBitCount n x : ℝ) / (n : ℝ) := rfl

/-- The zero-bit proportion is always nonnegative. -/
theorem zeroBitProportion_nonneg (n x : ℕ) : 0 ≤ zeroBitProportion n x := by
  rw [zeroBitProportion_def]
  positivity

/-- For `0 < n`, the zero-bit proportion is at most `1`. -/
theorem zeroBitProportion_le_one {n x : ℕ} (hn : 0 < n) : zeroBitProportion n x ≤ 1 := by
  rw [zeroBitProportion_def, div_le_one (by exact_mod_cast hn)]
  exact_mod_cast zeroBitCount_le n x

/-- The zero-bit proportion equals `n(x, 0) / (n(x, 0) + n(x, 1))`. -/
theorem zeroBitProportion_eq_div_add (n x : ℕ) :
    zeroBitProportion n x =
      (zeroBitCount n x : ℝ) / ((zeroBitCount n x : ℝ) + (oneBitCount n x : ℝ)) := by
  rw [zeroBitProportion_def]
  have hsum : (zeroBitCount n x : ℝ) + (oneBitCount n x : ℝ) = (n : ℝ) := by
    exact_mod_cast (add_comm (zeroBitCount n x) (oneBitCount n x)).trans
      (oneBitCount_add_zeroBitCount n x)
  rw [hsum]

/-- Bit-flip error `B` between bitstrings `x` and `p` of width `n`, defined as the average
over `i < n` of `(1 - x_i) * p_i + x_i * (1 - p_i)`. -/
noncomputable def bitFlipError (n x p : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n,
    let xi : ℝ := if x.testBit i then 1 else 0
    let pi : ℝ := if p.testBit i then 1 else 0
    (1 - xi) * pi + xi * (1 - pi)) / (n : ℝ)

/-- Definitional expansion of `bitFlipError`. -/
theorem bitFlipError_def (n x p : ℕ) :
    bitFlipError n x p =
      (∑ i ∈ Finset.range n,
        let xi : ℝ := if x.testBit i then 1 else 0
        let pi : ℝ := if p.testBit i then 1 else 0
        (1 - xi) * pi + xi * (1 - pi)) / (n : ℝ) := rfl

private theorem bitFlipSummand_eq_ite_xor (x p i : ℕ) :
    (let xi : ℝ := if x.testBit i then 1 else 0
     let pi : ℝ := if p.testBit i then 1 else 0
     (1 - xi) * pi + xi * (1 - pi)) =
      if (x ^^^ p).testBit i = true then (1 : ℝ) else 0 := by
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases p.testBit i <;> norm_num

/-- The bit-flip error equals the `1`-bit count of `x ^^^ p` in `Finset.range n` divided by
`n`. -/
theorem bitFlipError_eq_oneBitCount_div (n x p : ℕ) :
    bitFlipError n x p = (oneBitCount n (x ^^^ p) : ℝ) / (n : ℝ) := by
  rw [bitFlipError_def, oneBitCount_def]
  congr 1
  have hsum : (∑ i ∈ Finset.range n,
      let xi : ℝ := if x.testBit i then 1 else 0
      let pi : ℝ := if p.testBit i then 1 else 0
      (1 - xi) * pi + xi * (1 - pi)) =
      ∑ i ∈ Finset.range n, if (x ^^^ p).testBit i = true then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ bitFlipSummand_eq_ite_xor x p i
  rw [hsum, Finset.sum_boole]

/-- For `n`-bit integers `x, p < 2 ^ n`, the bit-flip error equals the normalized binary Hamming
distance `Nat.bitHammingDist x p / n`. -/
theorem bitFlipError_eq_bitHammingDist_div {n x p : ℕ} (hx : x < 2 ^ n) (hp : p < 2 ^ n) :
    bitFlipError n x p = (Nat.bitHammingDist x p : ℝ) / (n : ℝ) := by
  rw [bitFlipError_eq_oneBitCount_div, oneBitCount_eq_popcount (Nat.xor_lt_two_pow hx hp),
    Nat.bitHammingDist_def]

/-- The bit-flip error is always nonnegative. -/
theorem bitFlipError_nonneg (n x p : ℕ) : 0 ≤ bitFlipError n x p := by
  rw [bitFlipError_eq_oneBitCount_div]
  positivity

/-- For `0 < n`, the bit-flip error is at most `1`. -/
theorem bitFlipError_le_one {n x p : ℕ} (hn : 0 < n) : bitFlipError n x p ≤ 1 := by
  rw [bitFlipError_eq_oneBitCount_div, div_le_one (by exact_mod_cast hn)]
  exact_mod_cast oneBitCount_le n (x ^^^ p)

/-- For `0 < n`, the bit-flip error vanishes if and only if `x` and `p` agree on all bit
positions `i < n`. -/
theorem bitFlipError_eq_zero_iff {n x p : ℕ} (hn : 0 < n) :
    bitFlipError n x p = 0 ↔ ∀ i < n, x.testBit i = p.testBit i := by
  rw [bitFlipError_eq_oneBitCount_div, div_eq_zero_iff]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [hn0, or_false, Nat.cast_eq_zero, oneBitCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.mem_range, Nat.testBit_xor, bne_iff_ne, ne_eq, not_not]

/-- For `0 < n` and `n`-bit integers `x, p < 2 ^ n`, the bit-flip error vanishes if and only if
`x = p`. -/
theorem bitFlipError_eq_zero_iff_eq {n x p : ℕ} (hn : 0 < n) (hx : x < 2 ^ n) (hp : p < 2 ^ n) :
    bitFlipError n x p = 0 ↔ x = p := by
  rw [bitFlipError_eq_bitHammingDist_div hx hp, div_eq_zero_iff]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [hn0, or_false, Nat.cast_eq_zero, Nat.bitHammingDist_eq_zero_iff]

/-- The bit-flip error is symmetric in `x` and `p`. -/
theorem bitFlipError_comm (n x p : ℕ) : bitFlipError n x p = bitFlipError n p x := by
  rw [bitFlipError_eq_oneBitCount_div, bitFlipError_eq_oneBitCount_div, Nat.xor_comm]

/-- The bit-flip error between `x` and itself is `0`. -/
@[simp]
theorem bitFlipError_self (n x : ℕ) : bitFlipError n x x = 0 := by
  rw [bitFlipError_eq_oneBitCount_div, Nat.xor_self]
  simp [oneBitCount_def]

end Papers.arxiv_2508_00907
