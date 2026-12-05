module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, "A note on matrices over
   $\mathbb{Z}$ with entries stemming from binomial coefficients and from Catalan numbers once
   pure and once taken modulo $2$", arXiv:2502.01343, https://arxiv.org/abs/2502.01343v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01343.Defs
public import PaperLib.RingTheory.LaurentSeries.ContinuedFractionAlg

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Continued Fraction Expansions and Paperfolding Formulas in $\mathbb{Q}((X^{-1}))$

Formalization of the continued-fraction, paperfolding, and formal Laurent series results in
Section 3 of Roswitha Hofer's preprint `arXiv:2502.01343`:

1. **Paperfolding sequence properties and closed-form $2$-adic formula**:
   Every term `paperfoldSeq n` lies in $\{1, -1\}$, and for $n = 2^a (2m + 1)$ ($a, m \ge 0$),
   $s_{2^a (2m + 1)} = (-1)^m$ if $a = 0$ and $-(-1)^m$ if $a \ge 1$.
2. **Continued fraction of the pure Catalan Laurent series** (`Proposition 1`, first identity):
   $\mathcal{L}_1 = \sum_{k \ge 0} c_k X^{-k-1} = [0; \overline{X}]$ in $\mathbb{Q}((X^{-1}))$,
   proved via the quadratic equation $\xi^2 + X \xi = 1$ using the Catalan convolution identity
   $\sum_{i+j=r} C_i C_j = C_{r+1}$.
3. **Continued fraction of the modulo-2 Catalan Laurent series** (`Proposition 1`, second identity,
   repaired from the typographical $\mathcal{L}_1$ on the left-hand side in `Hofer.tex` line 261):
   $\mathcal{L}_2 = \sum_{k \ge 0} (c_k \bmod 2) X^{-k-1} = [0; s_1 X, s_2 X, s_3 X, \ldots]$
   in $\mathbb{Q}((X^{-1}))$, proved via the $2 \times 2$ convergent folding identity at
   dyadic indices $2^r - 1$, yielding $q_{2^r - 1} = X^{2^r - 1}$ and
   $p_{2^r - 1} / q_{2^r - 1} = \sum_{j=1}^r X^{-(2^j - 1)}$.
4. **Degree-one partial quotients and irrationality** (`Remark 3`):
   For both $\mathcal{L}_1$ and $\mathcal{L}_2$, every positive-index partial quotient
   `LaurentSeries.cfPartialQuot` has degree $1$ and both series are irrational over $\mathbb{Q}(X)$.
5. **Verified source erratum counterexample**:
   In `Hofer.tex` line 261, the second equality of Proposition 1 is printed with $\mathcal{L}_1$
   instead of $\mathcal{L}_2$ on the left-hand side; we prove
   `laurentSeriesPure ≠ LaurentSeries.cfLimit paperfoldCFSeq` (comparing coefficients at $X^{-3}$).

## Main declarations

* `Papers.arxiv_2502_01343.paperfoldSeq_eq_one_or_neg_one`,
  `Papers.arxiv_2502_01343.paperfoldSeq_two_pow_mul_two_mul_add_one`
* `Papers.arxiv_2502_01343.pureCatalanCFSeq`,
  `Papers.arxiv_2502_01343.laurentSeriesPure_eq_cfLimit`
* `Papers.arxiv_2502_01343.paperfoldCFSeq`,
  `Papers.arxiv_2502_01343.cfDen_paperfoldCFSeq_two_pow_sub_one`,
  `Papers.arxiv_2502_01343.cfNum_paperfoldCFSeq_two_pow_sub_one`,
  `Papers.arxiv_2502_01343.cfConv_paperfoldCFSeq_two_pow_sub_one`,
  `Papers.arxiv_2502_01343.laurentSeriesModTwo_eq_cfLimit`
* `Papers.arxiv_2502_01343.cfPartialQuot_laurentSeriesPure`,
  `Papers.arxiv_2502_01343.natDegree_cfPartialQuot_laurentSeriesPure`,
  `Papers.arxiv_2502_01343.cfPartialQuot_laurentSeriesModTwo`,
  `Papers.arxiv_2502_01343.natDegree_cfPartialQuot_laurentSeriesModTwo`,
  `Papers.arxiv_2502_01343.laurentSeriesPure_irrational`,
  `Papers.arxiv_2502_01343.laurentSeriesModTwo_irrational`
* `Papers.arxiv_2502_01343.laurentSeriesPure_ne_laurentSeriesModTwo`,
  `Papers.arxiv_2502_01343.erratum_prop1_laurentSeriesPure_ne_cfLimit_paperfold`

## Source correspondence

* `Hofer.tex` (`arXiv:2502.01343`):
  - Section 3, Remark `\ref{rem:3}` (lines 256–257): degree-one partial quotients of
    $\mathcal{L}_1$ and $\mathcal{L}_2$.
  - Section 3, `proposition` (lines 259–268): continued fraction expansions
    $\mathcal{L}_1 = [0; \overline{X}]$ and $\mathcal{L}_2 = [0; s_1 X, s_2 X, s_3 X, \ldots]$
    and the recursive paperfolding sequence $(s_i)_{i \ge 1}$.

## Formalization Notes

* In `Hofer.tex`, Section 3, line 261 (`proposition`), the second
  displayed equality prints $\mathcal{L}_1 = [0; s_1 X, s_2 X, s_3 X, \ldots]$ instead of
  $\mathcal{L}_2 = [0; s_1 X, s_2 X, s_3 X, \ldots]$ (confirmed false for $\mathcal{L}_1$ in
  `erratum_prop1_laurentSeriesPure_ne_cfLimit_paperfold` and proved for $\mathcal{L}_2$ in
  `laurentSeriesModTwo_eq_cfLimit`). See `README.md#formalization-notes`.
-/

@[expose] public section

open HahnSeries
open scoped LaurentSeries Polynomial Matrix

namespace Papers.arxiv_2502_01343

/-! ### 1. Paperfolding sequence values and closed-form 2-adic formula -/

section PaperfoldProperties

private theorem mem_paperfoldWord_eq_one_or_neg_one :
    ∀ (i : ℕ) (x : ℤ), x ∈ paperfoldWord i → x = 1 ∨ x = -1
  | 0, _, hx => by simp [paperfoldWord] at hx
  | 1, x, hx => by
    simp only [paperfoldWord_one, List.mem_singleton] at hx
    exact Or.inl hx
  | k + 2, x, hx => by
    rw [paperfoldWord_succ (by omega), List.append_assoc, List.mem_append, List.mem_append,
      List.mem_singleton, List.mem_map] at hx
    rcases hx with hx | rfl | ⟨y, hy, rfl⟩
    · exact mem_paperfoldWord_eq_one_or_neg_one (k + 1) x hx
    · exact Or.inr rfl
    · rw [List.mem_reverse] at hy
      rcases mem_paperfoldWord_eq_one_or_neg_one (k + 1) y hy with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl rfl

/-- Every value of `paperfoldSeq n` lies in `{1, -1}`. -/
theorem paperfoldSeq_eq_one_or_neg_one (n : ℕ) :
    paperfoldSeq n = 1 ∨ paperfoldSeq n = -1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl rfl
  · have hlt : n - 1 < (paperfoldWord n).length := by
      rw [length_paperfoldWord]
      have hpow : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    rw [paperfoldSeq_eq_getElem hn hn hlt]
    exact mem_paperfoldWord_eq_one_or_neg_one n _ (List.getElem_mem hlt)

/-- Every value of `paperfoldSeq n` is nonzero. -/
theorem paperfoldSeq_ne_zero (n : ℕ) : paperfoldSeq n ≠ 0 := by
  rcases paperfoldSeq_eq_one_or_neg_one n with h | h <;> simp [h]

private theorem paperfoldWord_getElem_right {i k : ℕ} (hi : 1 ≤ i) (hk : k < 2 ^ i - 1) :
    (paperfoldWord (i + 1))[2 ^ i + k]'(by
      rw [length_paperfoldWord, pow_succ']
      omega) =
      - (paperfoldWord i)[2 ^ i - 2 - k]'(by
        rw [length_paperfoldWord]
        omega) := by
  have hlen_i : (paperfoldWord i).length = 2 ^ i - 1 := length_paperfoldWord i
  have hlen_i1 : (paperfoldWord (i + 1)).length = 2 ^ (i + 1) - 1 := length_paperfoldWord (i + 1)
  have hk_rev : k < ((paperfoldWord i).reverse.map (- ·)).length := by
    rw [List.length_map, List.length_reverse, hlen_i]
    exact hk
  have hidx_ge : (paperfoldWord i ++ [-1]).length ≤ 2 ^ i + k := by
    rw [List.length_append, hlen_i, List.length_singleton]
    have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  have hsub : 2 ^ i + k - (paperfoldWord i ++ [-1]).length = k := by
    rw [List.length_append, hlen_i, List.length_singleton]
    have hpow : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  have hlt_orig : 2 ^ i - 2 - k < (paperfoldWord i).length := by omega
  have hlt_sum :
      2 ^ i + k < (paperfoldWord i ++ [-1] ++ (paperfoldWord i).reverse.map (- ·)).length := by
    rw [← paperfoldWord_succ hi, hlen_i1, pow_succ']
    omega
  calc
    (paperfoldWord (i + 1))[2 ^ i + k]'(by rw [hlen_i1, pow_succ']; omega)
        = (paperfoldWord i ++ [-1] ++ (paperfoldWord i).reverse.map (- ·))[2 ^ i + k]'hlt_sum := by
          simp only [paperfoldWord_succ hi]
    _ = ((paperfoldWord i).reverse.map (- ·))[2 ^ i + k - (paperfoldWord i ++ [-1]).length]'(by
            rw [hsub]; exact hk_rev) :=
          List.getElem_append_right hidx_ge
    _ = - (paperfoldWord i).reverse[k]'(by rw [List.length_reverse, hlen_i]; exact hk) := by
          simp only [hsub, List.getElem_map]
    _ = - (paperfoldWord i)[(paperfoldWord i).length - 1 - k]'(by omega) := by
          rw [List.getElem_reverse]
    _ = - (paperfoldWord i)[2 ^ i - 2 - k]'hlt_orig := by
          congr 2
          omega

/-- Reflection identity on `paperfoldSeq`: for `1 ≤ i` and `1 ≤ t ≤ 2 ^ i - 1`,
`paperfoldSeq (2 ^ i + t) = - paperfoldSeq (2 ^ i - t)`. -/
theorem paperfoldSeq_two_pow_add {i t : ℕ} (hi : 1 ≤ i) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ i - 1) :
    paperfoldSeq (2 ^ i + t) = - paperfoldSeq (2 ^ i - t) := by
  have hk : t - 1 < 2 ^ i - 1 := by omega
  have hlt_i1 : (2 ^ i + t) - 1 < (paperfoldWord (i + 1)).length := by
    rw [length_paperfoldWord, pow_succ']
    omega
  have hlt_i : (2 ^ i - t) - 1 < (paperfoldWord i).length := by
    rw [length_paperfoldWord]
    omega
  rw [paperfoldSeq_eq_getElem (by omega : 1 ≤ i + 1) (by omega) hlt_i1,
    paperfoldSeq_eq_getElem hi (by omega) hlt_i]
  have hidx1 : (2 ^ i + t) - 1 = 2 ^ i + (t - 1) := by omega
  have hidx2 : (2 ^ i - t) - 1 = 2 ^ i - 2 - (t - 1) := by omega
  have hrefl := paperfoldWord_getElem_right hi hk
  simpa only [← hidx1, ← hidx2] using hrefl

/-- Middle crease identity: for `1 ≤ i`, `paperfoldSeq (2 ^ i) = -1`. -/
theorem paperfoldSeq_two_pow {i : ℕ} (hi : 1 ≤ i) :
    paperfoldSeq (2 ^ i) = -1 := by
  have hlt_i1 : 2 ^ i - 1 < (paperfoldWord (i + 1)).length := by
    rw [length_paperfoldWord, pow_succ']
    have hpow : 2 ≤ 2 ^ i := Nat.le_self_pow (by omega) 2
    omega
  rw [paperfoldSeq_eq_getElem (by omega : 1 ≤ i + 1) Nat.one_le_two_pow hlt_i1]
  have hlen_i : (paperfoldWord i).length = 2 ^ i - 1 := length_paperfoldWord i
  have heq : paperfoldWord (i + 1) =
      paperfoldWord i ++ ([-1] ++ (paperfoldWord i).reverse.map (- ·)) := by
    rw [paperfoldWord_succ hi, List.append_assoc]
  have hidx : (paperfoldWord i).length ≤ 2 ^ i - 1 := by omega
  have hzero : 2 ^ i - 1 - (paperfoldWord i).length = 0 := by omega
  calc
    (paperfoldWord (i + 1))[2 ^ i - 1]'hlt_i1
        = (paperfoldWord i ++ ([-1] ++ (paperfoldWord i).reverse.map (- ·)))[2 ^ i - 1]'(by
            rw [← heq]; exact hlt_i1) := by simp only [heq]
    _ = ([-1] ++ (paperfoldWord i).reverse.map (- ·))[2 ^ i - 1 - (paperfoldWord i).length]'(by
            rw [hzero]; simp) :=
          List.getElem_append_right hidx
    _ = -1 := by
          simp only [hzero, List.singleton_append, List.getElem_cons_zero]

private theorem paperfoldSeq_two_mul {u : ℕ} (hu : 1 ≤ u) :
    paperfoldSeq (2 * u) = if u % 2 = 1 then - paperfoldSeq u else paperfoldSeq u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    obtain ⟨i, hi_le, hi_lt⟩ : ∃ i : ℕ, 2 ^ i ≤ u ∧ u < 2 ^ (i + 1) :=
      ⟨Nat.log 2 u, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by omega) u⟩
    rcases eq_or_lt_of_le hi_le with rfl | hlt_pow
    · rcases eq_or_ne i 0 with rfl | hi0
      · simp [paperfoldSeq_def, paperfoldWord_one, paperfoldWord_succ]
      · have hi : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have hev : (2 ^ i) % 2 = 0 := Nat.even_iff.mp (Even.pow_of_ne_zero even_two hi0)
        rw [ite_eq_right (by omega), show 2 * 2 ^ i = 2 ^ (i + 1) by ring,
          paperfoldSeq_two_pow (by omega : 1 ≤ i + 1), paperfoldSeq_two_pow hi]
    · have hi : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        omega
      set t : ℕ := u - 2 ^ i
      have ht1 : 1 ≤ t := by omega
      have ht2 : t ≤ 2 ^ i - 1 := by
        rw [pow_succ'] at hi_lt
        omega
      have hu_eq : u = 2 ^ i + t := by omega
      have h2u_eq : 2 * u = 2 ^ (i + 1) + 2 * t := by
        rw [pow_succ']
        omega
      have ht2' : 2 * t ≤ 2 ^ (i + 1) - 1 := by
        rw [pow_succ']
        omega
      have hrefl_u := paperfoldSeq_two_pow_add hi ht1 ht2
      have hrefl_2u := paperfoldSeq_two_pow_add (by omega : 1 ≤ i + 1) (by omega) ht2'
      rw [← hu_eq] at hrefl_u
      rw [← h2u_eq, show 2 ^ (i + 1) - 2 * t = 2 * (2 ^ i - t) by rw [pow_succ']; omega]
        at hrefl_2u
      set u' : ℕ := 2 ^ i - t
      have hu'1 : 1 ≤ u' := by omega
      have hu'_lt : u' < u := by omega
      have ih_u' := ih u' hu'_lt hu'1
      have hmod : u' % 2 = u % 2 := by
        have hev : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
        omega
      rw [hrefl_2u, ih_u', hrefl_u, hmod]
      split_ifs <;> ring

private theorem paperfoldSeq_two_mul_add_one (m : ℕ) :
    paperfoldSeq (2 * m + 1) = (-1 : ℤ) ^ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [paperfoldSeq_def, paperfoldWord_one]
    · obtain ⟨i, hi_le, hi_lt⟩ : ∃ i : ℕ, 2 ^ i ≤ 2 * m + 1 ∧ 2 * m + 1 < 2 ^ (i + 1) :=
        ⟨Nat.log 2 (2 * m + 1), Nat.pow_log_le_self 2 (by omega),
          Nat.lt_pow_succ_log_self (by omega) (2 * m + 1)⟩
      have hi : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0
        omega
      set t : ℕ := 2 * m + 1 - 2 ^ i
      have ht1 : 1 ≤ t := by
        have hev : Even (2 ^ i) := Even.pow_of_ne_zero even_two (by omega)
        have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
        have hne : 2 ^ i ≠ 2 * m + 1 := fun h ↦ by
          rw [← h] at hodd
          exact (Nat.not_odd_iff_even.mpr hev) hodd
        omega
      have ht2 : t ≤ 2 ^ i - 1 := by
        rw [pow_succ'] at hi_lt
        omega
      have hadd : 2 ^ i + t = 2 * m + 1 := by omega
      have hrefl := paperfoldSeq_two_pow_add hi ht1 ht2
      rw [hadd] at hrefl
      have hpow_even : 2 ∣ 2 ^ i := dvd_pow_self 2 (by omega)
      have hdif_odd : 2 ^ i - t = 2 * (2 ^ i - m - 1) + 1 := by omega
      have hm_lt : 2 ^ i - m - 1 < m := by omega
      rw [hrefl, hdif_odd, ih _ hm_lt]
      have hpar : (2 ^ i - m - 1 + m) % 2 = 1 := by omega
      have hodd_sum : Odd (2 ^ i - m - 1 + m) := Nat.odd_iff.mpr hpar
      have hprod : (-1 : ℤ) ^ (2 ^ i - m - 1) * (-1 : ℤ) ^ m = -1 := by
        rw [← pow_add, hodd_sum.neg_one_pow]
      have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      calc
        -((-1 : ℤ) ^ (2 ^ i - m - 1))
            = -((-1 : ℤ) ^ (2 ^ i - m - 1) * ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m)) := by
              rw [hsq, mul_one]
        _ = -(((-1 : ℤ) ^ (2 ^ i - m - 1) * (-1 : ℤ) ^ m) * (-1 : ℤ) ^ m) := by ring
        _ = (-1 : ℤ) ^ m := by
              rw [hprod]
              ring

/-- Closed-form $2$-adic evaluation of the paperfolding sequence: for all $a, m \ge 0$,
`paperfoldSeq (2 ^ a * (2 * m + 1))` equals `(-1) ^ m` when `a = 0` and `-(-1) ^ m` when
`a ≥ 1`. -/
theorem paperfoldSeq_two_pow_mul_two_mul_add_one (a m : ℕ) :
    paperfoldSeq (2 ^ a * (2 * m + 1)) =
      if a = 0 then (-1 : ℤ) ^ m else -((-1 : ℤ) ^ m) := by
  induction a with
  | zero =>
    simp [paperfoldSeq_two_mul_add_one]
  | succ a ih =>
    rw [ite_eq_right (Nat.succ_ne_zero a)]
    have hpos : 1 ≤ 2 ^ a * (2 * m + 1) := Nat.mul_pos Nat.one_le_two_pow (by omega)
    rw [pow_succ', mul_assoc, paperfoldSeq_two_mul hpos]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [paperfoldSeq_two_mul_add_one]
    · have hev : (2 ^ a * (2 * m + 1)) % 2 = 0 := by
        cases a with
        | zero => omega
        | succ k =>
          rw [pow_succ', mul_assoc]
          omega
      rw [ite_eq_right (by omega), ih, ite_eq_right (by omega)]

end PaperfoldProperties

/-! ### 2. Continued fraction of the pure Catalan Laurent series 𝓛₁ -/

section PureCatalanCF

/-- Regular continued-fraction partial-quotient sequence `[0; X, X, X, ...]` over `ℚ`. -/
noncomputable def pureCatalanCFSeq : ℕ → Polynomial ℚ
  | 0 => 0
  | _ + 1 => Polynomial.X

/-- Definitional evaluation of `pureCatalanCFSeq` at `0`. -/
@[simp, grind =]
theorem pureCatalanCFSeq_zero : pureCatalanCFSeq 0 = 0 := rfl

/-- Definitional evaluation of `pureCatalanCFSeq` at `n + 1`. -/
@[simp, grind =]
theorem pureCatalanCFSeq_succ (n : ℕ) : pureCatalanCFSeq (n + 1) = Polynomial.X := rfl

private theorem pureCatalanCFSeq_deg : ∀ n ≥ 1, 1 ≤ (pureCatalanCFSeq n).natDegree := by
  rintro (_ | _) hn <;> [omega; simp]

private noncomputable def pureCatalanPS : PowerSeries ℚ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else (catalanSignedSeq (k - 1) : ℚ)

@[simp]
private theorem coeff_pureCatalanPS_zero : pureCatalanPS.coeff 0 = 0 := by
  simp [pureCatalanPS]

@[simp]
private theorem coeff_pureCatalanPS_succ (k : ℕ) :
    pureCatalanPS.coeff (k + 1) = (catalanSignedSeq k : ℚ) := by
  simp [pureCatalanPS]

private theorem laurentSeriesPure_eq_coe :
    laurentSeriesPure = (pureCatalanPS : LaurentSeries ℚ) := by
  ext m
  rw [PowerSeries.coeff_coe]
  rcases lt_or_ge m 0 with hm | hm
  · rw [ite_eq_left hm, laurentSeriesPure_def, coeff_seriesFromNegPowers_of_nonpos _ (by omega)]
  · rw [ite_eq_right (not_lt.mpr hm)]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Int.natAbs_zero, coeff_pureCatalanPS_zero, laurentSeriesPure_def,
        coeff_seriesFromNegPowers_of_nonpos _ le_rfl]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
      have hnat : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [hnat, coeff_pureCatalanPS_succ, coeff_laurentSeriesPure_succ]

private theorem coeff_pureCatalanPS_sq_succ (k : ℕ) :
    (pureCatalanPS * pureCatalanPS).coeff (k + 1) = - (catalanSignedSeq (k + 1) : ℚ) := by
  rw [PowerSeries.coeff_mul]
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2r : r + r = 2 * r := by ring
    rw [h2r, catalanSignedSeq_two_mul_add_one, Int.cast_zero, neg_zero]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    have hij' : ij.1 + ij.2 = 2 * r + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rcases eq_or_ne ij.1 0 with h1 | h1
    · simp [h1]
    · obtain ⟨a, ha⟩ : ∃ a : ℕ, ij.1 = a + 1 := ⟨ij.1 - 1, by omega⟩
      rcases eq_or_ne ij.2 0 with h2 | h2
      · simp [h2]
      · obtain ⟨b, hb⟩ : ∃ b : ℕ, ij.2 = b + 1 := ⟨ij.2 - 1, by omega⟩
        rw [ha, hb, coeff_pureCatalanPS_succ, coeff_pureCatalanPS_succ]
        rcases Nat.even_or_odd a with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · have hodd : Odd b := ⟨r - u - 1, by omega⟩
          rcases hodd with ⟨v, rfl⟩
          simp
        · simp
  · rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, catalanSignedSeq_two_mul]
    simp only [pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_pow,
      Int.cast_natCast, mul_neg_one]
    have hfilt :
        (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (2 * (r + 1)),
          pureCatalanPS.coeff ij.1 * pureCatalanPS.coeff ij.2) =
          ∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (2 * (r + 1))).filter
              (fun ij ↦ ij.1 % 2 = 1 ∧ ij.2 % 2 = 1),
            pureCatalanPS.coeff ij.1 * pureCatalanPS.coeff ij.2 := by
      refine (Finset.sum_filter_of_ne fun ij hij hne ↦ ?_).symm
      have hij' : ij.1 + ij.2 = 2 * (r + 1) := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rcases eq_or_ne ij.1 0 with h1 | h1
      · exfalso; apply hne; simp [h1]
      · obtain ⟨a, ha⟩ : ∃ a : ℕ, ij.1 = a + 1 := ⟨ij.1 - 1, by omega⟩
        rcases eq_or_ne ij.2 0 with h2 | h2
        · exfalso; apply hne; simp [h2]
        · obtain ⟨b, hb⟩ : ∃ b : ℕ, ij.2 = b + 1 := ⟨ij.2 - 1, by omega⟩
          rcases Nat.even_or_odd a with ⟨u, rfl⟩ | ⟨u, rfl⟩
          · exact ⟨by omega, by omega⟩
          · exfalso; apply hne
            rw [ha, hb, coeff_pureCatalanPS_succ]
            simp
    have hsum :
        (∑ ij ∈ (Finset.HasAntidiagonal.antidiagonal (2 * (r + 1))).filter
            (fun ij ↦ ij.1 % 2 = 1 ∧ ij.2 % 2 = 1),
          pureCatalanPS.coeff ij.1 * pureCatalanPS.coeff ij.2) =
          ∑ uv ∈ Finset.HasAntidiagonal.antidiagonal r,
            pureCatalanPS.coeff (2 * uv.1 + 1) * pureCatalanPS.coeff (2 * uv.2 + 1) := by
      refine Finset.sum_bij'
        (fun ij _ ↦ (ij.1 / 2, ij.2 / 2))
        (fun uv _ ↦ (2 * uv.1 + 1, 2 * uv.2 + 1))
        ?_ ?_ ?_ ?_ ?_
      · intro ij hij
        rw [Finset.mem_filter] at hij
        have hij' : ij.1 + ij.2 = 2 * (r + 1) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hij.1
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · intro uv huv
        have huv' : uv.1 + uv.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, by omega, by omega⟩
      · intro ij hij
        rw [Finset.mem_filter] at hij
        ext <;> dsimp <;> omega
      · intro uv _
        ext <;> dsimp <;> omega
      · intro ij hij
        rw [Finset.mem_filter] at hij
        have h1 : 2 * (ij.1 / 2) + 1 = ij.1 := by omega
        have h2 : 2 * (ij.2 / 2) + 1 = ij.2 := by omega
        rw [h1, h2]
    rw [hfilt, hsum]
    have hcat :
        (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal r,
          pureCatalanPS.coeff (2 * uv.1 + 1) * pureCatalanPS.coeff (2 * uv.2 + 1)) =
          (-1 : ℚ) ^ r *
            (∑ uv ∈ Finset.HasAntidiagonal.antidiagonal r, (catalan uv.1 * catalan uv.2 : ℚ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      have huv' : uv.1 + uv.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      simp only [coeff_pureCatalanPS_succ, catalanSignedSeq_two_mul, Int.cast_mul, Int.cast_pow,
        Int.cast_neg, Int.cast_one, Int.cast_natCast]
      have hpow : (-1 : ℚ) ^ r = (-1 : ℚ) ^ uv.1 * (-1 : ℚ) ^ uv.2 := by
        rw [← pow_add, huv']
      rw [hpow]
      ring
    simp_rw [← Nat.cast_mul] at hcat
    rw [hcat, ← Nat.cast_sum, ← catalan_succ']
    ring

private theorem coeff_X_mul_ps (g : PowerSeries ℚ) (n : ℕ) :
    (PowerSeries.X * g).coeff n = if n = 0 then 0 else g.coeff (n - 1) := by
  rw [PowerSeries.coeff_mul]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    refine Eq.trans ?_ (show (PowerSeries.X.coeff 1 * g.coeff k : ℚ) = g.coeff k by simp)
    refine Finset.sum_eq_single ((1, k) : ℕ × ℕ) ?_ ?_
    · rintro ⟨a, b⟩ hab hne
      have hab' : a + b = k + 1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have ha1 : a ≠ 1 := fun h ↦ hne (Prod.ext h (by omega))
      rw [PowerSeries.coeff_X, ite_eq_right ha1, zero_mul]
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega

private theorem pureCatalanPS_eq_identity :
    PowerSeries.X * (pureCatalanPS * pureCatalanPS) + pureCatalanPS = PowerSeries.X := by
  ext n
  rw [map_add, coeff_X_mul_ps]
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases k with
    | zero =>
      have h0 : PowerSeries.constantCoeff pureCatalanPS = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_pureCatalanPS_zero]
      have hcat0 : catalanSignedSeq 0 = 1 := by
        rw [show (0 : ℕ) = 2 * 0 by rfl, catalanSignedSeq_two_mul, pow_zero, one_mul,
          catalan_zero, Int.ofNat_one]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, h0, mul_zero, zero_add,
        coeff_pureCatalanPS_succ, hcat0, Int.cast_one, PowerSeries.coeff_X]
      simp
    | succ m =>
      rw [coeff_pureCatalanPS_sq_succ, coeff_pureCatalanPS_succ, neg_add_cancel,
        PowerSeries.coeff_X, ite_eq_right (by omega)]

/-- Algebraic equation satisfied by the pure Catalan Laurent series $\mathcal{L}_1$:
$\mathcal{L}_1^2 + X \mathcal{L}_1 = 1$ in $\mathbb{Q}((X^{-1}))$. -/
theorem laurentSeriesPure_sq_add_mul :
    laurentSeriesPure ^ 2 + LaurentSeries.polyAtInf Polynomial.X * laurentSeriesPure = 1 := by
  have hcoe :
      ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        (laurentSeriesPure * laurentSeriesPure) + laurentSeriesPure =
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) := by
    rw [laurentSeriesPure_eq_coe, ← PowerSeries.coe_mul, ← PowerSeries.coe_mul,
      ← PowerSeries.coe_add, pureCatalanPS_eq_identity]
  have hXinv : ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) =
      HahnSeries.single (1 : ℤ) (1 : ℚ) := by
    ext m
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_X, HahnSeries.coeff_single]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [ite_eq_left hm, ite_eq_right (by omega)]
    · simp
    · rw [ite_eq_right (not_lt.mpr (by omega))]
      rcases eq_or_ne m 1 with rfl | hm1
      · simp
      · have hne : m.natAbs ≠ 1 := by omega
        rw [ite_eq_right hne, ite_eq_right (by omega)]
  have hmul_one : LaurentSeries.polyAtInf (Polynomial.X : Polynomial ℚ) *
      ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) = 1 := by
    rw [LaurentSeries.polyAtInf_X, hXinv, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
      ← HahnSeries.C_apply, map_one]
  calc
    laurentSeriesPure ^ 2 + LaurentSeries.polyAtInf Polynomial.X * laurentSeriesPure
        = (LaurentSeries.polyAtInf (Polynomial.X : Polynomial ℚ) *
            ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)) *
              (laurentSeriesPure * laurentSeriesPure) +
            LaurentSeries.polyAtInf Polynomial.X * laurentSeriesPure := by
          rw [hmul_one, one_mul, sq]
    _ = LaurentSeries.polyAtInf Polynomial.X *
          (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
            (laurentSeriesPure * laurentSeriesPure) + laurentSeriesPure) := by ring
    _ = LaurentSeries.polyAtInf Polynomial.X *
          ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) := by rw [hcoe]
    _ = 1 := hmul_one

/-- Continued fraction expansion of the pure Catalan Laurent series:
$\mathcal{L}_1 = [0; \overline{X}]$ in $\mathbb{Q}((X^{-1}))$. -/
theorem laurentSeriesPure_eq_cfLimit :
    laurentSeriesPure = LaurentSeries.cfLimit pureCatalanCFSeq := by
  set ξ : LaurentSeries ℚ := LaurentSeries.cfLimit pureCatalanCFSeq
  set b : ℕ → Polynomial ℚ := fun n ↦ pureCatalanCFSeq (n + 1)
  have hb : ∀ n ≥ 1, 1 ≤ (b n).natDegree := fun n hn ↦ pureCatalanCFSeq_deg (n + 1) (by omega)
  have hξ_eq : ξ = (LaurentSeries.cfLimit b)⁻¹ := by
    have h := LaurentSeries.cfLimit_eq_add_inv_shift pureCatalanCFSeq_deg
    change ξ = LaurentSeries.polyAtInf 0 + (LaurentSeries.cfLimit b)⁻¹ at h
    rwa [map_zero, zero_add] at h
  have hb_eq : LaurentSeries.cfLimit b =
      LaurentSeries.polyAtInf Polynomial.X + (LaurentSeries.cfLimit b)⁻¹ := by
    have h := LaurentSeries.cfLimit_eq_add_inv_shift hb
    rwa [show (fun n ↦ b (n + 1)) = b from funext fun _ ↦ rfl] at h
  have hξ_ne : ξ ≠ 0 := by
    simpa only [LaurentSeries.cfConv_zero, pureCatalanCFSeq, map_zero, sub_zero] using
      LaurentSeries.cfLimit_sub_cfConv_ne_zero pureCatalanCFSeq_deg 0
  have hrec : ξ⁻¹ = LaurentSeries.polyAtInf Polynomial.X + ξ := by
    calc
      ξ⁻¹ = LaurentSeries.cfLimit b := by rw [hξ_eq, inv_inv]
      _ = LaurentSeries.polyAtInf Polynomial.X + (LaurentSeries.cfLimit b)⁻¹ := hb_eq
      _ = LaurentSeries.polyAtInf Polynomial.X + ξ := by rw [← hξ_eq]
  have hξ_quad : ξ ^ 2 + LaurentSeries.polyAtInf Polynomial.X * ξ = 1 := by
    rw [show ξ ^ 2 + LaurentSeries.polyAtInf Polynomial.X * ξ =
      (LaurentSeries.polyAtInf Polynomial.X + ξ) * ξ by ring, ← hrec, inv_mul_cancel₀ hξ_ne]
  have hfactor :
      (laurentSeriesPure - ξ) *
        (laurentSeriesPure + ξ + LaurentSeries.polyAtInf Polynomial.X) = 0 := by
    calc
      (laurentSeriesPure - ξ) *
          (laurentSeriesPure + ξ + LaurentSeries.polyAtInf Polynomial.X)
          = (laurentSeriesPure ^ 2 + LaurentSeries.polyAtInf Polynomial.X * laurentSeriesPure) -
              (ξ ^ 2 + LaurentSeries.polyAtInf Polynomial.X * ξ) := by ring
      _ = 1 - 1 := by rw [laurentSeriesPure_sq_add_mul, hξ_quad]
      _ = 0 := sub_self 1
  have hsum_ne : laurentSeriesPure + ξ + LaurentSeries.polyAtInf Polynomial.X ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff (-1)) h0
    have hL1_coeff : laurentSeriesPure.coeff (-1) = 0 := by
      rw [laurentSeriesPure_def]
      exact coeff_seriesFromNegPowers_of_nonpos _ (by omega)
    have hξ_coeff : ξ.coeff (-1) = 0 := by
      have hconv := LaurentSeries.coeff_cfLimit_eq_coeff_cfConv pureCatalanCFSeq_deg 0
        (k := -1) (by simp)
      rw [hconv, LaurentSeries.cfConv_zero, pureCatalanCFSeq_zero, map_zero, HahnSeries.coeff_zero]
    rw [HahnSeries.coeff_add, HahnSeries.coeff_add, hL1_coeff, hξ_coeff, zero_add, zero_add,
      LaurentSeries.polyAtInf_X, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hc
    exact one_ne_zero hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hsum_ne)

end PureCatalanCF

/-! ### 3. Continued fraction of the modulo-2 Catalan Laurent series 𝓛₂ -/

section ModTwoCatalanCF

/-- Paperfolding partial-quotient sequence `[0; s₁ X, s₂ X, s₃ X, ...]` over `ℚ`. -/
noncomputable def paperfoldCFSeq : ℕ → Polynomial ℚ
  | 0 => 0
  | n + 1 => Polynomial.C (paperfoldSeq (n + 1) : ℚ) * Polynomial.X

/-- Definitional evaluation of `paperfoldCFSeq` at `0`. -/
@[simp, grind =]
theorem paperfoldCFSeq_zero : paperfoldCFSeq 0 = 0 := rfl

/-- Definitional evaluation of `paperfoldCFSeq` at `n + 1`. -/
@[simp, grind =]
theorem paperfoldCFSeq_succ (n : ℕ) :
    paperfoldCFSeq (n + 1) = Polynomial.C (paperfoldSeq (n + 1) : ℚ) * Polynomial.X := rfl

private theorem paperfoldCFSeq_ne_zero (n : ℕ) (hn : 1 ≤ n) : paperfoldCFSeq n ≠ 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [paperfoldCFSeq_succ]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr (paperfoldSeq_ne_zero _)))
      Polynomial.X_ne_zero

private theorem natDegree_paperfoldCFSeq (n : ℕ) (hn : 1 ≤ n) :
    (paperfoldCFSeq n).natDegree = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [paperfoldCFSeq_succ,
      Polynomial.natDegree_C_mul_X _ (Int.cast_ne_zero.mpr (paperfoldSeq_ne_zero _))]

private theorem paperfoldCFSeq_deg : ∀ n ≥ 1, 1 ≤ (paperfoldCFSeq n).natDegree := fun n hn ↦ by
  rw [natDegree_paperfoldCFSeq n hn]

private noncomputable def cfSegMat (a : ℕ → Polynomial ℚ) (start : ℕ) :
    ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℚ)
  | 0 => 1
  | k + 1 => cfSegMat a start k * LaurentSeries.cfStepMat (a (start + k))

@[simp]
private theorem cfSegMat_zero (a : ℕ → Polynomial ℚ) (start : ℕ) :
    cfSegMat a start 0 = 1 := rfl

private theorem cfSegMat_succ (a : ℕ → Polynomial ℚ) (start k : ℕ) :
    cfSegMat a start (k + 1) = cfSegMat a start k * LaurentSeries.cfStepMat (a (start + k)) := rfl

private theorem cfSegMat_one (a : ℕ → Polynomial ℚ) (start : ℕ) :
    cfSegMat a start 1 = LaurentSeries.cfStepMat (a start) := by
  simp [cfSegMat_succ]

private theorem cfSegMat_add (a : ℕ → Polynomial ℚ) (start k₁ k₂ : ℕ) :
    cfSegMat a start (k₁ + k₂) = cfSegMat a start k₁ * cfSegMat a (start + k₁) k₂ := by
  induction k₂ with
  | zero => simp
  | succ k₂ ih =>
    rw [← add_assoc, cfSegMat_succ, cfSegMat_succ, ih, Matrix.mul_assoc,
      show start + (k₁ + k₂) = start + k₁ + k₂ by omega]

private theorem cfMat_eq_cfStepMat_zero_mul_cfSegMat (a : ℕ → Polynomial ℚ) (m : ℕ) :
    LaurentSeries.cfMat a m = LaurentSeries.cfStepMat (a 0) * cfSegMat a 1 m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [LaurentSeries.cfMat_succ, ih, cfSegMat_succ, Matrix.mul_assoc, add_comm 1 m]

private theorem det_cfSegMat (a : ℕ → Polynomial ℚ) (start k : ℕ) :
    (cfSegMat a start k).det = (-1 : Polynomial ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cfSegMat_succ, Matrix.det_mul, ih, LaurentSeries.det_cfStepMat, pow_succ]

private theorem cfStepMat_transpose (p : Polynomial ℚ) :
    (LaurentSeries.cfStepMat p)ᵀ = LaurentSeries.cfStepMat p := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable def diagSignMat : Matrix (Fin 2) (Fin 2) (Polynomial ℚ) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

@[simp] private theorem diagSignMat_00 : diagSignMat 0 0 = 1 := rfl
@[simp] private theorem diagSignMat_01 : diagSignMat 0 1 = 0 := rfl
@[simp] private theorem diagSignMat_10 : diagSignMat 1 0 = 0 := rfl
@[simp] private theorem diagSignMat_11 : diagSignMat 1 1 = -1 := rfl

private theorem diagSignMat_mul_self : diagSignMat * diagSignMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagSignMat_conj_cfStepMat (p : Polynomial ℚ) :
    LaurentSeries.cfStepMat (-p) = - (diagSignMat * LaurentSeries.cfStepMat p * diagSignMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem cfSegMat_transpose_eq {a b : ℕ → Polynomial ℚ} {s₁ s₂ k : ℕ}
    (h : ∀ j < k, a (s₁ + j) = b (s₂ + k - 1 - j)) :
    (cfSegMat b s₂ k)ᵀ = cfSegMat a s₁ k := by
  induction k generalizing s₁ s₂ with
  | zero => simp
  | succ k ih =>
    rw [cfSegMat_succ, Matrix.transpose_mul, cfStepMat_transpose]
    have hfirst : b (s₂ + k) = a s₁ := by
      have := h 0 (Nat.zero_lt_succ k)
      simpa [show s₂ + (k + 1) - 1 - 0 = s₂ + k by omega] using this.symm
    have hrest : (cfSegMat b s₂ k)ᵀ = cfSegMat a (s₁ + 1) k := by
      refine ih fun j hj ↦ ?_
      have := h (j + 1) (by omega)
      simpa only [show s₁ + 1 + j = s₁ + (j + 1) by omega,
        show s₂ + (k + 1) - 1 - (j + 1) = s₂ + k - 1 - j by omega] using this
    rw [hfirst, hrest, ← cfSegMat_one a s₁, ← cfSegMat_add a s₁ 1 k, add_comm 1 k]

private theorem cfSegMat_neg_eq {a b : ℕ → Polynomial ℚ} {s₁ s₂ k : ℕ}
    (h : ∀ j < k, a (s₁ + j) = -b (s₂ + j)) :
    cfSegMat a s₁ k = (-1 : Polynomial ℚ) ^ k • (diagSignMat * cfSegMat b s₂ k * diagSignMat) := by
  induction k generalizing s₁ s₂ with
  | zero =>
    simp [diagSignMat_mul_self]
  | succ k ih =>
    rw [cfSegMat_succ, cfSegMat_succ, h k (Nat.lt_succ_self k), diagSignMat_conj_cfStepMat]
    have hlt : ∀ j < k, a (s₁ + j) = -b (s₂ + j) := fun j hj ↦ h j (by omega)
    rw [ih hlt]
    have hassoc :
        diagSignMat * cfSegMat b s₂ k * diagSignMat *
          (diagSignMat * LaurentSeries.cfStepMat (b (s₂ + k)) * diagSignMat) =
          diagSignMat * (cfSegMat b s₂ k * LaurentSeries.cfStepMat (b (s₂ + k))) *
            diagSignMat := by
      calc
        diagSignMat * cfSegMat b s₂ k * diagSignMat *
            (diagSignMat * LaurentSeries.cfStepMat (b (s₂ + k)) * diagSignMat)
            = diagSignMat * cfSegMat b s₂ k * (diagSignMat * diagSignMat) *
                LaurentSeries.cfStepMat (b (s₂ + k)) * diagSignMat := by
              simp only [Matrix.mul_assoc]
        _ = diagSignMat * (cfSegMat b s₂ k * LaurentSeries.cfStepMat (b (s₂ + k))) *
              diagSignMat := by
              rw [diagSignMat_mul_self, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [Algebra.smul_mul_assoc, Matrix.mul_neg, hassoc, pow_succ]
    simp

private theorem cfSegMat_paperfoldCFSeq_step {r : ℕ} (hr : 1 ≤ r) :
    cfSegMat paperfoldCFSeq 1 (2 ^ (r + 1) - 1) =
      - (cfSegMat paperfoldCFSeq 1 (2 ^ r - 1) * LaurentSeries.cfStepMat (-Polynomial.X) *
        diagSignMat * (cfSegMat paperfoldCFSeq 1 (2 ^ r - 1))ᵀ * diagSignMat) := by
  set m : ℕ := 2 ^ r - 1
  have hm_pos : 1 ≤ m := by
    have hpow : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
    omega
  have h2r1 : 2 ^ (r + 1) - 1 = m + 1 + m := by
    rw [pow_succ']
    omega
  rw [h2r1, cfSegMat_add, cfSegMat_add, cfSegMat_one, show 1 + m = 2 ^ r by omega]
  have hmid : paperfoldCFSeq (2 ^ r) = -Polynomial.X := by
    have h2r : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    rw [h2r, paperfoldCFSeq_succ, ← h2r, paperfoldSeq_two_pow hr]
    simp
  have htail :
      cfSegMat paperfoldCFSeq (2 ^ r + 1) m =
        - (diagSignMat * (cfSegMat paperfoldCFSeq 1 m)ᵀ * diagSignMat) := by
    let revCF : ℕ → Polynomial ℚ := fun j ↦ paperfoldCFSeq (1 + m - 1 - j)
    have hneg : ∀ j < m, paperfoldCFSeq (2 ^ r + 1 + j) = -revCF (0 + j) := by
      intro j hj
      have hidx : 2 ^ r + 1 + j = (2 ^ r + (j + 1) - 1) + 1 := by omega
      rw [hidx, paperfoldCFSeq_succ, show 2 ^ r + (j + 1) - 1 + 1 = 2 ^ r + (j + 1) by omega,
        paperfoldSeq_two_pow_add hr (by omega) hj]
      have hrev_idx : 1 + m - 1 - (0 + j) = (2 ^ r - (j + 1) - 1) + 1 := by omega
      rw [show revCF (0 + j) = paperfoldCFSeq (1 + m - 1 - (0 + j)) from rfl, hrev_idx,
        paperfoldCFSeq_succ]
      simp [show 2 ^ r - (j + 1) - 1 + 1 = 2 ^ r - (j + 1) by omega]
    have hseg := cfSegMat_neg_eq (a := paperfoldCFSeq) (b := revCF) (s₁ := 2 ^ r + 1) (s₂ := 0) hneg
    have htr : (cfSegMat paperfoldCFSeq 1 m)ᵀ = cfSegMat revCF 0 m := by
      refine cfSegMat_transpose_eq fun j hj ↦ ?_
      dsimp [revCF]
      congr 1
      omega
    have hodd_m : Odd m := by
      refine ⟨2 ^ (r - 1) - 1, ?_⟩
      cases r with
      | zero => omega
      | succ k =>
        dsimp only [m]
        have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [Nat.add_sub_cancel, pow_succ']
        omega
    have hpow_neg : (-1 : Polynomial ℚ) ^ m = -1 := hodd_m.neg_one_pow
    rw [hseg, ← htr, hpow_neg, neg_one_smul]
  rw [show 2 ^ r + 1 = 1 + (m + 1) by omega] at htail
  rw [hmid, htail, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

private theorem det_cfSegMat_paperfoldCFSeq {r : ℕ} (hr : 1 ≤ r) :
    (cfSegMat paperfoldCFSeq 1 (2 ^ r - 1)).det = -1 := by
  rw [det_cfSegMat]
  have hodd : Odd (2 ^ r - 1) := by
    refine ⟨2 ^ (r - 1) - 1, ?_⟩
    cases r with
    | zero => omega
    | succ k =>
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [Nat.add_sub_cancel, pow_succ']
      omega
  exact hodd.neg_one_pow

private theorem cfSegMat_paperfoldCFSeq_col0 {r : ℕ} (hr : 1 ≤ r) :
    cfSegMat paperfoldCFSeq 1 (2 ^ (r + 1) - 1) 0 0 =
        Polynomial.X * (cfSegMat paperfoldCFSeq 1 (2 ^ r - 1) 0 0) ^ 2 ∧
      cfSegMat paperfoldCFSeq 1 (2 ^ (r + 1) - 1) 1 0 =
        Polynomial.X * cfSegMat paperfoldCFSeq 1 (2 ^ r - 1) 1 0 *
          cfSegMat paperfoldCFSeq 1 (2 ^ r - 1) 0 0 + 1 := by
  set U := cfSegMat paperfoldCFSeq 1 (2 ^ r - 1)
  have hdet : U 0 0 * U 1 1 - U 0 1 * U 1 0 = -1 := by
    simpa [Matrix.det_fin_two] using det_cfSegMat_paperfoldCFSeq hr
  rw [cfSegMat_paperfoldCFSeq_step hr]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    LaurentSeries.cfStepMat_00, LaurentSeries.cfStepMat_01, LaurentSeries.cfStepMat_10,
    LaurentSeries.cfStepMat_11, diagSignMat_00, diagSignMat_01, diagSignMat_10, diagSignMat_11]
  constructor
  · ring
  · linear_combination -hdet

/-- Closed form of the convergent denominator `cfDen paperfoldCFSeq (2 ^ r - 1) = X ^ (2 ^ r - 1)`
for all `r ≥ 1`. -/
theorem cfDen_paperfoldCFSeq_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    LaurentSeries.cfDen paperfoldCFSeq (2 ^ r - 1) = Polynomial.X ^ (2 ^ r - 1) := by
  have hU00 : ∀ k : ℕ, 1 ≤ k →
      cfSegMat paperfoldCFSeq 1 (2 ^ k - 1) 0 0 = Polynomial.X ^ (2 ^ k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [cfSegMat_succ, LaurentSeries.cfStepMat_00, paperfoldSeq_def, paperfoldWord_one]
    | succ k hk ih =>
      rw [(cfSegMat_paperfoldCFSeq_col0 hk).1, ih]
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [sq, ← pow_add, ← pow_succ']
      congr 1
      rw [pow_succ']
      omega
  rw [LaurentSeries.cfDen_def, cfMat_eq_cfStepMat_zero_mul_cfSegMat, Matrix.mul_apply,
    Fin.sum_univ_two, LaurentSeries.cfStepMat_10, LaurentSeries.cfStepMat_11, one_mul, zero_mul,
    add_zero]
  exact hU00 r hr

/-- Closed form of the convergent numerator
`cfNum paperfoldCFSeq (2 ^ r - 1) = ∑ j ∈ Finset.Ico 1 (r + 1), X ^ (2 ^ r - 2 ^ j)`
for all `r ≥ 1`. -/
theorem cfNum_paperfoldCFSeq_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    LaurentSeries.cfNum paperfoldCFSeq (2 ^ r - 1) =
      ∑ j ∈ Finset.Ico 1 (r + 1), Polynomial.X ^ (2 ^ r - 2 ^ j) := by
  have hU10 : ∀ k : ℕ, 1 ≤ k →
      cfSegMat paperfoldCFSeq 1 (2 ^ k - 1) 1 0 =
        ∑ j ∈ Finset.Ico 1 (k + 1), Polynomial.X ^ (2 ^ k - 2 ^ j) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [cfSegMat_succ, LaurentSeries.cfStepMat_10]
    | succ k hk ih =>
      have hU00 : cfSegMat paperfoldCFSeq 1 (2 ^ k - 1) 0 0 = Polynomial.X ^ (2 ^ k - 1) := by
        have hden := cfDen_paperfoldCFSeq_two_pow_sub_one hk
        rwa [LaurentSeries.cfDen_def, cfMat_eq_cfStepMat_zero_mul_cfSegMat, Matrix.mul_apply,
          Fin.sum_univ_two, LaurentSeries.cfStepMat_10, LaurentSeries.cfStepMat_11, one_mul,
          zero_mul, add_zero] at hden
      rw [(cfSegMat_paperfoldCFSeq_col0 hk).2, ih, hU00, Finset.mul_sum, Finset.sum_mul,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), tsub_self, pow_zero]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hj_pow : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hj_le
      have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [mul_assoc, ← pow_add, ← pow_succ']
      congr 1
      rw [pow_succ']
      omega
  rw [LaurentSeries.cfNum_def, cfMat_eq_cfStepMat_zero_mul_cfSegMat, Matrix.mul_apply,
    Fin.sum_univ_two, paperfoldCFSeq_zero, LaurentSeries.cfStepMat_00, LaurentSeries.cfStepMat_01,
    zero_mul, one_mul, zero_add]
  exact hU10 r hr

/-- Dyadic convergent expansion of `paperfoldCFSeq`:
`cfConv paperfoldCFSeq (2 ^ r - 1) = ∑ j ∈ Finset.Ico 1 (r + 1), single (2 ^ j - 1 : ℤ) (1 : ℚ)`. -/
theorem cfConv_paperfoldCFSeq_two_pow_sub_one {r : ℕ} (hr : 1 ≤ r) :
    LaurentSeries.cfConv paperfoldCFSeq (2 ^ r - 1) =
      ∑ j ∈ Finset.Ico 1 (r + 1), HahnSeries.single ((2 ^ j - 1 : ℕ) : ℤ) (1 : ℚ) := by
  rw [LaurentSeries.cfConv_def, cfNum_paperfoldCFSeq_two_pow_sub_one hr,
    cfDen_paperfoldCFSeq_two_pow_sub_one hr, map_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj2 : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
  have hj_pow : 2 ^ j ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hj2
  have hj_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hr_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [← div_eq_mul_inv, ← Polynomial.monomial_one_right_eq_X_pow,
    ← Polynomial.monomial_one_right_eq_X_pow, LaurentSeries.polyAtInf_monomial,
    LaurentSeries.polyAtInf_monomial, HahnSeries.single_div_single, div_one]
  rw [show (-((2 ^ r - 2 ^ j : ℕ) : ℤ) - -((2 ^ r - 1 : ℕ) : ℤ)) = ((2 ^ j - 1 : ℕ) : ℤ) by
    rw [Int.natCast_sub hj_pow, Int.natCast_sub hr_pos, Int.natCast_sub hj_pos, Nat.cast_one]
    ring]

private theorem two_pow_gt_nat (r : ℕ) : r + 1 < 2 ^ (r + 2) - 1 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ']
    omega

private theorem odd_catalan_iff_exists_pos_pow (k : ℕ) :
    catalanSignedModTwoSeq k = 1 ↔ ∃ j : ℕ, 1 ≤ j ∧ k = 2 ^ j - 2 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, catalanSignedModTwoSeq_two_mul]
    constructor
    · intro h
      have hodd : Odd (catalan m) := Nat.odd_iff.mpr (by exact_mod_cast h)
      obtain ⟨s, hs⟩ := (Nat.odd_catalan_iff m).mp hodd
      refine ⟨s + 1, by omega, ?_⟩
      rw [pow_succ']
      omega
    · rintro ⟨j, hj, hm⟩
      have hpow : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
      have hm_eq : m = 2 ^ (j - 1) - 1 := by
        cases j with
        | zero => omega
        | succ s =>
          have hs1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
          rw [Nat.add_sub_cancel]
          rw [pow_succ'] at hm
          omega
      have hodd : Odd (catalan m) := (Nat.odd_catalan_iff m).mpr ⟨j - 1, hm_eq⟩
      rw [Nat.odd_iff.mp hodd]
      rfl
  · simp only [catalanSignedModTwoSeq_two_mul_add_one, zero_ne_one, false_iff, not_exists,
      not_and]
    intro j hj
    have hpow : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
    have hev : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    omega

/-- Continued fraction expansion of the modulo-2 Catalan Laurent series:
$\mathcal{L}_2 = \sum_{k \ge 0} (c_k \bmod 2) X^{-k-1} = [0; s_1 X, s_2 X, s_3 X, \ldots]$
in $\mathbb{Q}((X^{-1}))$. -/
theorem laurentSeriesModTwo_eq_cfLimit :
    laurentSeriesModTwo = LaurentSeries.cfLimit paperfoldCFSeq := by
  ext m
  set r : ℕ := m.toNat + 2
  have hr : 1 ≤ r := by omega
  have hdeg_lt :
      m < ((LaurentSeries.cfDen paperfoldCFSeq (2 ^ r - 1)).natDegree : ℤ) +
        ((LaurentSeries.cfDen paperfoldCFSeq (2 ^ r - 1 + 1)).natDegree : ℤ) := by
    have h1 := LaurentSeries.natDegree_cfDen_ge paperfoldCFSeq_deg (2 ^ r - 1)
    have h2 := LaurentSeries.natDegree_cfDen_ge paperfoldCFSeq_deg (2 ^ r - 1 + 1)
    have hgt : m.toNat + 1 < 2 ^ r - 1 := two_pow_gt_nat m.toNat
    omega
  rw [LaurentSeries.coeff_cfLimit_eq_coeff_cfConv paperfoldCFSeq_deg (2 ^ r - 1) hdeg_lt,
    cfConv_paperfoldCFSeq_two_pow_sub_one hr]
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_single]
  by_cases hex : ∃ j ∈ Finset.Ico 1 (r + 1), ((2 ^ j - 1 : ℕ) : ℤ) = m
  · obtain ⟨j, hj, rfl⟩ := hex
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hpow : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      have hm_succ : ((2 ^ j - 1 : ℕ) : ℤ) = ((2 ^ j - 2 : ℕ) : ℤ) + 1 := by omega
      rw [hm_succ, coeff_laurentSeriesModTwo_succ]
      have hc : catalanSignedModTwoSeq (2 ^ j - 2) = 1 :=
        (odd_catalan_iff_exists_pos_pow (2 ^ j - 2)).mpr ⟨j, hj1, rfl⟩
      rw [hc]
      rfl
    · intro x _ hne
      refine ite_eq_right fun heq ↦ hne ?_
      have heq_nat : 2 ^ x = 2 ^ j := by omega
      exact Nat.pow_right_injective (by omega) heq_nat
    · intro hnot
      exact (hnot hj).elim
  · refine Eq.trans ?_
      (Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun heq ↦ hex ⟨x, hx, heq.symm⟩).symm
    rcases le_or_gt m 0 with hm | hm
    · exact coeff_seriesFromNegPowers_of_nonpos _ hm
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
      have hr_eq : r = k + 3 := by dsimp [r]
      rw [coeff_laurentSeriesModTwo_succ]
      by_contra hne
      have hc : catalanSignedModTwoSeq k = 1 := by
        rcases Nat.even_or_odd k with ⟨u, rfl⟩ | ⟨u, rfl⟩
        · rw [← two_mul, catalanSignedModTwoSeq_two_mul] at hne ⊢
          have hne_nat : catalan u % 2 ≠ 0 := fun h ↦ hne (by simp [h])
          have hmod : catalan u % 2 = 1 := by
            have hlt2 : catalan u % 2 < 2 := Nat.mod_lt _ (by omega)
            omega
          rw [hmod]
          rfl
        · simp at hne
      obtain ⟨j, hj1, hk⟩ := (odd_catalan_iff_exists_pos_pow k).mp hc
      have hpow : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
      have hj_le : j ≤ r := by
        by_contra hlt
        have hj_gt : r + 1 ≤ j := by omega
        have hpow_le : 2 ^ (r + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj_gt
        have hpow_gt : k + 2 < 2 ^ (r + 1) := by
          have h := two_pow_gt_nat (k + 1)
          rw [show (k + 1) + 2 = k + 3 by omega] at h
          rw [hr_eq]
          omega
        omega
      exact hex ⟨j, Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by omega⟩

end ModTwoCatalanCF

/-! ### 4. Degree-one partial quotients and irrationality (Remark 3) -/

section RemarkThreeAndIrrationality

/-- Every positive-index continued-fraction partial quotient of `𝓛₁` equals `X`. -/
theorem cfPartialQuot_laurentSeriesPure {n : ℕ} (hn : 1 ≤ n) :
    LaurentSeries.cfPartialQuot laurentSeriesPure n = Polynomial.X := by
  rw [laurentSeriesPure_eq_cfLimit, LaurentSeries.cfPartialQuot_cfLimit pureCatalanCFSeq_deg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Every positive-index continued-fraction partial quotient of `𝓛₁` has degree `1`. -/
theorem natDegree_cfPartialQuot_laurentSeriesPure {n : ℕ} (hn : 1 ≤ n) :
    (LaurentSeries.cfPartialQuot laurentSeriesPure n).natDegree = 1 := by
  rw [cfPartialQuot_laurentSeriesPure hn, Polynomial.natDegree_X]

/-- Every positive-index continued-fraction partial quotient of `𝓛₂` equals `s_n X`. -/
theorem cfPartialQuot_laurentSeriesModTwo {n : ℕ} (hn : 1 ≤ n) :
    LaurentSeries.cfPartialQuot laurentSeriesModTwo n =
      Polynomial.C (paperfoldSeq n : ℚ) * Polynomial.X := by
  rw [laurentSeriesModTwo_eq_cfLimit, LaurentSeries.cfPartialQuot_cfLimit paperfoldCFSeq_deg]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Every positive-index continued-fraction partial quotient of `𝓛₂` has degree `1`. -/
theorem natDegree_cfPartialQuot_laurentSeriesModTwo {n : ℕ} (hn : 1 ≤ n) :
    (LaurentSeries.cfPartialQuot laurentSeriesModTwo n).natDegree = 1 := by
  rw [cfPartialQuot_laurentSeriesModTwo hn,
    Polynomial.natDegree_C_mul_X _ (Int.cast_ne_zero.mpr (paperfoldSeq_ne_zero n))]

/-- The pure Catalan Laurent series `𝓛₁` is irrational over `ℚ(X)`. -/
theorem laurentSeriesPure_irrational :
    laurentSeriesPure ∉ Set.range (LaurentSeries.ratFuncAtInf (K := ℚ)) := by
  rw [laurentSeriesPure_eq_cfLimit]
  exact LaurentSeries.cfLimit_not_mem_range_ratFuncAtInf pureCatalanCFSeq_deg

/-- The modulo-2 Catalan Laurent series `𝓛₂` is irrational over `ℚ(X)`. -/
theorem laurentSeriesModTwo_irrational :
    laurentSeriesModTwo ∉ Set.range (LaurentSeries.ratFuncAtInf (K := ℚ)) := by
  rw [laurentSeriesModTwo_eq_cfLimit]
  exact LaurentSeries.cfLimit_not_mem_range_ratFuncAtInf paperfoldCFSeq_deg

end RemarkThreeAndIrrationality

/-! ### 5. Verified source erratum counterexample (Hofer.tex line 261) -/

section SourceErratum

/-- The formal Laurent series `𝓛₁` and `𝓛₂` are distinct: their `X^{-3}` coefficients are
`c₂ = -C₁ = -1` and `c₂ mod 2 = 1`, respectively. -/
theorem laurentSeriesPure_ne_laurentSeriesModTwo :
    laurentSeriesPure ≠ laurentSeriesModTwo := by
  intro heq
  have hc := congrArg (fun f : LaurentSeries ℚ ↦ f.coeff 3) heq
  have h1 : laurentSeriesPure.coeff 3 = (-1 : ℚ) := by
    rw [show (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 by rfl, coeff_laurentSeriesPure_succ,
      show (2 : ℕ) = 2 * 1 by rfl, catalanSignedSeq_two_mul]
    simp [catalan_one]
  have h2 : laurentSeriesModTwo.coeff 3 = (1 : ℚ) := by
    rw [show (3 : ℤ) = ((2 : ℕ) : ℤ) + 1 by rfl, coeff_laurentSeriesModTwo_succ,
      show (2 : ℕ) = 2 * 1 by rfl, catalanSignedModTwoSeq_two_mul]
    simp [catalan_one]
  rw [h1, h2] at hc
  norm_num at hc

/-- The pure Catalan Laurent series `𝓛₁` does not equal the paperfolding continued fraction
`[0; s_1 X, s_2 X, s_3 X, ...]` in `ℚ((X^{-1}))`. -/
theorem erratum_prop1_laurentSeriesPure_ne_cfLimit_paperfold :
    laurentSeriesPure ≠ LaurentSeries.cfLimit paperfoldCFSeq := by
  rw [← laurentSeriesModTwo_eq_cfLimit]
  exact laurentSeriesPure_ne_laurentSeriesModTwo

end SourceErratum

end Papers.arxiv_2502_01343
