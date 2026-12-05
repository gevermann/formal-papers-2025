module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Doron Zeilberger,
   "Proofs Of Three Geode Conjectures", arXiv:2506.17862 (v1), https://arxiv.org/abs/2506.17862v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17862.Defs

/-!
# The First and Second Geode Conjectures (Theorems 1.1 and 2.1)

This module proves the first two Geode conjectures (`conj1` and `conj2` in `arXiv:2506.17862`),
both via the Wilf–Zeilberger telescoping certificate of Sections 1 and 2 and in direct exact
natural-number and factorial–denominator closed forms connected directly to
`Papers.arxiv_2506_17862.G12`, `G2`, and `Nat.geode`.

## Main declarations

- `Papers.arxiv_2506_17862.wzF`, `Papers.arxiv_2506_17862.wzH`,
  `Papers.arxiv_2506_17862.wzF_eq_wzH_sub`: generalized Wilf–Zeilberger telescoping pair
  $F(a, n, k) = H(a, n, k + 1) - H(a, n, k)$ for Section 2 (`a ≥ 1`, `n ≥ 1`) and Section 1
  (`a = 2`).
- `Papers.arxiv_2506_17862.polyP_neg_self`, `Papers.arxiv_2506_17862.polyP_eq_add_mul`,
  `Papers.arxiv_2506_17862.polyP_eq_add_mul_geode`: vanishing of $P_n(-t, t)$ and explicit
  polynomial division $P_n(u, v) = (u + v) Q_n(u, v)$ via WZ telescoping and Geode numbers.
- `Papers.arxiv_2506_17862.geode_consecutive_eq_rat`,
  `Papers.arxiv_2506_17862.geode_consecutive_factorial_mul`: rational and natural-number
  factorial product closed forms for `Nat.geode ![a, a + 1]` (`1 ≤ a`).
- `Papers.arxiv_2506_17862.conj2`, `Papers.arxiv_2506_17862.conj2_shifted`,
  `Papers.arxiv_2506_17862.conj2_geode`: Theorem 2.1 for unshifted
  `Nat.geode ![a, a + 1]` (`1 ≤ a`), shifted `G2 a (a + 1)`, and countable 1-based `geode`.
- `Papers.arxiv_2506_17862.conj1`, `Papers.arxiv_2506_17862.conj1_geode`,
  `conj1_conj2_witnesses`: exact statement of Theorem 1.1 for `G12 m₁ m₂` and `geode (m₁ e₁ + m₂
  e₂)`, plus concrete rational witnesses.

## Source correspondence

- `geode.tex` (`arXiv:2506.17862`, `\end{document}` at line 466):
  - Section 1 WZ proof and Theorem 1.1 (`\label{conj1}`, `geode.tex:215–243`): `wzF`, `wzH`,
    `wzF_eq_wzH_sub`, `polyP_neg_self`, `polyP_eq_add_mul`, `polyP_eq_add_mul_geode`, `conj1`,
    `conj1_geode`, `conj1_conj2_witnesses`.
  - Section 2 WZ proof and Theorem 2.1 (`\label{conj2}`, `geode.tex:250–284`): `wzF_eq_wzH_sub`,
    `polyP_neg_self`, `polyP_eq_add_mul`, `polyP_eq_add_mul_geode`, `geode_consecutive_eq_rat`,
    `geode_consecutive_factorial_mul`, `conj2`, `conj2_shifted`, `conj2_geode`,
    `conj1_conj2_witnesses`.

## Notation notes

Minor index slips in `geode.tex:221` (writing $t_2 + t_3$ for $t_1 + t_2$) and
`geode.tex:252,257` (writing $m_2, m_3$) are resolved cleanly in the formulas themselves, while
Section 2 uses unshifted consecutive arities $(a, a + 1)$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2506_17862

/-! ### Wilf–Zeilberger telescoping certificate (Sections 1 and 2) -/

/-- The alternating hypergeometric binomial summand
$$F(a, n, k) = (-1)^k \frac{\binom{n}{k} \binom{a n + 1 + k}{(a - 1) n + 1 + k}}{a n + 1 + k}$$
for parameters $a, n, k \in \mathbb{N}$ (representing the $a$-shifted two-arity sum at
`1 ≤ a`, `1 ≤ n`). -/
@[expose] def wzF (a n k : ℕ) : ℚ :=
  (-1 : ℚ) ^ k * ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ)) /
    ((a * n + 1 + k : ℕ) : ℚ)

/-- Unfolding formula for `wzF`. -/
theorem wzF_def (a n k : ℕ) :
    wzF a n k =
      (-1 : ℚ) ^ k * ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ)) /
        ((a * n + 1 + k : ℕ) : ℚ) := rfl

/-- The Wilf–Zeilberger companion term
$$H(a, n, k) = -F(a, n, k) \cdot \frac{k ((a - 1) n + 1 + k)}{n (a n + 1)}$$
(zero for `k > n`), certifying $F(a, n, k) = H(a, n, k + 1) - H(a, n, k)$. -/
@[expose] def wzH (a n k : ℕ) : ℚ :=
  if k ≤ n then
    -wzF a n k * ((k : ℚ) * (((a - 1) * n + 1 + k : ℕ) : ℚ)) /
      ((n : ℚ) * ((a * n + 1 : ℕ) : ℚ))
  else 0

/-- Unfolding formula for `wzH`. -/
theorem wzH_def (a n k : ℕ) :
    wzH a n k =
      if k ≤ n then
        -wzF a n k * ((k : ℚ) * (((a - 1) * n + 1 + k : ℕ) : ℚ)) /
          ((n : ℚ) * ((a * n + 1 : ℕ) : ℚ))
      else 0 := rfl

/-- At `k = 0`, `wzH a n 0 = 0`. -/
@[simp]
theorem wzH_zero (a n : ℕ) : wzH a n 0 = 0 := by
  simp [wzH]

/-- At `k = n + 1`, `wzH a n (n + 1) = 0`. -/
@[simp]
theorem wzH_succ_self (a n : ℕ) : wzH a n (n + 1) = 0 := by
  simp [wzH]

private lemma choose_mul_succ_nat (N k : ℕ) :
    (k + 1) * N.choose (k + 1) = (N - k) * N.choose k := by
  have h := Nat.choose_succ_right_eq N k
  linarith

private lemma wzH_closed (a n k : ℕ) (ha : 1 ≤ a) (hk : k ≤ n) :
    wzH a n k = -((-1 : ℚ) ^ k * (n.choose k : ℚ) *
      ((a * n + 1 + k).choose n : ℚ) * (k : ℚ) * (((a - 1) * n + 1 + k : ℕ) : ℚ)) /
      (((a * n + 1 + k : ℕ) : ℚ) * (n : ℚ) * ((a * n + 1 : ℕ) : ℚ)) := by
  have hbot : a * n + 1 + k - n = (a - 1) * n + 1 + k := by
    rw [show a * n = (a - 1) * n + n from by
      calc a * n = (a - 1 + 1) * n := by rw [Nat.sub_add_cancel ha]
      _ = (a - 1) * n + n := by rw [Nat.add_mul, one_mul]]
    omega
  have hsymm : (a * n + 1 + k).choose ((a - 1) * n + 1 + k) =
      (a * n + 1 + k).choose n := by
    rw [← hbot, Nat.choose_symm (by nlinarith)]
  simp only [wzH, ite_eq_left hk, wzF, hsymm]
  ring

private lemma rat_choose_succ_left (M n : ℕ) (hMn : n ≤ M + 1) :
    (((M + 1).choose n : ℕ) : ℚ) * ((M + 1 - n : ℕ) : ℚ) =
      ((M + 1 : ℕ) : ℚ) * ((M.choose n : ℕ) : ℚ) := by
  by_cases hM : n ≤ M
  · have h1 := Nat.choose_mul_factorial_mul_factorial hMn
    have h2 := Nat.choose_mul_factorial_mul_factorial hM
    have hm1 : (M + 1 - n).factorial = (M + 1 - n) * (M - n).factorial := by
      rw [show M + 1 - n = (M - n) + 1 by omega]
      exact Nat.factorial_succ (M - n)
    have hfac : (M + 1).factorial = (M + 1) * M.factorial := Nat.factorial_succ M
    have hnat : (M + 1).choose n * (M + 1 - n) * n.factorial * (M - n).factorial =
        (M + 1) * M.choose n * n.factorial * (M - n).factorial := by
      calc
        (M + 1).choose n * (M + 1 - n) * n.factorial * (M - n).factorial
          = (M + 1).choose n * n.factorial * ((M + 1 - n) * (M - n).factorial) := by ring
        _ = (M + 1).choose n * n.factorial * (M + 1 - n).factorial := by rw [hm1]
        _ = (M + 1).factorial := h1
        _ = (M + 1) * M.factorial := hfac
        _ = (M + 1) * (M.choose n * n.factorial * (M - n).factorial) := by rw [h2]
        _ = (M + 1) * M.choose n * n.factorial * (M - n).factorial := by ring
    have hpos1 : 0 < n.factorial := Nat.factorial_pos n
    have hpos2 : 0 < (M - n).factorial := Nat.factorial_pos (M - n)
    have hc : (M + 1).choose n * (M + 1 - n) = (M + 1) * M.choose n :=
      mul_right_cancel₀ hpos1.ne' (mul_right_cancel₀ hpos2.ne' hnat)
    exact_mod_cast hc
  · have heq : M + 1 = n := by omega
    rw [heq, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Core Wilf–Zeilberger certificate identity for `1 ≤ a`, `1 ≤ n`, and `k ≤ n`:
$$F(a, n, k) = H(a, n, k + 1) - H(a, n, k).$$ -/
theorem wzF_eq_wzH_sub (a n k : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (hk : k ≤ n) :
    wzF a n k = wzH a n (k + 1) - wzH a n k := by
  have han : a * n = (a - 1) * n + n := by
    calc a * n = (a - 1 + 1) * n := by rw [Nat.sub_add_cancel ha]
    _ = (a - 1) * n + n := by rw [Nat.add_mul, one_mul]
  have hbot : a * n + 1 + k - n = (a - 1) * n + 1 + k := by omega
  have hsymm : (a * n + 1 + k).choose ((a - 1) * n + 1 + k) =
      (a * n + 1 + k).choose n := by
    rw [← hbot, Nat.choose_symm (by nlinarith)]
  have hF : wzF a n k = (-1 : ℚ) ^ k * (n.choose k : ℚ) *
      ((a * n + 1 + k).choose n : ℚ) / ((a * n + 1 + k : ℕ) : ℚ) := by
    simp only [wzF, hsymm]
    ring
  rw [hF, wzH_closed a n k ha hk]
  by_cases hkn : k = n
  · have hsub_eq : (a - 1) * n + 1 + n = a * n + 1 := by omega
    subst hkn
    rw [wzH_succ_self, Nat.choose_self, Nat.cast_one, zero_sub]
    have hd1 : ((a * k + 1 + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2 : ((k : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd3 : ((a * k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnum : (((a - 1) * k + 1 + k : ℕ) : ℚ) = ((a * k + 1 : ℕ) : ℚ) := by
      rw [hsub_eq]
    rw [hnum]
    field_simp [hd1, hd2, hd3]
  · have hk1 : k + 1 ≤ n := by omega
    rw [wzH_closed a n (k + 1) ha hk1]
    let Ck : ℚ := (n.choose k : ℚ)
    let Dk : ℚ := ((a * n + 1 + k).choose n : ℚ)
    have hCk1 : ((n.choose (k + 1) : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) =
        ((n - k : ℕ) : ℚ) * Ck := by
      have hnat := choose_mul_succ_nat n k
      have hnatq : (((n.choose (k + 1) * (k + 1) : ℕ) : ℚ)) =
          (((n - k) * n.choose k : ℕ) : ℚ) := by
        exact_mod_cast (by linarith : n.choose (k + 1) * (k + 1) = (n - k) * n.choose k)
      simpa [Ck] using hnatq
    have hDk1 : (((a * n + 1 + (k + 1)).choose n : ℕ) : ℚ) *
        (((a - 1) * n + 1 + (k + 1) : ℕ) : ℚ) =
        ((a * n + 1 + (k + 1) : ℕ) : ℚ) * Dk := by
      have hsub : a * n + 1 + (k + 1) - n = (a - 1) * n + 1 + (k + 1) := by omega
      have hrc := rat_choose_succ_left (a * n + 1 + k) n (by nlinarith)
      rw [show (a * n + 1 + k) + 1 = a * n + 1 + (k + 1) by omega, hsub] at hrc
      exact hrc
    have hc1 : ((n.choose (k + 1) : ℕ) : ℚ) = ((n - k : ℕ) : ℚ) * Ck / ((k + 1 : ℕ) : ℚ) := by
      have hkpos : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact eq_div_of_mul_eq hkpos hCk1
    have hd_rel : (((a * n + 1 + (k + 1)).choose n : ℕ) : ℚ) =
        ((a * n + 1 + (k + 1) : ℕ) : ℚ) * Dk / (((a - 1) * n + 1 + (k + 1) : ℕ) : ℚ) := by
      have hpos : (((a - 1) * n + 1 + (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact eq_div_of_mul_eq hpos hDk1
    have hnk_cast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
    have hA_nat : (a - 1) * n + 1 + k + n = a * n + 1 + k := by omega
    have hA_cast : (((a - 1) * n + 1 + k : ℕ) : ℚ) =
        ((a * n + 1 : ℕ) : ℚ) + (k : ℚ) - (n : ℚ) := by
      have hq : ((((a - 1) * n + 1 + k + n : ℕ) : ℚ)) = ((a * n + 1 + k : ℕ) : ℚ) := by
        exact_mod_cast hA_nat
      push_cast at hq ⊢
      linarith
    have hA1_cast : (((a - 1) * n + 1 + (k + 1) : ℕ) : ℚ) =
        ((a * n + 1 : ℕ) : ℚ) + ((k : ℚ) + 1) - (n : ℚ) := by
      have h1 : (a - 1) * n + 1 + (k + 1) = ((a - 1) * n + 1 + k) + 1 := by omega
      rw [h1, Nat.cast_add, Nat.cast_one, hA_cast]
      ring
    have hd1 : ((a * n + 1 + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd2 : ((a * n + 1 + (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd3 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd4 : ((a * n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd5 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd6 : (((a - 1) * n + 1 + (k + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1_cast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by simp
    have hm1_cast : ((a * n + 1 + k : ℕ) : ℚ) = ((a * n + 1 : ℕ) : ℚ) + (k : ℚ) := by
      push_cast; ring
    have hd6' : ((a * n + 1 : ℕ) : ℚ) + ((k : ℚ) + 1) - (n : ℚ) ≠ 0 := by
      rw [← hA1_cast]; exact hd6
    rw [hc1, hd_rel, hnk_cast, hA_cast, hA1_cast, hk1_cast, hm1_cast]
    rw [show (-1 : ℚ) ^ (k + 1) = -((-1 : ℚ) ^ k) by ring]
    dsimp only [Ck, Dk]
    field_simp [hd1, hd2, hd3, hd4, hd5, hd6']
    ring

/-- Alternating WZ telescoping sum: for `1 ≤ a`, `1 ≤ n`, and `i ≤ n`,
$$\sum_{j=0}^i (-1)^{i-j} \frac{\binom{n}{j}\binom{an+1+j}{(a-1)n+1+j}}{an+1+j}
  = (-1)^i H(a, n, i + 1).$$ -/
theorem sum_alternating_wz (a n i : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (hi : i ≤ n) :
    ∑ j ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (i - j) *
          ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ) /
            ((a * n + 1 + j : ℕ) : ℚ)) =
      (-1 : ℚ) ^ i * wzH a n (i + 1) := by
  have htel : ∀ r ≤ n,
      ∑ j ∈ Finset.range (r + 1), wzF a n j = wzH a n (r + 1) := by
    intro r hr
    induction r with
    | zero =>
      simp [wzF_eq_wzH_sub a n 0 ha hn (Nat.zero_le n)]
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr),
        wzF_eq_wzH_sub a n (r + 1) ha hn hr]
      ring
  have hsign : ∀ j ≤ i,
      (-1 : ℚ) ^ (i - j) *
          ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ) /
            ((a * n + 1 + j : ℕ) : ℚ)) =
        (-1 : ℚ) ^ i * wzF a n j := fun j hj ↦ by
    have hpow : (-1 : ℚ) ^ (i - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hsq : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [wzF]
    calc
      (-1 : ℚ) ^ (i - j) *
          ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ) /
            ((a * n + 1 + j : ℕ) : ℚ))
        = ((-1 : ℚ) ^ (i - j) * ((-1 : ℚ) ^ j * (-1 : ℚ) ^ j)) *
            ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ) /
              ((a * n + 1 + j : ℕ) : ℚ)) := by rw [hsq, mul_one]
      _ = (-1 : ℚ) ^ i *
            ((-1 : ℚ) ^ j *
              ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ)) /
              ((a * n + 1 + j : ℕ) : ℚ)) := by
            rw [← mul_assoc, hpow]; ring
  calc
    ∑ j ∈ Finset.range (i + 1),
        (-1 : ℚ) ^ (i - j) *
          ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ) /
            ((a * n + 1 + j : ℕ) : ℚ))
      = ∑ j ∈ Finset.range (i + 1), (-1 : ℚ) ^ i * wzF a n j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          exact hsign j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    _ = (-1 : ℚ) ^ i * ∑ j ∈ Finset.range (i + 1), wzF a n j := by rw [Finset.mul_sum]
    _ = (-1 : ℚ) ^ i * wzH a n (i + 1) := by rw [htel i hi]

/-- Explicit closed form of `(-1)^i * wzH a n (i + 1)` for `1 ≤ a`, `1 ≤ n`, `i < n`:
$$\frac{1}{a n + 1} \binom{n - 1}{i} \binom{a n + 1 + i}{(a - 1) n + 1 + i}.$$ -/
theorem altern_wzH_succ_eq (a n i : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (hi : i < n) :
    (-1 : ℚ) ^ i * wzH a n (i + 1) =
      ((n - 1).choose i : ℚ) * ((a * n + 1 + i).choose ((a - 1) * n + 1 + i) : ℚ) /
        ((a * n + 1 : ℕ) : ℚ) := by
  have hi1 : i + 1 ≤ n := hi
  rw [wzH_closed a n (i + 1) ha hi1]
  have h1 : ((n.choose (i + 1) : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ) =
      (n : ℚ) * (((n - 1).choose i : ℕ) : ℚ) := by
    have hnat := Nat.add_one_mul_choose_eq (n - 1) i
    rw [Nat.sub_add_cancel hn] at hnat
    exact_mod_cast (by linarith : n.choose (i + 1) * (i + 1) = n * (n - 1).choose i)
  have h2 : (((a * n + 1 + (i + 1)).choose n : ℕ) : ℚ) *
      (((a - 1) * n + 1 + (i + 1) : ℕ) : ℚ) =
      ((a * n + 1 + (i + 1) : ℕ) : ℚ) * ((a * n + 1 + i).choose n : ℚ) := by
    have hsub : a * n + 1 + (i + 1) - n = (a - 1) * n + 1 + (i + 1) := by
      rw [show a * n = (a - 1) * n + n from by
        calc a * n = (a - 1 + 1) * n := by rw [Nat.sub_add_cancel ha]
        _ = (a - 1) * n + n := by rw [Nat.add_mul, one_mul]]
      omega
    have hrc := rat_choose_succ_left (a * n + 1 + i) n (by nlinarith)
    rw [show (a * n + 1 + i) + 1 = a * n + 1 + (i + 1) by omega, hsub] at hrc
    exact hrc
  have hbot : a * n + 1 + i - n = (a - 1) * n + 1 + i := by
    rw [show a * n = (a - 1) * n + n from by
      calc a * n = (a - 1 + 1) * n := by rw [Nat.sub_add_cancel ha]
      _ = (a - 1) * n + n := by rw [Nat.add_mul, one_mul]]
    omega
  have hsymm : (a * n + 1 + i).choose ((a - 1) * n + 1 + i) =
      (a * n + 1 + i).choose n := by
    rw [← hbot, Nat.choose_symm (by nlinarith)]
  rw [hsymm]
  have hd1 : ((a * n + 1 + (i + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd3 : ((a * n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnc : ((n.choose (i + 1) : ℕ) : ℚ) = (n : ℚ) * (((n - 1).choose i : ℕ) : ℚ) /
      ((i + 1 : ℕ) : ℚ) := by
    have hpos : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact eq_div_of_mul_eq hpos h1
  have hdc : (((a * n + 1 + (i + 1)).choose n : ℕ) : ℚ) =
      ((a * n + 1 + (i + 1) : ℕ) : ℚ) * ((a * n + 1 + i).choose n : ℚ) /
        (((a - 1) * n + 1 + (i + 1) : ℕ) : ℚ) := by
    have hpos : (((a - 1) * n + 1 + (i + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact eq_div_of_mul_eq hpos h2
  have hsq : ((-1 : ℚ) ^ i) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos_i1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos_A1 : (((a - 1) * n + 1 + (i + 1) : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hnc, hdc]
  rw [show (-1 : ℚ) ^ (i + 1) = -((-1 : ℚ) ^ i) by ring]
  field_simp [hd1, hd2, hd3, hpos_i1, hpos_A1]
  rw [hsq]
  ring

/-- Vanishing of `polyP a n (-t) t` for `1 ≤ a`, `1 ≤ n`, and `t : ℚ`: $P_n(-t, t) = 0$. -/
theorem polyP_neg_self (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (t : ℚ) :
    polyP a n (-t) t = 0 := by
  rw [polyP_def]
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
            ((a * n + 1 + k : ℕ) : ℚ)) * (-t) ^ (n - k) * t ^ k =
        t ^ n * ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ (n - k) *
            ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
              ((a * n + 1 + k : ℕ) : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [neg_eq_neg_one_mul, mul_pow]
    calc
      ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
          ((a * n + 1 + k : ℕ) : ℚ)) * ((-1 : ℚ) ^ (n - k) * t ^ (n - k)) * t ^ k
        = ((-1 : ℚ) ^ (n - k) * ((n.choose k : ℚ) *
            ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
            ((a * n + 1 + k : ℕ) : ℚ))) * (t ^ (n - k) * t ^ k) := by ring
      _ = ((-1 : ℚ) ^ (n - k) * ((n.choose k : ℚ) *
            ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
            ((a * n + 1 + k : ℕ) : ℚ))) * t ^ n := by
            rw [← pow_add, Nat.sub_add_cancel hkn]
      _ = t ^ n * ((-1 : ℚ) ^ (n - k) *
            ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
              ((a * n + 1 + k : ℕ) : ℚ))) := by ring
  rw [hsum, sum_alternating_wz a n n ha hn le_rfl, wzH_succ_self, mul_zero, mul_zero]

/-- Explicit linear division identity for `polyP`: for `1 ≤ a`, `1 ≤ n`, and `u v : ℚ`,
$$P_n(u, v) = (u + v) \sum_{i=0}^{n-1}
  \frac{\binom{n-1}{i}\binom{a n + 1 + i}{(a-1) n + 1 + i}}{a n + 1}\, u^{n-1-i} v^i.$$ -/
theorem polyP_eq_add_mul (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (u v : ℚ) :
    polyP a n u v = (u + v) * ∑ i ∈ Finset.range n,
      ((n - 1).choose i : ℚ) * ((a * n + 1 + i).choose ((a - 1) * n + 1 + i) : ℚ) /
        ((a * n + 1 : ℕ) : ℚ) * u ^ (n - 1 - i) * v ^ i := by
  let c : ℕ → ℚ := fun j ↦
    ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ)) /
      ((a * n + 1 + j : ℕ) : ℚ)
  let b : ℕ → ℚ := fun i ↦
    ∑ j ∈ Finset.range (i + 1), (-1 : ℚ) ^ (i - j) * c j
  have hb_eq : ∀ i < n, b i =
      ((n - 1).choose i : ℚ) * ((a * n + 1 + i).choose ((a - 1) * n + 1 + i) : ℚ) /
        ((a * n + 1 : ℕ) : ℚ) := fun i hi ↦ by
    dsimp only [b, c]
    rw [sum_alternating_wz a n i ha hn (Nat.le_of_lt hi), altern_wzH_succ_eq a n i ha hn hi]
  have hbn : b n = 0 := by
    dsimp only [b, c]
    rw [sum_alternating_wz a n n ha hn le_rfl, wzH_succ_self, mul_zero]
  have hb_step : ∀ i ≤ n, (if i = 0 then 0 else b (i - 1)) + b i = c i := fun i _ ↦ by
    cases i with
    | zero => simp [b]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel]
      have hb_succ : b (k + 1) =
          (∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k + 1 - j) * c j) + c (k + 1) := by
        dsimp only [b]
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      have hsub :
          ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k + 1 - j) * c j = -b k := by
        dsimp only [b]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
        ring
      rw [hb_succ, hsub]
      ring
  have hsum_split :
      (u + v) * ∑ i ∈ Finset.range n, b i * u ^ (n - 1 - i) * v ^ i =
        ∑ k ∈ Finset.range (n + 1), c k * u ^ (n - k) * v ^ k := by
    have h1 :
        u * ∑ i ∈ Finset.range n, b i * u ^ (n - 1 - i) * v ^ i =
          ∑ k ∈ Finset.range n, b k * u ^ (n - k) * v ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hpow : n - k = (n - 1 - k) + 1 := by omega
      rw [hpow, pow_succ]
      ring
    have h2 :
        v * ∑ i ∈ Finset.range n, b i * u ^ (n - 1 - i) * v ^ i =
          ∑ k ∈ Finset.range n, b k * u ^ (n - (k + 1)) * v ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ, show n - 1 - k = n - (k + 1) by omega]
      ring
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1), (if k = n then 0 else b k) * u ^ (n - k) * v ^ k =
          ∑ k ∈ Finset.range n, b k * u ^ (n - k) * v ^ k := by
      rw [Finset.sum_range_succ]
      simp only [↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.mem_range.mp hk).ne]
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1),
            (if k = 0 then 0 else b (k - 1)) * u ^ (n - k) * v ^ k =
          ∑ k ∈ Finset.range n, b k * u ^ (n - (k + 1)) * v ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_right (Nat.succ_ne_zero k)]
    rw [add_mul, h1, h2, ← hsum1, ← hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkn' : k = n
    · subst hkn'
      rw [ite_eq_left rfl, zero_mul, zero_mul, zero_add]
      have h0 : (if k = 0 then 0 else b (k - 1)) = b (k - 1) :=
        ite_eq_right (Nat.pos_iff_ne_zero.mp hn)
      have hb' := hb_step k le_rfl
      rw [h0, hbn, add_zero] at hb'
      rw [h0, hb']
    · rw [ite_eq_right hkn', ← hb_step k hkn]
      ring
  have hcongr :
      ∑ i ∈ Finset.range n,
          ((n - 1).choose i : ℚ) * ((a * n + 1 + i).choose ((a - 1) * n + 1 + i) : ℚ) /
            ((a * n + 1 : ℕ) : ℚ) * u ^ (n - 1 - i) * v ^ i =
        ∑ i ∈ Finset.range n, b i * u ^ (n - 1 - i) * v ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hb_eq i (Finset.mem_range.mp hi)]
  rw [hcongr, hsum_split, polyP_def]

/-! ### Consecutive-arity closed forms -/

/-- Exact rational quotient identity for consecutive-arity Geode numbers `Nat.geode ![a, a + 1]`
when `1 ≤ a`, obtained via alternating-sum cancellation and WZ telescoping:
$$\mathrm{geode}([a, a+1], m_1 e_0 + m_2 e_1)
  = \frac{\binom{m_1 + m_2}{m_2}
      \binom{a(m_1 + m_2 + 1) + 1 + m_2}{(a-1)(m_1 + m_2 + 1) + 1 + m_2}}
      {a(m_1 + m_2 + 1) + 1}.$$ -/
theorem geode_consecutive_eq_rat (a : ℕ) (ha : 1 ≤ a) (m₁ m₂ : ℕ) :
    (Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ) =
      ((m₁ + m₂).choose m₂ : ℚ) *
        ((a * (m₁ + m₂ + 1) + 1 + m₂).choose ((a - 1) * (m₁ + m₂ + 1) + 1 + m₂) : ℚ) /
        ((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) := by
  let n : ℕ := m₁ + m₂ + 1
  have hn : 1 ≤ n := by omega
  have h1 :
      (Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ) =
        ∑ j ∈ Finset.range (m₂ + 1), (-1 : ℚ) ^ (m₂ - j) *
          (Nat.hyperCatalan ![a, a + 1] (Finsupp.single 0 (n - j) + Finsupp.single 1 j) : ℚ) := by
    have hmul := Nat.mul_geode_two_arity_eq_sum ![a, a + 1] (by decide : (0 : Fin 2) ≠ 1) m₁ m₂
    have hsum_nat :
        ((n : ℚ) * (Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ)) =
          ∑ j ∈ Finset.range (m₂ + 1), (-1 : ℚ) ^ (m₂ - j) *
            ((n.choose j : ℚ) *
              ((a * (n - j) + (a + 1) * j).choose (m₁ + m₂) : ℚ)) := by
      have hcast :
          ((n : ℤ) * (Nat.geode ![a, a + 1]
              (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℤ) : ℚ) =
            ((∑ j ∈ Finset.range (m₂ + 1), (-1 : ℤ) ^ (m₂ - j) *
              ((m₁ + m₂ + 1).choose j : ℤ) *
              ((![a, a + 1] 0 * (m₁ + m₂ + 1 - j) +
                ![a, a + 1] 1 * j).choose (m₁ + m₂) : ℤ)) : ℚ) := by
        exact_mod_cast hmul
      simpa [n, mul_assoc] using hcast
    have hrhs :
        (∑ j ∈ Finset.range (m₂ + 1), (-1 : ℚ) ^ (m₂ - j) *
            ((n.choose j : ℚ) * ((a * (n - j) + (a + 1) * j).choose (m₁ + m₂) : ℚ))) =
          (n : ℚ) * ∑ j ∈ Finset.range (m₂ + 1), (-1 : ℚ) ^ (m₂ - j) *
            (Nat.hyperCatalan ![a, a + 1]
              (Finsupp.single 0 (n - j) + Finsupp.single 1 j) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjn : j ≤ n := by omega
      have hc := Nat.degree_mul_hyperCatalan ![a, a + 1]
        (d := Finsupp.single 0 (n - j) + Finsupp.single 1 j)
        (by
          intro h0
          have h00 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
          simp at h00
          omega)
      have hdeg :
          (Finsupp.single (0 : Fin 2) (n - j) + Finsupp.single (1 : Fin 2) j).degree = n := by
        classical
        rw [map_add (Finsupp.degree : (Fin 2 →₀ ℕ) →+ ℕ), Finsupp.degree_single,
          Finsupp.degree_single, Nat.sub_add_cancel hjn]
      have hw :
          (Finsupp.single (0 : Fin 2) (n - j) + Finsupp.single (1 : Fin 2) j).weight
              ![a, a + 1] =
            a * (n - j) + (a + 1) * j := by
        rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
        ring
      have hm :
          (Finsupp.single (0 : Fin 2) (n - j) + Finsupp.single (1 : Fin 2) j).multinomial =
            n.choose j := by
        classical
        let d : Fin 2 →₀ ℕ := Finsupp.single 0 (n - j) + Finsupp.single 1 j
        have hsub : d.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ ↦ by fin_cases x <;> simp
        rw [show (Finsupp.single (0 : Fin 2) (n - j) + Finsupp.single (1 : Fin 2) j) = d from rfl,
          Finsupp.multinomial_eq_of_support_subset hsub]
        have hbin := Nat.binomial_eq_choose (f := d) (by decide : (0 : Fin 2) ≠ 1)
        have hd0 : d 0 = n - j := by simp [d]
        have hd1 : d 1 = j := by simp [d]
        rw [hd0, hd1, Nat.sub_add_cancel hjn] at hbin
        rw [hbin, ← Nat.choose_symm hjn]
      rw [hdeg, hw, hm, show n - 1 = m₁ + m₂ by omega] at hc
      have hcq : ((n : ℚ) *
          (Nat.hyperCatalan ![a, a + 1] (Finsupp.single 0 (n - j) + Finsupp.single 1 j) : ℚ)) =
          (n.choose j : ℚ) * ((a * (n - j) + (a + 1) * j).choose (m₁ + m₂) : ℚ) := by
        exact_mod_cast hc
      rw [← hcq]
      ring
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hrhs] at hsum_nat
    exact mul_left_cancel₀ hn0 hsum_nat
  have h2 :
      ∑ j ∈ Finset.range (m₂ + 1), (-1 : ℚ) ^ (m₂ - j) *
          (Nat.hyperCatalan ![a, a + 1] (Finsupp.single 0 (n - j) + Finsupp.single 1 j) : ℚ) =
        ∑ j ∈ Finset.range (m₂ + 1), (-1 : ℚ) ^ (m₂ - j) *
          ((n.choose j : ℚ) * ((a * n + 1 + j).choose ((a - 1) * n + 1 + j) : ℚ) /
            ((a * n + 1 + j : ℕ) : ℚ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      omega
    rw [hyperCatalan_consecutive_eq_rat a ha n j hjn]
  rw [h1, h2, sum_alternating_wz a n m₂ ha hn (by omega),
    altern_wzH_succ_eq a n m₂ ha hn (by omega)]
  simp only [n, Nat.add_sub_cancel]

/-- Natural-number factorial product identity for consecutive-arity Geode numbers (`1 ≤ a`):
writing $m = m_1 + m_2$,
$$\mathrm{geode}([a, a+1], m_1 e_0 + m_2 e_1) \cdot
    (a(m+1)+1)(m+1)\bigl((a-1)m_1 + a(m_2+1)\bigr)!\, m_1!\, m_2!
  = \bigl(a m_1 + (a + 1)(m_2 + 1)\bigr)!.$$ -/
theorem geode_consecutive_factorial_mul (a : ℕ) (ha : 1 ≤ a) (m₁ m₂ : ℕ) :
    Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) *
      ((a * (m₁ + m₂ + 1) + 1) * (m₁ + m₂ + 1) *
        ((a - 1) * m₁ + a * (m₂ + 1)).factorial * m₁.factorial * m₂.factorial) =
      (a * m₁ + (a + 1) * (m₂ + 1)).factorial := by
  have hrat := geode_consecutive_eq_rat a ha m₁ m₂
  have hden0 : ((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_q :
      (Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ) *
        ((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) =
        ((m₁ + m₂).choose m₂ : ℚ) *
          ((a * (m₁ + m₂ + 1) + 1 + m₂).choose ((a - 1) * (m₁ + m₂ + 1) + 1 + m₂) : ℚ) := by
    rw [hrat, div_mul_cancel₀ _ hden0]
  have hmul :
      Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) *
        (a * (m₁ + m₂ + 1) + 1) =
        (m₁ + m₂).choose m₂ *
          (a * (m₁ + m₂ + 1) + 1 + m₂).choose ((a - 1) * (m₁ + m₂ + 1) + 1 + m₂) := by
    exact_mod_cast hmul_q
  have htop : a * (m₁ + m₂ + 1) + 1 + m₂ = a * m₁ + (a + 1) * (m₂ + 1) := by ring
  have hbot : (a - 1) * (m₁ + m₂ + 1) + 1 + m₂ = (a - 1) * m₁ + a * (m₂ + 1) := by
    calc
      (a - 1) * (m₁ + m₂ + 1) + 1 + m₂
        = (a - 1) * m₁ + ((a - 1) + 1) * (m₂ + 1) := by ring
      _ = (a - 1) * m₁ + a * (m₂ + 1) := by rw [Nat.sub_add_cancel ha]
  have hadd_top : a * m₁ + (a + 1) * (m₂ + 1) =
      ((a - 1) * m₁ + a * (m₂ + 1)) + (m₁ + m₂ + 1) := by
    calc
      a * m₁ + (a + 1) * (m₂ + 1)
        = (a - 1 + 1) * m₁ + (a + 1) * (m₂ + 1) := by rw [Nat.sub_add_cancel ha]
      _ = ((a - 1) * m₁ + a * (m₂ + 1)) + (m₁ + m₂ + 1) := by ring
  have hdiff : a * m₁ + (a + 1) * (m₂ + 1) - ((a - 1) * m₁ + a * (m₂ + 1)) =
      m₁ + m₂ + 1 := by
    omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m₂ m₁)
  rw [Nat.add_sub_cancel_right] at hc1
  have hc2 := Nat.choose_mul_factorial_mul_factorial
    (by omega : (a - 1) * m₁ + a * (m₂ + 1) ≤ a * m₁ + (a + 1) * (m₂ + 1))
  rw [hdiff] at hc2
  have hm_fac : (m₁ + m₂ + 1) * (m₁ + m₂).factorial = (m₁ + m₂ + 1).factorial :=
    Nat.factorial_succ (m₁ + m₂)
  rw [htop, hbot] at hmul
  calc
    Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) *
        ((a * (m₁ + m₂ + 1) + 1) * (m₁ + m₂ + 1) *
          ((a - 1) * m₁ + a * (m₂ + 1)).factorial * m₁.factorial * m₂.factorial)
      = (Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) *
          (a * (m₁ + m₂ + 1) + 1)) *
          ((a - 1) * m₁ + a * (m₂ + 1)).factorial *
          ((m₁ + m₂ + 1) * m₁.factorial * m₂.factorial) := by ring
    _ = ((m₁ + m₂).choose m₂ *
          (a * m₁ + (a + 1) * (m₂ + 1)).choose ((a - 1) * m₁ + a * (m₂ + 1))) *
          ((a - 1) * m₁ + a * (m₂ + 1)).factorial *
          ((m₁ + m₂ + 1) * m₁.factorial * m₂.factorial) := by rw [hmul]
    _ = ((a * m₁ + (a + 1) * (m₂ + 1)).choose ((a - 1) * m₁ + a * (m₂ + 1)) *
          ((a - 1) * m₁ + a * (m₂ + 1)).factorial) *
          ((m₁ + m₂ + 1) * ((m₁ + m₂).choose m₂ * m₂.factorial * m₁.factorial)) := by ring
    _ = (a * m₁ + (a + 1) * (m₂ + 1)).choose ((a - 1) * m₁ + a * (m₂ + 1)) *
          ((a - 1) * m₁ + a * (m₂ + 1)).factorial * (m₁ + m₂ + 1).factorial := by
          rw [hc1, hm_fac]
    _ = (a * m₁ + (a + 1) * (m₂ + 1)).factorial := hc2

/-- Exact factorial closed form over $\mathbb{Q}$ for consecutive arities `(a, a + 1)` with
`1 ≤ a` and `m₁, m₂ : ℕ` (writing $m = m_1 + m_2$):
$$\mathrm{geode}([a, a+1], m_1 e_0 + m_2 e_1)
  = \frac{(a m_1 + (a + 1)(m_2 + 1))!}
    {(a(m + 1) + 1)(m + 1)((a - 1) m_1 + a(m_2 + 1))!\, m_1!\, m_2!}.$$
In the 1-based series `geode`, this coincides with `G2 (a - 1) a m₁ m₂` when `2 ≤ a`. -/
theorem conj2 (a : ℕ) (ha : 1 ≤ a) (m₁ m₂ : ℕ) :
    (Nat.geode ![a, a + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ) =
      ((a * m₁ + (a + 1) * (m₂ + 1)).factorial : ℚ) /
        (((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
          (((a - 1) * m₁ + a * (m₂ + 1)).factorial : ℚ) *
          (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  have hmul := geode_consecutive_factorial_mul a ha m₁ m₂
  have hd1 : ((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : ((m₁ + m₂ + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd3 : (((a - 1) * m₁ + a * (m₂ + 1)).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd4 : (m₁.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd5 : (m₂.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden :
      ((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
        (((a - 1) * m₁ + a * (m₂ + 1)).factorial : ℚ) *
        (m₁.factorial : ℚ) * (m₂.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) hd3) hd4) hd5
  rw [eq_div_iff hden]
  exact_mod_cast hmul

/-- Shifted 1-based consecutive-arity factorial formula for `G2 a (a + 1) m₁ m₂` (arities
`a + 1, a + 2`):
$$G_2(a, a+1, m_1, m_2) = \frac{((a + 1) m_1 + (a + 2)(m_2 + 1))!}
  {((a + 1)(m_1 + m_2 + 1) + 1)(m_1 + m_2 + 1)
    (a m_1 + (a + 1)(m_2 + 1))!\, m_1!\, m_2!}.$$ -/
theorem conj2_shifted (a m₁ m₂ : ℕ) :
    (G2 a (a + 1) m₁ m₂ : ℚ) =
      (((a + 1) * m₁ + (a + 2) * (m₂ + 1)).factorial : ℚ) /
        ((((a + 1) * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
          ((a * m₁ + (a + 1) * (m₂ + 1)).factorial : ℚ) *
          (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  have h := conj2 (a + 1) (by omega) m₁ m₂
  rw [G2_def]
  change (Nat.geode ![a + 1, a + 1 + 1]
      (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ) = _
  simpa using h

/-- Closed-form factorial identity over $\mathbb{Q}$ for `G12 m₁ m₂` (arities `2, 3`):
$$G[m_1, m_2] = \frac{1}{(2 m_1 + 2 m_2 + 3)(m_1 + m_2 + 1)}
  \frac{(2 m_1 + 3 m_2 + 3)!}{(m_1 + 2 m_2 + 2)!\, m_1!\, m_2!}.$$ -/
theorem conj1 (m₁ m₂ : ℕ) :
    (G12 m₁ m₂ : ℚ) =
      ((2 * m₁ + 3 * m₂ + 3).factorial : ℚ) /
        (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
          ((m₁ + 2 * m₂ + 2).factorial : ℚ) * (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  have h := conj2 2 (by omega) m₁ m₂
  have h2a : 2 * m₁ + (2 + 1) * (m₂ + 1) = 2 * m₁ + 3 * m₂ + 3 := by ring
  have h2b : 2 * (m₁ + m₂ + 1) + 1 = 2 * m₁ + 2 * m₂ + 3 := by ring
  have h2c : (2 - 1) * m₁ + 2 * (m₂ + 1) = m₁ + 2 * m₂ + 2 := by ring
  rw [h2a, h2b, h2c] at h
  change (Nat.geode ![2, 2 + 1] (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) : ℚ) = _
  exact h

/-- Countable-series closed-form factorial identity for `geode (single 1 m₁ + single 2 m₂)`:
$$G[m_1, m_2, 0, \dots] = \frac{1}{(2 m_1 + 2 m_2 + 3)(m_1 + m_2 + 1)}
  \frac{(2 m_1 + 3 m_2 + 3)!}{(m_1 + 2 m_2 + 2)!\, m_1!\, m_2!}.$$ -/
theorem conj1_geode (m₁ m₂ : ℕ) :
    (geode (Finsupp.single (1 : ℕ+) m₁ + Finsupp.single (2 : ℕ+) m₂) : ℚ) =
      ((2 * m₁ + 3 * m₂ + 3).factorial : ℚ) /
        (((2 * m₁ + 2 * m₂ + 3 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
          ((m₁ + 2 * m₂ + 2).factorial : ℚ) * (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  rw [geode_two_eq_G2 1 2 (by decide)]
  exact conj1 m₁ m₂

/-- Polynomial division identity expressing `polyP a n u v` directly in terms of the
consecutive-arity Geode numbers `Nat.geode ![a, a + 1]` (`geode.tex:233–238, 252–259`):
$$P_n(u, v) = (u + v) \sum_{i=0}^{n-1}
  \mathrm{geode}([a, a + 1], (n - 1 - i) e_0 + i e_1)\, u^{n - 1 - i} v^i.$$ -/
theorem polyP_eq_add_mul_geode (a n : ℕ) (ha : 1 ≤ a) (hn : 1 ≤ n) (u v : ℚ) :
    polyP a n u v = (u + v) * ∑ i ∈ Finset.range n,
      (Nat.geode ![a, a + 1] (Finsupp.single 0 (n - 1 - i) + Finsupp.single 1 i) : ℚ) *
        u ^ (n - 1 - i) * v ^ i := by
  rw [polyP_eq_add_mul a n ha hn u v]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have h1 : n - 1 - i + i = n - 1 := by omega
  have h2 : n - 1 + 1 = n := by omega
  rw [geode_consecutive_eq_rat a ha (n - 1 - i) i, h1, h2]

/-- Countable 1-based closed-form factorial identity for `geode (single a m₁ + single (a + 1) m₂)`
($G[0, \dots, 0, m_a, m_{a+1}]$ with $a - 1$ leading zeros, arities `a + 1` and `a + 2`;
Theorem 2.1):
$$G[0, \dots, 0, m_a, m_{a+1}] = \frac{((a + 1) m_1 + (a + 2)(m_2 + 1))!}
  {((a + 1)(m_1 + m_2 + 1) + 1)(m_1 + m_2 + 1)
    (a m_1 + (a + 1)(m_2 + 1))!\, m_1!\, m_2!}.$$ -/
theorem conj2_geode (a : ℕ+) (m₁ m₂ : ℕ) :
    (geode (Finsupp.single a m₁ + Finsupp.single (a + 1) m₂) : ℚ) =
      ((((a : ℕ) + 1) * m₁ + ((a : ℕ) + 2) * (m₂ + 1)).factorial : ℚ) /
        (((((a : ℕ) + 1) * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
          (((a : ℕ) * m₁ + ((a : ℕ) + 1) * (m₂ + 1)).factorial : ℚ) *
          (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  rw [geode_two_eq_G2 a (a + 1)
    (by intro h; exact Nat.ne_of_lt (Nat.lt_succ_self (a : ℕ)) (congrArg PNat.val h))]
  exact conj2_shifted (a : ℕ) m₁ m₂

/-- Polynomial division identity specialized to $a = 2$ (arities $2, 3$), expressing
`polyP 2 n t₁ t₂` in terms of `G12` (`geode.tex:233–238`):
$$P_n(t_1, t_2) = (t_1 + t_2) \sum_{i=0}^{n-1} G[n - 1 - i, i]\, t_1^{n - 1 - i} t_2^i.$$ -/
theorem polyP_two_eq_add_mul_G12 (n : ℕ) (hn : 1 ≤ n) (t₁ t₂ : ℚ) :
    polyP 2 n t₁ t₂ = (t₁ + t₂) * ∑ i ∈ Finset.range n,
      (G12 (n - 1 - i) i : ℚ) * t₁ ^ (n - 1 - i) * t₂ ^ i := by
  have h := polyP_eq_add_mul_geode 2 n (by omega) hn t₁ t₂
  exact h

/-- Unshifted 1-based Geode evaluation for $a \ge 2$ with $a - 2$ leading zeros
($G[0, \dots, 0, m_a, m_{a+1}]$ at 1-based indices $a - 1$ and $a$, arities $a$ and $a + 1$;
Theorem 2.1):
$$G[0, \dots, 0, m_a, m_{a+1}] = \frac{(a m_1 + (a + 1)(m_2 + 1))!}
  {(a(m_1 + m_2 + 1) + 1)(m_1 + m_2 + 1)((a - 1) m_1 + a(m_2 + 1))!\, m_1!\, m_2!}.$$ -/
theorem conj2_geode_unshifted (a : ℕ) (ha : 2 ≤ a) (m₁ m₂ : ℕ) :
    (geode (Finsupp.single ⟨a - 1, by omega⟩ m₁ + Finsupp.single ⟨a, by omega⟩ m₂) : ℚ) =
      ((a * m₁ + (a + 1) * (m₂ + 1)).factorial : ℚ) /
        (((a * (m₁ + m₂ + 1) + 1 : ℕ) : ℚ) * ((m₁ + m₂ + 1 : ℕ) : ℚ) *
          (((a - 1) * m₁ + a * (m₂ + 1)).factorial : ℚ) *
          (m₁.factorial : ℚ) * (m₂.factorial : ℚ)) := by
  have hne : (⟨a - 1, by omega⟩ : ℕ+) ≠ ⟨a, by omega⟩ := by
    intro h
    have hv := congrArg PNat.val h
    dsimp at hv
    omega
  rw [geode_two_eq_G2 _ _ hne]
  have h := conj2_shifted (a - 1) m₁ m₂
  have ha1 : a - 1 + 1 = a := by omega
  have ha2 : a - 1 + 2 = a + 1 := by omega
  simpa [ha1, ha2] using h

/-- Unconditional concrete rational witnesses for Theorems 1.1 and 2.1 (`geode.tex:217, 219` and
`conj2` at `a = 3`). -/
theorem conj1_conj2_witnesses :
    (G12 2 0 : ℚ) = 5 ∧ (G12 1 1 : ℚ) = 16 ∧ (G12 0 2 : ℚ) = 12 ∧
      (G12 3 0 : ℚ) = 14 ∧ (G12 2 1 : ℚ) = 70 ∧ (G12 1 2 : ℚ) = 110 ∧
      (G12 0 3 : ℚ) = 55 ∧
      (Nat.geode ![3, 4] (Finsupp.single 0 2 + Finsupp.single 1 1) : ℚ) = 231 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := conj1 2 0; norm_num at h; exact h
  · have h := conj1 1 1; norm_num at h; exact h
  · have h := conj1 0 2; norm_num at h; exact h
  · have h := conj1 3 0; norm_num at h; exact h
  · have h := conj1 2 1; norm_num at h; exact h
  · have h := conj1 1 2; norm_num at h; exact h
  · have h := conj1 0 3; norm_num at h; exact h
  · have h := conj2 3 (by decide) 2 1; norm_num at h; exact h

end Papers.arxiv_2506_17862
