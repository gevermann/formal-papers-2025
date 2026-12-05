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
import Papers.arxiv_2506_17862.ConjectureOneTwo

/-!
# The Third Geode Conjecture: Case $a = 1$ via Wilf–Zeilberger Certificate

This module formalizes Section 3's Wilf–Zeilberger proof for the $a = 1$ case of Theorem 3.1
(`geode.tex:309–312` in `arXiv:2506.17862` v1):
- **Alternating summand and WZ certificate** (`fThree`, `wzCertR`, `gThree`,
  `gThree_eq_wzCertR_mul_fThree`, `conj3_a_eq_one_wz_step`, `conj3_a_eq_one_wz_cert_step`):
  verifies the telescoping relation $f_3(n + 1, m) - f_3(n, m) = G_3(n, m + 1) - G_3(n, m)$ for
  all $n \ge 1$ and $0 \le m \le n$ with certificate
  $$R(n, m) = \frac{m (8 m n + 10 n^2 + 6 m + 15 n + 6)}{2 (2 n + 3)(n + 1)(n - m)}.$$
- **Sum evaluation and `G12` bridge** (`conj3_a_eq_one_wz_sum`, `G12_alt_eq_fThree`,
  `conj3_a_eq_one_geode_sum`, `conj3_a_eq_one_geode_homog_sum`): proves
  $\sum_{m=0}^{n-1} (-1)^{n-1-m} G[n-1-m, m] = 1$ and its homogeneous degree-$(n - 1)$ form
  $\sum_{m=0}^{n-1} G[n-1-m, m] (-f)^{n-1-m} f^m = f^{n-1}$ over any `ℚ`-algebra.

## Main declarations

- `Papers.arxiv_2506_17862.fThree`, `Papers.arxiv_2506_17862.wzCertR`,
  `Papers.arxiv_2506_17862.gThree`: alternating hypergeometric summand, WZ certificate, and
  telescoping companion function.
- `Papers.arxiv_2506_17862.conj3_a_eq_one_wz_step`,
  `Papers.arxiv_2506_17862.conj3_a_eq_one_wz_cert_step`,
  `Papers.arxiv_2506_17862.conj3_a_eq_one_wz_sum`: WZ telescoping identity and sum evaluation.
- `Papers.arxiv_2506_17862.G12_alt_eq_fThree`,
  `Papers.arxiv_2506_17862.conj3_a_eq_one_geode_sum`,
  `Papers.arxiv_2506_17862.conj3_a_eq_one_geode_homog_sum`: bridge from `G12` to `fThree` and
  the $a = 1$ Geode sum identities.

## Source correspondence

- `geode.tex` (`arXiv:2506.17862` v1, `\end{document}` at line 466):
  - Section 3 `a = 1` WZ certificate and `G12` sum (`geode.tex:309–312`): `fThree`, `wzCertR`,
    `gThree`, `gThree_eq_wzCertR_mul_fThree`, `conj3_a_eq_one_wz_step`,
    `conj3_a_eq_one_wz_cert_step`, `conj3_a_eq_one_wz_sum`, `G12_alt_eq_fThree`,
    `conj3_a_eq_one_geode_sum`, `conj3_a_eq_one_geode_homog_sum`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2506_17862

/-! ### Case $a = 1$: Wilf–Zeilberger certificate `R(n, m)` -/

/-- Alternating hypergeometric summand for $a = 1$ (defined for `m < n`, zero otherwise):
$$f_3(n, m) = \frac{(-1)^{n-1-m}}{2n+1} \binom{n-1}{m} \binom{2n+1+m}{n+1+m}.$$ -/
def fThree (n m : ℕ) : ℚ :=
  if m < n then
    (-1 : ℚ) ^ (n - 1 - m) * ((n - 1).choose m : ℚ) * ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) /
      ((2 * n + 1 : ℕ) : ℚ)
  else 0

/-- Unfolding formula for `fThree`. -/
theorem fThree_def (n m : ℕ) :
    fThree n m =
      if m < n then
        (-1 : ℚ) ^ (n - 1 - m) * ((n - 1).choose m : ℚ) *
          ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) / ((2 * n + 1 : ℕ) : ℚ)
      else 0 := by
  unfold fThree
  rfl

/-- Rational Wilf–Zeilberger certificate for $a = 1$ (guarded on `m < n`, zero otherwise):
$$R(n, m) = \frac{m (8 m n + 10 n^2 + 6 m + 15 n + 6)}{2 (2 n + 3)(n + 1)(n - m)}.$$ -/
def wzCertR (n m : ℕ) : ℚ :=
  if m < n then
    ((m : ℚ) * (8 * (m : ℚ) * (n : ℚ) + 10 * (n : ℚ) ^ 2 + 6 * (m : ℚ) +
      15 * (n : ℚ) + 6)) /
      (2 * (2 * (n : ℚ) + 3) * ((n : ℚ) + 1) * ((n : ℚ) - (m : ℚ)))
  else 0

/-- Unfolding formula for `wzCertR`. -/
theorem wzCertR_def (n m : ℕ) :
    wzCertR n m =
      if m < n then
        ((m : ℚ) * (8 * (m : ℚ) * (n : ℚ) + 10 * (n : ℚ) ^ 2 + 6 * (m : ℚ) +
          15 * (n : ℚ) + 6)) /
          (2 * (2 * (n : ℚ) + 3) * ((n : ℚ) + 1) * ((n : ℚ) - (m : ℚ)))
      else 0 := by
  unfold wzCertR
  rfl

/-- The WZ companion function $G_3(n, m) = R(n, m) f_3(n, m)$ (extended at $m = n$ via
$\binom{n-1}{m}/(n-m) = \binom{n}{m}/n$, using integer sign exponent $n - 1 - m \in \mathbb{Z}$). -/
def gThree (n m : ℕ) : ℚ :=
  if m ≤ n ∧ 1 ≤ n then
    (-1 : ℚ) ^ ((n : ℤ) - 1 - (m : ℤ)) * (n.choose m : ℚ) *
      ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) *
      ((m : ℚ) * (8 * (m : ℚ) * (n : ℚ) + 10 * (n : ℚ) ^ 2 + 6 * (m : ℚ) +
        15 * (n : ℚ) + 6)) /
      (2 * (2 * (n : ℚ) + 3) * ((n : ℚ) + 1) * (n : ℚ) * (2 * (n : ℚ) + 1))
  else 0

/-- Unfolding formula for `gThree`. -/
theorem gThree_def (n m : ℕ) :
    gThree n m =
      if m ≤ n ∧ 1 ≤ n then
        (-1 : ℚ) ^ ((n : ℤ) - 1 - (m : ℤ)) * (n.choose m : ℚ) *
          ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) *
          ((m : ℚ) * (8 * (m : ℚ) * (n : ℚ) + 10 * (n : ℚ) ^ 2 + 6 * (m : ℚ) +
            15 * (n : ℚ) + 6)) /
          (2 * (2 * (n : ℚ) + 3) * ((n : ℚ) + 1) * (n : ℚ) * (2 * (n : ℚ) + 1))
      else 0 := by
  unfold gThree
  rfl

private lemma rat_choose_mul_sub {n m : ℕ} (hm : m < n) :
    (n.choose m : ℚ) * ((n - m : ℕ) : ℚ) = (n : ℚ) * ((n - 1).choose m : ℚ) := by
  have hm1 : n - 1 - m = n - m - 1 := by omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial hm.le
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n - 1)
  rw [hm1] at hc2
  have hnfac : n.factorial = n * (n - 1).factorial := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact Nat.factorial_succ (n - 1)
  have hmfac : (n - m).factorial = (n - m) * (n - m - 1).factorial := by
    rw [show n - m = (n - m - 1) + 1 by omega]; exact Nat.factorial_succ (n - m - 1)
  have hnat : n.choose m * (n - m) * m.factorial * (n - m - 1).factorial =
      n * (n - 1).choose m * m.factorial * (n - m - 1).factorial := by
    calc
      n.choose m * (n - m) * m.factorial * (n - m - 1).factorial
        = n.choose m * m.factorial * ((n - m) * (n - m - 1).factorial) := by ring
      _ = n.choose m * m.factorial * (n - m).factorial := by rw [hmfac]
      _ = n.factorial := hc1
      _ = n * (n - 1).factorial := hnfac
      _ = n * ((n - 1).choose m * m.factorial * (n - m - 1).factorial) := by rw [hc2]
      _ = n * (n - 1).choose m * m.factorial * (n - m - 1).factorial := by ring
  exact_mod_cast mul_right_cancel₀ (Nat.factorial_pos m).ne'
    (mul_right_cancel₀ (Nat.factorial_pos (n - m - 1)).ne' hnat)

private lemma rat_choose_mul_succ {n m : ℕ} (hm : m < n) :
    (n.choose (m + 1) : ℚ) * ((m + 1 : ℕ) : ℚ) = (n : ℚ) * ((n - 1).choose m : ℚ) := by
  have hm1 : n - 1 - m = n - (m + 1) := by omega
  have hc1 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ n)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n - 1)
  rw [hm1] at hc2
  have hnfac : n.factorial = n * (n - 1).factorial := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]; exact Nat.factorial_succ (n - 1)
  have hmfac : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hnat : n.choose (m + 1) * (m + 1) * m.factorial * (n - (m + 1)).factorial =
      n * (n - 1).choose m * m.factorial * (n - (m + 1)).factorial := by
    calc
      n.choose (m + 1) * (m + 1) * m.factorial * (n - (m + 1)).factorial
        = n.choose (m + 1) * (m + 1).factorial * (n - (m + 1)).factorial := by rw [hmfac]; ring
      _ = n.factorial := hc1
      _ = n * (n - 1).factorial := hnfac
      _ = n * ((n - 1).choose m * m.factorial * (n - (m + 1)).factorial) := by rw [hc2]
      _ = n * (n - 1).choose m * m.factorial * (n - (m + 1)).factorial := by ring
  exact_mod_cast mul_right_cancel₀ (Nat.factorial_pos m).ne'
    (mul_right_cancel₀ (Nat.factorial_pos (n - (m + 1))).ne' hnat)

/-- When $m < n$ and $1 \le n$, `gThree n m = wzCertR n m * fThree n m`. -/
theorem gThree_eq_wzCertR_mul_fThree (n m : ℕ) (hm : m < n) (hn : 1 ≤ n) :
    gThree n m = wzCertR n m * fThree n m := by
  simp only [gThree, wzCertR, fThree, ite_eq_left hm,
    ite_eq_left (⟨Nat.le_of_lt hm, hn⟩ : m ≤ n ∧ 1 ≤ n)]
  have hcast_sub : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := Nat.cast_sub (Nat.le_of_lt hm)
  have hdiv : ((n - 1).choose m : ℚ) = (n.choose m : ℚ) * ((n : ℚ) - (m : ℚ)) / (n : ℚ) := by
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← hcast_sub]
    exact eq_div_of_mul_eq hn0 ((mul_comm _ _).trans (rat_choose_mul_sub hm).symm)
  have hpow : (-1 : ℚ) ^ ((n : ℤ) - 1 - (m : ℤ)) = (-1 : ℚ) ^ (n - 1 - m) := by
    rw [show (n : ℤ) - 1 - (m : ℤ) = ((n - 1 - m : ℕ) : ℤ) by omega, zpow_natCast]
  rw [hdiv, hpow]
  have hd1 : (2 * (n : ℚ) + 3) ≠ 0 := by positivity
  have hd2 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hd3 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd4 : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  have hd5 : ((n : ℚ) - (m : ℚ)) ≠ 0 := by
    have : (m : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hm
    linarith
  have hd4' : ((2 * n + 1 : ℕ) : ℚ) = 2 * (n : ℚ) + 1 := by push_cast; ring
  rw [hd4']
  field_simp [hd1, hd2, hd3, hd4, hd5]

private lemma rat_choose_ratio_next (N K : ℕ) :
    ((N.choose (K + 1) : ℕ) : ℚ) * ((K + 1 : ℕ) : ℚ) =
      ((N - K : ℕ) : ℚ) * (N.choose K : ℚ) := by
  have h := Nat.choose_succ_right_eq N K
  exact_mod_cast (by linarith : N.choose (K + 1) * (K + 1) = (N - K) * N.choose K)

private lemma rat_choose_symm_2n1 (n m : ℕ) (hm : m ≤ n + 1) :
    ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) = ((2 * n + 1 + m).choose n : ℚ) := by
  have hsub : 2 * n + 1 + m - n = n + 1 + m := by omega
  rw [← hsub, Nat.choose_symm (by omega)]

private lemma rat_choose_step_top {N n : ℕ} (hNn : n ≤ N) :
    (((N + 1).choose n : ℕ) : ℚ) * ((N + 1 - n : ℕ) : ℚ) =
      ((N + 1 : ℕ) : ℚ) * (N.choose n : ℚ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ N + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial hNn
  have hm1 : (N + 1 - n).factorial = (N + 1 - n) * (N - n).factorial := by
    rw [show N + 1 - n = (N - n) + 1 by omega]; exact Nat.factorial_succ (N - n)
  have hfac : (N + 1).factorial = (N + 1) * N.factorial := Nat.factorial_succ N
  have hnat : (N + 1).choose n * (N + 1 - n) * n.factorial * (N - n).factorial =
      (N + 1) * N.choose n * n.factorial * (N - n).factorial := by
    calc
      (N + 1).choose n * (N + 1 - n) * n.factorial * (N - n).factorial
        = (N + 1).choose n * n.factorial * ((N + 1 - n) * (N - n).factorial) := by ring
      _ = (N + 1).choose n * n.factorial * (N + 1 - n).factorial := by rw [hm1]
      _ = (N + 1).factorial := h1
      _ = (N + 1) * N.factorial := hfac
      _ = (N + 1) * (N.choose n * n.factorial * (N - n).factorial) := by rw [h2]
      _ = (N + 1) * N.choose n * n.factorial * (N - n).factorial := by ring
  exact_mod_cast mul_right_cancel₀ (Nat.factorial_pos n).ne'
    (mul_right_cancel₀ (Nat.factorial_pos (N - n)).ne' hnat)

private lemma rat_choose_2n3_rel (n m : ℕ) :
    ((2 * (n + 1) + 1 + m).choose (n + 1) : ℚ) *
        ((n + 1 : ℕ) : ℚ) * ((n + 2 + m : ℕ) : ℚ) =
      ((2 * n + 3 + m : ℕ) : ℚ) * ((2 * n + 2 + m : ℕ) : ℚ) *
        ((2 * n + 1 + m).choose n : ℚ) := by
  have s1 := rat_choose_step_top (by omega : n ≤ 2 * n + 1 + m)
  have s2 := rat_choose_step_top (by omega : n ≤ 2 * n + 2 + m)
  have s3 := rat_choose_ratio_next (2 * n + 3 + m) n
  have e1 : ((2 * (n + 1) + 1 + m).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) =
      ((n + 3 + m : ℕ) : ℚ) * ((2 * n + 3 + m).choose n : ℚ) := by
    rw [show 2 * n + 3 + m - n = n + 3 + m by omega] at s3
    rw [show 2 * (n + 1) + 1 + m = 2 * n + 3 + m by omega]
    exact s3
  have e2 : ((2 * n + 3 + m).choose n : ℚ) * ((n + 3 + m : ℕ) : ℚ) =
      ((2 * n + 3 + m : ℕ) : ℚ) * ((2 * n + 2 + m).choose n : ℚ) := by
    rw [show 2 * n + 2 + m + 1 = 2 * n + 3 + m by omega,
      show 2 * n + 3 + m - n = n + 3 + m by omega] at s2
    exact s2
  have e3 : ((2 * n + 2 + m).choose n : ℚ) * ((n + 2 + m : ℕ) : ℚ) =
      ((2 * n + 2 + m : ℕ) : ℚ) * ((2 * n + 1 + m).choose n : ℚ) := by
    rw [show 2 * n + 1 + m + 1 = 2 * n + 2 + m by omega,
      show 2 * n + 2 + m - n = n + 2 + m by omega] at s1
    exact s1
  calc
    ((2 * (n + 1) + 1 + m).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ) * ((n + 2 + m : ℕ) : ℚ)
      = (((2 * (n + 1) + 1 + m).choose (n + 1) : ℚ) * ((n + 1 : ℕ) : ℚ)) *
          ((n + 2 + m : ℕ) : ℚ) := by ring
    _ = (((2 * n + 3 + m).choose n : ℚ) * ((n + 3 + m : ℕ) : ℚ)) *
          ((n + 2 + m : ℕ) : ℚ) := by rw [e1]; ring
    _ = ((2 * n + 3 + m : ℕ) : ℚ) *
          (((2 * n + 2 + m).choose n : ℚ) * ((n + 2 + m : ℕ) : ℚ)) := by rw [e2]; ring
    _ = ((2 * n + 3 + m : ℕ) : ℚ) * ((2 * n + 2 + m : ℕ) : ℚ) *
          ((2 * n + 1 + m).choose n : ℚ) := by rw [e3]; ring

private lemma conj3_a_eq_one_wz_step_eq (m : ℕ) (hm : 1 ≤ m) :
    fThree (m + 1) m - fThree m m = gThree m (m + 1) - gThree m m := by
  simp only [fThree, gThree, ite_eq_left (by omega : m < m + 1), ite_eq_right (lt_irrefl m),
    ite_eq_left (⟨le_rfl, hm⟩ : m ≤ m ∧ 1 ≤ m),
    ite_eq_right (by omega : ¬(m + 1 ≤ m ∧ 1 ≤ m)),
    sub_zero, zero_sub]
  have hsub1 : m + 1 - 1 - m = 0 := by omega
  have hsub2 : (m : ℤ) - 1 - (m : ℤ) = -1 := by omega
  have hc1 : (m + 1 - 1).choose m = 1 := by rw [Nat.add_sub_cancel]; exact Nat.choose_self m
  have hc2 : m.choose m = 1 := Nat.choose_self m
  have hd1 : (2 * (m + 1) + 1 + m).choose (m + 1 + 1 + m) = (3 * m + 3).choose (2 * m + 2) := by
    congr 1 <;> omega
  have hd2 : (2 * m + 1 + m).choose (m + 1 + m) = (3 * m + 1).choose (2 * m + 1) := by
    congr 1 <;> omega
  rw [hsub1, hsub2, pow_zero, zpow_neg_one, hc1, hc2, Nat.cast_one, one_mul, one_mul, hd1, hd2,
    show (-1 : ℚ)⁻¹ = -1 by norm_num]
  have hsym1 : ((3 * m + 3).choose (2 * m + 2) : ℚ) = ((3 * m + 3).choose (m + 1) : ℚ) := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 3 * m + 3),
      show 3 * m + 3 - (m + 1) = 2 * m + 2 by omega]
  have hsym2 : ((3 * m + 1).choose (2 * m + 1) : ℚ) = ((3 * m + 1).choose m : ℚ) := by
    rw [← Nat.choose_symm (by omega : m ≤ 3 * m + 1), show 3 * m + 1 - m = 2 * m + 1 by omega]
  rw [hsym1, hsym2]
  have hrel := rat_choose_2n3_rel m m
  have hrel' : ((3 * m + 3).choose (m + 1) : ℚ) * (((m + 1 : ℕ) : ℚ) * ((2 * m + 2 : ℕ) : ℚ)) =
      ((3 * m + 3 : ℕ) : ℚ) * ((3 * m + 2 : ℕ) : ℚ) * ((3 * m + 1).choose m : ℚ) := by
    simpa [show 2 * (m + 1) + 1 + m = 3 * m + 3 by omega,
      show m + 2 + m = 2 * m + 2 by omega, show 2 * m + 3 + m = 3 * m + 3 by omega,
      show 2 * m + 2 + m = 3 * m + 2 by omega, show 2 * m + 1 + m = 3 * m + 1 by omega,
      mul_assoc] using hrel
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h22 : ((2 * m + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_rel : ((3 * m + 3).choose (m + 1) : ℚ) =
      ((3 * m + 3 : ℕ) : ℚ) * ((3 * m + 2 : ℕ) : ℚ) /
        (((m + 1 : ℕ) : ℚ) * ((2 * m + 2 : ℕ) : ℚ)) * ((3 * m + 1).choose m : ℚ) :=
    (eq_div_of_mul_eq (mul_ne_zero hm1 h22) hrel').trans (by ring)
  rw [hd_rel]
  have hc_1 : ((2 * (m + 1) + 1 : ℕ) : ℚ) = 2 * (m : ℚ) + 3 := by push_cast; ring
  have hc_2 : ((3 * m + 3 : ℕ) : ℚ) = 3 * (m : ℚ) + 3 := by push_cast; ring
  have hc_3 : ((3 * m + 2 : ℕ) : ℚ) = 3 * (m : ℚ) + 2 := by push_cast; ring
  have hc_4 : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
  have hc_5 : ((2 * m + 2 : ℕ) : ℚ) = 2 * (m : ℚ) + 2 := by push_cast; ring
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2m1 : (2 * (m : ℚ) + 1) ≠ 0 := by positivity
  have h2m3 : (2 * (m : ℚ) + 3) ≠ 0 := by positivity
  have hm1' : (m : ℚ) + 1 ≠ 0 := by positivity
  have h22' : 2 * (m : ℚ) + 2 ≠ 0 := by positivity
  rw [hc_1, hc_2, hc_3, hc_4, hc_5]
  field_simp [h2m3, hm1', h22', hm0, h2m1]
  ring

private lemma conj3_a_eq_one_wz_step_lt (n m : ℕ) (hn : 1 ≤ n) (hm : m < n) :
    fThree (n + 1) m - fThree n m = gThree n (m + 1) - gThree n m := by
  simp only [fThree, gThree, ite_eq_left (by omega : m < n + 1), ite_eq_left hm,
    ite_eq_left (⟨by omega, hn⟩ : m + 1 ≤ n ∧ 1 ≤ n),
    ite_eq_left (⟨hm.le, hn⟩ : m ≤ n ∧ 1 ≤ n)]
  rw [rat_choose_symm_2n1 (n + 1) m (by omega), rat_choose_symm_2n1 n (m + 1) (by omega),
    rat_choose_symm_2n1 n m (by omega)]
  let B : ℚ := ((2 * n + 1 + m).choose n : ℚ)
  let C : ℚ := ((n - 1).choose m : ℚ)
  have hB_next : ((2 * n + 1 + (m + 1)).choose n : ℚ) * ((n + 1 + (m + 1) : ℕ) : ℚ) =
      ((2 * n + 1 + (m + 1) : ℕ) : ℚ) * B := by
    have hs := rat_choose_step_top (by omega : n ≤ 2 * n + 1 + m)
    rw [show 2 * n + 1 + m + 1 - n = n + 1 + (m + 1) by omega,
      show 2 * n + 1 + m + 1 = 2 * n + 1 + (m + 1) by omega] at hs
    exact hs
  have hcm_eq : (n.choose m : ℚ) = (n : ℚ) * C / ((n - m : ℕ) : ℚ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (rat_choose_mul_sub hm)
  have hcm1_eq : (n.choose (m + 1) : ℚ) = (n : ℚ) * C / ((m + 1 : ℕ) : ℚ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) (rat_choose_mul_succ hm)
  have hBn_eq : ((2 * n + 1 + (m + 1)).choose n : ℚ) =
      ((2 * n + 1 + (m + 1) : ℕ) : ℚ) * B / ((n + 1 + (m + 1) : ℕ) : ℚ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (by omega)) hB_next
  have hBu_eq : ((2 * (n + 1) + 1 + m).choose (n + 1) : ℚ) =
      ((2 * n + 3 + m : ℕ) : ℚ) * ((2 * n + 2 + m : ℕ) : ℚ) * B /
        (((n + 1 : ℕ) : ℚ) * ((n + 2 + m : ℕ) : ℚ)) := by
    have hpos : ((n + 1 : ℕ) : ℚ) * ((n + 2 + m : ℕ) : ℚ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
    exact eq_div_of_mul_eq hpos (by rw [← mul_assoc]; exact rat_choose_2n3_rel n m)
  have hCup : ((n + 1 - 1).choose m : ℚ) = (n : ℚ) * C / ((n - m : ℕ) : ℚ) := by
    rw [Nat.add_sub_cancel]; exact hcm_eq
  have hpow_g : (-1 : ℚ) ^ ((n : ℤ) - 1 - (m : ℤ)) = (-1 : ℚ) ^ (n - 1 - m) := by
    rw [show (n : ℤ) - 1 - (m : ℤ) = ((n - 1 - m : ℕ) : ℤ) by omega, zpow_natCast]
  have hpow_g1 : (-1 : ℚ) ^ ((n : ℤ) - 1 - ((m + 1 : ℕ) : ℤ)) = -((-1 : ℚ) ^ (n - 1 - m)) := by
    have h1 : (n : ℤ) - 1 - ((m + 1 : ℕ) : ℤ) = ((n - 1 - m : ℕ) : ℤ) - 1 := by omega
    rw [h1, zpow_sub_one₀ (by norm_num), zpow_natCast]
    ring
  have hpow_up : (-1 : ℚ) ^ (n + 1 - 1 - m) = -((-1 : ℚ) ^ (n - 1 - m)) := by
    rw [show n + 1 - 1 - m = (n - 1 - m) + 1 by omega, pow_succ]; ring
  rw [hCup, hcm_eq, hcm1_eq, hBn_eq, hBu_eq, hpow_g, hpow_g1, hpow_up]
  have hcast_nm : ((n - m : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := Nat.cast_sub hm.le
  have hd_nm : (n : ℚ) - (m : ℚ) ≠ 0 := by
    have : (m : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hm
    linarith
  have hd_n : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_m1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hd_n1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hd_2n1 : 2 * (n : ℚ) + 1 ≠ 0 := by positivity
  have hd_2n3 : 2 * (n : ℚ) + 3 ≠ 0 := by positivity
  have hd_n2m : (n : ℚ) + 2 + (m : ℚ) ≠ 0 := by positivity
  have hc_a : ((2 * (n + 1) + 1 : ℕ) : ℚ) = 2 * (n : ℚ) + 3 := by push_cast; ring
  have hc_b : ((2 * n + 1 : ℕ) : ℚ) = 2 * (n : ℚ) + 1 := by push_cast; ring
  have hc_c : ((2 * n + 3 + m : ℕ) : ℚ) = 2 * (n : ℚ) + 3 + (m : ℚ) := by push_cast; ring
  have hc_d : ((2 * n + 2 + m : ℕ) : ℚ) = 2 * (n : ℚ) + 2 + (m : ℚ) := by push_cast; ring
  have hc_e : ((2 * n + 1 + (m + 1) : ℕ) : ℚ) = 2 * (n : ℚ) + 2 + (m : ℚ) := by push_cast; ring
  have hc_f : ((n + 1 : ℕ) : ℚ) = (n : ℚ) + 1 := by push_cast; ring
  have hc_g : ((n + 2 + m : ℕ) : ℚ) = (n : ℚ) + 2 + (m : ℚ) := by push_cast; ring
  have hc_h : ((n + 1 + (m + 1) : ℕ) : ℚ) = (n : ℚ) + 2 + (m : ℚ) := by push_cast; ring
  have hc_i : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; ring
  rw [hcast_nm, hc_a, hc_b, hc_c, hc_d, hc_e, hc_f, hc_g, hc_h, hc_i]
  field_simp [hd_nm, hd_n, hd_m1, hd_n1, hd_2n1, hd_2n3, hd_n2m]
  ring

/-- Core Wilf–Zeilberger telescoping identity for $a = 1$: for every $n \ge 1$ and $m \le n$,
$$f_3(n + 1, m) - f_3(n, m) = G_3(n, m + 1) - G_3(n, m).$$ -/
theorem conj3_a_eq_one_wz_step (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n) :
    fThree (n + 1) m - fThree n m = gThree n (m + 1) - gThree n m := by
  by_cases hmn : m = n
  · subst hmn
    exact conj3_a_eq_one_wz_step_eq m hn
  · exact conj3_a_eq_one_wz_step_lt n m hn (lt_of_le_of_ne hm hmn)

/-- Literal Wilf–Zeilberger certificate identity for $a = 1$ at interior indices
($1 \le n$ and $m + 1 < n$):
$$f_3(n + 1, m) - f_3(n, m) = R(n, m + 1) f_3(n, m + 1) - R(n, m) f_3(n, m).$$ -/
theorem conj3_a_eq_one_wz_cert_step (n m : ℕ) (hn : 1 ≤ n) (hm : m + 1 < n) :
    fThree (n + 1) m - fThree n m =
      wzCertR n (m + 1) * fThree n (m + 1) - wzCertR n m * fThree n m := by
  rw [← gThree_eq_wzCertR_mul_fThree n (m + 1) hm hn,
    ← gThree_eq_wzCertR_mul_fThree n m (by omega) hn]
  exact conj3_a_eq_one_wz_step n m hn (by omega)

/-- Sum evaluation for $a = 1$: for all $n \ge 1$,
$$\sum_{m=0}^{n-1} \frac{(-1)^{n-1-m}}{2 n + 1}
  \binom{n - 1}{m} \binom{2 n + 1 + m}{n + 1 + m} = 1.$$ -/
theorem conj3_a_eq_one_wz_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range n,
        (-1 : ℚ) ^ (n - 1 - m) * ((n - 1).choose m : ℚ) *
          ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) / ((2 * n + 1 : ℕ) : ℚ) = 1 := by
  have hsum : ∀ k ≥ 1,
      ∑ m ∈ Finset.range k, fThree k m = 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [fThree]
    | succ k hk ih =>
      have htel :
          ∑ m ∈ Finset.range (k + 1), (fThree (k + 1) m - fThree k m) =
            gThree k (k + 1) - gThree k 0 := by
        have hcongr :
            ∑ m ∈ Finset.range (k + 1), (fThree (k + 1) m - fThree k m) =
              ∑ m ∈ Finset.range (k + 1), (gThree k (m + 1) - gThree k m) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          exact conj3_a_eq_one_wz_step k m hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
        rw [hcongr, Finset.sum_range_sub (gThree k) (k + 1)]
      have hg0 : gThree k 0 = 0 := by simp [gThree]
      have hgk1 : gThree k (k + 1) = 0 := by simp [gThree]
      have hfk : fThree k k = 0 := by simp [fThree]
      rw [hg0, hgk1, sub_zero] at htel
      have hsplit :
          ∑ m ∈ Finset.range (k + 1), (fThree (k + 1) m - fThree k m) =
            ∑ m ∈ Finset.range (k + 1), fThree (k + 1) m - ∑ m ∈ Finset.range k, fThree k m := by
        rw [Finset.sum_sub_distrib, Finset.sum_range_succ (fThree k) k, hfk, add_zero]
      rw [hsplit, ih] at htel
      linarith
  have heq :
      ∑ m ∈ Finset.range n,
          (-1 : ℚ) ^ (n - 1 - m) * ((n - 1).choose m : ℚ) *
            ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) / ((2 * n + 1 : ℕ) : ℚ) =
        ∑ m ∈ Finset.range n, fThree n m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp [fThree, ite_eq_left (Finset.mem_range.mp hm)]
  rw [heq]
  exact hsum n hn

/-- Direct bridge between the two-variable Geode number `G12 (n - 1 - m) m` and `fThree n m`
for `m < n` (`geode.tex:309–310`):
$$(-1)^{n - 1 - m} G[n - 1 - m, m] = f_3(n, m).$$ -/
theorem G12_alt_eq_fThree (n m : ℕ) (hm : m < n) :
    (-1 : ℚ) ^ (n - 1 - m) * (G12 (n - 1 - m) m : ℚ) = fThree n m := by
  have hc1 := conj1 (n - 1 - m) m
  have h1 : 2 * (n - 1 - m) + 3 * m + 3 = 2 * n + 1 + m := by omega
  have h2 : 2 * (n - 1 - m) + 2 * m + 3 = 2 * n + 1 := by omega
  have h3 : (n - 1 - m) + m + 1 = n := by omega
  have h4 : (n - 1 - m) + 2 * m + 2 = n + 1 + m := by omega
  rw [h1, h2, h3, h4] at hc1
  have hch1 : ((n - 1).choose m * m.factorial * (n - 1 - m).factorial : ℕ) =
      (n - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n - 1)
  have hch2 :
      ((2 * n + 1 + m).choose (n + 1 + m) * (n + 1 + m).factorial * n.factorial : ℕ) =
        (2 * n + 1 + m).factorial := by
    have hsub : 2 * n + 1 + m - (n + 1 + m) = n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 + m ≤ 2 * n + 1 + m)
    rw [hsub] at h
    exact h
  have hnfac : n * (n - 1).factorial = n.factorial := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
    exact Nat.factorial_succ (n - 1)
  have hq1 : ((n - 1).choose m : ℚ) * (m.factorial : ℚ) * ((n - 1 - m).factorial : ℚ) =
      ((n - 1).factorial : ℚ) := by
    exact_mod_cast hch1
  have hq2 : ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) *
      ((n + 1 + m).factorial : ℚ) * (n.factorial : ℚ) =
      ((2 * n + 1 + m).factorial : ℚ) := by
    exact_mod_cast hch2
  have hqn : (n : ℚ) * ((n - 1).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hnfac
  have hd1 : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd3 : ((n + 1 + m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd4 : ((n - 1 - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd5 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hg : (G12 (n - 1 - m) m : ℚ) =
      ((n - 1).choose m : ℚ) * ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) /
        ((2 * n + 1 : ℕ) : ℚ) := by
    rw [hc1, ← hq2, ← hqn, ← hq1]
    field_simp [hd1, hd2, hd3, hd4, hd5]
  rw [hg, fThree_def, ite_eq_left hm]
  ring

/-- Geode sum evaluation for $a = 1$ (`geode.tex:309–312`): for all $n \ge 1$,
$$\sum_{m=0}^{n-1} (-1)^{n - 1 - m} G[n - 1 - m, m] = 1.$$ -/
theorem conj3_a_eq_one_geode_sum (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range n, (-1 : ℚ) ^ (n - 1 - m) * (G12 (n - 1 - m) m : ℚ) = 1 := by
  have hcongr :
      ∑ m ∈ Finset.range n, (-1 : ℚ) ^ (n - 1 - m) * (G12 (n - 1 - m) m : ℚ) =
        ∑ m ∈ Finset.range n,
          (-1 : ℚ) ^ (n - 1 - m) * ((n - 1).choose m : ℚ) *
            ((2 * n + 1 + m).choose (n + 1 + m) : ℚ) / ((2 * n + 1 : ℕ) : ℚ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt := Finset.mem_range.mp hm
    rw [G12_alt_eq_fThree n m hlt, fThree_def, ite_eq_left hlt]
  rw [hcongr]
  exact conj3_a_eq_one_wz_sum n hn

/-- Homogeneous degree-$(n - 1)$ Geode sum evaluation for $a = 1$ (`geode.tex:310`): for any
`ℚ`-algebra `R`, `f : R`, and `1 ≤ n`,
$$\sum_{m=0}^{n-1} G[n - 1 - m, m] (-f)^{n - 1 - m} f^m = f^{n - 1}.$$ -/
theorem conj3_a_eq_one_geode_homog_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : R) (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.range n,
        (G12 (n - 1 - m) m : R) * (-f) ^ (n - 1 - m) * f ^ m =
      f ^ (n - 1) := by
  have hcongr :
      ∑ m ∈ Finset.range n, (G12 (n - 1 - m) m : R) * (-f) ^ (n - 1 - m) * f ^ m =
        f ^ (n - 1) * algebraMap ℚ R
          (∑ m ∈ Finset.range n, (-1 : ℚ) ^ (n - 1 - m) * (G12 (n - 1 - m) m : ℚ)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hlt : m < n := Finset.mem_range.mp hm
    have hexp : (n - 1 - m) + m = n - 1 := by omega
    rw [neg_eq_neg_one_mul f, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
    calc
      (G12 (n - 1 - m) m : R) * ((-1 : R) ^ (n - 1 - m) * f ^ (n - 1 - m)) * f ^ m
        = f ^ (n - 1 - m) * f ^ m * ((-1 : R) ^ (n - 1 - m) * (G12 (n - 1 - m) m : R)) := by ring
      _ = f ^ (n - 1) * ((-1 : R) ^ (n - 1 - m) * (G12 (n - 1 - m) m : R)) := by
          rw [← pow_add, hexp]
  rw [hcongr, conj3_a_eq_one_geode_sum n hn, map_one, mul_one]

end Papers.arxiv_2506_17862
