module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kittipong Subwattanachai, "Formulas for the
   Generalized Frobenius Number of Triangular Numbers", arXiv:2501.08602,
   https://arxiv.org/abs/2501.08602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Additive.PolygonalNumber.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Triangular Numbers, GCD Identities, and Auxiliary Parameter Sequences

This module formalizes the triangular-number arithmetic, greatest-common-divisor reductions, unique
block decomposition $s = k(k + 1) + i$ ($0 \le i \le 2k + 1$), auxiliary parameter sequences
$(q_s, c_s, \delta_s)$ and $(x_s^{\mathrm{even}}, y_s^{\mathrm{even}}, x_s^{\mathrm{odd}},
y_s^{\mathrm{odd}})$, threshold bounds $(N_s^{\mathrm{even}}, N_s^{\mathrm{odd}})$, the jump set
$\mathbb{B}$, real floor-square-root bridges, and explicit table checks used in the formalization
of Kittipong Subwattanachai, *"Formulas for the Generalized Frobenius Number of Triangular
Numbers"* (`arXiv:2501.08602`).

## Main declarations

- `Papers.arxiv_2501_08602.triNum`, `triNum_def`, `triNum_eq_mul_div`, `triNum_eq_choose`,
  `two_mul_triNum`, `triNum_two_mul`, `triNum_two_mul_add_one`, `triNum_succ_eq`, `triNum_pos`:
  ordinary triangular numbers $t_n = p_3(n) = n(n + 1)/2 = \binom{n+1}{2}$.
- `Papers.arxiv_2501_08602.triGcd`, `triGcd_def`, `triGcd_pos`, `triGcd_eq_ite`,
  `triNum_succ_div_triGcd_eq`, `triNum_succ_div_triGcd_pos`, `triNum_succ_succ_div_triGcd_eq`,
  `triNum_succ_succ_div_triGcd_pos`, `triNum_succ_div_triGcd_lt`, `coprime_triNum_div_triGcd`,
  `triNum_div_triGcd_dvd_triNum`, `univ_gcd_triNum_triple`:
  exact formulas for $d_1 = \gcd(t_{n+1}, t_{n+2})$, reduced quotients $t_{n+1}/d_1$ and
  $t_{n+2}/d_1$, pairwise coprimality, divisibility $t_{n+1}/d_1 \mid t_n$, and
  $\gcd(t_n, t_{n+1}, t_{n+2}) = 1$.
- `Papers.arxiv_2501_08602.blockIdx`, `blockIdx_def`, `blockRem`, `blockRem_def`,
  `blockIdx_zero`, `blockRem_zero`, `blockIdx_spec`, `blockIdx_add_blockRem`, `blockRem_le`,
  `blockIdx_eq_of_eq`, `blockIdx_add_eq`, `blockRem_add_eq`:
  existence and uniqueness of the block decomposition $s = k(k + 1) + i$ with $0 \le i \le 2k + 1$.
- `Papers.arxiv_2501_08602.deltaParam`, `qParam`, `cParam`, `xEven`, `yEven`, `xOdd`, `yOdd`,
  `evenBound`, `oddBound`, `kEvenParam`, `kOddParam`, `specialB`, `specialB_iff_blockRem`,
  `not_specialB_iff_blockRem`, `specialB_succ_iff`, `evenBound_eq_block`, `oddBound_eq_block`,
  `two_mul_xEven_add_yEven_add_three`, `xEven_eq_cParam`, `xOdd_add_two_mul_yOdd_add_three`,
  `three_mul_xOdd_sub_one`, `deltaParam_succ_of_not_specialB`, `qParam_succ_of_not_specialB`,
  `cParam_succ_of_not_specialB`, `param_diff_of_succ_eq_sq`, `param_diff_of_succ_eq_pronic`:
  the parameter sequences, piecewise block evaluations, linear relations, and step-difference
  formulas across $s \mapsto s + 1$ inside and outside $\mathbb{B}$.
- `Papers.arxiv_2501_08602.intFloor_sqrt_natCast`, `intFloor_sqrt_add_one_sub_one`,
  `evenBound_eq_floor_sqrt`, `intFloor_sqrt_four_add_five_sub_one_div_two`,
  `oddBound_eq_floor_sqrt`, `deltaParam_eq_real`, `qParam_eq_real`, `cParam_eq_real`:
  real floor-square-root bridges connecting computable $\mathbb{N}$ formulas to real expressions.
- `Papers.arxiv_2501_08602.table_one_values`, `table_two_values`, `table_N_values`:
  verified values of $(q_s, c_s, \delta_s)$ for $0 \le s \le 20$, $(x_s^{\mathrm{even}},
  y_s^{\mathrm{even}}, x_s^{\mathrm{odd}}, y_s^{\mathrm{odd}})$ for $0 \le s \le 19$, and
  $(N_s^{\mathrm{even}}, N_s^{\mathrm{odd}})$ for $k \ge 1$.

## Source correspondence

- `main.tex`:
  - Introduction (`q_s`, `c_s`, `\delta_s`, `N_s^{even}`, `N_s^{odd}`, `\mathbb{B}`, and
    values for $0 \le s \le 20$): `deltaParam`, `qParam`, `cParam`, `evenBound`, `oddBound`,
    `specialB`, `table_one_values`, and the real floor-square-root bridges.
  - Reformulation and preliminary lemmas (`x_s^{even}`, `y_s^{even}`, `x_s^{odd}`, `y_s^{odd}`,
    piecewise bounds, values for $0 \le s \le 19$, $t_n$, $d_1 = \gcd(t_{n+1}, t_{n+2})$,
    $t_{n+1}/d_1$, $t_{n+2}/d_1$, $t_{n+1}/d_1 \mid t_n$): `triNum`, `triGcd`, `blockIdx`,
    `blockRem`, `xEven`, `yEven`, `xOdd`, `yOdd`, `table_two_values`, `table_N_values`.
  - Proofs of the main formula and difference theorem and final remark: algebraic identities
    connecting `xEven`, `yEven`, `xOdd`, `yOdd` to `(qParam, cParam, deltaParam)`, step-difference
    lemmas on `specialB (s + 1)` vs `¬ specialB (s + 1)`, and `kEvenParam`, `kOddParam`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_08602

open PaperLib

private lemma nat_sqrt_eq_of_sq_le_lt {n k : ℕ} (h1 : k ^ 2 ≤ n) (h2 : n < (k + 1) ^ 2) :
    Nat.sqrt n = k := by
  have hlo : k ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by simpa [sq] using h1)
  have hhi : Nat.sqrt n < k + 1 := Nat.sqrt_lt'.mpr (by simpa [sq] using h2)
  omega

section TriangularNumbers

/-- The $n$-th ordinary triangular number $t_n = p_3(n) = n(n + 1)/2$. -/
def triNum (n : ℕ) : ℕ :=
  Nat.polygonalNumber 3 n

/-- Defining formula for `triNum`. -/
theorem triNum_def (n : ℕ) : triNum n = Nat.polygonalNumber 3 n := rfl

/-- Closed formula $t_n = n(n + 1)/2$ for `triNum`. -/
@[simp, grind =]
theorem triNum_eq_mul_div (n : ℕ) : triNum n = n * (n + 1) / 2 :=
  Nat.polygonalNumber_three_left n

/-- Binomial formula $t_n = \binom{n + 1}{2}$ for `triNum`. -/
theorem triNum_eq_choose (n : ℕ) : triNum n = (n + 1).choose 2 := by
  rw [triNum_eq_mul_div, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- Twice the $n$-th triangular number equals $n(n + 1)$. -/
theorem two_mul_triNum (n : ℕ) : 2 * triNum n = n * (n + 1) := by
  rw [triNum_eq_mul_div]
  have heven : 2 ∣ n * (n + 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd
  exact Nat.mul_div_cancel' heven

/-- Evaluation $t_{2k} = k(2k + 1)$ at even indices. -/
theorem triNum_two_mul (k : ℕ) : triNum (2 * k) = k * (2 * k + 1) := by
  have h := two_mul_triNum (2 * k)
  nlinarith

/-- Evaluation $t_{2k + 1} = (2k + 1)(k + 1)$ at odd indices. -/
theorem triNum_two_mul_add_one (k : ℕ) : triNum (2 * k + 1) = (2 * k + 1) * (k + 1) := by
  have h := two_mul_triNum (2 * k + 1)
  nlinarith

/-- Recurrence $t_{n + 1} = t_n + (n + 1)$ for triangular numbers. -/
theorem triNum_succ_eq (n : ℕ) : triNum (n + 1) = triNum n + (n + 1) := by
  have h1 := two_mul_triNum n
  have h2 := two_mul_triNum (n + 1)
  nlinarith

/-- Every triangular number $t_n$ with $n > 0$ is strictly positive. -/
theorem triNum_pos {n : ℕ} (hn : 0 < n) : 0 < triNum n := by
  have h := two_mul_triNum n
  nlinarith

/-- Greatest common divisor $d_1 = \gcd(t_{n + 1}, t_{n + 2})$ of consecutive triangular
numbers. -/
def triGcd (n : ℕ) : ℕ :=
  Nat.gcd (triNum (n + 1)) (triNum (n + 2))

/-- Defining formula for `triGcd`. -/
theorem triGcd_def (n : ℕ) : triGcd n = Nat.gcd (triNum (n + 1)) (triNum (n + 2)) := rfl

private lemma coprime_two_mul_add_one_two_mul_add_three (k : ℕ) :
    Nat.Coprime (2 * k + 1) (2 * k + 3) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (2 * k + 1) (2 * k + 3)
  have h1 : g ∣ 2 * k + 1 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ 2 * k + 3 := Nat.gcd_dvd_right _ _
  have hsub : g ∣ 2 := by
    have heq : (2 * k + 1) + 2 = 2 * k + 3 := by omega
    exact (Nat.dvd_add_right h1).mp (heq ▸ h2)
  have hle : g ≤ 2 := Nat.le_of_dvd (by omega) hsub
  have hodd : ¬ (2 ∣ 2 * k + 1) := by omega
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 by omega) with hg | hg | hg
  · exfalso
    rw [hg] at hsub
    exact (by decide : ¬ (0 ∣ 2)) hsub
  · exact hg
  · exfalso
    rw [hg] at h1
    exact hodd h1

private lemma coprime_add_one_add_two (k : ℕ) :
    Nat.Coprime (k + 1) (k + 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (k + 1) (k + 2)
  have h1 : g ∣ k + 1 := Nat.gcd_dvd_left _ _
  have h2 : g ∣ k + 2 := Nat.gcd_dvd_right _ _
  have h4 : g ∣ 1 := by
    have heq : (k + 1) + 1 = k + 2 := by omega
    exact (Nat.dvd_add_right h1).mp (heq ▸ h2)
  exact Nat.eq_one_of_dvd_one h4

/-- Closed piecewise formula for `triGcd`: $(n + 2)/2$ for even $n$ and $n + 2$ for odd $n$. -/
@[simp, grind =]
theorem triGcd_eq_ite (n : ℕ) : triGcd n = if Even n then (n + 2) / 2 else n + 2 := by
  rw [triGcd_def]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hsucc : 2 * k + 2 = 2 * (k + 1) := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h2k, hsucc, triNum_two_mul_add_one, triNum_two_mul, h3, mul_comm (k + 1) (2 * k + 3)]
    rw [Nat.gcd_mul_right, (coprime_two_mul_add_one_two_mul_add_three k).gcd_eq_one, one_mul]
    have hev : Even (2 * k) := ⟨k, by omega⟩
    simp [hev]
  · have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [h1, h2, triNum_two_mul, triNum_two_mul_add_one, h3, hk2, mul_comm (2 * k + 3) (k + 2)]
    rw [Nat.gcd_mul_right, (coprime_add_one_add_two k).gcd_eq_one, one_mul]
    have hodd : ¬ Even (2 * k + 1) := by
      intro ⟨m, hm⟩
      omega
    simp [hodd]

/-- For every $n \in \mathbb{N}$, `triGcd n` is strictly positive. -/
theorem triGcd_pos (n : ℕ) : 0 < triGcd n := by
  rw [triGcd_eq_ite]
  split_ifs <;> omega

/-- Exact formula for the reduced quotient $t_{n + 1} / d_1$: $n + 1$ for even $n$ and
$(n + 1)/2$ for odd $n$. -/
theorem triNum_succ_div_triGcd_eq (n : ℕ) :
    triNum (n + 1) / triGcd n = if Even n then n + 1 else (n + 1) / 2 := by
  rw [triGcd_eq_ite]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hev : Even (2 * k) := ⟨k, by omega⟩
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    rw [h2k, triNum_two_mul_add_one]
    simp [hev, hdiv, Nat.mul_div_cancel _ (by omega : 0 < k + 1)]
  · have hodd : ¬ Even (2 * k + 1) := by
      intro ⟨m, hm⟩
      omega
    have h1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    rw [h1, triNum_two_mul, h3]
    simp only [hodd, ↓reduceIte]
    have h2 : 2 * k + 1 + 2 = 2 * k + 3 := by omega
    rw [h2, Nat.mul_div_cancel _ (by omega : 0 < 2 * k + 3)]
    omega

/-- For every $n \in \mathbb{N}$, the reduced quotient $t_{n + 1} / d_1$ is strictly positive. -/
theorem triNum_succ_div_triGcd_pos (n : ℕ) : 0 < triNum (n + 1) / triGcd n := by
  rw [triNum_succ_div_triGcd_eq]
  split_ifs with hn
  · omega
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact False.elim (hn ⟨k, by omega⟩)
    · omega

/-- Exact formula for the reduced quotient $t_{n + 2} / d_1$: $n + 3$ for even $n$ and
$(n + 3)/2$ for odd $n$. -/
theorem triNum_succ_succ_div_triGcd_eq (n : ℕ) :
    triNum (n + 2) / triGcd n = if Even n then n + 3 else (n + 3) / 2 := by
  rw [triGcd_eq_ite]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hev : Even (2 * k) := ⟨k, by omega⟩
    have hsucc : 2 * k + 2 = 2 * (k + 1) := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hdiv : 2 * (k + 1) / 2 = k + 1 := by omega
    rw [h2k, hsucc, triNum_two_mul, h3]
    simp only [hev, ↓reduceIte]
    rw [hdiv, mul_comm (k + 1) (2 * k + 3), Nat.mul_div_cancel _ (by omega : 0 < k + 1)]
  · have hodd : ¬ Even (2 * k + 1) := by
      intro ⟨m, hm⟩
      omega
    have h2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [h2, triNum_two_mul_add_one, h3, hk2]
    simp only [hodd, ↓reduceIte]
    rw [mul_comm (2 * k + 3) (k + 2), Nat.mul_div_cancel _ (by omega : 0 < 2 * k + 3)]
    omega

/-- For every $n \in \mathbb{N}$, the reduced quotient $t_{n + 2} / d_1$ is strictly positive. -/
theorem triNum_succ_succ_div_triGcd_pos (n : ℕ) : 0 < triNum (n + 2) / triGcd n := by
  rw [triNum_succ_succ_div_triGcd_eq]
  split_ifs with hn
  · omega
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact False.elim (hn ⟨k, by omega⟩)
    · omega

/-- Strict monotonicity $t_{n + 1} / d_1 < t_{n + 2} / d_1$. -/
theorem triNum_succ_div_triGcd_lt (n : ℕ) :
    triNum (n + 1) / triGcd n < triNum (n + 2) / triGcd n := by
  rw [triNum_succ_div_triGcd_eq, triNum_succ_succ_div_triGcd_eq]
  split_ifs <;> omega

/-- The reduced triangular quotients $t_{n + 1} / d_1$ and $t_{n + 2} / d_1$ are coprime. -/
theorem coprime_triNum_div_triGcd (n : ℕ) :
    Nat.Coprime (triNum (n + 1) / triGcd n) (triNum (n + 2) / triGcd n) := by
  rw [triGcd_def]
  exact Nat.coprime_div_gcd_div_gcd (by rw [← triGcd_def]; exact triGcd_pos n)

/-- For every $n \in \mathbb{N}$, $t_{n + 1} / d_1$ divides $t_n$. -/
theorem triNum_div_triGcd_dvd_triNum (n : ℕ) : (triNum (n + 1) / triGcd n) ∣ triNum n := by
  rw [triNum_succ_div_triGcd_eq]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    have hev : Even (2 * k) := ⟨k, by omega⟩
    rw [h2k, triNum_two_mul]
    simp [hev, dvd_mul_left]
  · have hodd : ¬ Even (2 * k + 1) := by
      intro ⟨m, hm⟩
      omega
    have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [triNum_two_mul_add_one]
    simp [hodd, hdiv, dvd_mul_left]

/-- Any three consecutive triangular numbers have greatest common divisor $1$. -/
theorem univ_gcd_triNum_triple (n : ℕ) :
    Finset.univ.gcd ![triNum n, triNum (n + 1), triNum (n + 2)] = 1 := by
  set d : ℕ := Finset.univ.gcd ![triNum n, triNum (n + 1), triNum (n + 2)]
  have hd0 : d ∣ triNum n := Finset.gcd_dvd (Finset.mem_univ (0 : Fin 3))
  have hd1 : d ∣ triNum (n + 1) := Finset.gcd_dvd (Finset.mem_univ (1 : Fin 3))
  have hd2 : d ∣ triNum (n + 2) := Finset.gcd_dvd (Finset.mem_univ (2 : Fin 3))
  have hs1 : triNum n + (n + 1) = triNum (n + 1) := (triNum_succ_eq n).symm
  have hs2 : triNum (n + 1) + (n + 2) = triNum (n + 2) := (triNum_succ_eq (n + 1)).symm
  have hdn1 : d ∣ n + 1 := (Nat.dvd_add_right hd0).mp (hs1 ▸ hd1)
  have hdn2 : d ∣ n + 2 := (Nat.dvd_add_right hd1).mp (hs2 ▸ hd2)
  have hd_one : d ∣ 1 := by
    have hsub : (n + 1) + 1 = n + 2 := by omega
    exact (Nat.dvd_add_right hdn1).mp (hsub ▸ hdn2)
  exact Nat.eq_one_of_dvd_one hd_one

end TriangularNumbers

section BlockDecomposition

/-- The unique block index $k \in \mathbb{N}$ such that $k(k + 1) \le s < (k + 1)(k + 2)$,
computed explicitly as $\lfloor (\lfloor \sqrt{4s + 1} \rfloor - 1) / 2 \rfloor$. -/
def blockIdx (s : ℕ) : ℕ :=
  (Nat.sqrt (4 * s + 1) - 1) / 2

/-- Defining formula for `blockIdx`. -/
theorem blockIdx_def (s : ℕ) : blockIdx s = (Nat.sqrt (4 * s + 1) - 1) / 2 := rfl

/-- The block remainder $i = s - k(k + 1) \in \{0, \dots, 2k + 1\}$ associated with
$k = \mathrm{blockIdx}(s)$. -/
def blockRem (s : ℕ) : ℕ :=
  s - blockIdx s * (blockIdx s + 1)

/-- Defining formula for `blockRem`. -/
theorem blockRem_def (s : ℕ) : blockRem s = s - blockIdx s * (blockIdx s + 1) := rfl

/-- Evaluation `blockIdx 0 = 0`. -/
@[simp, grind =]
theorem blockIdx_zero : blockIdx 0 = 0 := rfl

/-- Evaluation `blockRem 0 = 0`. -/
@[simp, grind =]
theorem blockRem_zero : blockRem 0 = 0 := rfl

/-- Bracket property $k(k + 1) \le s < (k + 1)(k + 2)$ for $k = \mathrm{blockIdx}(s)$. -/
theorem blockIdx_spec (s : ℕ) :
    blockIdx s * (blockIdx s + 1) ≤ s ∧ s < (blockIdx s + 1) * (blockIdx s + 2) := by
  rw [blockIdx_def]
  set m : ℕ := Nat.sqrt (4 * s + 1)
  set k : ℕ := (m - 1) / 2
  have hm_ge : 1 ≤ m := by
    rw [show m = Nat.sqrt (4 * s + 1) from rfl, Nat.le_sqrt]
    omega
  have hm_sq : m ^ 2 ≤ 4 * s + 1 := by simpa [sq] using Nat.sqrt_le (4 * s + 1)
  have hm_lt : 4 * s + 1 < (m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (4 * s + 1)
  have hk_bounds : 2 * k + 1 ≤ m ∧ m ≤ 2 * k + 2 := by
    change 2 * ((m - 1) / 2) + 1 ≤ m ∧ m ≤ 2 * ((m - 1) / 2) + 2
    omega
  have hlo : (2 * k + 1) ^ 2 ≤ 4 * s + 1 := by nlinarith [hk_bounds.1, hm_sq]
  have hhi : 4 * s + 1 < (2 * k + 3) ^ 2 := by nlinarith [hk_bounds.2, hm_lt]
  constructor
  · nlinarith
  · nlinarith

/-- Decomposition identity $k(k + 1) + i = s$ for $k = \mathrm{blockIdx}(s)$ and
$i = \mathrm{blockRem}(s)$. -/
@[simp, grind =]
theorem blockIdx_add_blockRem (s : ℕ) : blockIdx s * (blockIdx s + 1) + blockRem s = s := by
  rw [blockRem_def]
  exact Nat.add_sub_of_le (blockIdx_spec s).1

/-- Upper bound $i \le 2k + 1$ on the block remainder $i = \mathrm{blockRem}(s)$. -/
theorem blockRem_le (s : ℕ) : blockRem s ≤ 2 * blockIdx s + 1 := by
  have hadd := blockIdx_add_blockRem s
  have hlt := (blockIdx_spec s).2
  nlinarith

/-- Uniqueness of the decomposition $s = k(k + 1) + i$ with $0 \le i \le 2k + 1$. -/
theorem blockIdx_eq_of_eq {s k i : ℕ} (hi : i ≤ 2 * k + 1) (hs : s = k * (k + 1) + i) :
    blockIdx s = k ∧ blockRem s = i := by
  obtain ⟨hlo, hhi⟩ := blockIdx_spec s
  have hk' : blockIdx s = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : blockIdx s + 1 ≤ k := hlt
      have h2 : (blockIdx s + 1) * (blockIdx s + 2) ≤ k * (k + 1) := by nlinarith
      nlinarith
    · have h1 : k + 1 ≤ blockIdx s := hgt
      have h2 : (k + 1) * (k + 2) ≤ blockIdx s * (blockIdx s + 1) := by nlinarith
      nlinarith
  refine ⟨hk', ?_⟩
  have hbr : blockIdx s * (blockIdx s + 1) + blockRem s = k * (k + 1) + i :=
    (blockIdx_add_blockRem s).trans hs
  rw [hk'] at hbr
  omega

/-- Evaluation of `blockIdx` on a canonical block element $k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem blockIdx_add_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    blockIdx (k * (k + 1) + i) = k :=
  (blockIdx_eq_of_eq hi rfl).1

/-- Evaluation of `blockRem` on a canonical block element $k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem blockRem_add_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    blockRem (k * (k + 1) + i) = i :=
  (blockIdx_eq_of_eq hi rfl).2

end BlockDecomposition

section AuxiliaryParameters

/-- Indicator $\delta_s \in \{0, 1\}$, equal to $1$ iff $s \ge \lfloor \sqrt{s} \rfloor^2 +
\lfloor \sqrt{s} \rfloor$. -/
def deltaParam (s : ℕ) : ℕ :=
  if Nat.sqrt s ^ 2 + Nat.sqrt s ≤ s then 1 else 0

/-- Defining formula for `deltaParam`. -/
theorem deltaParam_def (s : ℕ) :
    deltaParam s = if Nat.sqrt s ^ 2 + Nat.sqrt s ≤ s then 1 else 0 := rfl

/-- Evaluation `deltaParam 0 = 1`. -/
@[simp, grind =]
theorem deltaParam_zero : deltaParam 0 = 1 := by
  rw [deltaParam_def]
  decide

/-- Characterization of when `deltaParam s = 1`. -/
@[simp, grind =]
theorem deltaParam_eq_one_iff (s : ℕ) :
    deltaParam s = 1 ↔ Nat.sqrt s ^ 2 + Nat.sqrt s ≤ s := by
  rw [deltaParam_def]
  split_ifs <;> simp_all

/-- Characterization of when `deltaParam s = 0`. -/
@[simp, grind =]
theorem deltaParam_eq_zero_iff (s : ℕ) :
    deltaParam s = 0 ↔ s < Nat.sqrt s ^ 2 + Nat.sqrt s := by
  rw [deltaParam_def]
  split_ifs with h
  · simp [h]
  · simp [Nat.lt_of_not_ge h]

/-- Upper bound `deltaParam s ≤ 1`. -/
theorem deltaParam_le_one (s : ℕ) : deltaParam s ≤ 1 := by
  rw [deltaParam_def]
  split_ifs <;> omega

/-- Linear coefficient parameter $q_s = 2 \lfloor \sqrt{s} \rfloor + 2 + \delta_s$. -/
def qParam (s : ℕ) : ℕ :=
  2 * Nat.sqrt s + 2 + deltaParam s

/-- Defining formula for `qParam`. -/
theorem qParam_def (s : ℕ) : qParam s = 2 * Nat.sqrt s + 2 + deltaParam s := rfl

/-- Evaluation `qParam 0 = 3`. -/
@[simp, grind =]
theorem qParam_zero : qParam 0 = 3 := by
  rw [qParam_def, deltaParam_zero]
  decide

/-- Constant-shift parameter $c_s = s - \lfloor \sqrt{s} \rfloor^2 -
\delta_s \lfloor \sqrt{s} \rfloor$. -/
def cParam (s : ℕ) : ℕ :=
  s - Nat.sqrt s ^ 2 - deltaParam s * Nat.sqrt s

/-- Defining formula for `cParam`. -/
theorem cParam_def (s : ℕ) :
    cParam s = s - Nat.sqrt s ^ 2 - deltaParam s * Nat.sqrt s := rfl

/-- Evaluation `cParam 0 = 0`. -/
@[simp, grind =]
theorem cParam_zero : cParam 0 = 0 := by
  rw [cParam_def]
  decide

/-- Exact non-truncating lower bound $\lfloor \sqrt{s} \rfloor^2 +
\delta_s \lfloor \sqrt{s} \rfloor \le s$. -/
theorem sqrt_sq_add_delta_mul_sqrt_le (s : ℕ) :
    Nat.sqrt s ^ 2 + deltaParam s * Nat.sqrt s ≤ s := by
  rw [deltaParam_def]
  split_ifs with h
  · simpa using h
  · simpa [sq] using Nat.sqrt_le s

/-- Auxiliary sequence $x_s^{\mathrm{even}}$ indexed by the block decomposition $s = k(k+1)+i$. -/
def xEven (s : ℕ) : ℕ :=
  if blockRem s ≤ blockIdx s then blockRem s else blockRem s - blockIdx s - 1

/-- Defining formula for `xEven`. -/
theorem xEven_def (s : ℕ) :
    xEven s = if blockRem s ≤ blockIdx s then blockRem s else blockRem s - blockIdx s - 1 := rfl

/-- Evaluation `xEven 0 = 0`. -/
@[simp, grind =]
theorem xEven_zero : xEven 0 = 0 := by
  rw [xEven_def, blockRem_zero, blockIdx_zero]
  decide

/-- Auxiliary sequence $y_s^{\mathrm{even}}$ indexed by the block decomposition $s = k(k+1)+i$. -/
def yEven (s : ℕ) : ℕ :=
  if blockRem s ≤ blockIdx s then
    2 * (blockIdx s - blockRem s)
  else
    4 * blockIdx s + 3 - 2 * blockRem s

/-- Defining formula for `yEven`. -/
theorem yEven_def (s : ℕ) :
    yEven s =
      if blockRem s ≤ blockIdx s then
        2 * (blockIdx s - blockRem s)
      else
        4 * blockIdx s + 3 - 2 * blockRem s := rfl

/-- Evaluation `yEven 0 = 0`. -/
@[simp, grind =]
theorem yEven_zero : yEven 0 = 0 := by
  rw [yEven_def, blockRem_zero, blockIdx_zero]
  decide

/-- Auxiliary sequence $x_s^{\mathrm{odd}}$ indexed by the block decomposition $s = k(k+1)+i$. -/
def xOdd (s : ℕ) : ℕ :=
  if blockRem s ≤ blockIdx s then
    2 * blockRem s
  else
    2 * (blockRem s - blockIdx s) - 1

/-- Defining formula for `xOdd`. -/
theorem xOdd_def (s : ℕ) :
    xOdd s =
      if blockRem s ≤ blockIdx s then
        2 * blockRem s
      else
        2 * (blockRem s - blockIdx s) - 1 := rfl

/-- Evaluation `xOdd 0 = 0`. -/
@[simp, grind =]
theorem xOdd_zero : xOdd 0 = 0 := by
  rw [xOdd_def, blockRem_zero, blockIdx_zero]
  decide

/-- Auxiliary sequence $y_s^{\mathrm{odd}}$ indexed by the block decomposition $s = k(k+1)+i$. -/
def yOdd (s : ℕ) : ℕ :=
  if blockRem s ≤ blockIdx s then
    blockIdx s - blockRem s
  else
    2 * blockIdx s + 1 - blockRem s

/-- Defining formula for `yOdd`. -/
theorem yOdd_def (s : ℕ) :
    yOdd s =
      if blockRem s ≤ blockIdx s then
        blockIdx s - blockRem s
      else
        2 * blockIdx s + 1 - blockRem s := rfl

/-- Evaluation `yOdd 0 = 0`. -/
@[simp, grind =]
theorem yOdd_zero : yOdd 0 = 0 := by
  rw [yOdd_def, blockRem_zero, blockIdx_zero]
  decide

/-- Block evaluation of `xEven` on $s = k(k + 1) + i$ for $0 \le i \le 2k + 1$. -/
@[simp, grind =]
theorem xEven_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    xEven (k * (k + 1) + i) = if i ≤ k then i else i - k - 1 := by
  rw [xEven_def, blockIdx_add_eq hi, blockRem_add_eq hi]

/-- Block evaluation of `yEven` on $s = k(k + 1) + i$ for $0 \le i \le 2k + 1$. -/
@[simp, grind =]
theorem yEven_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    yEven (k * (k + 1) + i) = if i ≤ k then 2 * (k - i) else 4 * k + 3 - 2 * i := by
  rw [yEven_def, blockIdx_add_eq hi, blockRem_add_eq hi]

/-- Block evaluation of `xOdd` on $s = k(k + 1) + i$ for $0 \le i \le 2k + 1$. -/
@[simp, grind =]
theorem xOdd_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    xOdd (k * (k + 1) + i) = if i ≤ k then 2 * i else 2 * (i - k) - 1 := by
  rw [xOdd_def, blockIdx_add_eq hi, blockRem_add_eq hi]

/-- Block evaluation of `yOdd` on $s = k(k + 1) + i$ for $0 \le i \le 2k + 1$. -/
@[simp, grind =]
theorem yOdd_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    yOdd (k * (k + 1) + i) = if i ≤ k then k - i else 2 * k + 1 - i := by
  rw [yOdd_def, blockIdx_add_eq hi, blockRem_add_eq hi]

/-- Integer parameter $K_s^{\mathrm{ev}} = \lfloor \sqrt{s + 1} \rfloor - 1$. -/
def kEvenParam (s : ℕ) : ℕ :=
  Nat.sqrt (s + 1) - 1

/-- Defining formula for `kEvenParam`. -/
theorem kEvenParam_def (s : ℕ) : kEvenParam s = Nat.sqrt (s + 1) - 1 := rfl

/-- Evaluation `kEvenParam 0 = 0`. -/
@[simp, grind =]
theorem kEvenParam_zero : kEvenParam 0 = 0 := by
  rw [kEvenParam_def]
  decide

/-- Integer parameter $K_s^{\mathrm{od}} = \lfloor (\sqrt{4s + 5} - 1)/2 \rfloor$. -/
def kOddParam (s : ℕ) : ℕ :=
  (Nat.sqrt (4 * s + 5) - 1) / 2

/-- Defining formula for `kOddParam`. -/
theorem kOddParam_def (s : ℕ) : kOddParam s = (Nat.sqrt (4 * s + 5) - 1) / 2 := rfl

/-- Evaluation `kOddParam 0 = 0`. -/
@[simp, grind =]
theorem kOddParam_zero : kOddParam 0 = 0 := by
  rw [kOddParam_def, nat_sqrt_eq_of_sq_le_lt (n := 4 * 0 + 5) (k := 2) (by decide) (by decide)]

/-- Threshold bound $N_s^{\mathrm{even}} = 6 \lfloor \sqrt{s + 1} \rfloor - 6$ as an integer. -/
def evenBound (s : ℕ) : ℤ :=
  6 * (Nat.sqrt (s + 1) : ℤ) - 6

/-- Defining formula for `evenBound`. -/
theorem evenBound_def (s : ℕ) : evenBound s = 6 * (Nat.sqrt (s + 1) : ℤ) - 6 := rfl

/-- Evaluation `evenBound 0 = 0`. -/
@[simp, grind =]
theorem evenBound_zero : evenBound 0 = 0 := by
  rw [evenBound_def]
  decide

/-- Threshold bound $N_s^{\mathrm{odd}} = 6 \lfloor (\sqrt{4s + 5} - 1)/2 \rfloor - 3$ as an
integer. -/
def oddBound (s : ℕ) : ℤ :=
  6 * (((Nat.sqrt (4 * s + 5) - 1) / 2 : ℕ) : ℤ) - 3

/-- Defining formula for `oddBound`. -/
theorem oddBound_def (s : ℕ) :
    oddBound s = 6 * (((Nat.sqrt (4 * s + 5) - 1) / 2 : ℕ) : ℤ) - 3 := rfl

/-- Evaluation `oddBound 0 = -3`. -/
@[simp, grind =]
theorem oddBound_zero : oddBound 0 = -3 := by
  rw [oddBound_def, nat_sqrt_eq_of_sq_le_lt (n := 4 * 0 + 5) (k := 2) (by decide) (by decide)]
  decide

/-- Relation `evenBound s = 6 * (kEvenParam s : ℤ)`. -/
theorem evenBound_eq_six_mul_kEvenParam (s : ℕ) : evenBound s = 6 * (kEvenParam s : ℤ) := by
  rw [evenBound_def, kEvenParam_def]
  have h1 : 1 ≤ Nat.sqrt (s + 1) := by
    rw [Nat.le_sqrt]
    omega
  omega

/-- Relation `oddBound s = 6 * (kOddParam s : ℤ) - 3`. -/
theorem oddBound_eq_six_mul_kOddParam_sub_three (s : ℕ) :
    oddBound s = 6 * (kOddParam s : ℤ) - 3 := by
  rw [oddBound_def, kOddParam_def]

/-- Lower bound `0 ≤ evenBound s`. -/
theorem evenBound_nonneg (s : ℕ) : 0 ≤ evenBound s := by
  rw [evenBound_eq_six_mul_kEvenParam]
  omega

/-- Lower bound `-3 ≤ oddBound s`. -/
theorem neg_three_le_oddBound (s : ℕ) : -3 ≤ oddBound s := by
  rw [oddBound_eq_six_mul_kOddParam_sub_three]
  omega

/-- The special jump set $\mathbb{B} = \{k^2, k(k + 1) \mid k \ge 1\}$. -/
def specialB (n : ℕ) : Prop :=
  ∃ k ≥ 1, n = k ^ 2 ∨ n = k * (k + 1)

/-- Defining formula for `specialB`. -/
theorem specialB_def (n : ℕ) : specialB n = (∃ k ≥ 1, n = k ^ 2 ∨ n = k * (k + 1)) := rfl

/-- Unfolding characterization of `specialB`. -/
@[simp, grind =]
theorem specialB_iff (n : ℕ) : specialB n ↔ ∃ k ≥ 1, n = k ^ 2 ∨ n = k * (k + 1) :=
  Iff.rfl

/-- Zero does not lie in `specialB`. -/
theorem not_specialB_zero : ¬ specialB 0 := by
  rw [specialB_iff]
  rintro ⟨k, hk, h | h⟩ <;> nlinarith

private lemma nat_sqrt_block_le {k i : ℕ} (hi : i ≤ k) :
    Nat.sqrt (k * (k + 1) + i) = k :=
  nat_sqrt_eq_of_sq_le_lt (by nlinarith) (by nlinarith)

private lemma nat_sqrt_block_gt {k i : ℕ} (hk : k + 1 ≤ i) (hi : i ≤ 2 * k + 1) :
    Nat.sqrt (k * (k + 1) + i) = k + 1 :=
  nat_sqrt_eq_of_sq_le_lt (by nlinarith) (by nlinarith)

/-- Block evaluation of `deltaParam` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem deltaParam_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    deltaParam (k * (k + 1) + i) = if i ≤ k then 1 else 0 := by
  rw [deltaParam_def]
  by_cases hik : i ≤ k
  · rw [nat_sqrt_block_le hik]
    have hle : k ^ 2 + k ≤ k * (k + 1) + i := by nlinarith
    simp [hik, hle]
  · have hgt : k + 1 ≤ i := Nat.lt_of_not_ge hik
    rw [nat_sqrt_block_gt hgt hi]
    have hlt : k * (k + 1) + i < (k + 1) ^ 2 + (k + 1) := by nlinarith
    simp [hik, Nat.not_le.mpr hlt]

/-- Block evaluation of `qParam` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem qParam_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    qParam (k * (k + 1) + i) = if i ≤ k then 2 * k + 3 else 2 * k + 4 := by
  rw [qParam_def, deltaParam_add_block_eq hi]
  by_cases hik : i ≤ k
  · rw [nat_sqrt_block_le hik]
    simp [hik]
  · rw [nat_sqrt_block_gt (Nat.lt_of_not_ge hik) hi]
    simp [hik]
    omega

/-- Block evaluation of `cParam` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem cParam_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    cParam (k * (k + 1) + i) = if i ≤ k then i else i - k - 1 := by
  rw [cParam_def, deltaParam_add_block_eq hi]
  by_cases hik : i ≤ k
  · rw [nat_sqrt_block_le hik]
    have h1 : k * (k + 1) + i = k ^ 2 + k + i := by ring
    simp only [hik, ↓reduceIte, one_mul, h1]
    omega
  · rw [nat_sqrt_block_gt (Nat.lt_of_not_ge hik) hi]
    have h1 : (k + 1) ^ 2 = k * (k + 1) + k + 1 := by ring
    simp only [hik, ↓reduceIte, zero_mul, Nat.sub_zero, h1]
    omega

/-- Block evaluation of `kEvenParam` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem kEvenParam_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    kEvenParam (k * (k + 1) + i) = if i < k then k - 1 else k := by
  rw [kEvenParam_def]
  by_cases hik : i < k
  · have hkpos : 1 ≤ k := by omega
    have hlo : k ^ 2 ≤ k * (k + 1) + i + 1 := by nlinarith
    have hhi : k * (k + 1) + i + 1 < (k + 1) ^ 2 := by nlinarith
    rw [nat_sqrt_eq_of_sq_le_lt hlo hhi]
    simp [hik]
  · have hge : k ≤ i := Nat.not_lt.mp hik
    have hlo : (k + 1) ^ 2 ≤ k * (k + 1) + i + 1 := by nlinarith
    have hhi : k * (k + 1) + i + 1 < (k + 2) ^ 2 := by nlinarith
    rw [nat_sqrt_eq_of_sq_le_lt hlo hhi]
    simp [hik]

/-- Piecewise block formula for `kEvenParam s` in terms of `blockIdx s` and `blockRem s`. -/
theorem kEvenParam_eq_block (s : ℕ) :
    kEvenParam s =
      if blockRem s < blockIdx s then blockIdx s - 1 else blockIdx s := by
  have h := kEvenParam_add_block_eq (blockRem_le s)
  rwa [blockIdx_add_blockRem] at h

/-- Block evaluation of `evenBound` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem evenBound_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    evenBound (k * (k + 1) + i) = if i < k then 6 * (k : ℤ) - 6 else 6 * (k : ℤ) := by
  rw [evenBound_eq_six_mul_kEvenParam, kEvenParam_add_block_eq hi]
  split_ifs with hik
  · have hkpos : 1 ≤ k := by omega
    omega
  · rfl

/-- Piecewise block formula for `evenBound s` in terms of `blockIdx s` and `blockRem s`. -/
theorem evenBound_eq_block (s : ℕ) :
    evenBound s =
      if blockRem s < blockIdx s then
        6 * (blockIdx s : ℤ) - 6
      else
        6 * (blockIdx s : ℤ) := by
  have h := evenBound_add_block_eq (blockRem_le s)
  rwa [blockIdx_add_blockRem] at h

/-- Block evaluation of `kOddParam` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem kOddParam_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    kOddParam (k * (k + 1) + i) = if i ≤ 2 * k then k else k + 1 := by
  rw [kOddParam_def]
  by_cases hik : i ≤ 2 * k
  · have hlo : (2 * k + 1) ^ 2 ≤ 4 * (k * (k + 1) + i) + 5 := by nlinarith
    have hhi : 4 * (k * (k + 1) + i) + 5 < (2 * k + 3) ^ 2 := by nlinarith
    set m := Nat.sqrt (4 * (k * (k + 1) + i) + 5)
    have hm1 : 2 * k + 1 ≤ m := Nat.le_sqrt.mpr (by simpa [sq] using hlo)
    have hm2 : m < 2 * k + 3 := Nat.sqrt_lt'.mpr (by simpa [sq] using hhi)
    simp only [hik, ↓reduceIte]
    omega
  · have hieq : i = 2 * k + 1 := by omega
    rw [hieq]
    have hsq : 4 * (k * (k + 1) + (2 * k + 1)) + 5 = (2 * k + 3) ^ 2 := by ring
    have hsqrt : Nat.sqrt (4 * (k * (k + 1) + (2 * k + 1)) + 5) = 2 * k + 3 :=
      nat_sqrt_eq_of_sq_le_lt (by rw [hsq]) (by rw [hsq]; nlinarith)
    have hnot : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    rw [hsqrt]
    simp only [hnot, ↓reduceIte]
    omega

/-- Piecewise block formula for `kOddParam s` in terms of `blockIdx s` and `blockRem s`. -/
theorem kOddParam_eq_block (s : ℕ) :
    kOddParam s =
      if blockRem s ≤ 2 * blockIdx s then blockIdx s else blockIdx s + 1 := by
  have h := kOddParam_add_block_eq (blockRem_le s)
  rwa [blockIdx_add_blockRem] at h

/-- Block evaluation of `oddBound` on $s = k(k + 1) + i$ with $i \le 2k + 1$. -/
@[simp, grind =]
theorem oddBound_add_block_eq {k i : ℕ} (hi : i ≤ 2 * k + 1) :
    oddBound (k * (k + 1) + i) = if i ≤ 2 * k then 6 * (k : ℤ) - 3 else 6 * (k : ℤ) + 3 := by
  rw [oddBound_eq_six_mul_kOddParam_sub_three, kOddParam_add_block_eq hi]
  split_ifs <;> omega

/-- Piecewise block formula for `oddBound s` in terms of `blockIdx s` and `blockRem s`. -/
theorem oddBound_eq_block (s : ℕ) :
    oddBound s =
      if blockRem s ≤ 2 * blockIdx s then
        6 * (blockIdx s : ℤ) - 3
      else
        6 * (blockIdx s : ℤ) + 3 := by
  have h := oddBound_add_block_eq (blockRem_le s)
  rwa [blockIdx_add_blockRem] at h

/-- Characterization of membership in `specialB` via `blockIdx` and `blockRem`. -/
theorem specialB_iff_blockRem (s : ℕ) :
    specialB s ↔ (1 ≤ blockIdx s ∧ blockRem s = 0) ∨ blockRem s = blockIdx s + 1 := by
  rw [specialB_iff]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · cases k with
      | zero => omega
      | succ m =>
        have hde : s = m * (m + 1) + (m + 1) := by
          rw [h]
          ring
        obtain ⟨hidx, hrem⟩ := blockIdx_eq_of_eq (by omega) hde
        right
        omega
    · obtain ⟨hidx, hrem⟩ := blockIdx_eq_of_eq (by omega : 0 ≤ 2 * k + 1) (by omega)
      left
      omega
  · rintro (⟨hk, hr⟩ | hr)
    · refine ⟨blockIdx s, hk, Or.inr ?_⟩
      have hadd := blockIdx_add_blockRem s
      omega
    · refine ⟨blockIdx s + 1, by omega, Or.inl ?_⟩
      have hadd := blockIdx_add_blockRem s
      rw [hr] at hadd
      nlinarith

/-- Characterization of non-membership in `specialB` via `blockIdx` and `blockRem`. -/
theorem not_specialB_iff_blockRem (s : ℕ) :
    ¬ specialB s ↔ s = 0 ∨ (blockRem s ≠ 0 ∧ blockRem s ≠ blockIdx s + 1) := by
  rw [specialB_iff_blockRem]
  by_cases hs0 : s = 0
  · subst hs0
    simp
  · constructor
    · intro h
      right
      by_cases hidx : blockIdx s = 0
      · have hrem : blockRem s ≤ 1 := by
          have := blockRem_le s
          omega
        have hadd := blockIdx_add_blockRem s
        rw [hidx] at hadd
        have hr1 : blockRem s ≠ 0 := by omega
        have hr2 : blockRem s ≠ blockIdx s + 1 := fun heq ↦ h (Or.inr heq)
        exact ⟨hr1, hr2⟩
      · have hk : 1 ≤ blockIdx s := Nat.pos_of_ne_zero hidx
        exact ⟨fun hr0 ↦ h (Or.inl ⟨hk, hr0⟩), fun hr1 ↦ h (Or.inr hr1)⟩
    · rintro (rfl | ⟨h0, h1⟩)
      · exact False.elim (hs0 rfl)
      · rintro (⟨_, hr0⟩ | hr1)
        · exact h0 hr0
        · exact h1 hr1

/-- Characterization of `specialB (s + 1)` in terms of `blockIdx s` and `blockRem s`. -/
theorem specialB_succ_iff (s : ℕ) :
    specialB (s + 1) ↔ blockRem s = blockIdx s ∨ blockRem s = 2 * blockIdx s + 1 := by
  have hle := blockRem_le s
  have hadd := blockIdx_add_blockRem s
  constructor
  · intro hs
    rw [specialB_iff_blockRem] at hs
    rcases hs with ⟨hk, hr⟩ | hr
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hbi : blockIdx (s + 1) = blockIdx s ∧ blockRem (s + 1) = blockRem s + 1 :=
          blockIdx_eq_of_eq (by omega) (by omega)
        omega
      · right
        exact heq
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hbi : blockIdx (s + 1) = blockIdx s ∧ blockRem (s + 1) = blockRem s + 1 :=
          blockIdx_eq_of_eq (by omega) (by omega)
        left
        omega
      · have hbi : blockIdx (s + 1) = blockIdx s + 1 ∧ blockRem (s + 1) = 0 := by
          refine blockIdx_eq_of_eq (by omega) ?_
          nlinarith
        omega
  · rintro (heq | heq)
    · have hbi : blockIdx (s + 1) = blockIdx s ∧ blockRem (s + 1) = blockRem s + 1 :=
        blockIdx_eq_of_eq (by omega) (by omega)
      rw [specialB_iff_blockRem]
      right
      omega
    · have hbi : blockIdx (s + 1) = blockIdx s + 1 ∧ blockRem (s + 1) = 0 := by
        refine blockIdx_eq_of_eq (by omega) ?_
        nlinarith
      rw [specialB_iff_blockRem]
      left
      omega

/-- Fundamental identity $2 x_s^{\mathrm{even}} + y_s^{\mathrm{even}} + 3 = q_s$. -/
theorem two_mul_xEven_add_yEven_add_three (s : ℕ) :
    2 * xEven s + yEven s + 3 = qParam s := by
  have hle := blockRem_le s
  have hadd := blockIdx_add_blockRem s
  rw [← hadd, xEven_add_block_eq hle, yEven_add_block_eq hle, qParam_add_block_eq hle]
  split_ifs <;> omega

/-- Identity $x_s^{\mathrm{even}} = c_s$. -/
theorem xEven_eq_cParam (s : ℕ) : xEven s = cParam s := by
  have hle := blockRem_le s
  have hadd := blockIdx_add_blockRem s
  rw [← hadd, xEven_add_block_eq hle, cParam_add_block_eq hle]

/-- Fundamental identity $x_s^{\mathrm{odd}} + 2 y_s^{\mathrm{odd}} + 3 = q_s$. -/
theorem xOdd_add_two_mul_yOdd_add_three (s : ℕ) :
    xOdd s + 2 * yOdd s + 3 = qParam s := by
  have hle := blockRem_le s
  have hadd := blockIdx_add_blockRem s
  rw [← hadd, xOdd_add_block_eq hle, yOdd_add_block_eq hle, qParam_add_block_eq hle]
  split_ifs <;> omega

/-- Integer identity $3(x_s^{\mathrm{odd}} - 1) = 6 c_s - 3 \delta_s$. -/
theorem three_mul_xOdd_sub_one (s : ℕ) :
    3 * ((xOdd s : ℤ) - 1) = 6 * (cParam s : ℤ) - 3 * (deltaParam s : ℤ) := by
  have hle := blockRem_le s
  have hadd := blockIdx_add_blockRem s
  rw [← hadd, xOdd_add_block_eq hle, cParam_add_block_eq hle, deltaParam_add_block_eq hle]
  split_ifs <;> omega

private lemma succ_block_of_not_specialB {s : ℕ} (hs : ¬ specialB (s + 1)) :
    s + 1 = blockIdx s * (blockIdx s + 1) + (blockRem s + 1) ∧
      blockRem s + 1 ≤ 2 * blockIdx s + 1 ∧
      (blockRem s + 1 ≤ blockIdx s ↔ blockRem s ≤ blockIdx s) := by
  have hne : blockRem s ≠ blockIdx s ∧ blockRem s ≠ 2 * blockIdx s + 1 := by
    rw [← not_or, ← specialB_succ_iff]
    exact hs
  have hle := blockRem_le s
  have hadd := blockIdx_add_blockRem s
  exact ⟨by omega, by omega, by omega⟩

/-- When $s + 1 \notin \mathbb{B}$, $\delta_{s + 1} = \delta_s$. -/
theorem deltaParam_succ_of_not_specialB {s : ℕ} (hs : ¬ specialB (s + 1)) :
    deltaParam (s + 1) = deltaParam s := by
  obtain ⟨hs1, hle1, hiff⟩ := succ_block_of_not_specialB hs
  rw [hs1, deltaParam_add_block_eq hle1]
  conv_rhs => rw [← blockIdx_add_blockRem s, deltaParam_add_block_eq (blockRem_le s)]
  simp only [hiff]

/-- When $s + 1 \notin \mathbb{B}$, $q_{s + 1} = q_s$. -/
theorem qParam_succ_of_not_specialB {s : ℕ} (hs : ¬ specialB (s + 1)) :
    qParam (s + 1) = qParam s := by
  obtain ⟨hs1, hle1, hiff⟩ := succ_block_of_not_specialB hs
  rw [hs1, qParam_add_block_eq hle1]
  conv_rhs => rw [← blockIdx_add_blockRem s, qParam_add_block_eq (blockRem_le s)]
  simp only [hiff]

/-- When $s + 1 \notin \mathbb{B}$, $c_{s + 1} = c_s + 1$. -/
theorem cParam_succ_of_not_specialB {s : ℕ} (hs : ¬ specialB (s + 1)) :
    cParam (s + 1) = cParam s + 1 := by
  obtain ⟨hs1, hle1, hiff⟩ := succ_block_of_not_specialB hs
  rw [hs1, cParam_add_block_eq hle1]
  conv_rhs => rw [← blockIdx_add_blockRem s, cParam_add_block_eq (blockRem_le s)]
  simp only [hiff]
  split_ifs <;> omega

/-- When $s + 1 = k^2$ with $k \ge 1$, the increments of $q$, $c$, and $\delta$ are
$q_{s+1} - q_s = 1$, $c_{s+1} - c_s = 1 - k$, and $\delta_{s+1} - \delta_s = -1$. -/
theorem param_diff_of_succ_eq_sq {s k : ℕ} (hk : 1 ≤ k) (hs : s + 1 = k ^ 2) :
    (qParam (s + 1) : ℤ) - (qParam s : ℤ) = 1 ∧
      (cParam (s + 1) : ℤ) - (cParam s : ℤ) = 1 - (k : ℤ) ∧
      (deltaParam (s + 1) : ℤ) - (deltaParam s : ℤ) = -1 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    have hs1 : s + 1 = m * (m + 1) + (m + 1) := by
      rw [hs]
      ring
    have hs0 : s = m * (m + 1) + m := by omega
    have hi1 : m + 1 ≤ 2 * m + 1 := by omega
    have hi0 : m ≤ 2 * m + 1 := by omega
    rw [hs1, hs0, qParam_add_block_eq hi1, qParam_add_block_eq hi0,
      cParam_add_block_eq hi1, cParam_add_block_eq hi0,
      deltaParam_add_block_eq hi1, deltaParam_add_block_eq hi0]
    have hnot : ¬ (m + 1 ≤ m) := by omega
    have hle : m ≤ m := le_rfl
    simp only [hnot, hle, ↓reduceIte]
    omega

/-- When $s + 1 = k(k + 1)$ with $k \ge 1$, the increments of $q$, $c$, and $\delta$ are
$q_{s+1} - q_s = 1$, $c_{s+1} - c_s = 1 - k$, and $\delta_{s+1} - \delta_s = 1$. -/
theorem param_diff_of_succ_eq_pronic {s k : ℕ} (hk : 1 ≤ k) (hs : s + 1 = k * (k + 1)) :
    (qParam (s + 1) : ℤ) - (qParam s : ℤ) = 1 ∧
      (cParam (s + 1) : ℤ) - (cParam s : ℤ) = 1 - (k : ℤ) ∧
      (deltaParam (s + 1) : ℤ) - (deltaParam s : ℤ) = 1 := by
  cases k with
  | zero => exact absurd hk (by decide)
  | succ m =>
    have hs1 : s + 1 = (m + 1) * ((m + 1) + 1) + 0 := by omega
    have hs0 : s = m * (m + 1) + (2 * m + 1) := by nlinarith
    have hi1 : 0 ≤ 2 * (m + 1) + 1 := by omega
    have hi0 : 2 * m + 1 ≤ 2 * m + 1 := le_rfl
    rw [hs1, hs0, qParam_add_block_eq hi1, qParam_add_block_eq hi0,
      cParam_add_block_eq hi1, cParam_add_block_eq hi0,
      deltaParam_add_block_eq hi1, deltaParam_add_block_eq hi0]
    have hnot : ¬ (2 * m + 1 ≤ m) := by omega
    simp only [Nat.zero_le, hnot, ↓reduceIte]
    omega

end AuxiliaryParameters

section RealFloorBridges

/-- Bridge between `Int.floor (Real.sqrt (m : ℝ))` and `Nat.sqrt m`. -/
theorem intFloor_sqrt_natCast (m : ℕ) :
    Int.floor (Real.sqrt (m : ℝ)) = (Nat.sqrt m : ℤ) := by
  rw [Int.floor_eq_iff]
  constructor
  · norm_cast
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hsq : Nat.sqrt m ^ 2 ≤ m := by simpa [sq] using Nat.sqrt_le m
    exact_mod_cast hsq
  · have hlt : (m : ℝ) < ((Nat.sqrt m : ℝ) + 1) ^ 2 := by
      have hnat : m < (Nat.sqrt m + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt m
      exact_mod_cast hnat
    rw [Int.cast_natCast]
    exact Real.sqrt_lt' (by positivity) |>.mpr hlt

/-- Bridge between `Int.floor (Real.sqrt ((s : ℝ) + 1)) - 1` and `kEvenParam s`. -/
theorem intFloor_sqrt_add_one_sub_one (s : ℕ) :
    Int.floor (Real.sqrt ((s : ℝ) + 1)) - 1 = (kEvenParam s : ℤ) := by
  have hcast : (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, intFloor_sqrt_natCast (s + 1), kEvenParam_def]
  have h1 : 1 ≤ Nat.sqrt (s + 1) := by
    rw [Nat.le_sqrt]
    omega
  omega

/-- Real floor-square-root formula for `evenBound s`. -/
theorem evenBound_eq_floor_sqrt (s : ℕ) :
    evenBound s = 6 * Int.floor (Real.sqrt ((s : ℝ) + 1)) - 6 := by
  rw [evenBound_eq_six_mul_kEvenParam, ← intFloor_sqrt_add_one_sub_one]
  ring

/-- Bridge between `Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2)` and `kOddParam s`. -/
theorem intFloor_sqrt_four_add_five_sub_one_div_two (s : ℕ) :
    Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) = (kOddParam s : ℤ) := by
  rw [kOddParam_def, Int.floor_eq_iff, Int.cast_natCast]
  set a : ℕ := Nat.sqrt (4 * s + 5)
  set q : ℕ := (a - 1) / 2
  have ha1 : 1 ≤ a := by
    rw [show a = Nat.sqrt (4 * s + 5) from rfl, Nat.le_sqrt]
    omega
  have hq_bounds : 2 * q + 1 ≤ a ∧ a ≤ 2 * q + 2 := by
    change 2 * ((a - 1) / 2) + 1 ≤ a ∧ a ≤ 2 * ((a - 1) / 2) + 2
    omega
  have ha_sq : a ^ 2 ≤ 4 * s + 5 := by simpa [sq] using Nat.sqrt_le (4 * s + 5)
  have ha_lt : 4 * s + 5 < (a + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (4 * s + 5)
  have hnat_lo : (2 * q + 1) ^ 2 ≤ 4 * s + 5 := by nlinarith [hq_bounds.1, ha_sq]
  have hnat_hi : 4 * s + 5 < (2 * q + 3) ^ 2 := by nlinarith [hq_bounds.2, ha_lt]
  have hreal_lo : (2 * (q : ℝ) + 1) ^ 2 ≤ 4 * (s : ℝ) + 5 := by exact_mod_cast hnat_lo
  have hreal_hi : 4 * (s : ℝ) + 5 < (2 * (q : ℝ) + 3) ^ 2 := by exact_mod_cast hnat_hi
  have hsqrt_lo : 2 * (q : ℝ) + 1 ≤ Real.sqrt (4 * (s : ℝ) + 5) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hreal_lo
  have hsqrt_hi : Real.sqrt (4 * (s : ℝ) + 5) < 2 * (q : ℝ) + 3 :=
    (Real.sqrt_lt' (by positivity)).mpr hreal_hi
  constructor <;> linarith

/-- Real floor-square-root formula for `oddBound s`. -/
theorem oddBound_eq_floor_sqrt (s : ℕ) :
    oddBound s = 6 * Int.floor ((Real.sqrt (4 * (s : ℝ) + 5) - 1) / 2) - 3 := by
  rw [oddBound_eq_six_mul_kOddParam_sub_three, intFloor_sqrt_four_add_five_sub_one_div_two]

/-- Real floor-square-root formula for `deltaParam s`. -/
theorem deltaParam_eq_real (s : ℕ) :
    (deltaParam s : ℤ) =
      if (s : ℤ) ≥ Int.floor (Real.sqrt (s : ℝ)) ^ 2 + Int.floor (Real.sqrt (s : ℝ)) then
        1
      else
        0 := by
  rw [deltaParam_def, intFloor_sqrt_natCast s]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso
    exact h2 (by exact_mod_cast h1)
  · exfalso
    exact h1 (by exact_mod_cast h2)
  · rfl

/-- Real floor-square-root formula for `qParam s`. -/
theorem qParam_eq_real (s : ℕ) :
    (qParam s : ℤ) =
      2 * Int.floor (Real.sqrt (s : ℝ)) + 2 + (deltaParam s : ℤ) := by
  rw [qParam_def, intFloor_sqrt_natCast s]
  push_cast
  ring

/-- Real floor-square-root formula for `cParam s`. -/
theorem cParam_eq_real (s : ℕ) :
    (cParam s : ℤ) =
      (s : ℤ) - Int.floor (Real.sqrt (s : ℝ)) ^ 2 -
        (deltaParam s : ℤ) * Int.floor (Real.sqrt (s : ℝ)) := by
  rw [cParam_def, intFloor_sqrt_natCast s]
  have hle : Nat.sqrt s ^ 2 + deltaParam s * Nat.sqrt s ≤ s := sqrt_sq_add_delta_mul_sqrt_le s
  have hsq : ((Nat.sqrt s ^ 2 : ℕ) : ℤ) = (Nat.sqrt s : ℤ) ^ 2 := by push_cast; rfl
  have hmul : ((deltaParam s * Nat.sqrt s : ℕ) : ℤ) = (deltaParam s : ℤ) * (Nat.sqrt s : ℤ) := by
    push_cast; rfl
  omega

end RealFloorBridges

section Tables

private lemma qcd_of_block {s k i : ℕ} (hi : i ≤ 2 * k + 1) (hs : s = k * (k + 1) + i) :
    (qParam s, cParam s, deltaParam s) =
      if i ≤ k then (2 * k + 3, i, 1) else (2 * k + 4, i - k - 1, 0) := by
  subst hs
  simp only [qParam_add_block_eq hi, cParam_add_block_eq hi, deltaParam_add_block_eq hi]
  split_ifs <;> rfl

private lemma xy_of_block {s k i : ℕ} (hi : i ≤ 2 * k + 1) (hs : s = k * (k + 1) + i) :
    (xEven s, yEven s, xOdd s, yOdd s) =
      if i ≤ k then (i, 2 * (k - i), 2 * i, k - i)
      else (i - k - 1, 4 * k + 3 - 2 * i, 2 * (i - k) - 1, 2 * k + 1 - i) := by
  subst hs
  simp only [xEven_add_block_eq hi, yEven_add_block_eq hi, xOdd_add_block_eq hi,
    yOdd_add_block_eq hi]
  split_ifs <;> rfl

/-- Explicit values of `(qParam s, cParam s, deltaParam s)` for $0 \le s \le 20$. -/
theorem table_one_values :
    (List.range 21).map (fun s ↦ (qParam s, cParam s, deltaParam s)) =
      [ (3, 0, 1), (4, 0, 0), (5, 0, 1), (5, 1, 1), (6, 0, 0), (6, 1, 0), (7, 0, 1),
        (7, 1, 1), (7, 2, 1), (8, 0, 0), (8, 1, 0), (8, 2, 0), (9, 0, 1), (9, 1, 1),
        (9, 2, 1), (9, 3, 1), (10, 0, 0), (10, 1, 0), (10, 2, 0), (10, 3, 0), (11, 0, 1) ] := by
  rw [show List.range 21 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] from by decide]
  simp only [List.map_cons, List.map_nil]
  rw [qcd_of_block (s := 0) (k := 0) (i := 0) (by decide) rfl]
  rw [qcd_of_block (s := 1) (k := 0) (i := 1) (by decide) rfl]
  rw [qcd_of_block (s := 2) (k := 1) (i := 0) (by decide) rfl]
  rw [qcd_of_block (s := 3) (k := 1) (i := 1) (by decide) rfl]
  rw [qcd_of_block (s := 4) (k := 1) (i := 2) (by decide) rfl]
  rw [qcd_of_block (s := 5) (k := 1) (i := 3) (by decide) rfl]
  rw [qcd_of_block (s := 6) (k := 2) (i := 0) (by decide) rfl]
  rw [qcd_of_block (s := 7) (k := 2) (i := 1) (by decide) rfl]
  rw [qcd_of_block (s := 8) (k := 2) (i := 2) (by decide) rfl]
  rw [qcd_of_block (s := 9) (k := 2) (i := 3) (by decide) rfl]
  rw [qcd_of_block (s := 10) (k := 2) (i := 4) (by decide) rfl]
  rw [qcd_of_block (s := 11) (k := 2) (i := 5) (by decide) rfl]
  rw [qcd_of_block (s := 12) (k := 3) (i := 0) (by decide) rfl]
  rw [qcd_of_block (s := 13) (k := 3) (i := 1) (by decide) rfl]
  rw [qcd_of_block (s := 14) (k := 3) (i := 2) (by decide) rfl]
  rw [qcd_of_block (s := 15) (k := 3) (i := 3) (by decide) rfl]
  rw [qcd_of_block (s := 16) (k := 3) (i := 4) (by decide) rfl]
  rw [qcd_of_block (s := 17) (k := 3) (i := 5) (by decide) rfl]
  rw [qcd_of_block (s := 18) (k := 3) (i := 6) (by decide) rfl]
  rw [qcd_of_block (s := 19) (k := 3) (i := 7) (by decide) rfl]
  rw [qcd_of_block (s := 20) (k := 4) (i := 0) (by decide) rfl]
  decide

/-- Explicit values of `(xEven s, yEven s, xOdd s, yOdd s)` for $0 \le s \le 19$. -/
theorem table_two_values :
    (List.range 20).map (fun s ↦ (xEven s, yEven s, xOdd s, yOdd s)) =
      [ (0, 0, 0, 0), (0, 1, 1, 0), (0, 2, 0, 1), (1, 0, 2, 0), (0, 3, 1, 1),
        (1, 1, 3, 0), (0, 4, 0, 2), (1, 2, 2, 1), (2, 0, 4, 0), (0, 5, 1, 2),
        (1, 3, 3, 1), (2, 1, 5, 0), (0, 6, 0, 3), (1, 4, 2, 2), (2, 2, 4, 1),
        (3, 0, 6, 0), (0, 7, 1, 3), (1, 5, 3, 2), (2, 3, 5, 1), (3, 1, 7, 0) ] := by
  rw [show List.range 20 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19] from by decide]
  simp only [List.map_cons, List.map_nil]
  rw [xy_of_block (s := 0) (k := 0) (i := 0) (by decide) rfl]
  rw [xy_of_block (s := 1) (k := 0) (i := 1) (by decide) rfl]
  rw [xy_of_block (s := 2) (k := 1) (i := 0) (by decide) rfl]
  rw [xy_of_block (s := 3) (k := 1) (i := 1) (by decide) rfl]
  rw [xy_of_block (s := 4) (k := 1) (i := 2) (by decide) rfl]
  rw [xy_of_block (s := 5) (k := 1) (i := 3) (by decide) rfl]
  rw [xy_of_block (s := 6) (k := 2) (i := 0) (by decide) rfl]
  rw [xy_of_block (s := 7) (k := 2) (i := 1) (by decide) rfl]
  rw [xy_of_block (s := 8) (k := 2) (i := 2) (by decide) rfl]
  rw [xy_of_block (s := 9) (k := 2) (i := 3) (by decide) rfl]
  rw [xy_of_block (s := 10) (k := 2) (i := 4) (by decide) rfl]
  rw [xy_of_block (s := 11) (k := 2) (i := 5) (by decide) rfl]
  rw [xy_of_block (s := 12) (k := 3) (i := 0) (by decide) rfl]
  rw [xy_of_block (s := 13) (k := 3) (i := 1) (by decide) rfl]
  rw [xy_of_block (s := 14) (k := 3) (i := 2) (by decide) rfl]
  rw [xy_of_block (s := 15) (k := 3) (i := 3) (by decide) rfl]
  rw [xy_of_block (s := 16) (k := 3) (i := 4) (by decide) rfl]
  rw [xy_of_block (s := 17) (k := 3) (i := 5) (by decide) rfl]
  rw [xy_of_block (s := 18) (k := 3) (i := 6) (by decide) rfl]
  rw [xy_of_block (s := 19) (k := 3) (i := 7) (by decide) rfl]
  decide

/-- Explicit piecewise values of `(evenBound s, oddBound s)` when $k \ge 1$ and
$s = k(k + 1) + i$ with $0 \le i \le 2k + 1$. -/
theorem table_N_values {s k i : ℕ} (hk : 1 ≤ k) (hi : i ≤ 2 * k + 1)
    (hs : s = k * (k + 1) + i) :
    (evenBound s, oddBound s) =
      if i ≤ k - 1 then (6 * (k : ℤ) - 6, 6 * (k : ℤ) - 3)
      else if i = k then (6 * (k : ℤ), 6 * (k : ℤ) - 3)
      else if i ≤ 2 * k then (6 * (k : ℤ), 6 * (k : ℤ) - 3)
      else (6 * (k : ℤ), 6 * (k : ℤ) + 3) := by
  rw [hs, evenBound_add_block_eq hi, oddBound_add_block_eq hi]
  split_ifs <;> simp_all <;> omega

end Tables

end Papers.arxiv_2501_08602
