module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Nicolas
   Saussay, "On the Generalization of Kitaev Codes as Generalized Bicycle Codes",
   arXiv:2504.18360 (v1), https://arxiv.org/abs/2504.18360. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_18360.MainTheorem
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Application of Theorem 2.2: Lemma 4.1, `[|2n, 2, ≥ √n|]` Codes, and Table I

This module formalizes Section IV (`\label{section: application of the main theorem}`, `main.tex`
lines 642–736) of François Arnault, Philippe Gaborit, and Nicolas Saussay, *On the Generalization
of Kitaev Codes as Generalized Bicycle Codes* (`arXiv:2504.18360v1`):

* **Lemma 4.1** (`\label{lemma:minoration_norme_reseau}`, `main.tex` lines 653–665):
  `le_euclidNormSq_of_mem_gbLattice`, `le_norm_sq_of_mem_gbEuclideanLattice`, and
  `sqrt_le_shortestVector_gbEuclideanLattice`: when $0 < \alpha$ and $n \mid 1 + \alpha^2$, every
  non-zero vector $T \in \mathbb{L} = \mathbb{Z}(n, 0) \oplus \mathbb{Z}(-\alpha, 1)$ satisfies
  $n \le \|T\|^2$, hence $\sqrt{n} \le \lambda(\mathbb{L})$.
* **Section IV Combined Code Parameters `[|2n, 2, ≥ √n|]`** (`main.tex` lines 106, 149, 667):
  `sqrt_le_stdGBCode_mod_minDistance`, `le_stdGBCode_mod_minDistance_sq`, and
  `stdGBCode_mod_parameters`: for every $n \ge 1$ and $\alpha \ge 1$ with $n \mid 1 + \alpha^2$,
  $GB(1 + x, 1 + x^{\alpha \bmod n}, n)$ has length $2n$, dimension $k = 2$, and minimum distance
  $d \ge \sqrt{n}$ (including the small Table I lengths $n = 2, 5$).
* **Arithmetic Characterization of Divisors of `1 + α²`** (`main.tex` line 670):
  `exists_dvd_one_add_sq_iff`: $n > 0$ divides $1 + \alpha^2$ for some $\alpha \ge 1$ iff
  $4 \nmid n$ and every prime factor $p \mid n$ satisfies $p = 2$ or $p \equiv 1 \pmod 4$.
* **Table I Half-Lengths** (`\label{tab:code-comparison}`, `main.tex` lines 107, 153, 691–736):
  `tableOneDivisors`, `card_tableOneDivisors`, and
  `mem_insert_eightyTwo_tableOneDivisors_iff_exists_dvd_one_add_sq`.

## Source correspondence

* Lemma 4.1 (`main.tex` lines 653–665, `\label{lemma:minoration_norme_reseau}`) ↔
  `le_euclidNormSq_of_mem_gbLattice`, `le_norm_sq_of_mem_gbEuclideanLattice`,
  `sqrt_le_shortestVector_gbEuclideanLattice`.
* Section IV combined code parameters (`main.tex` lines 106, 149, 667) ↔
  `sqrt_le_stdGBCode_mod_minDistance`, `stdGBCode_mod_parameters`.
* Arithmetic characterization (`main.tex` line 670) ↔ `exists_dvd_one_add_sq_iff`.
* Table I (`main.tex` lines 107, 153, 691–736, `\label{tab:code-comparison}`) ↔
  `tableOneDivisors`, `card_tableOneDivisors`,
  `mem_insert_eightyTwo_tableOneDivisors_iff_exists_dvd_one_add_sq`.
-/

public section

namespace Papers.arxiv_2504_18360

open Matrix Polynomial InformationTheory
open PaperLib

/-! ### Section 1: Lemma 4.1 (`\label{lemma:minoration_norme_reseau}`) -/

/-- Expansion of `‖(n u - α v, v)‖² = n² u² - 2 n α u v + (1 + α²) v²`
(`main.tex` Proof of Lemma 4.1, line 663). -/
theorem euclidNormSq_basisLinearComb (n : ℕ) (α u v : ℤ) :
    (euclidNormSq ((n : ℤ) * u - α * v, v) : ℤ) =
      (n : ℤ) ^ 2 * u ^ 2 - 2 * (n : ℤ) * α * u * v + (1 + α ^ 2) * v ^ 2 := by
  rw [natCast_euclidNormSq_int]
  ring

/-- If `(n : ℤ) ∣ 1 + α ^ 2`, then `(n : ℤ)` divides `(euclidNormSq T : ℤ)` for every
`T ∈ gbLattice n α` (`main.tex` Proof of Lemma 4.1, line 663). -/
theorem intCast_dvd_euclidNormSq_of_mem_gbLattice {n : ℕ} {α : ℤ}
    (hdvd : (n : ℤ) ∣ 1 + α ^ 2) {T : ℤ × ℤ} (hT : T ∈ gbLattice n α) :
    (n : ℤ) ∣ (euclidNormSq T : ℤ) := by
  obtain ⟨u, v, rfl⟩ := (mem_gbLattice_iff_exists_basis n α T).mp hT
  obtain ⟨k, hk⟩ := hdvd
  rw [euclidNormSq_basisLinearComb, hk]
  exact ⟨(n : ℤ) * u ^ 2 - 2 * α * u * v + k * v ^ 2, by ring⟩

/-- If `n ∣ 1 + α ^ 2`, then `n ∣ euclidNormSq T` for every `T ∈ gbLattice n α`
(`main.tex` Proof of Lemma 4.1, line 663). -/
theorem dvd_euclidNormSq_of_mem_gbLattice {n α : ℕ}
    (hdvd : n ∣ 1 + α ^ 2) {T : ℤ × ℤ} (hT : T ∈ gbLattice n α) :
    n ∣ euclidNormSq T := by
  rw [← Int.ofNat_dvd]
  refine intCast_dvd_euclidNormSq_of_mem_gbLattice ?_ hT
  exact_mod_cast hdvd

/-- **Lemma 4.1** (`\label{lemma:minoration_norme_reseau}`, `main.tex` lines 653–657, integer form):
Let `0 < α` and let `n` be a factor of `1 + α²`. If `T` is a non-zero element of
`𝕃 := ℤ(n, 0) ⊕ ℤ(-α, 1)`, then `n ≤ ‖T‖²`. -/
theorem le_euclidNormSq_of_mem_gbLattice {n α : ℕ} (hα : 0 < α)
    (hdvd : n ∣ 1 + α ^ 2) {T : ℤ × ℤ} (hT : T ∈ gbLattice n α) (hne : T ≠ 0) :
    n ≤ euclidNormSq T := by
  obtain ⟨k, hk⟩ := dvd_euclidNormSq_of_mem_gbLattice hdvd hT
  have hn : 0 < n := Nat.pos_of_dvd_of_pos hdvd (Nat.add_pos_right 1 (Nat.pow_pos hα))
  have hpos : 0 < n * k := hk ▸ euclidNormSq_pos_iff.mpr hne
  have hk_pos : 0 < k := (Nat.mul_pos_iff_of_pos_left hn).mp hpos
  rw [hk]
  exact Nat.le_mul_of_pos_right n hk_pos

/-- **Lemma 4.1** (`\label{lemma:minoration_norme_reseau}`, `main.tex` lines 653–657, Euclidean
form): if `0 < α` and `n ∣ 1 + α²`, then every non-zero `v ∈ gbEuclideanLattice n α` satisfies
`(n : ℝ) ≤ ‖v‖ ^ 2`. -/
theorem le_norm_sq_of_mem_gbEuclideanLattice {n α : ℕ} (hα : 0 < α)
    (hdvd : n ∣ 1 + α ^ 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ gbEuclideanLattice n (α : ℤ)) (hne : v ≠ 0) :
    (n : ℝ) ≤ ‖v‖ ^ 2 := by
  obtain ⟨T, hT, rfl⟩ := (mem_gbEuclideanLattice_iff n (α : ℤ) v).mp hv
  have hTne : T ≠ 0 := fun h0 ↦ hne (by simp [h0])
  rw [norm_z2ToEuclidean_sq, ← natCast_euclidNormSq_real]
  exact Nat.cast_le.mpr (le_euclidNormSq_of_mem_gbLattice hα hdvd hT hTne)

/-- **Lemma 4.1** (`\label{lemma:minoration_norme_reseau}`, `main.tex` line 658):
Let `0 < α` and let `n` be a factor of `1 + α²`. Then
`√n ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n α)`. -/
theorem sqrt_le_shortestVector_gbEuclideanLattice {n α : ℕ} (hα : 0 < α)
    (hdvd : n ∣ 1 + α ^ 2) :
    Real.sqrt n ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n (α : ℤ)) := by
  have hn : 0 < n := Nat.pos_of_dvd_of_pos hdvd (Nat.add_pos_right 1 (Nat.pow_pos hα))
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  exact sqrt_le_shortestVector_gbEuclideanLattice_of_forall_le_sq
    fun _ hT hne ↦ le_euclidNormSq_of_mem_gbLattice hα hdvd hT hne

/-- When `0 < α` and `n ∣ 1 + α ^ 2`, the lattice `gbEuclideanLattice n (α % n)` associated to
`GB(1 + x, 1 + x^{α mod n}, n)` also satisfies
`√n ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n (α % n))` (`main.tex` line 667). -/
theorem sqrt_le_shortestVector_gbEuclideanLattice_mod {n α : ℕ} (hα : 0 < α)
    (hdvd : n ∣ 1 + α ^ 2) :
    Real.sqrt n ≤ EuclideanLattice.shortestVector (gbEuclideanLattice n ((α % n : ℕ) : ℤ)) := by
  rw [gbEuclideanLattice_natMod]
  exact sqrt_le_shortestVector_gbEuclideanLattice hα hdvd

/-- If `n ∣ 1 + α ^ 2`, then `α` and `n` are coprime (`main.tex` line 667). -/
theorem coprime_of_dvd_one_add_sq {n α : ℕ} (hdvd : n ∣ 1 + α ^ 2) :
    Nat.Coprime α n := by
  rw [Nat.Coprime, ← Nat.dvd_one]
  have hd1 : Nat.gcd α n ∣ 1 + α ^ 2 := dvd_trans (Nat.gcd_dvd_right α n) hdvd
  have hd2 : Nat.gcd α n ∣ α ^ 2 := by
    rw [sq]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left α n) α
  exact (Nat.dvd_add_left hd2).mp hd1

/-- If `1 < n` and `n ∣ 1 + α ^ 2`, then `n` does not divide `α`. -/
theorem not_dvd_of_dvd_one_add_sq {n α : ℕ} (hn : 1 < n) (hdvd : n ∣ 1 + α ^ 2) :
    ¬(n ∣ α) := by
  intro hna
  have h1 : n ∣ 1 := by
    rw [← (coprime_of_dvd_one_add_sq hdvd).gcd_eq_one]
    exact Nat.dvd_gcd hna dvd_rfl
  exact Nat.not_lt.mpr (Nat.le_of_dvd Nat.one_pos h1) hn

/-- If `1 < n` and `n ∣ 1 + α ^ 2`, then `1 ≤ α % n` (`main.tex` line 667). -/
theorem one_le_mod_of_dvd_one_add_sq {n α : ℕ} (hn : 1 < n) (hdvd : n ∣ 1 + α ^ 2) :
    1 ≤ α % n := by
  have hne : α % n ≠ 0 := mt Nat.dvd_of_mod_eq_zero (not_dvd_of_dvd_one_add_sq hn hdvd)
  omega

/-- For `0 < n`, the reduced exponent `α % n` satisfies `α % n ≤ n - 1` (`main.tex` line 667). -/
theorem mod_le_sub_one_of_pos {n α : ℕ} (hn : 0 < n) :
    α % n ≤ n - 1 := by
  have hlt : α % n < n := Nat.mod_lt α hn
  omega

/-! ### Section 2: Section IV Combined Parameter Bound `[|2n, 2, ≥ √n|]` (`main.tex` line 667) -/

/-- When `[NeZero n]`, `1 ≤ α`, and `n ∣ 1 + α ^ 2`, the `2n`-length code
`stdGBCode n (α % n) = GB(1 + x, 1 + x^{α mod n}, n)` has minimum distance at least `√n`
(`main.tex` Section IV, lines 106, 149, 667). -/
theorem sqrt_le_stdGBCode_mod_minDistance {n α : ℕ} [NeZero n]
    (hα : 1 ≤ α) (hdvd : n ∣ 1 + α ^ 2) :
    Real.sqrt n ≤ ((stdGBCode n (α % n)).minDistance : ℝ) := by
  have hn0 : 0 < n := NeZero.pos n
  by_cases hn1 : n = 1
  · subst hn1
    have hpos : 0 < (stdGBCode 1 (α % 1)).minDistance :=
      (stdGBCode 1 (α % 1)).minDistance_pos (by rw [stdGBCode_logicalDim]; omega)
    have h1 : (1 : ℝ) ≤ ((stdGBCode 1 (α % 1)).minDistance : ℝ) := by exact_mod_cast hpos
    simpa using h1
  · have hn : 1 < n := by omega
    have hα1 : 1 ≤ α % n := one_le_mod_of_dvd_one_add_sq hn hdvd
    have hα2 : α % n < n := Nat.mod_lt α hn0
    exact (sqrt_le_shortestVector_gbEuclideanLattice_mod (by omega) hdvd).trans
      (shortestVector_le_stdGBCode_minDistance_of_lt hn hα1 hα2)

/-- Integer squared form of `sqrt_le_stdGBCode_mod_minDistance`: when `[NeZero n]`, `1 ≤ α`, and
`n ∣ 1 + α ^ 2`, `n ≤ d(GB(1 + x, 1 + x^{α mod n}, n)) ^ 2`. -/
theorem le_stdGBCode_mod_minDistance_sq {n α : ℕ} [NeZero n]
    (hα : 1 ≤ α) (hdvd : n ∣ 1 + α ^ 2) :
    n ≤ (stdGBCode n (α % n)).minDistance ^ 2 := by
  have h := sqrt_le_stdGBCode_mod_minDistance hα hdvd
  have hsq := (Real.sqrt_le_iff.mp h).2
  exact_mod_cast hsq

/-- **Section IV Combined Code Parameters `[|2n, 2, ≥ √n|]`**
(`main.tex` Abstract line 106, Introduction line 149, Section IV line 667):
For every `n ≥ 1` (`[NeZero n]`) and `1 ≤ α` with `n ∣ 1 + α ^ 2`, the Generalized Bicycle code
`GB(1 + x, 1 + x^{α mod n}, n)` has length `2n`, dimension `k = 2`, and minimum distance
`d ≥ √n`. -/
theorem stdGBCode_mod_parameters {n α : ℕ} [NeZero n]
    (hα : 1 ≤ α) (hdvd : n ∣ 1 + α ^ 2) :
    Fintype.card (ZMod n ⊕ ZMod n) = 2 * n ∧
      (stdGBCode n (α % n)).logicalDim = 2 ∧
      Real.sqrt n ≤ ((stdGBCode n (α % n)).minDistance : ℝ) :=
  ⟨by rw [Fintype.card_sum, ZMod.card]; omega, stdGBCode_logicalDim n (α % n),
    sqrt_le_stdGBCode_mod_minDistance hα hdvd⟩

/-! ### Section 3: Arithmetic Characterization of Divisors of `1 + α²` (`main.tex` line 670) -/

/-- For `0 < n`, `n` divides `1 + α²` for some positive integer `α ≥ 1` if and only if `-1` has a
square root in `ZMod n` (`main.tex` line 670). -/
theorem exists_dvd_one_add_sq_iff_exists_sq_eq_neg_one {n : ℕ} (hn : 0 < n) :
    (∃ α : ℕ, 1 ≤ α ∧ n ∣ 1 + α ^ 2) ↔ ∃ x : ZMod n, x ^ 2 = -1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  constructor
  · rintro ⟨α, -, hdvd⟩
    refine ⟨(α : ZMod n), ?_⟩
    have h0 : ((1 + α ^ 2 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    linear_combination h0
  · rintro ⟨x, hx⟩
    refine ⟨x.val + n, by omega, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero, hx, add_neg_cancel]

/-- For `0 < n`, `n` divides `1 + α²` for some `α ≥ 1` if and only if `IsSquare (-1 : ZMod n)`. -/
theorem exists_dvd_one_add_sq_iff_isSquare_neg_one {n : ℕ} (hn : 0 < n) :
    (∃ α : ℕ, 1 ≤ α ∧ n ∣ 1 + α ^ 2) ↔ IsSquare (-1 : ZMod n) := by
  rw [exists_dvd_one_add_sq_iff_exists_sq_eq_neg_one hn]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, by rw [← sq, hx]⟩
  · rintro ⟨x, hx⟩; exact ⟨x, by rw [sq, ← hx]⟩

/-- Hensel lifting of a square root of `-1` modulo `p` to modulo `p ^ k` for an odd prime
`p ≡ 1 (mod 4)`. -/
theorem isSquare_neg_one_prime_pow {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (k : ℕ) :
    IsSquare (-1 : ZMod (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨x₀, hx₀⟩ := h1
  have hdvd1 : (p : ℤ) ∣ 1 + (x₀.val : ℤ) ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hx₀, add_neg_cancel]
  have hlift : ∀ j : ℕ, ∃ x : ℤ, (p : ℤ) ^ (j + 1) ∣ 1 + x ^ 2 := by
    intro j
    induction j with
    | zero => exact ⟨x₀.val, by simpa using hdvd1⟩
    | succ j ih =>
      obtain ⟨x, m, hxm⟩ := ih
      have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hnotdvd : ¬((p : ℤ) ∣ 2 * x) := by
        intro hd
        rcases hp_int.dvd_or_dvd hd with h2 | hx
        · have h2' : p ∣ 2 := Int.ofNat_dvd.mp h2
          have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2'
          have hp2 : 2 ≤ p := hp.two_le
          omega
        · have hp_dvd_pow : (p : ℤ) ∣ (p : ℤ) ^ (j + 1) * m :=
            dvd_mul_of_dvd_left (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero j)) m
          rw [← hxm] at hp_dvd_pow
          have hp_dvd_x2 : (p : ℤ) ∣ x ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hx x
          have hp_dvd_one : (p : ℤ) ∣ 1 := (Int.dvd_add_left hp_dvd_x2).mp hp_dvd_pow
          exact hp_int.not_isUnit (isUnit_of_dvd_one hp_dvd_one)
      obtain ⟨u, v, huv⟩ : IsCoprime (2 * x) (p : ℤ) :=
        (hp_int.coprime_iff_not_dvd.mpr hnotdvd).symm
      refine ⟨x - m * u * (p : ℤ) ^ (j + 1), m * v + m ^ 2 * u ^ 2 * (p : ℤ) ^ j, ?_⟩
      have hpow1 : (p : ℤ) ^ (j + 1 + 1) = (p : ℤ) ^ (j + 1) * (p : ℤ) := by rw [pow_succ]
      have hpow2 : ((p : ℤ) ^ (j + 1)) ^ 2 = (p : ℤ) ^ (j + 1) * (p : ℤ) * (p : ℤ) ^ j := by
        rw [sq, pow_succ]; ring
      linear_combination hxm - m * (p : ℤ) ^ (j + 1) * huv + m ^ 2 * u ^ 2 * hpow2 -
        (m * v + m ^ 2 * u ^ 2 * (p : ℤ) ^ j) * hpow1
  rcases k with _ | j
  · rw [pow_zero]; exact ⟨0, Subsingleton.elim _ _⟩
  · obtain ⟨x, hx⟩ := hlift j
    refine ⟨(x : ZMod (p ^ (j + 1))), ?_⟩
    have h0 : ((1 + x ^ 2 : ℤ) : ZMod (p ^ (j + 1))) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast hx)
    push_cast at h0
    linear_combination -h0

/-- For `0 < n`, `-1` is a square in `ZMod n` if and only if `4` does not divide `n` and every
prime factor `p` of `n` satisfies `p = 2` or `p ≡ 1 (mod 4)` (`main.tex` line 670). -/
theorem isSquare_neg_one_iff_not_four_dvd_and_prime_mod_four {n : ℕ} (hn : 0 < n) :
    IsSquare (-1 : ZMod n) ↔ ¬(4 ∣ n) ∧ ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p % 4 = 1 := by
  constructor
  · intro hsq
    refine ⟨?_, ?_⟩
    · intro h4
      have hsq4 : IsSquare (-1 : ZMod 4) := ZMod.isSquare_neg_one_of_dvd h4 hsq
      revert hsq4
      decide
    · intro p hp hpn
      have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, Nat.ne_of_gt hn⟩
      have hne3 : p % 4 ≠ 3 :=
        Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hpmem hsq
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact Or.inl rfl
      · omega
  · induction n using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => intro _; exact ⟨0, Subsingleton.elim _ _⟩
    | prime_pow p k hp hk =>
      rintro ⟨h4, hpr⟩
      rcases hpr p hp (dvd_pow_self p hk.ne') with rfl | hp4
      · have hk1 : k = 1 := by
          by_contra hk1
          have hk2 : 2 ≤ k := by omega
          exact h4 (pow_dvd_pow 2 hk2)
        subst hk1
        exact ⟨1, rfl⟩
      · exact isSquare_neg_one_prime_pow hp hp4 k
    | coprime a b ha hb hab iha ihb =>
      rintro ⟨h4, hpr⟩
      have ha_sq : IsSquare (-1 : ZMod a) :=
        iha (by omega) ⟨fun h ↦ h4 (dvd_mul_of_dvd_left h b),
          fun p hp hpa ↦ hpr p hp (dvd_mul_of_dvd_left hpa b)⟩
      have hb_sq : IsSquare (-1 : ZMod b) :=
        ihb (by omega) ⟨fun h ↦ h4 (dvd_mul_of_dvd_right h a),
          fun p hp hpb ↦ hpr p hp (dvd_mul_of_dvd_right hpb a)⟩
      exact ZMod.isSquare_neg_one_mul hab ha_sq hb_sq

/-- **Arithmetic Characterization of Divisors of `1 + α²`** (`main.tex` Section IV, line 670):
A positive integer `n` divides `1 + α²` for some positive integer `α ≥ 1` if and only if
`4` does not divide `n` and every prime factor `p` of `n` satisfies `p = 2` or `p ≡ 1 (mod 4)`
(equivalently, `n = 2^e ∏ p_i^{ε_i}` with `e ∈ {0, 1}` and primes `p_i ≡ 1 (mod 4)`). -/
theorem exists_dvd_one_add_sq_iff {n : ℕ} (hn : 0 < n) :
    (∃ α : ℕ, 1 ≤ α ∧ n ∣ 1 + α ^ 2) ↔
      ¬(4 ∣ n) ∧ ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p % 4 = 1 :=
  (exists_dvd_one_add_sq_iff_isSquare_neg_one hn).trans
    (isSquare_neg_one_iff_not_four_dvd_and_prime_mod_four hn)

/-! ### Section 4: Table I Half-Lengths (`\label{tab:code-comparison}`) -/

/-- The 21 half-lengths `2 ≤ n < 100` (giving code lengths `2 * n < 200`) listed in the
"Our Codes" column of Table I (`\label{tab:code-comparison}`, `main.tex` lines 107, 153,
691–736). -/
def tableOneDivisors : Finset ℕ :=
  {2, 5, 10, 13, 17, 25, 26, 29, 34, 37, 41, 50, 53, 58, 61, 65, 73, 74, 85, 89, 97}

/-- Table I lists exactly `21` half-lengths `n` with code length `2 * n < 200`
(`main.tex` lines 107, 153: "For code lengths below 200, our analysis yields 21 codes"). -/
@[simp]
theorem card_tableOneDivisors : tableOneDivisors.card = 21 := by
  decide

private def primesModFourEqThreeUnder100 : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83]

private theorem mem_primesModFourEqThreeUnder100_iff_slice1 :
    ∀ p ∈ List.range' 0 25, p ∈ primesModFourEqThreeUnder100 ↔ (p.Prime ∧ p % 4 = 3) := by
  decide

private theorem mem_primesModFourEqThreeUnder100_iff_slice2 :
    ∀ p ∈ List.range' 25 25, p ∈ primesModFourEqThreeUnder100 ↔ (p.Prime ∧ p % 4 = 3) := by
  decide

private theorem mem_primesModFourEqThreeUnder100_iff_slice3 :
    ∀ p ∈ List.range' 50 25, p ∈ primesModFourEqThreeUnder100 ↔ (p.Prime ∧ p % 4 = 3) := by
  decide

private theorem mem_primesModFourEqThreeUnder100_iff_slice4 :
    ∀ p ∈ List.range' 75 25, p ∈ primesModFourEqThreeUnder100 ↔ (p.Prime ∧ p % 4 = 3) := by
  decide

private theorem mem_primesModFourEqThreeUnder100_iff {p : ℕ} (hp : p < 100) :
    p ∈ primesModFourEqThreeUnder100 ↔ (p.Prime ∧ p % 4 = 3) := by
  by_cases h25 : p < 25
  · exact mem_primesModFourEqThreeUnder100_iff_slice1 p
      (List.mem_range'.mpr ⟨p, by omega, by omega⟩)
  · by_cases h50 : p < 50
    · exact mem_primesModFourEqThreeUnder100_iff_slice2 p
        (List.mem_range'.mpr ⟨p - 25, by omega, by omega⟩)
    · by_cases h75 : p < 75
      · exact mem_primesModFourEqThreeUnder100_iff_slice3 p
          (List.mem_range'.mpr ⟨p - 50, by omega, by omega⟩)
      · exact mem_primesModFourEqThreeUnder100_iff_slice4 p
          (List.mem_range'.mpr ⟨p - 75, by omega, by omega⟩)

private def tableOneDivisorsList : List ℕ :=
  [2, 5, 10, 13, 17, 25, 26, 29, 34, 37, 41, 50, 53, 58, 61, 65, 73, 74, 85, 89, 97]

private theorem mem_tableOneDivisors_iff_mem_list (n : ℕ) :
    n ∈ tableOneDivisors ↔ n ∈ tableOneDivisorsList := by
  simp [tableOneDivisors, tableOneDivisorsList]

private theorem mem_cons_eightyTwo_tableOneDivisorsList_slice1 :
    ∀ n ∈ List.range' 2 24,
      (n ∈ (82 :: tableOneDivisorsList) ↔
        (¬(4 ∣ n) ∧ ∀ p ∈ primesModFourEqThreeUnder100, ¬(p ∣ n))) := by
  decide

private theorem mem_cons_eightyTwo_tableOneDivisorsList_slice2 :
    ∀ n ∈ List.range' 26 24,
      (n ∈ (82 :: tableOneDivisorsList) ↔
        (¬(4 ∣ n) ∧ ∀ p ∈ primesModFourEqThreeUnder100, ¬(p ∣ n))) := by
  decide

private theorem mem_cons_eightyTwo_tableOneDivisorsList_slice3 :
    ∀ n ∈ List.range' 50 25,
      (n ∈ (82 :: tableOneDivisorsList) ↔
        (¬(4 ∣ n) ∧ ∀ p ∈ primesModFourEqThreeUnder100, ¬(p ∣ n))) := by
  decide

private theorem mem_cons_eightyTwo_tableOneDivisorsList_slice4 :
    ∀ n ∈ List.range' 75 25,
      (n ∈ (82 :: tableOneDivisorsList) ↔
        (¬(4 ∣ n) ∧ ∀ p ∈ primesModFourEqThreeUnder100, ¬(p ∣ n))) := by
  decide

private theorem mem_cons_eightyTwo_tableOneDivisorsList_iff_bounded {n : ℕ}
    (hn2 : 2 ≤ n) (hn100 : n < 100) :
    n ∈ (82 :: tableOneDivisorsList) ↔
      (¬(4 ∣ n) ∧ ∀ p ∈ primesModFourEqThreeUnder100, ¬(p ∣ n)) := by
  by_cases h26 : n < 26
  · exact mem_cons_eightyTwo_tableOneDivisorsList_slice1 n
      (List.mem_range'.mpr ⟨n - 2, by omega, by omega⟩)
  · by_cases h50 : n < 50
    · exact mem_cons_eightyTwo_tableOneDivisorsList_slice2 n
        (List.mem_range'.mpr ⟨n - 26, by omega, by omega⟩)
    · by_cases h75 : n < 75
      · exact mem_cons_eightyTwo_tableOneDivisorsList_slice3 n
          (List.mem_range'.mpr ⟨n - 50, by omega, by omega⟩)
      · exact mem_cons_eightyTwo_tableOneDivisorsList_slice4 n
          (List.mem_range'.mpr ⟨n - 75, by omega, by omega⟩)

/-- An integer `n` with `2 ≤ n < 100` satisfies `4 ∤ n` and has all prime factors equal to `2`
or congruent to `1` modulo `4` if and only if `n ∈ insert 82 tableOneDivisors`
(`main.tex` line 670 and Table I, lines 691–736; `n = 82 = 2 * 41`, giving code length
`2 * n = 164 < 200` with `82 ∣ 1 + 9 ^ 2`, is the single divisor in `[2, 100)` omitted from
Table I). -/
theorem mem_insert_eightyTwo_tableOneDivisors_iff {n : ℕ} (hn2 : 2 ≤ n) (hn100 : n < 100) :
    n ∈ insert 82 tableOneDivisors ↔ (¬(4 ∣ n) ∧ ∀ p ∈ n.primeFactors, p = 2 ∨ p % 4 = 1) := by
  have hn0 : 0 < n := by omega
  have hmem : n ∈ insert 82 tableOneDivisors ↔ n ∈ (82 :: tableOneDivisorsList) := by
    rw [Finset.mem_insert, List.mem_cons, mem_tableOneDivisors_iff_mem_list]
  rw [hmem, mem_cons_eightyTwo_tableOneDivisorsList_iff_bounded hn2 hn100]
  refine and_congr_right' ⟨fun h p hp ↦ ?_, fun h p hp hdvd ↦ ?_⟩
  · obtain ⟨hpr, hpn, _⟩ := Nat.mem_primeFactors.mp hp
    have hplt : p < 100 := lt_of_le_of_lt (Nat.le_of_dvd hn0 hpn) hn100
    have hnot3 : ¬(p % 4 = 3) := fun h3 ↦
      h p ((mem_primesModFourEqThreeUnder100_iff hplt).mpr ⟨hpr, h3⟩) hpn
    rcases hpr.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · omega
  · have hplt : p < 100 := lt_of_le_of_lt (Nat.le_of_dvd hn0 hdvd) hn100
    obtain ⟨hpr, h3⟩ := (mem_primesModFourEqThreeUnder100_iff hplt).mp hp
    rcases h p (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, Nat.ne_of_gt hn0⟩) with rfl | h1 <;> omega

/-- An integer `n` with `2 ≤ n < 100` divides `1 + α ^ 2` for some `α ≥ 1` if and only if
`n ∈ insert 82 tableOneDivisors` (`main.tex` lines 667–736). -/
theorem mem_insert_eightyTwo_tableOneDivisors_iff_exists_dvd_one_add_sq {n : ℕ}
    (hn2 : 2 ≤ n) (hn100 : n < 100) :
    n ∈ insert 82 tableOneDivisors ↔ ∃ α : ℕ, 1 ≤ α ∧ n ∣ 1 + α ^ 2 := by
  have hn0 : 0 < n := by omega
  rw [mem_insert_eightyTwo_tableOneDivisors_iff hn2 hn100, exists_dvd_one_add_sq_iff hn0]
  refine and_congr_right' (forall_congr' fun p ↦ ?_)
  rw [Nat.mem_primeFactors]
  exact ⟨fun h hp hpn ↦ h ⟨hp, hpn, Nat.ne_of_gt hn0⟩, fun h ⟨hp, hpn, _⟩ ↦ h hp hpn⟩

/-- Every `n ∈ tableOneDivisors` satisfies `2 ≤ n < 100`. -/
theorem bounds_of_mem_tableOneDivisors {n : ℕ} (hn : n ∈ tableOneDivisors) :
    2 ≤ n ∧ n < 100 := by
  revert n; decide

/-- Every `n ∈ tableOneDivisors` satisfies `4 ∤ n` and has all prime factors equal to `2` or
congruent to `1` modulo `4`. -/
theorem not_four_dvd_and_primeFactors_of_mem_tableOneDivisors {n : ℕ}
    (hn : n ∈ tableOneDivisors) :
    ¬(4 ∣ n) ∧ ∀ p ∈ n.primeFactors, p = 2 ∨ p % 4 = 1 := by
  obtain ⟨hn2, hn100⟩ := bounds_of_mem_tableOneDivisors hn
  exact (mem_insert_eightyTwo_tableOneDivisors_iff hn2 hn100).mp (Finset.mem_insert_of_mem hn)

/-- Every `n ∈ tableOneDivisors` divides `1 + α ^ 2` for some positive integer `α ≥ 1`. -/
theorem exists_dvd_one_add_sq_of_mem_tableOneDivisors {n : ℕ} (hn : n ∈ tableOneDivisors) :
    ∃ α : ℕ, 1 ≤ α ∧ n ∣ 1 + α ^ 2 := by
  obtain ⟨hn2, hn100⟩ := bounds_of_mem_tableOneDivisors hn
  exact (mem_insert_eightyTwo_tableOneDivisors_iff_exists_dvd_one_add_sq hn2 hn100).mp
    (Finset.mem_insert_of_mem hn)

/-- For `2 ≤ n < 100` with `n ≠ 82`, `n ∈ tableOneDivisors` if and only if `4 ∤ n` and every
prime factor `p` of `n` satisfies `p = 2` or `p ≡ 1 (mod 4)`
(`main.tex` line 670 and Table I, lines 691–736). -/
theorem mem_tableOneDivisors_iff {n : ℕ} (hn2 : 2 ≤ n) (hn100 : n < 100) (hne : n ≠ 82) :
    n ∈ tableOneDivisors ↔ (¬(4 ∣ n) ∧ ∀ p ∈ n.primeFactors, p = 2 ∨ p % 4 = 1) := by
  rw [← mem_insert_eightyTwo_tableOneDivisors_iff hn2 hn100, Finset.mem_insert,
    or_iff_right hne]

/-- For `2 ≤ n < 100` with `n ≠ 82`, `n ∈ tableOneDivisors` if and only if `n` divides
`1 + α ^ 2` for some positive integer `α ≥ 1` (`main.tex` lines 667–736). -/
theorem mem_tableOneDivisors_iff_exists_dvd_one_add_sq {n : ℕ}
    (hn2 : 2 ≤ n) (hn100 : n < 100) (hne : n ≠ 82) :
    n ∈ tableOneDivisors ↔ ∃ α : ℕ, 1 ≤ α ∧ n ∣ 1 + α ^ 2 := by
  rw [← mem_insert_eightyTwo_tableOneDivisors_iff_exists_dvd_one_add_sq hn2 hn100,
    Finset.mem_insert, or_iff_right hne]

end Papers.arxiv_2504_18360
