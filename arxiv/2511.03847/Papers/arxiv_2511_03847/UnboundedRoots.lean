module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2511_03847.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Unbounded Real and Imaginary Parts of Complex Zeros of Stern Polynomials

Section 6 (*Comments and Future Work*) of David Altizio, *Zeros of Stern polynomials in the complex
plane* (`arXiv:2511.03847v1`).

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.sternAlphaSeq`,
  `Papers.arxiv_2511_03847.sternPoly_sternAlphaSeq_add_two`,
  `Papers.arxiv_2511_03847.sternPoly_sternAlphaSeq_cassini`,
  `Papers.arxiv_2511_03847.natDegree_sternPoly_sternAlphaSeq`: the Jacobsthal index sequence
  $\alpha_n = \frac{1}{3}(2^n - (-1)^n)$, the three-term recurrence
  $S_{\alpha_{n+2}}(\lambda) = S_{\alpha_{n+1}}(\lambda) + \lambda S_{\alpha_n}(\lambda)$, the
  Cassini identity $S_{\alpha_n}(\lambda) S_{\alpha_{n+2}}(\lambda) -
  S_{\alpha_{n+1}}(\lambda)^2 = -(-\lambda)^n$, and the exact degree $\lfloor (n - 1) / 2 \rfloor$.
* `Papers.arxiv_2511_03847.eval_neg_one_fourth_inv_cos_sq_sternPoly_sternAlphaSeq`,
  `Papers.arxiv_2511_03847.isRoot_sternPoly_sternAlphaSeq_iff`: trigonometric evaluation at
  $-\frac{1}{4}\sec^2\theta$ and the Dilcher–Kidwai–Tomkins root characterization of
  $S_{\alpha_n}(\lambda)$ as $\{-\frac{1}{4}\sec^2(j\pi/n) : 1 \le j \le \lfloor (n-1)/2 \rfloor\}$.
* `Papers.arxiv_2511_03847.neg_one_fourth_notMem_oddRootSet`,
  `Papers.arxiv_2511_03847.not_oddRootSet_subset_closure_neg_ray`,
  `Papers.arxiv_2511_03847.neg_ray_subset_closure_oddRootSet`,
  `Papers.arxiv_2511_03847.closure_real_oddRootSet_inter_Iic`,
  `Papers.arxiv_2511_03847.not_bddBelow_re_oddRootSet`: endpoint exclusion and non-real root
  witnesses for the literal density phrasing, the sharp density of odd Stern roots in
  $(-\infty, -1/4]$, and unboundedness below of $\{\mathrm{Re}\,w : w \in \mathcal{S}\}$.
* `Papers.arxiv_2511_03847.sternTSeq`,
  `Papers.arxiv_2511_03847.sternPoly_sternTSeq_eq_mul_add`,
  `Papers.arxiv_2511_03847.sternPoly_sternTSeq_eq`,
  `Papers.arxiv_2511_03847.eval_neg_div_sq_sternTSeq`: the index sequence
  $t_n = \frac{1}{3}(4^{n+1} + (-2)^n + 1)$, the closed polynomial identity
  $S_{t_n}(\lambda) = (1 + \lambda) S_{\alpha_{n+1}}(\lambda)^2 - (-\lambda)^n$, and its rational
  parametrization at $\lambda = -w / (w + 1)^2$.
* `Papers.arxiv_2511_03847.exists_isRoot_sternPoly_sternTSeq_tendsto_im_atTop`,
  `Papers.arxiv_2511_03847.not_bddAbove_im_oddRootSet`,
  `Papers.arxiv_2511_03847.not_bddBelow_im_oddRootSet`: existence via Rouché's theorem of roots
  $z_n \in \mathbb{C}$ of $S_{t_n}(\lambda)$ satisfying $\mathrm{Im}\,z_n \to +\infty$ as
  $n \to \infty$, and unboundedness of $\{\mathrm{Im}\,w : w \in \mathcal{S}\}$.

## Source correspondence

* Section 6 (`arXiv:2511.03847v1`, unlabelled first theorem citing Proposition 3.3 of
  Dilcher–Kidwai–Tomkins 2017, lines 1090–1096): `Papers.arxiv_2511_03847.sternAlphaSeq`,
  `Papers.arxiv_2511_03847.isRoot_sternPoly_sternAlphaSeq_iff`,
  `Papers.arxiv_2511_03847.neg_ray_subset_closure_oddRootSet`,
  `Papers.arxiv_2511_03847.closure_real_oddRootSet_inter_Iic`,
  `Papers.arxiv_2511_03847.not_bddBelow_re_oddRootSet`.
* Section 6 (`arXiv:2511.03847v1`, unlabelled second theorem on $S_{t_n}(\lambda)$, lines
  1100–1106): `Papers.arxiv_2511_03847.sternTSeq`,
  `Papers.arxiv_2511_03847.sternPoly_sternTSeq_eq`,
  `Papers.arxiv_2511_03847.exists_isRoot_sternPoly_sternTSeq_tendsto_im_atTop`,
  `Papers.arxiv_2511_03847.not_bddAbove_im_oddRootSet`.

## Formalization Notes

* Section 6 (`arXiv:2511.03847v1`, line 1095): the sentence following the root formula for
  $S_{\alpha_n}(\lambda)$ writes *"Consequently, the interval $(-\infty, -\frac{1}{4}]$ is dense in
  $\mathcal{S}$"*, transposing the subset and ambient space in Corollary 3.4 of
  Dilcher–Kidwai–Tomkins (2017). Literally, $-\frac{1}{4} \notin \mathcal{S}$ because every
  $z \in \mathcal{S}$ satisfies $|z| > \frac{1}{4}$
  (`Papers.arxiv_2511_03847.neg_one_fourth_notMem_oddRootSet`), and $\mathcal{S} \not\subseteq
  \overline{(-\infty, -\frac{1}{4}]}$ because $\mathcal{S}$ contains non-real roots such as the
  primitive cube roots of unity from $S_7(\lambda) = 1 + \lambda + \lambda^2$
  (`Papers.arxiv_2511_03847.not_oddRootSet_subset_closure_neg_ray`). The intended mathematical
  conclusion, that $\mathcal{S} \cap (-\infty, -\frac{1}{4})$ is dense in $(-\infty, -\frac{1}{4}]$,
  is proved in `Papers.arxiv_2511_03847.neg_ray_subset_closure_oddRootSet` and
  `Papers.arxiv_2511_03847.closure_real_oddRootSet_inter_Iic`.
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

open Polynomial

/-! ### 1. Jacobsthal indices $\alpha_n$ and the Fibonacci-like recurrence of $S_{\alpha_n}$ -/

/-- The Jacobsthal index sequence $\alpha_n = \frac{1}{3}(2^n - (-1)^n) \in \mathbb{N}$, defined by
$(2^n - 1) / 3$ for even $n$ and $(2^n + 1) / 3$ for odd $n$. -/
def sternAlphaSeq (n : ℕ) : ℕ :=
  if Even n then (2 ^ n - 1) / 3 else (2 ^ n + 1) / 3

theorem sternAlphaSeq_def (n : ℕ) :
    sternAlphaSeq n = if Even n then (2 ^ n - 1) / 3 else (2 ^ n + 1) / 3 := rfl

@[simp, grind =] theorem sternAlphaSeq_zero : sternAlphaSeq 0 = 0 := by decide
@[simp, grind =] theorem sternAlphaSeq_one : sternAlphaSeq 1 = 1 := by decide
@[simp, grind =] theorem sternAlphaSeq_two : sternAlphaSeq 2 = 1 := by decide
/-- Value $\alpha_3 = 3$ of the Jacobsthal index sequence. -/
theorem sternAlphaSeq_three : sternAlphaSeq 3 = 3 := by decide

private lemma three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    exact ⟨4 * m + 1, by rw [pow_succ']; omega⟩

/-- Closed integer identity $3 \alpha_n = 2^n - (-1)^n$ for every $n \in \mathbb{N}$. -/
theorem cast_sternAlphaSeq_int (n : ℕ) :
    3 * (sternAlphaSeq n : ℤ) = (2 : ℤ) ^ n - (-1 : ℤ) ^ n := by
  rw [sternAlphaSeq_def]
  rcases Nat.even_or_odd n with hn | hn
  · simp only [hn, ↓reduceIte]
    rcases hn with ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := three_dvd_four_pow_sub_one k
    have h4 : 2 ^ (k + k) = 4 ^ k := by rw [← two_mul, pow_mul]; norm_num
    have hpos4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hdiv : (2 ^ (k + k) - 1) / 3 = m := by omega
    rw [hdiv, Even.neg_one_pow ⟨k, rfl⟩]
    have hm' : (4 : ℤ) ^ k - 1 = 3 * (m : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hm
      rwa [Nat.cast_sub hpos4, Nat.cast_pow, Nat.cast_mul] at this
    have h4' : (2 : ℤ) ^ (k + k) = (4 : ℤ) ^ k := by exact_mod_cast h4
    linarith
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    simp only [hne, ↓reduceIte]
    rcases hn with ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := three_dvd_four_pow_sub_one k
    have hp : 2 ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ', pow_mul]; norm_num
    have hpos4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hdiv : (2 ^ (2 * k + 1) + 1) / 3 = 2 * m + 1 := by omega
    rw [hdiv, Odd.neg_one_pow ⟨k, rfl⟩]
    have hm' : (4 : ℤ) ^ k - 1 = 3 * (m : ℤ) := by
      have := congrArg (Nat.cast : ℕ → ℤ) hm
      rwa [Nat.cast_sub hpos4, Nat.cast_pow, Nat.cast_mul] at this
    have hp' : (2 : ℤ) ^ (2 * k + 1) = 2 * (4 : ℤ) ^ k := by exact_mod_cast hp
    push_cast; linarith

/-- Closed real formula $\alpha_n = \frac{1}{3}(2^n - (-1)^n)$ for every $n \in \mathbb{N}$. -/
theorem cast_sternAlphaSeq_real (n : ℕ) :
    (sternAlphaSeq n : ℝ) = ((2 : ℝ) ^ n - (-1 : ℝ) ^ n) / 3 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (cast_sternAlphaSeq_int n)
  push_cast at h; linarith

/-- Jacobsthal recurrence $\alpha_{n+2} = \alpha_{n+1} + 2 \alpha_n$ for every $n \in \mathbb{N}$.
-/
theorem sternAlphaSeq_add_two (n : ℕ) :
    sternAlphaSeq (n + 2) = sternAlphaSeq (n + 1) + 2 * sternAlphaSeq n := by
  suffices 3 * (sternAlphaSeq (n + 2) : ℤ) =
      3 * ((sternAlphaSeq (n + 1) + 2 * sternAlphaSeq n : ℕ) : ℤ) by omega
  push_cast
  have h0 := cast_sternAlphaSeq_int n
  have h1 := cast_sternAlphaSeq_int (n + 1)
  have h2 := cast_sternAlphaSeq_int (n + 2)
  rw [pow_add, pow_add] at h2; rw [pow_succ, pow_succ] at h1; linarith

/-- For every $n \ge 1$, the Jacobsthal index $\alpha_n$ is odd. -/
theorem odd_sternAlphaSeq {n : ℕ} (hn : 1 ≤ n) : Odd (sternAlphaSeq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih (by omega)
    rw [show m + 1 + 1 = m + 2 by omega, sternAlphaSeq_add_two]
    exact ⟨q + sternAlphaSeq m, by omega⟩

/-- For every $n \ge 1$, $\alpha_n \neq 0$. -/
theorem sternAlphaSeq_ne_zero {n : ℕ} (hn : 1 ≤ n) : sternAlphaSeq n ≠ 0 :=
  (Odd.pos (odd_sternAlphaSeq hn)).ne'

private lemma sternAlphaSeq_step_identities (m : ℕ) :
    sternAlphaSeq (2 * m + 1) = 2 * sternAlphaSeq (2 * m) + 1 ∧
      sternAlphaSeq (2 * m + 2) = 2 * (2 * sternAlphaSeq (2 * m)) + 1 ∧
      sternAlphaSeq (2 * m + 2) + 1 = 2 * sternAlphaSeq (2 * m + 1) := by
  have h0 := cast_sternAlphaSeq_int (2 * m)
  have h1 := cast_sternAlphaSeq_int (2 * m + 1)
  have h2 := cast_sternAlphaSeq_int (2 * m + 2)
  rw [Even.neg_one_pow ⟨m, by omega⟩] at h0
  rw [Odd.neg_one_pow ⟨m, rfl⟩, pow_succ] at h1
  rw [Even.neg_one_pow ⟨m + 1, by omega⟩, pow_add] at h2
  refine ⟨?_, ?_, ?_⟩
  · suffices 3 * (sternAlphaSeq (2 * m + 1) : ℤ) =
        3 * ((2 * sternAlphaSeq (2 * m) + 1 : ℕ) : ℤ) by omega
    push_cast; linarith
  · suffices 3 * (sternAlphaSeq (2 * m + 2) : ℤ) =
        3 * ((2 * (2 * sternAlphaSeq (2 * m)) + 1 : ℕ) : ℤ) by omega
    push_cast; linarith
  · suffices 3 * ((sternAlphaSeq (2 * m + 2) + 1 : ℕ) : ℤ) =
        3 * ((2 * sternAlphaSeq (2 * m + 1) : ℕ) : ℤ) by omega
    push_cast; linarith

/-- Three-term Stern polynomial recurrence along Jacobsthal indices: for every $n \in \mathbb{N}$
and semiring `R`,
$S_{\alpha_{n+2}}(\lambda) = S_{\alpha_{n+1}}(\lambda) + \lambda S_{\alpha_n}(\lambda)$. -/
theorem sternPoly_sternAlphaSeq_add_two {R : Type*} [Semiring R] (n : ℕ) :
    sternPoly R (sternAlphaSeq (n + 2)) =
      sternPoly R (sternAlphaSeq (n + 1)) + X * sternPoly R (sternAlphaSeq n) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · obtain ⟨h1, h2, _⟩ := sternAlphaSeq_step_identities m
    rw [h2, sternPoly_two_mul_add_one, ← h1, sternPoly_two_mul, add_comm]
  · obtain ⟨h3, _⟩ := sternAlphaSeq_step_identities (m + 1)
    obtain ⟨_, _, h2⟩ := sternAlphaSeq_step_identities m
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by omega,
      h3, sternPoly_two_mul_add_one, show 2 * (m + 1) = 2 * m + 2 by omega, h2, sternPoly_two_mul]

/-- Pointwise evaluation $S_{\alpha_{n+2}}(x) = S_{\alpha_{n+1}}(x) + x S_{\alpha_n}(x)$ over any
commutative semiring `R`. -/
theorem eval_sternPoly_sternAlphaSeq_add_two {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    eval x (sternPoly R (sternAlphaSeq (n + 2))) =
      eval x (sternPoly R (sternAlphaSeq (n + 1))) +
        x * eval x (sternPoly R (sternAlphaSeq n)) := by
  rw [sternPoly_sternAlphaSeq_add_two, eval_add, eval_mul, eval_X]

/-- Cassini identity for Stern polynomials at Jacobsthal indices: over any commutative ring `R`,
$S_{\alpha_n}(\lambda) S_{\alpha_{n+2}}(\lambda) - S_{\alpha_{n+1}}(\lambda)^2 = -(-\lambda)^n$. -/
theorem sternPoly_sternAlphaSeq_cassini {R : Type*} [CommRing R] (n : ℕ) :
    sternPoly R (sternAlphaSeq n) * sternPoly R (sternAlphaSeq (n + 2)) -
        sternPoly R (sternAlphaSeq (n + 1)) ^ 2 =
      -(-X) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := sternPoly_sternAlphaSeq_add_two (R := R) n
    have h3 := sternPoly_sternAlphaSeq_add_two (R := R) (n + 1)
    rw [h3, show n + 1 + 1 = n + 2 by omega, pow_succ]
    linear_combination (-X) * ih - sternPoly R (sternAlphaSeq (n + 2)) * h2

private lemma natDegree_and_coeff_sternPoly_sternAlphaSeq_nat (k : ℕ) :
    ((sternPoly ℕ (sternAlphaSeq (2 * k + 1))).natDegree ≤ k ∧
      (sternPoly ℕ (sternAlphaSeq (2 * k + 1))).coeff k = 1) ∧
    ((sternPoly ℕ (sternAlphaSeq (2 * k + 2))).natDegree ≤ k ∧
      (sternPoly ℕ (sternAlphaSeq (2 * k + 2))).coeff k = k + 1) := by
  have hX : ∀ p : Polynomial ℕ, (X * p).natDegree ≤ p.natDegree + 1 := fun p ↦ by
    simpa [natDegree_X, add_comm] using natDegree_mul_le (p := (X : Polynomial ℕ)) (q := p)
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨⟨hd1, hc1⟩, ⟨hd2, hc2⟩⟩ := ih
    have h_odd : (sternPoly ℕ (sternAlphaSeq (2 * (k + 1) + 1))).natDegree ≤ k + 1 ∧
        (sternPoly ℕ (sternAlphaSeq (2 * (k + 1) + 1))).coeff (k + 1) = 1 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, sternPoly_sternAlphaSeq_add_two,
        show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      refine ⟨natDegree_add_le_of_degree_le (by omega) ((hX _).trans (by omega)), ?_⟩
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), coeff_X_mul, hc1, zero_add]
    refine ⟨h_odd, ?_⟩
    rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, sternPoly_sternAlphaSeq_add_two,
      show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by omega]
    refine ⟨natDegree_add_le_of_degree_le h_odd.1 ((hX _).trans (by omega)), ?_⟩
    rw [coeff_add, h_odd.2, coeff_X_mul, hc2]; omega

/-- Over any characteristic-zero semiring `R`, $S_{\alpha_n}(\lambda)$ ($n \ge 1$) has degree
$\lfloor (n - 1) / 2 \rfloor$. -/
theorem natDegree_sternPoly_sternAlphaSeq {R : Type*} [Semiring R] [CharZero R] {n : ℕ}
    (hn : 1 ≤ n) :
    (sternPoly R (sternAlphaSeq n)).natDegree = (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← map_sternPoly (Nat.castRingHom R)]
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · obtain ⟨⟨hd1, hc1⟩, _⟩ := natDegree_and_coeff_sternPoly_sternAlphaSeq_nat k
    rw [show (2 * k + 1 - 1) / 2 = k by omega]
    refine le_antisymm (natDegree_map_le.trans hd1) (le_natDegree_of_ne_zero ?_)
    rw [coeff_map, hc1, map_one]; exact one_ne_zero
  · obtain ⟨_, ⟨hd2, hc2⟩⟩ := natDegree_and_coeff_sternPoly_sternAlphaSeq_nat k
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, show (2 * k + 2 - 1) / 2 = k by omega]
    refine le_antisymm (natDegree_map_le.trans hd2) (le_natDegree_of_ne_zero ?_)
    rw [coeff_map, hc2, Nat.coe_castRingHom]; exact Nat.cast_ne_zero.mpr (by omega)

/-! ### 2. Exact roots of $S_{\alpha_n}(\lambda)$ and density in $(-\infty, -1/4]$ -/

private lemma eval_ofReal_sternPoly (x : ℝ) (n : ℕ) :
    eval (x : ℂ) (sternPoly ℂ n) = ((eval x (sternPoly ℝ n) : ℝ) : ℂ) := by
  rw [← map_sternPoly Complex.ofRealHom n, eval_map]
  exact eval₂_hom Complex.ofRealHom x

private lemma eval_neg_one_fourth_inv_cos_sq_real {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    eval (-(1 / 4) * (Real.cos θ)⁻¹ ^ 2) (sternPoly ℝ (sternAlphaSeq n)) =
      Real.sin (n * θ) / ((2 * Real.cos θ) ^ (n - 1) * Real.sin θ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp [hsin]
    · change eval _ (sternPoly ℝ (sternAlphaSeq 2)) =
        Real.sin (((2 : ℕ) : ℝ) * θ) / ((2 * Real.cos θ) ^ 1 * Real.sin θ)
      rw [sternAlphaSeq_two, sternPoly_one, eval_one, pow_one, Nat.cast_ofNat, Real.sin_two_mul]
      field_simp [hcos, hsin]
    · have ih0 := ih m (by omega) (by omega)
      have ih1 := ih (m + 1) (by omega) (by omega)
      rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, eval_sternPoly_sternAlphaSeq_add_two]
      rw [show m + 1 + 1 = m + 2 by omega] at ih1 ⊢
      rw [ih1, ih0, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
        show (m + 1 + 2) - 1 = m + 2 by omega, show (m + 1) + 2 = m + 3 by omega]
      have hd : (2 * Real.cos θ) ^ (m + 2) * Real.sin θ ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero hcos)) hsin
      rw [eq_div_iff hd]
      have ha : ((m + 3 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have hb : ((m + 1 : ℕ) : ℝ) * θ = ((m + 2 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [ha, hb, Real.sin_add, Real.sin_sub]
      field_simp [hcos, hsin]; ring

/-- Trigonometric evaluation of $S_{\alpha_n}(-\frac{1}{4}\sec^2\theta)$ in $\mathbb{C}$ for every
$n \ge 1$ and $\theta \in \mathbb{R}$ with $\cos\theta \neq 0$ and $\sin\theta \neq 0$. -/
theorem eval_neg_one_fourth_inv_cos_sq_sternPoly_sternAlphaSeq {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hsin : Real.sin θ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    eval ((-(1 / 4) * (Real.cos θ)⁻¹ ^ 2 : ℝ) : ℂ) (sternPoly ℂ (sternAlphaSeq n)) =
      ((Real.sin (n * θ) / ((2 * Real.cos θ) ^ (n - 1) * Real.sin θ) : ℝ) : ℂ) := by
  rw [eval_ofReal_sternPoly, eval_neg_one_fourth_inv_cos_sq_real hcos hsin hn]

private lemma angle_bounds_of_mem_Icc {n j : ℕ} (hj : j ∈ Finset.Icc 1 ((n - 1) / 2)) :
    0 < (j : ℝ) * Real.pi / n ∧ (j : ℝ) * Real.pi / n < Real.pi / 2 := by
  rw [Finset.mem_Icc] at hj
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj.1
  refine ⟨div_pos (mul_pos hj_pos Real.pi_pos) hn_pos, ?_⟩
  rw [div_lt_div_iff₀ hn_pos two_pos]
  have hlt : 2 * (j : ℝ) < n := by exact_mod_cast (by omega : 2 * j < n)
  nlinarith [Real.pi_pos]

private lemma isRoot_sternAlphaSeq_of_mem_Icc {n j : ℕ} (hn : 1 ≤ n)
    (hj : j ∈ Finset.Icc 1 ((n - 1) / 2)) :
    IsRoot (sternPoly ℂ (sternAlphaSeq n))
      ((-(1 / 4) * (Real.cos (j * Real.pi / n))⁻¹ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hpos, hlt⟩ := angle_bounds_of_mem_Icc hj
  set θ : ℝ := (j : ℝ) * Real.pi / n
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])
  rw [IsRoot.def, eval_neg_one_fourth_inv_cos_sq_sternPoly_sternAlphaSeq hcos.ne' hsin.ne' hn]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hmul : (n : ℝ) * θ = (j : ℤ) * Real.pi := by simp [θ, mul_div_cancel₀ _ hn_ne]
  rw [hmul, Real.sin_int_mul_pi, zero_div, Complex.ofReal_zero]

/-- Exact characterization of the complex roots of $S_{\alpha_n}(\lambda)$ ($n \ge 1$): the roots
are precisely the $\lfloor (n - 1) / 2 \rfloor$ negative real numbers
$-\frac{1}{4}\sec^2(j\pi / n)$ for $1 \le j \le \lfloor (n - 1) / 2 \rfloor$. -/
theorem isRoot_sternPoly_sternAlphaSeq_iff {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    IsRoot (sternPoly ℂ (sternAlphaSeq n)) z ↔
      ∃ j ∈ Finset.Icc 1 ((n - 1) / 2),
        z = ((-(1 / 4) * (Real.cos (j * Real.pi / n))⁻¹ ^ 2 : ℝ) : ℂ) := by
  refine ⟨fun hz ↦ ?_, by rintro ⟨j, hj, rfl⟩; exact isRoot_sternAlphaSeq_of_mem_Icc hn hj⟩
  let d := (n - 1) / 2
  let f : ℕ → ℂ := fun j ↦ ((-(1 / 4) * (Real.cos (j * Real.pi / n))⁻¹ ^ 2 : ℝ) : ℂ)
  let P := sternPoly ℂ (sternAlphaSeq n)
  have hP_ne : P ≠ 0 := sternPoly_ne_zero (sternAlphaSeq_ne_zero hn)
  have hinj : Set.InjOn f (Finset.Icc 1 d) := by
    intro j₁ hj₁ j₂ hj₂ hfj
    rw [Finset.mem_coe] at hj₁ hj₂
    obtain ⟨hpos₁, hlt₁⟩ := angle_bounds_of_mem_Icc hj₁
    obtain ⟨hpos₂, hlt₂⟩ := angle_bounds_of_mem_Icc hj₂
    set θ₁ : ℝ := (j₁ : ℝ) * Real.pi / n
    set θ₂ : ℝ := (j₂ : ℝ) * Real.pi / n
    have hcos₁ : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt₁⟩
    have hcos₂ : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt₂⟩
    have hreal := Complex.ofReal_injective hfj
    have hinv : (Real.cos θ₁)⁻¹ = (Real.cos θ₂)⁻¹ :=
      (sq_eq_sq₀ (inv_nonneg.mpr hcos₁.le) (inv_nonneg.mpr hcos₂.le)).mp (by linarith)
    have hθ : θ₁ = θ₂ := Real.strictAntiOn_cos.injOn
      ⟨hpos₁.le, by linarith [Real.pi_pos]⟩ ⟨hpos₂.le, by linarith [Real.pi_pos]⟩ (inv_inj.mp hinv)
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hj_eq : (j₁ : ℝ) * Real.pi = (j₂ : ℝ) * Real.pi := by
      simpa [θ₁, θ₂, div_mul_cancel₀ _ hn_ne] using congrArg (· * (n : ℝ)) hθ
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero hj_eq
  have hsub : (Finset.Icc 1 d).image f ⊆ P.roots.toFinset := fun w hw ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr (isRoot_sternAlphaSeq_of_mem_Icc hn hj))
  have hcard_img : ((Finset.Icc 1 d).image f).card = d := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
  have hcard_roots : P.roots.toFinset.card ≤ d :=
    (Multiset.toFinset_card_le P.roots).trans
      ((Polynomial.card_roots' P).trans_eq (natDegree_sternPoly_sternAlphaSeq hn))
  have heq : (Finset.Icc 1 d).image f = P.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hz_mem : z ∈ (Finset.Icc 1 d).image f :=
    heq.symm ▸ Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr hz)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz_mem
  exact ⟨j, hj, rfl⟩

/-- Every complex root of $S_{\alpha_n}(\lambda)$ ($n \ge 1$) is a real number strictly less than
$-1/4$. -/
theorem re_lt_neg_one_fourth_of_isRoot_sternPoly_sternAlphaSeq {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : IsRoot (sternPoly ℂ (sternAlphaSeq n)) z) :
    z.im = 0 ∧ z.re < -(1 / 4 : ℝ) := by
  obtain ⟨j, hj, rfl⟩ := (isRoot_sternPoly_sternAlphaSeq_iff hn z).mp hz
  obtain ⟨hpos, hlt⟩ := angle_bounds_of_mem_Icc hj
  set θ : ℝ := (j : ℝ) * Real.pi / n
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt⟩
  have hcos_lt : Real.cos θ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, by linarith [Real.pi_pos]⟩ hpos
  have h1lt : 1 < (Real.cos θ)⁻¹ := (one_lt_inv₀ hcos_pos).mpr hcos_lt
  have hsq : 1 < (Real.cos θ)⁻¹ ^ 2 := by nlinarith
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; linarith⟩

/-- Endpoint exclusion counterexample: $-1/4 \notin \mathcal{S}$, since every $z \in \mathcal{S}$
satisfies $|z| > 1/4$. -/
theorem neg_one_fourth_notMem_oddRootSet : ((-(1 / 4 : ℝ)) : ℂ) ∉ oddRootSet := by
  intro hmem
  have hlt := one_fourth_lt_norm_of_mem_oddRootSet hmem
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at hlt
  norm_num at hlt

/-- Non-real root counterexample to $\mathcal{S} \subseteq \overline{(-\infty, -1/4]}$: the root
$\omega = -\frac{1}{2} + \frac{\sqrt{3}}{2} i$ of $S_7(\lambda) = 1 + \lambda + \lambda^2$ lies in
$\mathcal{S}$ but not in the closure of $(-\infty, -1/4] \subseteq \mathbb{C}$. -/
theorem not_oddRootSet_subset_closure_neg_ray :
    ¬ oddRootSet ⊆ closure (Complex.ofReal '' Set.Iic (-(1 / 4 : ℝ))) := by
  intro hsub
  let ω : ℂ := -(1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hω_mem : ω ∈ oddRootSet := by
    refine mem_oddRootSet_iff.mpr ⟨7, by decide, ?_⟩
    rw [sternPoly_seven, eval_add, eval_add, eval_one, eval_X, eval_X_pow]
    have hsq3 : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    calc (1 : ℂ) + ω + ω ^ 2
        = (3 + ((Real.sqrt 3 : ℂ)) ^ 2 * Complex.I ^ 2) / 4 := by simp only [ω]; push_cast; ring
      _ = 0 := by rw [hsq3, Complex.I_sq]; norm_num
  have hclos_sub : closure (Complex.ofReal '' Set.Iic (-(1 / 4 : ℝ))) ⊆ {z : ℂ | z.im = 0} :=
    closure_minimal (by rintro _ ⟨x, _, rfl⟩; exact Complex.ofReal_im x)
      (isClosed_eq Complex.continuous_im continuous_const)
  have him0 : ω.im = 0 := hclos_sub (hsub hω_mem)
  have him_val : ω.im = Real.sqrt 3 / 2 := by simp [ω]
  have hpos : 0 < Real.sqrt 3 / 2 := by positivity
  linarith

private lemma sternAlphaRoot_mem_real_oddRootSet {n j : ℕ} (hn : 3 ≤ n)
    (hj : j ∈ Finset.Icc 1 ((n - 1) / 2)) :
    -(1 / 4 : ℝ) * (Real.cos (j * Real.pi / n))⁻¹ ^ 2 ∈
      {y : ℝ | (y : ℂ) ∈ oddRootSet ∧ y < -(1 / 4 : ℝ)} := by
  have hn1 : 1 ≤ n := by omega
  have hroot := isRoot_sternAlphaSeq_of_mem_Icc hn1 hj
  have hlt := (re_lt_neg_one_fourth_of_isRoot_sternPoly_sternAlphaSeq hn1 hroot).2
  rw [Complex.ofReal_re] at hlt
  exact ⟨mem_oddRootSet_iff.mpr ⟨sternAlphaSeq n, odd_sternAlphaSeq hn1, hroot⟩, hlt⟩

private lemma Iic_subset_closure_real_oddRootSet_inter_Iio :
    Set.Iic (-(1 / 4 : ℝ)) ⊆ closure {y : ℝ | (y : ℂ) ∈ oddRootSet ∧ y < -(1 / 4 : ℝ)} := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Iic.mp hx) with rfl | hlt
  · let r : ℕ → ℝ := fun n ↦ -(1 / 4 : ℝ) * (Real.cos (((1 : ℕ) : ℝ) * Real.pi / n))⁻¹ ^ 2
    have htend_arg : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℕ) : ℝ) * Real.pi / n)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have htend_cos : Filter.Tendsto (fun n : ℕ ↦ Real.cos (((1 : ℕ) : ℝ) * Real.pi / n))
        Filter.atTop (nhds 1) := by
      rw [← Real.cos_zero]
      exact (Real.continuous_cos.tendsto 0).comp htend_arg
    have htend : Filter.Tendsto r Filter.atTop (nhds (-(1 / 4 : ℝ))) := by
      simpa [r] using ((htend_cos.inv₀ one_ne_zero).pow 2).const_mul (-(1 / 4 : ℝ))
    refine mem_closure_of_tendsto htend (Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩)
    exact sternAlphaRoot_mem_real_oddRootSet hn (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · have hsqrt_gt : 1 / 2 < Real.sqrt (-x) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
    set c : ℝ := (2 * Real.sqrt (-x))⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (by linarith)
    have hc_lt_one : c < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    set θ₀ : ℝ := Real.arccos c
    have hθ_pos : 0 < θ₀ := Real.arccos_pos.mpr hc_lt_one
    have hθ_lt : θ₀ < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.arccos_lt_arccos (by norm_num) hc_pos hc_lt_one.le
    have hcos_θ : Real.cos θ₀ = c := Real.cos_arccos (by linarith) hc_lt_one.le
    have hx_eq : -(1 / 4 : ℝ) * (Real.cos θ₀)⁻¹ ^ 2 = x := by
      rw [hcos_θ]; simp only [c, inv_inv, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ -x)]; ring
    let j : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * θ₀ / Real.pi⌋₊
    let r : ℕ → ℝ := fun n ↦ -(1 / 4 : ℝ) * (Real.cos ((j n : ℝ) * Real.pi / n))⁻¹ ^ 2
    have htend_θ : Filter.Tendsto (fun n : ℕ ↦ (j n : ℝ) * Real.pi / n)
        Filter.atTop (nhds θ₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun n : ℕ ↦ θ₀ - Real.pi / n) (h := fun _ : ℕ ↦ θ₀) ?_ tendsto_const_nhds ?_ ?_
      · simpa using (tendsto_const_nhds (x := θ₀)).sub
          ((tendsto_const_nhds (x := Real.pi)).div_atTop tendsto_natCast_atTop_atTop)
      · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hfl : (n : ℝ) * θ₀ / Real.pi ≤ (j n : ℝ) + 1 :=
          (Nat.lt_floor_add_one ((n : ℝ) * θ₀ / Real.pi)).le
        have hmul := mul_le_mul_of_nonneg_right hfl (div_nonneg Real.pi_pos.le hn_pos.le)
        have hsimp : ((n : ℝ) * θ₀ / Real.pi) * (Real.pi / n) = θ₀ := by
          field_simp [Real.pi_ne_zero, hn_pos.ne']
        have hrhs : ((j n : ℝ) + 1) * (Real.pi / n) = (j n : ℝ) * Real.pi / n + Real.pi / n := by
          ring
        linarith
      · refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have hfl : (j n : ℝ) ≤ (n : ℝ) * θ₀ / Real.pi :=
          Nat.floor_le (div_nonneg (mul_nonneg n.cast_nonneg hθ_pos.le) Real.pi_pos.le)
        have hmul := mul_le_mul_of_nonneg_right hfl (div_nonneg Real.pi_pos.le hn_pos.le)
        have hsimp : ((n : ℝ) * θ₀ / Real.pi) * (Real.pi / n) = θ₀ := by
          field_simp [Real.pi_ne_zero, hn_pos.ne']
        have hlhs : (j n : ℝ) * (Real.pi / n) = (j n : ℝ) * Real.pi / n := by ring
        linarith
    have htend : Filter.Tendsto r Filter.atTop (nhds x) := by
      rw [← hx_eq]
      have hcos_ne : Real.cos θ₀ ≠ 0 := by rw [hcos_θ]; exact hc_pos.ne'
      exact (((Real.continuous_cos.tendsto θ₀).comp htend_θ).inv₀ hcos_ne |>.pow 2).const_mul _
    refine mem_closure_of_tendsto htend ?_
    have hgap : 0 < 1 - 2 * θ₀ / Real.pi := by
      rw [sub_pos, div_lt_one Real.pi_pos]; linarith
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.pi / θ₀)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (1 - 2 * θ₀ / Real.pi))
    refine Filter.eventually_atTop.mpr ⟨max 3 (max N₁ N₂), fun n hn ↦ ?_⟩
    have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
    have hnN₁ : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnN₂ : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    refine sternAlphaRoot_mem_real_oddRootSet hn3 (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
    · refine (Nat.one_le_floor_iff _).mpr ((one_le_div Real.pi_pos).mpr ?_)
      exact ((div_lt_iff₀ hθ_pos).mp (hN₁.trans_le (by exact_mod_cast hnN₁))).le
    · have hfl : (j n : ℝ) ≤ (n : ℝ) * θ₀ / Real.pi :=
        Nat.floor_le (div_nonneg (mul_nonneg n.cast_nonneg hθ_pos.le) Real.pi_pos.le)
      have hgap_n : 1 < (n : ℝ) * (1 - 2 * θ₀ / Real.pi) :=
        (div_lt_iff₀ hgap).mp (hN₂.trans_le (by exact_mod_cast hnN₂))
      have h2j_real : 2 * (j n : ℝ) + 1 < n := by
        have : 2 * ((n : ℝ) * θ₀ / Real.pi) = (n : ℝ) * (2 * θ₀ / Real.pi) := by ring
        linarith
      have h2j_nat : 2 * j n + 1 < n := by exact_mod_cast h2j_real
      omega

/-- Sharp repaired density in $\mathbb{C}$: every point of $(-\infty, -1/4]$ lies in the closure of
$\mathcal{S} \cap (-\infty, -1/4)$. -/
theorem neg_ray_subset_closure_oddRootSet :
    Complex.ofReal '' Set.Iic (-(1 / 4 : ℝ)) ⊆
      closure (oddRootSet ∩ (Complex.ofReal '' Set.Iio (-(1 / 4 : ℝ)))) := by
  rintro _ ⟨x, hx, rfl⟩
  have himg := image_closure_subset_closure_image Complex.continuous_ofReal
    ⟨x, Iic_subset_closure_real_oddRootSet_inter_Iio hx, rfl⟩
  exact closure_mono (by rintro _ ⟨y, ⟨hy, hlt⟩, rfl⟩; exact ⟨hy, ⟨y, hlt, rfl⟩⟩) himg

/-- Sharp repaired density in $\mathbb{R}$: the real odd Stern roots in $(-\infty, -1/4]$ have
closure equal to $(-\infty, -1/4]$. -/
theorem closure_real_oddRootSet_inter_Iic :
    closure ((Complex.ofReal ⁻¹' oddRootSet) ∩ Set.Iic (-(1 / 4 : ℝ))) =
      Set.Iic (-(1 / 4 : ℝ)) :=
  Set.Subset.antisymm (closure_minimal Set.inter_subset_right isClosed_Iic)
    (Iic_subset_closure_real_oddRootSet_inter_Iio.trans
      (closure_mono fun _ ⟨hy, hlt⟩ ↦ ⟨hy, hlt.le⟩))

/-- The set $\{\mathrm{Re}\,w : w \in \mathcal{S}\}$ of real parts of odd Stern roots is not bounded
below. -/
theorem not_bddBelow_re_oddRootSet : ¬ BddBelow (Complex.re '' oddRootSet) := by
  rintro ⟨B, hB⟩
  let x : ℝ := min (B - 1) (-1)
  have hx_le : x ≤ -(1 / 4 : ℝ) := (min_le_right _ _).trans (by norm_num)
  have hx : (x : ℂ) ∈ closure (oddRootSet ∩ (Complex.ofReal '' Set.Iio (-(1 / 4 : ℝ)))) :=
    neg_ray_subset_closure_oddRootSet ⟨x, hx_le, rfl⟩
  obtain ⟨w, ⟨hw, _⟩, hdist⟩ := Metric.mem_closure_iff.mp hx (1 / 2) (by norm_num)
  rw [dist_comm, dist_eq_norm] at hdist
  have hre : |w.re - x| < 1 / 2 :=
    (Complex.abs_re_le_norm (w - (x : ℂ))).trans_lt (by simpa using hdist)
  have hw_lt : w.re < B := by linarith [(abs_lt.mp hre).2, min_le_left (B - 1) (-1)]
  exact hw_lt.not_ge (hB ⟨w, hw, rfl⟩)

/-! ### 3. The sequence $t_n$ and the closed rational-exponential form of $S_{t_n}(\lambda)$ -/

/-- The index sequence $t_n = \frac{1}{3}(4^{n+1} + (-2)^n + 1) \in \mathbb{N}$. -/
def sternTSeq (n : ℕ) : ℕ :=
  (((4 : ℤ) ^ (n + 1) + (-2 : ℤ) ^ n + 1) / 3).toNat

theorem sternTSeq_def (n : ℕ) :
    sternTSeq n = (((4 : ℤ) ^ (n + 1) + (-2 : ℤ) ^ n + 1) / 3).toNat := rfl

@[simp, grind =] theorem sternTSeq_zero : sternTSeq 0 = 2 := by decide
@[simp, grind =] theorem sternTSeq_one : sternTSeq 1 = 5 := by decide
/-- Value $t_2 = 23$ of the index sequence `sternTSeq`. -/
theorem sternTSeq_two : sternTSeq 2 = 23 := by decide

private lemma three_dvd_sternTSeq_num (n : ℕ) :
    (3 : ℤ) ∣ (4 : ℤ) ^ (n + 1) + (-2 : ℤ) ^ n + 1 := by
  have h4 : ∀ k : ℕ, (3 : ℤ) ∣ (4 : ℤ) ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => obtain ⟨m, hm⟩ := ih; exact ⟨4 * m + 1, by rw [pow_succ']; linarith⟩
  have h2 : ∀ k : ℕ, (3 : ℤ) ∣ (-2 : ℤ) ^ k - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => obtain ⟨m, hm⟩ := ih; exact ⟨-2 * m - 1, by rw [pow_succ']; linarith⟩
  obtain ⟨a, ha⟩ := h4 (n + 1)
  obtain ⟨b, hb⟩ := h2 n
  exact ⟨a + b + 1, by linarith⟩

private lemma six_le_sternTSeq_num (n : ℕ) :
    (6 : ℤ) ≤ (4 : ℤ) ^ (n + 1) + (-2 : ℤ) ^ n + 1 := by
  have h2_le_4 : (2 : ℤ) ^ n ≤ (4 : ℤ) ^ n := by gcongr; norm_num
  have habs : -((2 : ℤ) ^ n) ≤ (-2 : ℤ) ^ n := by
    have := neg_abs_le ((-2 : ℤ) ^ n)
    rwa [abs_pow, show |(-2 : ℤ)| = 2 by decide] at this
  have hpow : (4 : ℤ) ^ (n + 1) = 4 * (4 : ℤ) ^ n := by rw [pow_succ']
  rcases n with _ | m
  · norm_num
  · have h4m : (4 : ℤ) ≤ (4 : ℤ) ^ (m + 1) := by
      rw [pow_succ']; linarith [one_le_pow₀ (a := (4 : ℤ)) (n := m) (by norm_num)]
    linarith

/-- Closed integer identity $3 t_n = 4^{n+1} + (-2)^n + 1$ for every $n \in \mathbb{N}$. -/
theorem cast_sternTSeq_int (n : ℕ) :
    3 * (sternTSeq n : ℤ) = (4 : ℤ) ^ (n + 1) + (-2 : ℤ) ^ n + 1 := by
  rw [sternTSeq_def]
  have h6 := six_le_sternTSeq_num n
  obtain ⟨q, hq⟩ := three_dvd_sternTSeq_num n
  have hdiv : ((4 : ℤ) ^ (n + 1) + (-2 : ℤ) ^ n + 1) / 3 = q := by omega
  rw [hdiv, Int.toNat_of_nonneg (by omega)]; linarith

/-- Closed real formula $t_n = \frac{1}{3}(4^{n+1} + (-2)^n + 1)$ for every $n \in \mathbb{N}$. -/
theorem cast_sternTSeq_real (n : ℕ) :
    (sternTSeq n : ℝ) = ((4 : ℝ) ^ (n + 1) + (-2 : ℝ) ^ n + 1) / 3 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (cast_sternTSeq_int n)
  push_cast at h; linarith

/-- Every term of $t_n$ satisfies $2 \le t_n$. -/
theorem two_le_sternTSeq (n : ℕ) : 2 ≤ sternTSeq n := by
  have := cast_sternTSeq_int n; have := six_le_sternTSeq_num n; omega

/-- For every $n \ge 1$, the index $t_n$ is odd. -/
theorem odd_sternTSeq {n : ℕ} (hn : 1 ≤ n) : Odd (sternTSeq n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← Int.odd_natCast]
  have h := cast_sternTSeq_int (m + 1)
  have h4 : (4 : ℤ) ^ (m + 2) = 4 * (4 : ℤ) ^ (m + 1) := pow_succ' 4 (m + 1)
  have h2 : (-2 : ℤ) ^ (m + 1) = -2 * (-2 : ℤ) ^ m := pow_succ' (-2) m
  have h3odd : Odd (3 * (sternTSeq (m + 1) : ℤ)) :=
    ⟨2 * (4 : ℤ) ^ (m + 1) - (-2 : ℤ) ^ m, by linarith⟩
  exact (Int.odd_mul.mp h3odd).2

/-- Dyadic decomposition identity $S_{t_n}(\lambda) = S_{\alpha_n}(\lambda)
S_{\alpha_{n+2}}(\lambda) + \lambda S_{\alpha_{n+1}}(\lambda)^2$ for every $n \ge 1$ over any
commutative semiring `R`. -/
theorem sternPoly_sternTSeq_eq_mul_add {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n) :
    sternPoly R (sternTSeq n) =
      sternPoly R (sternAlphaSeq n) * sternPoly R (sternAlphaSeq (n + 2)) +
        X * sternPoly R (sternAlphaSeq (n + 1)) ^ 2 := by
  have ht := cast_sternTSeq_int n
  have ha0 := cast_sternAlphaSeq_int n
  have ha1 := cast_sternAlphaSeq_int (n + 1)
  have ha2 := cast_sternAlphaSeq_int (n + 2)
  have h4n : (4 : ℤ) ^ (n + 1) = 4 * (2 : ℤ) ^ n * (2 : ℤ) ^ n := by
    rw [pow_succ', show (4 : ℤ) = 2 * 2 by rfl, mul_pow]; ring
  have h2pow_gt1 : (1 : ℤ) < (2 : ℤ) ^ n := by
    have : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hn)
    exact_mod_cast lt_of_lt_of_le (by omega) this
  rcases Nat.even_or_odd n with hpar | hpar
  · have hneg2 : (-2 : ℤ) ^ n = (2 : ℤ) ^ n := by
      rcases hpar with ⟨k, rfl⟩; rw [← two_mul, pow_mul, pow_mul]; norm_num
    rw [Even.neg_one_pow hpar] at ha0
    rw [Odd.neg_one_pow hpar.add_one, pow_succ'] at ha1
    rw [Even.neg_one_pow (hpar.add ⟨1, rfl⟩), pow_add] at ha2
    rw [hneg2, h4n] at ht
    have hr_lt : sternAlphaSeq (n + 1) < 2 ^ n := by
      suffices 3 * (sternAlphaSeq (n + 1) : ℤ) < 3 * ((2 ^ n : ℕ) : ℤ) by omega
      push_cast; linarith
    have hsub : 2 ^ n - sternAlphaSeq (n + 1) = sternAlphaSeq n := by
      suffices 3 * ((2 ^ n - sternAlphaSeq (n + 1) : ℕ) : ℤ) = 3 * (sternAlphaSeq n : ℤ) by omega
      rw [Nat.cast_sub hr_lt.le]; push_cast; linarith
    have hm1 : sternAlphaSeq (n + 2) + 1 = 2 * sternAlphaSeq (n + 1) := by
      suffices 3 * ((sternAlphaSeq (n + 2) + 1 : ℕ) : ℤ) =
          3 * ((2 * sternAlphaSeq (n + 1) : ℕ) : ℤ) by omega
      push_cast; linarith
    have hdecomp : sternTSeq n = 2 ^ n * sternAlphaSeq (n + 2) + sternAlphaSeq (n + 1) := by
      suffices 3 * (sternTSeq n : ℤ) =
          3 * ((2 ^ n * sternAlphaSeq (n + 2) + sternAlphaSeq (n + 1) : ℕ) : ℤ) by omega
      push_cast; linear_combination ht - (2 : ℤ) ^ n * ha2 - ha1
    rw [hdecomp, sternPoly_two_pow_mul_add hr_lt, hsub, hm1, sternPoly_two_mul]; ring
  · have hneg2 : (-2 : ℤ) ^ n = -(2 : ℤ) ^ n := by
      rcases hpar with ⟨k, rfl⟩; rw [pow_succ', pow_mul, pow_succ', pow_mul]; norm_num
    rw [Odd.neg_one_pow hpar] at ha0
    rw [Even.neg_one_pow hpar.add_one, pow_succ'] at ha1
    rw [Odd.neg_one_pow (hpar.add_even ⟨1, rfl⟩), pow_add] at ha2
    rw [hneg2, h4n] at ht
    have hr_lt : sternAlphaSeq n < 2 ^ n := by
      suffices 3 * (sternAlphaSeq n : ℤ) < 3 * ((2 ^ n : ℕ) : ℤ) by omega
      push_cast; linarith
    have hsub : 2 ^ n - sternAlphaSeq n = sternAlphaSeq (n + 1) := by
      suffices 3 * ((2 ^ n - sternAlphaSeq n : ℕ) : ℤ) = 3 * (sternAlphaSeq (n + 1) : ℤ) by omega
      rw [Nat.cast_sub hr_lt.le]; push_cast; linarith
    have hm1 : 2 * sternAlphaSeq (n + 1) + 1 = sternAlphaSeq (n + 2) := by
      suffices 3 * ((2 * sternAlphaSeq (n + 1) + 1 : ℕ) : ℤ) =
          3 * (sternAlphaSeq (n + 2) : ℤ) by omega
      push_cast; linarith
    have hdecomp : sternTSeq n = 2 ^ n * (2 * sternAlphaSeq (n + 1)) + sternAlphaSeq n := by
      suffices 3 * (sternTSeq n : ℤ) =
          3 * ((2 ^ n * (2 * sternAlphaSeq (n + 1)) + sternAlphaSeq n : ℕ) : ℤ) by omega
      push_cast; linear_combination ht - 2 * (2 : ℤ) ^ n * ha1 - ha0
    rw [hdecomp, sternPoly_two_pow_mul_add hr_lt, hsub, hm1, sternPoly_two_mul]; ring

/-- Closed polynomial identity $S_{t_n}(\lambda) = (1 + \lambda) S_{\alpha_{n+1}}(\lambda)^2 -
(-\lambda)^n$ for every $n \in \mathbb{N}$ over any commutative ring `R`. -/
theorem sternPoly_sternTSeq_eq {R : Type*} [CommRing R] (n : ℕ) :
    sternPoly R (sternTSeq n) =
      (1 + X) * sternPoly R (sternAlphaSeq (n + 1)) ^ 2 - (-X) ^ n := by
  rcases n with _ | m
  · simp
  · rw [sternPoly_sternTSeq_eq_mul_add (by omega)]
    linear_combination sternPoly_sternAlphaSeq_cassini (R := R) (m + 1)

/-- Rational substitution along Jacobsthal Stern polynomials: over any field `K`, for every
$m \in \mathbb{N}$ and $w \in K$ with $w + 1 \neq 0$,
$(1 - w)(w + 1)^m S_{\alpha_{m+1}}(-w / (w + 1)^2) = 1 - w^{m+1}$. -/
theorem eval_neg_div_sq_sternAlphaSeq {K : Type*} [Field K] {w : K} (hw : w + 1 ≠ 0) (m : ℕ) :
    (1 - w) * (w + 1) ^ m * eval (-w / (w + 1) ^ 2) (sternPoly K (sternAlphaSeq (m + 1))) =
      1 - w ^ (m + 1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp
    · simp; ring
    · have ih0 := ih m (by omega)
      have ih1 := ih (m + 1) (by omega)
      rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, eval_sternPoly_sternAlphaSeq_add_two]
      have hstep : (1 - w) * (w + 1) ^ (m + 2) *
          (eval (-w / (w + 1) ^ 2) (sternPoly K (sternAlphaSeq (m + 2))) +
            -w / (w + 1) ^ 2 * eval (-w / (w + 1) ^ 2) (sternPoly K (sternAlphaSeq (m + 1)))) =
          (w + 1) * ((1 - w) * (w + 1) ^ (m + 1) *
            eval (-w / (w + 1) ^ 2) (sternPoly K (sternAlphaSeq (m + 2)))) -
            w * ((1 - w) * (w + 1) ^ m *
              eval (-w / (w + 1) ^ 2) (sternPoly K (sternAlphaSeq (m + 1)))) := by
        field_simp [hw]; ring
      rw [show m + 1 + 1 = m + 2 by omega] at ih1 ⊢
      rw [hstep, ih1, ih0, show (m + 1) + 2 = m + 3 by omega]; ring

/-- Rational substitution for $S_{t_n}(\lambda)$: over any field `K`, for every $n \in \mathbb{N}$
and $w \in K$ with $w + 1 \neq 0$,
$(w - 1)^2 (w + 1)^{2n+2} S_{t_n}(-w / (w + 1)^2) = (w^2 + w + 1)(w^{n+1} - 1)^2 -
(w^2 - 1)^2 w^n$. -/
theorem eval_neg_div_sq_sternTSeq {K : Type*} [Field K] {w : K} (hw : w + 1 ≠ 0) (n : ℕ) :
    (w - 1) ^ 2 * (w + 1) ^ (2 * n + 2) * eval (-w / (w + 1) ^ 2) (sternPoly K (sternTSeq n)) =
      (w ^ 2 + w + 1) * (w ^ (n + 1) - 1) ^ 2 - (w ^ 2 - 1) ^ 2 * w ^ n := by
  set z : K := -w / (w + 1) ^ 2
  have hev : eval z (sternPoly K (sternTSeq n)) =
      (1 + z) * eval z (sternPoly K (sternAlphaSeq (n + 1))) ^ 2 - (-z) ^ n := by
    rw [sternPoly_sternTSeq_eq, eval_sub, eval_mul, eval_add, eval_one, eval_X, eval_pow,
      eval_pow, eval_neg, eval_X]
  have hsq_alpha : (w - 1) ^ 2 * (w + 1) ^ (2 * n) *
      eval z (sternPoly K (sternAlphaSeq (n + 1))) ^ 2 = (w ^ (n + 1) - 1) ^ 2 := by
    have hlhs : (w - 1) ^ 2 * (w + 1) ^ (2 * n) *
        eval z (sternPoly K (sternAlphaSeq (n + 1))) ^ 2 =
        ((1 - w) * (w + 1) ^ n * eval z (sternPoly K (sternAlphaSeq (n + 1)))) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm n 2]; ring
    rw [hlhs, eval_neg_div_sq_sternAlphaSeq hw n]; ring
  have h1z : (w + 1) ^ 2 * (1 + z) = w ^ 2 + w + 1 := by simp only [z]; field_simp [hw]; ring
  have hpowz : (w + 1) ^ (2 * n) * (-z) ^ n = w ^ n := by
    simp only [z, neg_div, neg_neg, div_pow, ← pow_mul]
    exact mul_div_cancel₀ (w ^ n) (pow_ne_zero (2 * n) hw)
  have hp : (w + 1) ^ (2 * n + 2) = (w + 1) ^ 2 * (w + 1) ^ (2 * n) := by
    rw [add_comm (2 * n) 2, pow_add]
  rw [hev, mul_sub]
  linear_combination ((w + 1) ^ 2 * (1 + z)) * hsq_alpha +
    ((w ^ (n + 1) - 1) ^ 2) * h1z - (w ^ 2 - 1) ^ 2 * hpowz +
    ((w - 1) ^ 2 * ((1 + z) * eval z (sternPoly K (sternAlphaSeq (n + 1))) ^ 2 - (-z) ^ n)) * hp

/-! ### 4. Rouché's theorem and roots of $S_{t_n}(\lambda)$ with unbounded imaginary part -/

private lemma norm_exp_quad_rem_le {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖Complex.exp v - (1 + v + v ^ 2 / 2)‖ ≤ ‖v‖ ^ 3 := by
  have hb := Complex.exp_bound hv (n := 3) (by omega)
  have hsum : (∑ m ∈ Finset.range 3, v ^ m / (m.factorial : ℂ)) = 1 + v + v ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hb
  have hcoeff : ((Nat.succ 3 : ℝ) * ((Nat.factorial 3 : ℝ) * (3 : ℝ))⁻¹) ≤ 1 := by
    norm_num [Nat.factorial]
  exact hb.trans (mul_le_of_le_one_right (pow_nonneg (norm_nonneg v) 3) hcoeff)

private lemma norm_cot_approx_le {v : ℂ} (hv0 : v ≠ 0) (hv : ‖v‖ ≤ 1 / 2) :
    -Complex.exp (-v) + 1 ≠ 0 ∧ -Complex.exp (-v) ≠ 1 ∧
      ‖(-Complex.exp (-v) - 1) / (-Complex.exp (-v) + 1) + 2 / v‖ ≤ 8 * ‖v‖ := by
  have hv1 : ‖v‖ ≤ 1 := by linarith
  have hnv1 : ‖-v‖ ≤ 1 := by simpa using hv1
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hexp_rem := Complex.norm_exp_sub_one_sub_id_le hv1
  have hexp_lb : 1 / 2 * ‖v‖ ≤ ‖Complex.exp v - 1‖ := by
    have htri : ‖v‖ ≤ ‖Complex.exp v - 1‖ + ‖Complex.exp v - 1 - v‖ := by
      simpa using norm_sub_le (Complex.exp v - 1) (Complex.exp v - 1 - v)
    nlinarith
  have hexp_ne : Complex.exp v - 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hexp_lb; linarith
  have hp : Complex.exp (-v) * Complex.exp v = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hw_add_ne : -Complex.exp (-v) + 1 ≠ 0 := fun h0 ↦ by
    have hm : (-Complex.exp (-v) + 1) * Complex.exp v = Complex.exp v - 1 := by
      linear_combination -hp
    rw [h0, zero_mul] at hm; exact hexp_ne hm.symm
  have hw_ne_one : -Complex.exp (-v) ≠ 1 := fun h1 ↦ by
    have hle := Complex.norm_exp_sub_one_le hnv1
    have heq : Complex.exp (-v) - 1 = -2 := by linear_combination -h1
    rw [heq, norm_neg, Complex.norm_ofNat, norm_neg] at hle; linarith
  refine ⟨hw_add_ne, hw_ne_one, ?_⟩
  set R : ℂ := Complex.exp v - (1 + v + v ^ 2 / 2)
  have hR : ‖R‖ ≤ ‖v‖ ^ 3 := norm_exp_quad_rem_le hv1
  have hnum_le : ‖v * (Complex.exp v + 1) - 2 * (Complex.exp v - 1)‖ ≤ 4 * ‖v‖ ^ 3 := by
    have hnum_id : v * (Complex.exp v + 1) - 2 * (Complex.exp v - 1) = v ^ 3 / 2 + (v - 2) * R := by
      simp only [R]; ring
    have hv2 : ‖v - 2‖ ≤ 3 := by
      have := norm_sub_le v (2 : ℂ); have : ‖(2 : ℂ)‖ = 2 := by norm_num
      linarith
    have hv3 : 0 ≤ ‖v‖ ^ 3 := by positivity
    rw [hnum_id]
    calc ‖v ^ 3 / 2 + (v - 2) * R‖
        ≤ ‖v ^ 3 / 2‖ + ‖(v - 2) * R‖ := norm_add_le _ _
      _ = ‖v‖ ^ 3 / 2 + ‖v - 2‖ * ‖R‖ := by
          rw [norm_div, norm_pow, Complex.norm_ofNat, norm_mul]
      _ ≤ ‖v‖ ^ 3 / 2 + 3 * ‖v‖ ^ 3 := by gcongr
      _ ≤ 4 * ‖v‖ ^ 3 := by linarith
  have hfrac_id : (-Complex.exp (-v) - 1) / (-Complex.exp (-v) + 1) + 2 / v =
      -(v * (Complex.exp v + 1) - 2 * (Complex.exp v - 1)) / (v * (Complex.exp v - 1)) := by
    have hu : (-Complex.exp (-v) - 1) / (-Complex.exp (-v) + 1) =
        -(Complex.exp v + 1) / (Complex.exp v - 1) := by
      rw [div_eq_div_iff hw_add_ne hexp_ne]; linear_combination -2 * hp
    rw [hu]; field_simp [hexp_ne, hv0]; ring
  rw [hfrac_id, norm_div, norm_neg, norm_mul, div_le_iff₀ (mul_pos hv_pos (by linarith))]
  exact hnum_le.trans (by nlinarith)

private def roucheParityConst (n : ℕ) : ℝ :=
  if Even n then 1 else 2

private lemma roucheParityConst_bounds (n : ℕ) :
    1 ≤ roucheParityConst n ∧ roucheParityConst n ≤ 2 := by
  rw [roucheParityConst]; split_ifs <;> constructor <;> norm_num

private noncomputable def roucheCenter (n : ℕ) : ℂ :=
  ((2 * Real.pi * roucheParityConst n : ℝ) : ℂ)

private noncomputable def roucheV (n : ℕ) (ζ : ℂ) : ℂ :=
  ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I / (n + 1 : ℂ) - ζ / (n + 1 : ℂ) ^ 2

private noncomputable def roucheW (n : ℕ) (ζ : ℂ) : ℂ :=
  -Complex.exp (-roucheV n ζ)

private lemma norm_roucheV_le {n : ℕ} (hn : 10000 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 17) :
    ‖roucheV n ζ‖ ≤ 9 * ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨hk1, hk2⟩ := roucheParityConst_bounds n
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn_real : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hNc_norm : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
    rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos]
  have hv1 : ‖((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I / (n + 1 : ℂ)‖ ≤
      8 * ((n : ℝ) + 1)⁻¹ := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), hNc_norm, div_eq_mul_inv]
    gcongr; nlinarith [Real.pi_pos]
  have hv2 : ‖ζ / (n + 1 : ℂ) ^ 2‖ ≤ 1 * ((n : ℝ) + 1)⁻¹ := by
    rw [norm_div, norm_pow, hNc_norm, one_mul, ← one_div,
      div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
    nlinarith
  exact (norm_sub_le _ _).trans (by linarith)

private lemma roucheW_pow_succ (n : ℕ) (ζ : ℂ) :
    roucheW n ζ ^ (n + 1) = Complex.exp (ζ / (n + 1 : ℂ)) := by
  have hN : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [roucheW, neg_pow, ← Complex.exp_nat_mul]
  have hexp_arg : ((n + 1 : ℕ) : ℂ) * (-roucheV n ζ) =
      -((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I + ζ / (n + 1 : ℂ) := by
    simp only [roucheV, Nat.cast_add, Nat.cast_one]; field_simp [hN]; ring
  rw [hexp_arg, Complex.exp_add, ← mul_assoc]
  suffices hsign : (-1 : ℂ) ^ (n + 1) *
      Complex.exp (-((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) = 1 by
    rw [hsign, one_mul]
  rw [roucheParityConst]
  rcases Nat.even_or_odd n with hn | hn
  · simp only [hn, ↓reduceIte, Odd.neg_one_pow hn.add_one, one_mul]
    have harg : -(Real.pi : ℂ) * Complex.I = -(Real.pi * Complex.I) := neg_mul _ _
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]; ring
  · have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    simp only [hne, ↓reduceIte, Even.neg_one_pow hn.add_one, one_mul]
    have harg : -((2 * Real.pi : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

private noncomputable def roucheH (n : ℕ) (ζ : ℂ) : ℂ :=
  (n + 1 : ℂ) ^ 2 * ((roucheW n ζ ^ 2 + roucheW n ζ + 1) * (roucheW n ζ ^ (n + 1) - 1) ^ 2 -
    (roucheW n ζ ^ 2 - 1) ^ 2 * roucheW n ζ ^ n)

private noncomputable def roucheH0 (n : ℕ) (ζ : ℂ) : ℂ :=
  ζ ^ 2 - roucheCenter n ^ 2

private lemma analyticOnNhd_roucheH (n : ℕ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (roucheH n) s := by
  have hv : AnalyticOnNhd ℂ (fun ζ ↦ -roucheV n ζ) s := by
    simp only [roucheV, div_eq_mul_inv]
    exact (analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const)).neg
  have hw : AnalyticOnNhd ℂ (roucheW n) s := hv.cexp.neg
  exact analyticOnNhd_const.mul
    (((hw.pow 2 |>.add hw |>.add analyticOnNhd_const).mul
      ((hw.pow (n + 1) |>.sub analyticOnNhd_const).pow 2)).sub
      (((hw.pow 2 |>.sub analyticOnNhd_const).pow 2).mul (hw.pow n)))

private lemma analyticOnNhd_roucheH0 (n : ℕ) (s : Set ℂ) :
    AnalyticOnNhd ℂ (roucheH0 n) s :=
  (analyticOnNhd_id.pow 2).sub analyticOnNhd_const

private lemma norm_mul_diff_le {A B a b : ℂ} {rA rB mA mB : ℝ}
    (ha : ‖A - a‖ ≤ rA) (hb : ‖B - b‖ ≤ rB) (hA : ‖A‖ ≤ mA) (hB : ‖b‖ ≤ mB) :
    ‖A * B - a * b‖ ≤ mA * rB + rA * mB := by
  rw [show A * B - a * b = A * (B - b) + (A - a) * b by ring]
  have h1 : ‖A * (B - b)‖ ≤ mA * rB := by
    rw [norm_mul]; exact mul_le_mul hA hb (norm_nonneg _) ((norm_nonneg _).trans hA)
  have h2 : ‖(A - a) * b‖ ≤ rA * mB := by
    rw [norm_mul]; exact mul_le_mul ha hB (norm_nonneg _) ((norm_nonneg _).trans ha)
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma norm_sq_diff_le {A a : ℂ} {r m : ℝ}
    (ha : ‖A - a‖ ≤ r) (hsum : ‖A + a‖ ≤ m) :
    ‖A ^ 2 - a ^ 2‖ ≤ r * m := by
  rw [show A ^ 2 - a ^ 2 = (A - a) * (A + a) by ring, norm_mul]
  exact mul_le_mul ha hsum (norm_nonneg _) ((norm_nonneg _).trans ha)

private lemma rouche_basic_bounds {n : ℕ} (hn : 10000 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 17) :
    ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 ∧
      ‖ζ / (n + 1 : ℂ)‖ ≤ 17 * ((n : ℝ) + 1)⁻¹ ∧
      ‖ζ / (n + 1 : ℂ)‖ ≤ 1 ∧
      ‖-roucheV n ζ‖ ≤ 1 ∧
      ‖roucheW n ζ + 1‖ ≤ 18 * ((n : ℝ) + 1)⁻¹ ∧
      ‖roucheW n ζ‖ ≤ 2 ∧
      1 / 2 ≤ ‖roucheW n ζ‖ := by
  have hn_real : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hε_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hN_pos
  have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 / 10000 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 10000) (by linarith)
  have hNc : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
    rw [show (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos]
  have hu : ‖ζ / (n + 1 : ℂ)‖ ≤ 17 * ((n : ℝ) + 1)⁻¹ := by
    rw [norm_div, hNc, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hζ hε_pos.le
  have hv_norm : ‖roucheV n ζ‖ ≤ 9 * ((n : ℝ) + 1)⁻¹ := norm_roucheV_le hn hζ
  have hnv : ‖-roucheV n ζ‖ ≤ 1 := by rw [norm_neg]; exact hv_norm.trans (by linarith)
  have hw_add : ‖roucheW n ζ + 1‖ ≤ 18 * ((n : ℝ) + 1)⁻¹ := by
    rw [show roucheW n ζ + 1 = -(Complex.exp (-roucheV n ζ) - 1) by simp [roucheW]; ring, norm_neg]
    have hb := Complex.norm_exp_sub_one_le hnv
    rw [norm_neg] at hb; linarith
  have hw_ub : ‖roucheW n ζ‖ ≤ 2 := by
    have := norm_sub_le (roucheW n ζ + 1) (1 : ℂ); rw [add_sub_cancel_right, norm_one] at this
    linarith
  have hw_lb : 1 / 2 ≤ ‖roucheW n ζ‖ := by
    have := norm_sub_le (roucheW n ζ) (roucheW n ζ + 1)
    rw [show roucheW n ζ - (roucheW n ζ + 1) = -1 by ring, norm_neg, norm_one] at this; linarith
  exact ⟨hNc, hu, hu.trans (by linarith), hnv, hw_add, hw_ub, hw_lb⟩

private lemma rouche_partA_le {n : ℕ} (hn : 10000 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 17) :
    ‖(roucheW n ζ ^ 2 + roucheW n ζ + 1) *
        ((n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1)) ^ 2 - ζ ^ 2‖ ≤
      30634 * ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨hNc_norm, hu_norm, hu_le1, _, hw_add, hw_ub, _⟩ := rouche_basic_bounds hn hζ
  have hn_real : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 / 10000 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 10000) (by linarith)
  have hNε : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
  have hP_diff : ‖(roucheW n ζ ^ 2 + roucheW n ζ + 1) - 1‖ ≤ 36 * ((n : ℝ) + 1)⁻¹ := by
    rw [show (roucheW n ζ ^ 2 + roucheW n ζ + 1) - 1 = roucheW n ζ * (roucheW n ζ + 1) by ring,
      norm_mul]
    exact (mul_le_mul hw_ub hw_add (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hP_ub : ‖roucheW n ζ ^ 2 + roucheW n ζ + 1‖ ≤ 2 := by
    have := norm_add_le ((roucheW n ζ ^ 2 + roucheW n ζ + 1) - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at this; linarith
  have hN_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hQ_diff : ‖(n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1) - ζ‖ ≤
      289 * ((n : ℝ) + 1)⁻¹ := by
    rw [show (n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1) - ζ =
        (n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1 - ζ / (n + 1 : ℂ)) by
          field_simp [hN_ne], norm_mul, hNc_norm]
    have hb := Complex.norm_exp_sub_one_sub_id_le hu_le1
    have hu2 : ‖ζ / (n + 1 : ℂ)‖ ^ 2 ≤ 289 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
      nlinarith [norm_nonneg (ζ / (n + 1 : ℂ))]
    calc ((n : ℝ) + 1) * ‖Complex.exp (ζ / (n + 1 : ℂ)) - 1 - ζ / (n + 1 : ℂ)‖
        ≤ ((n : ℝ) + 1) * (289 * ((n : ℝ) + 1)⁻¹ ^ 2) :=
          mul_le_mul_of_nonneg_left (hb.trans hu2) hN_pos.le
      _ = 289 * (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1)⁻¹ := by ring
      _ = 289 * ((n : ℝ) + 1)⁻¹ := by rw [hNε]; ring
  have hQ_sum : ‖(n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1) + ζ‖ ≤ 35 := by
    have h1 := norm_add_le ((n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1) - ζ) ((2 : ℂ) * ζ)
    rw [show (n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1) - ζ + (2 : ℂ) * ζ =
      (n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1) + ζ by ring, norm_mul,
      Complex.norm_ofNat] at h1
    linarith
  have hQ2_diff := (norm_sq_diff_le hQ_diff hQ_sum).trans_eq (by ring :
    289 * ((n : ℝ) + 1)⁻¹ * 35 = 10115 * ((n : ℝ) + 1)⁻¹)
  have hζ2 : ‖ζ ^ 2‖ ≤ 289 := by rw [norm_pow]; nlinarith [norm_nonneg ζ]
  have hm := norm_mul_diff_le hP_diff hQ2_diff hP_ub hζ2
  rw [one_mul] at hm; exact hm.trans_eq (by ring)

private lemma rouche_partB_le {n : ℕ} (hn : 10000 ≤ n) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 17) :
    ‖(roucheW n ζ - 1) ^ 2 * ((n + 1 : ℂ) * (roucheW n ζ + 1)) ^ 2 * roucheW n ζ ^ n -
        roucheCenter n ^ 2‖ ≤ 54532 * ((n : ℝ) + 1)⁻¹ := by
  obtain ⟨hNc_norm, hu_norm, hu_le1, hnv_le1, hw_add, hw_ub, hw_lb⟩ := rouche_basic_bounds hn hζ
  obtain ⟨hk1, hk2⟩ := roucheParityConst_bounds n
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hn_real : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 / 10000 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 10000) (by linarith)
  have hNε : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
  have hv_norm : ‖roucheV n ζ‖ ≤ 9 * ((n : ℝ) + 1)⁻¹ := norm_roucheV_le hn hζ
  have hw_ne0 : roucheW n ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_lb; linarith
  have hF₁_diff : ‖(roucheW n ζ - 1) ^ 2 - 4‖ ≤ 90 * ((n : ℝ) + 1)⁻¹ := by
    rw [show (roucheW n ζ - 1) ^ 2 - 4 = (roucheW n ζ + 1) * (roucheW n ζ - 3) by ring, norm_mul]
    have hw3 : ‖roucheW n ζ - 3‖ ≤ 5 := by
      have := norm_sub_le (roucheW n ζ) (3 : ℂ); have : ‖(3 : ℂ)‖ = 3 := by norm_num
      linarith
    exact (mul_le_mul hw_add hw3 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hF₁_ub : ‖(roucheW n ζ - 1) ^ 2‖ ≤ 5 := by
    have := norm_add_le ((roucheW n ζ - 1) ^ 2 - 4) (4 : ℂ)
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [sub_add_cancel, h4] at this; linarith
  have hN_ne : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hNW_diff : ‖(n + 1 : ℂ) * (roucheW n ζ + 1) -
      ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I‖ ≤ 98 * ((n : ℝ) + 1)⁻¹ := by
    have hv_mul : (n + 1 : ℂ) * roucheV n ζ =
        ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I - ζ / (n + 1 : ℂ) := by
      simp only [roucheV]; field_simp [hN_ne]
    have heq : (n + 1 : ℂ) * (roucheW n ζ + 1) -
        ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I =
        -(n + 1 : ℂ) * (Complex.exp (-roucheV n ζ) - 1 - (-roucheV n ζ)) - ζ / (n + 1 : ℂ) := by
      change (n + 1 : ℂ) * (-Complex.exp (-roucheV n ζ) + 1) - _ = _; linear_combination hv_mul
    rw [heq]
    have hb := Complex.norm_exp_sub_one_sub_id_le hnv_le1
    have hv2 : ‖-roucheV n ζ‖ ^ 2 ≤ 81 * ((n : ℝ) + 1)⁻¹ ^ 2 := by
      rw [norm_neg]; nlinarith [norm_nonneg (roucheV n ζ)]
    have h1 : ‖-(n + 1 : ℂ) * (Complex.exp (-roucheV n ζ) - 1 - (-roucheV n ζ))‖ ≤
        81 * ((n : ℝ) + 1)⁻¹ := by
      rw [norm_mul, norm_neg, hNc_norm]
      calc ((n : ℝ) + 1) * ‖Complex.exp (-roucheV n ζ) - 1 - -roucheV n ζ‖
          ≤ ((n : ℝ) + 1) * (81 * ((n : ℝ) + 1)⁻¹ ^ 2) :=
            mul_le_mul_of_nonneg_left (hb.trans hv2) hN_pos.le
        _ = 81 * (((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) * ((n : ℝ) + 1)⁻¹ := by ring
        _ = 81 * ((n : ℝ) + 1)⁻¹ := by rw [hNε]; ring
    exact (norm_sub_le _ _).trans (by linarith)
  have hkI_norm : ‖((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I‖ ≤ 8 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos]
  have hNW_sum : ‖(n + 1 : ℂ) * (roucheW n ζ + 1) +
      ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I‖ ≤ 17 := by
    have h1 := norm_add_le
      ((n + 1 : ℂ) * (roucheW n ζ + 1) - ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I)
      ((2 : ℂ) * (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I))
    rw [show (n + 1 : ℂ) * (roucheW n ζ + 1) -
        ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I +
        (2 : ℂ) * (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) =
        (n + 1 : ℂ) * (roucheW n ζ + 1) +
        ((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I by ring,
      norm_mul, Complex.norm_ofNat] at h1
    linarith
  have hF₂_diff := (norm_sq_diff_le hNW_diff hNW_sum).trans_eq (by ring :
    98 * ((n : ℝ) + 1)⁻¹ * 17 = 1666 * ((n : ℝ) + 1)⁻¹)
  have hT₂_ub : ‖(((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 64 := by
    rw [norm_pow]; nlinarith [norm_nonneg (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I)]
  have hF₁₂_diff := (norm_mul_diff_le hF₁_diff hF₂_diff hF₁_ub hT₂_ub).trans_eq (by ring :
    5 * (1666 * ((n : ℝ) + 1)⁻¹) + 90 * ((n : ℝ) + 1)⁻¹ * 64 = 14090 * ((n : ℝ) + 1)⁻¹)
  have hF₁₂_ub : ‖(roucheW n ζ - 1) ^ 2 * ((n + 1 : ℂ) * (roucheW n ζ + 1)) ^ 2‖ ≤ 258 := by
    have h4T : ‖(4 : ℂ) * (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 256 := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    have h1 := norm_add_le ((roucheW n ζ - 1) ^ 2 * ((n + 1 : ℂ) * (roucheW n ζ + 1)) ^ 2 -
      (4 : ℂ) * (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2)
      ((4 : ℂ) * (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2)
    rw [sub_add_cancel] at h1; linarith
  have hF₃_diff : ‖roucheW n ζ ^ n - (-1)‖ ≤ 104 * ((n : ℝ) + 1)⁻¹ := by
    have hpow := roucheW_pow_succ n ζ
    have heq : roucheW n ζ ^ n - (-1) =
        ((Complex.exp (ζ / (n + 1 : ℂ)) - 1) + (roucheW n ζ + 1)) / roucheW n ζ := by
      rw [eq_div_iff hw_ne0]
      have hmul : roucheW n ζ ^ n * roucheW n ζ = Complex.exp (ζ / (n + 1 : ℂ)) := by
        simpa [pow_succ] using hpow
      linear_combination hmul
    rw [heq, norm_div, div_le_iff₀ (by linarith)]
    have hexpu : ‖Complex.exp (ζ / (n + 1 : ℂ)) - 1‖ ≤ 34 * ((n : ℝ) + 1)⁻¹ :=
      (Complex.norm_exp_sub_one_le hu_le1).trans (by linarith)
    have hnum : ‖(Complex.exp (ζ / (n + 1 : ℂ)) - 1) + (roucheW n ζ + 1)‖ ≤
        52 * ((n : ℝ) + 1)⁻¹ := (norm_add_le _ _).trans (by linarith)
    nlinarith
  have hc2 : (4 : ℂ) * (((roucheParityConst n * Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 * (-1) =
      roucheCenter n ^ 2 := by
    simp only [roucheCenter, mul_pow, Complex.I_sq]; push_cast; ring
  have hm := norm_mul_diff_le hF₁₂_diff hF₃_diff hF₁₂_ub (by norm_num : ‖(-1 : ℂ)‖ ≤ 1)
  have hε_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr hN_pos
  rw [hc2] at hm; exact hm.trans (by linarith)

private lemma rouche_sphere_estimate {n : ℕ} (hn : 10000 ≤ n) {ζ : ℂ}
    (hζ : ζ ∈ Metric.sphere (roucheCenter n) 1) :
    ‖roucheH0 n ζ - roucheH n ζ‖ < ‖roucheH0 n ζ‖ := by
  obtain ⟨hk1, hk2⟩ := roucheParityConst_bounds n
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hdist : ‖ζ - roucheCenter n‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hζ
  have hc_norm : ‖roucheCenter n‖ = 2 * Real.pi * roucheParityConst n := by
    rw [roucheCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hH0_lb : 11 < ‖roucheH0 n ζ‖ := by
    rw [show roucheH0 n ζ = (ζ - roucheCenter n) * (ζ + roucheCenter n) by simp [roucheH0]; ring,
      norm_mul, hdist, one_mul]
    have htri : ‖(2 : ℂ) * roucheCenter n‖ ≤ ‖ζ + roucheCenter n‖ + ‖ζ - roucheCenter n‖ := by
      simpa [show (ζ + roucheCenter n) - (ζ - roucheCenter n) = (2 : ℂ) * roucheCenter n by ring]
        using norm_sub_le (ζ + roucheCenter n) (ζ - roucheCenter n)
    rw [norm_mul, Complex.norm_ofNat, hc_norm] at htri; nlinarith
  have hζ_norm : ‖ζ‖ ≤ 17 := by
    have := norm_add_le (ζ - roucheCenter n) (roucheCenter n)
    rw [sub_add_cancel, hdist, hc_norm] at this; nlinarith
  have hA := rouche_partA_le hn hζ_norm
  have hB := rouche_partB_le hn hζ_norm
  have hdecomp : roucheH0 n ζ - roucheH n ζ =
      -((roucheW n ζ ^ 2 + roucheW n ζ + 1) *
          ((n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1)) ^ 2 - ζ ^ 2) +
        ((roucheW n ζ - 1) ^ 2 * ((n + 1 : ℂ) * (roucheW n ζ + 1)) ^ 2 * roucheW n ζ ^ n -
          roucheCenter n ^ 2) := by
    simp only [roucheH0, roucheH, roucheW_pow_succ]; ring
  rw [hdecomp]
  have htot : ‖-((roucheW n ζ ^ 2 + roucheW n ζ + 1) *
        ((n + 1 : ℂ) * (Complex.exp (ζ / (n + 1 : ℂ)) - 1)) ^ 2 - ζ ^ 2) +
      ((roucheW n ζ - 1) ^ 2 * ((n + 1 : ℂ) * (roucheW n ζ + 1)) ^ 2 * roucheW n ζ ^ n -
        roucheCenter n ^ 2)‖ ≤ 85166 * ((n : ℝ) + 1)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]; linarith
  have hn_real : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hε_le : ((n : ℝ) + 1)⁻¹ ≤ 1 / 10000 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 10000) (by linarith)
  linarith

private lemma exists_root_sternTSeq_im_lower_bound {n : ℕ} (hn : 10000 ≤ n) :
    ∃ z : ℂ, IsRoot (sternPoly ℂ (sternTSeq n)) z ∧
      ((n + 1 : ℝ) / 810 - 1 / 40) ≤ z.im := by
  obtain ⟨hk1, hk2⟩ := roucheParityConst_bounds n
  have hrouche := TauCeti.rouche_exists_eq_zero_iff
    (analyticOnNhd_roucheH0 n (Metric.closedBall (roucheCenter n) 1))
    (analyticOnNhd_roucheH n (Metric.closedBall (roucheCenter n) 1))
    (fun ζ hζ ↦ rouche_sphere_estimate hn hζ)
  obtain ⟨ζ, hζ_ball, hH_zero⟩ :=
    hrouche.mp ⟨roucheCenter n, Metric.mem_ball_self zero_lt_one, by simp [roucheH0]⟩
  rw [Metric.mem_ball, dist_eq_norm] at hζ_ball
  have hn_real : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  let N : ℝ := (n : ℝ) + 1
  have hN_ge : 10000 ≤ N := by dsimp [N]; linarith
  have hN_pos : 0 < N := by linarith
  have hNc : (n + 1 : ℂ) = (N : ℂ) := by simp [N]
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hζ_re_diff : |ζ.re - 2 * Real.pi * roucheParityConst n| < 1 := by
    simpa [roucheCenter, Complex.sub_re, Complex.ofReal_re] using
      (Complex.abs_re_le_norm (ζ - roucheCenter n)).trans_lt hζ_ball
  have hζ_im_diff : |ζ.im| < 1 := by
    simpa [roucheCenter, Complex.sub_im, Complex.ofReal_im] using
      (Complex.abs_im_le_norm (ζ - roucheCenter n)).trans_lt hζ_ball
  have hζ_re_gt : 5 < ζ.re := by nlinarith [(abs_lt.mp hζ_re_diff).1]
  have hζ_norm : ‖ζ‖ ≤ 17 := by
    have hc_norm : ‖roucheCenter n‖ = 2 * Real.pi * roucheParityConst n := by
      rw [roucheCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := norm_add_le (ζ - roucheCenter n) (roucheCenter n)
    rw [sub_add_cancel, hc_norm] at this; nlinarith
  have hv_re : (roucheV n ζ).re = -ζ.re / N ^ 2 := by
    simp only [roucheV, hNc, Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, zero_div,
      Complex.sub_re, ← Complex.ofReal_pow]
    ring
  have hv_im : (roucheV n ζ).im = roucheParityConst n * Real.pi / N - ζ.im / N ^ 2 := by
    simp only [roucheV, hNc, Complex.div_ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.sub_im,
      ← Complex.ofReal_pow]
  have hv_im_gt : 2 / N < (roucheV n ζ).im := by
    rw [hv_im]
    have h1 : 3 / N < roucheParityConst n * Real.pi / N :=
      div_lt_div_of_pos_right (by nlinarith) hN_pos
    have h2 : ζ.im / N ^ 2 < 1 / N := by
      refine (div_lt_div_of_pos_right (abs_lt.mp hζ_im_diff).2 (pow_pos hN_pos 2)).trans_le ?_
      rw [div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]; nlinarith
    have hdiff : 3 / N - 1 / N = 2 / N := by ring
    linarith
  have hv_ne0 : roucheV n ζ ≠ 0 := fun h0 ↦ by
    have : (roucheV n ζ).im = 0 := by simp [h0]
    have : 0 < 2 / N := by positivity
    linarith
  have hv_norm : ‖roucheV n ζ‖ ≤ 9 / N := by
    simpa [N, div_eq_mul_inv] using norm_roucheV_le hn hζ_norm
  have hv_half : ‖roucheV n ζ‖ ≤ 1 / 2 := hv_norm.trans (by rw [div_le_iff₀ hN_pos]; linarith)
  obtain ⟨hw_add_ne, hw_ne1, hcot⟩ := norm_cot_approx_le hv_ne0 hv_half
  have hw_add_ne' : roucheW n ζ + 1 ≠ 0 := hw_add_ne
  have hw_ne1' : roucheW n ζ ≠ 1 := hw_ne1
  let z : ℂ := -roucheW n ζ / (roucheW n ζ + 1) ^ 2
  have hz_root : IsRoot (sternPoly ℂ (sternTSeq n)) z := by
    rw [IsRoot.def]
    have hN2_ne : (n + 1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Nat.succ_ne_zero n)
    have hrhs_zero : (roucheW n ζ ^ 2 + roucheW n ζ + 1) * (roucheW n ζ ^ (n + 1) - 1) ^ 2 -
        (roucheW n ζ ^ 2 - 1) ^ 2 * roucheW n ζ ^ n = 0 :=
      (mul_eq_zero.mp hH_zero).resolve_left hN2_ne
    have hid := eval_neg_div_sq_sternTSeq hw_add_ne' n
    rw [hrhs_zero] at hid
    have hfac_ne : (roucheW n ζ - 1) ^ 2 * (roucheW n ζ + 1) ^ (2 * n + 2) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hw_ne1')) (pow_ne_zero _ hw_add_ne')
    exact (mul_eq_zero.mp hid).resolve_left hfac_ne
  refine ⟨z, hz_root, ?_⟩
  let u : ℂ := (roucheW n ζ - 1) / (roucheW n ζ + 1)
  have hz_im : z.im = 1 / 2 * u.re * u.im := by
    have hz_eq_u : z = (u ^ 2 - 1) / 4 := by
      dsimp [z, u]
      rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hw_add_ne') (by norm_num)]
      have hsq := div_mul_cancel₀ ((roucheW n ζ - 1) ^ 2) (pow_ne_zero 2 hw_add_ne')
      linear_combination -hsq
    rw [hz_eq_u]
    have h4 : ((u ^ 2 - 1) / (4 : ℂ)).im = (u ^ 2 - 1).im / 4 := by simp
    rw [h4, Complex.sub_im, Complex.one_im, sub_zero, sq, Complex.mul_im]; ring
  have hv_sq_pos : 0 < Complex.normSq (roucheV n ζ) := Complex.normSq_pos.mpr hv_ne0
  have hv_sq_le : Complex.normSq (roucheV n ζ) ≤ 81 / N ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hv_norm 2).trans_eq (by rw [div_pow]; norm_num)
  have h2v_re_lb : 10 / 81 < (-2 / roucheV n ζ).re := by
    have h2v_re : (-2 / roucheV n ζ).re = -2 * (roucheV n ζ).re / Complex.normSq (roucheV n ζ) := by
      rw [div_eq_mul_inv, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.inv_re]; ring
    rw [h2v_re, hv_re]
    have hnum_gt : 10 / N ^ 2 < -2 * (-ζ.re / N ^ 2) := by
      rw [show -2 * (-ζ.re / N ^ 2) = 2 * ζ.re / N ^ 2 by ring]
      exact div_lt_div_of_pos_right (by linarith) (pow_pos hN_pos 2)
    have h1 := (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 10 / N ^ 2)
      hv_sq_pos hv_sq_le).trans_lt (div_lt_div_of_pos_right hnum_gt hv_sq_pos)
    have hsimp : (10 / N ^ 2) / (81 / N ^ 2) = 10 / 81 := by field_simp [hN_pos.ne']
    linarith
  have h2v_im_lb : 4 / 81 * N < (-2 / roucheV n ζ).im := by
    have h2v_im : (-2 / roucheV n ζ).im = 2 * (roucheV n ζ).im / Complex.normSq (roucheV n ζ) := by
      rw [div_eq_mul_inv, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.inv_im]; ring
    rw [h2v_im]
    have hnum_gt : 4 / N < 2 * (roucheV n ζ).im := by
      have : 2 * (2 / N) = 4 / N := by ring
      linarith
    have h1 := (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 / N)
      hv_sq_pos hv_sq_le).trans_lt (div_lt_div_of_pos_right hnum_gt hv_sq_pos)
    have hsimp : (4 / N) / (81 / N ^ 2) = 4 / 81 * N := by field_simp [hN_pos.ne']
    linarith
  have hu_err : ‖u - (-2 / roucheV n ζ)‖ ≤ 72 / N := by
    have heq : u - (-2 / roucheV n ζ) =
        (-Complex.exp (-roucheV n ζ) - 1) / (-Complex.exp (-roucheV n ζ) + 1) +
          2 / roucheV n ζ := by
      dsimp [u, roucheW]; ring
    rw [heq]
    exact hcot.trans (by rw [le_div_iff₀ hN_pos]; rw [le_div_iff₀ hN_pos] at hv_norm; linarith)
  have hu_re_lb : 1 / 20 ≤ u.re := by
    have hre := (Complex.abs_re_le_norm (u - (-2 / roucheV n ζ))).trans hu_err
    rw [Complex.sub_re] at hre
    have h72 : 72 / N ≤ 72 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN_ge
    linarith [(abs_le.mp hre).1]
  have hu_im_lb : 4 / 81 * N - 1 ≤ u.im := by
    have him := (Complex.abs_im_le_norm (u - (-2 / roucheV n ζ))).trans hu_err
    rw [Complex.sub_im] at him
    have h72 : 72 / N ≤ 1 := by rw [div_le_one hN_pos]; linarith
    linarith [(abs_le.mp him).1]
  have hfinal : ((n + 1 : ℝ) / 810 - 1 / 40) ≤ 1 / 2 * (1 / 20) * (4 / 81 * N - 1) := by
    dsimp [N]; linarith
  have hprod : 1 / 2 * (1 / 20) * (4 / 81 * N - 1) ≤ 1 / 2 * u.re * u.im := by
    have hpos_im : 0 ≤ 4 / 81 * N - 1 := by linarith
    nlinarith
  rw [hz_im]; exact hfinal.trans hprod

private lemma zero_lt_degree_sternPoly_of_two_le {m : ℕ} (hm : 2 ≤ m) :
    0 < (sternPoly ℂ m).degree := by
  by_contra hle
  push Not at hle
  have heqC : sternPoly ℂ m = C ((sternPoly ℂ m).coeff 0) := degree_le_zero_iff.mp hle
  have hev0 : eval 0 (sternPoly ℂ m) = eval 2 (sternPoly ℂ m) := by rw [heqC, eval_C, eval_C]
  rw [eval_two_sternPoly] at hev0
  rcases Nat.even_or_odd m with hpar | hpar
  · rw [eval_zero_sternPoly_of_even hpar] at hev0
    exact (Nat.cast_ne_zero.mpr (by omega)) hev0.symm
  · rw [eval_zero_sternPoly_of_odd hpar] at hev0
    have : m = 1 := by exact_mod_cast hev0.symm
    omega

/-- The Stern polynomials $S_{t_n}(\lambda)$ ($t_n = \frac{1}{3}(4^{n+1} + (-2)^n + 1)$) admit
complex roots $z_n \in \mathbb{C}$ satisfying $\mathrm{Im}\,z_n \to +\infty$ as $n \to \infty$. -/
theorem exists_isRoot_sternPoly_sternTSeq_tendsto_im_atTop :
    ∃ z : ℕ → ℂ, (∀ n, IsRoot (sternPoly ℂ (sternTSeq n)) (z n)) ∧
      Filter.Tendsto (fun n ↦ (z n).im) Filter.atTop Filter.atTop := by
  classical
  have hall : ∀ n : ℕ, ∃ z : ℂ, IsRoot (sternPoly ℂ (sternTSeq n)) z ∧
      (10000 ≤ n → ((n + 1 : ℝ) / 810 - 1 / 40) ≤ z.im) := fun n ↦ by
    by_cases hn : 10000 ≤ n
    · obtain ⟨z, hz, him⟩ := exists_root_sternTSeq_im_lower_bound hn
      exact ⟨z, hz, fun _ ↦ him⟩
    · obtain ⟨z, hz⟩ :=
        Complex.exists_root (zero_lt_degree_sternPoly_of_two_le (two_le_sternTSeq n))
      exact ⟨z, hz, fun h ↦ absurd h hn⟩
  choose z hz_root hz_im using hall
  refine ⟨z, hz_root, Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨10000, fun n hn ↦ hz_im n hn⟩) ?_⟩
  refine (((tendsto_natCast_atTop_atTop.atTop_add
    (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const
    (by norm_num : (0 : ℝ) < (810 : ℝ)⁻¹)).atTop_add
    (tendsto_const_nhds (x := -(1 / 40 : ℝ)))).congr fun n ↦ by ring

/-- The set $\{\mathrm{Im}\,w : w \in \mathcal{S}\}$ of imaginary parts of odd Stern roots is not
bounded above. -/
theorem not_bddAbove_im_oddRootSet : ¬ BddAbove (Complex.im '' oddRootSet) := by
  rintro ⟨B, hB⟩
  obtain ⟨z, hz_root, hz_tend⟩ := exists_isRoot_sternPoly_sternTSeq_tendsto_im_atTop
  obtain ⟨n, hgt, hn1⟩ :=
    ((Filter.tendsto_atTop.mp hz_tend (B + 1)).and (Filter.eventually_ge_atTop 1)).exists
  have hmem : z n ∈ oddRootSet :=
    mem_oddRootSet_iff.mpr ⟨sternTSeq n, odd_sternTSeq hn1, hz_root n⟩
  linarith [hB ⟨z n, hmem, rfl⟩]

/-- By conjugation symmetry of $\mathcal{S}$, the set $\{\mathrm{Im}\,w : w \in \mathcal{S}\}$ of
imaginary parts of odd Stern roots is also not bounded below. -/
theorem not_bddBelow_im_oddRootSet : ¬ BddBelow (Complex.im '' oddRootSet) := by
  rintro ⟨B, hB⟩
  refine not_bddAbove_im_oddRootSet ⟨-B, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have hconj := hB ⟨starRingEnd ℂ w, star_mem_oddRootSet hw, rfl⟩
  rw [Complex.conj_im] at hconj; linarith

end Papers.arxiv_2511_03847
