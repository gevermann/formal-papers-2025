module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Extensions of the
   truncated pentagonal number theorem", arXiv:2504.04697, https://arxiv.org/abs/2504.04697v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.TruncatedPentagonal

/-!
# Extensions of the Truncated Pentagonal Number Theorem: Shifted Variants

Formalization of Section 2 of John M. Campbell,
*Extensions of the truncated pentagonal number theorem* (`arXiv:2504.04697`), in Lean with
standard axioms:

1. **$q$-Zeilberger certificate and recurrence ingredients**: the hypergeometric summand
   `naturalreplaceF`, polynomial recurrence coefficients `naturalreplaceP1`, `naturalreplaceP2`,
   `naturalreplaceP3`, rational certificate `naturalreplaceR`, creative-telescoping identity
   `qZeilberger_naturalreplace`, partial-fraction decomposition `partial_fraction_naturalreplace`,
   nonvanishing of $1 - q^k + q^{2 k}$ for $\lVert q \rVert < 1$ and $1 \le k$, and closed forms
   `f1_naturalreplace` and `f2_naturalreplace` for the $k = 1, 2$ base sums.
2. **First truncated pentagonal variant (`naturalreplace`)**: the finite truncation identity
   evaluating $\sum_{j=0}^{k-1} (-1)^j q^{j(3j-1)/2}(1 + q^j)$ in terms of $(q; q)_\infty$ and
   the shifted $q$-binomial tail series $\sum_{n=2}^\infty \frac{q^{\binom{k}{2} + (k+1) n}}
   {(q; q)_n} \binom{n - 2}{k - 1}_q$ for all $1 \le k$ and $\lVert q \rVert < 1$.
3. **Asymptotic limit and erratum counterexample**: the convergent $k \to \infty$ unilateral
   pentagonal number identity `hasSum_naturalreplace_limit` and `tsum_naturalreplace_limit`,
   together with `erratum_naturalreplace_limit_counterexample` witnessing that the literal finite
   upper bound $k - 1$ in the source limit display fails at $q = 1/2$, $k = 1$.
4. **Second truncated pentagonal variant (`anothernatural`)**: the shifted $(q; q)_{n+1}$
   truncation identity for all $1 \le k$ and $\lVert q \rVert < 1$.

## Main declarations

* `Papers.arxiv_2504_04697.naturalreplaceF`, `Papers.arxiv_2504_04697.naturalreplaceP1`,
  `Papers.arxiv_2504_04697.naturalreplaceP2`, `Papers.arxiv_2504_04697.naturalreplaceP3`,
  `Papers.arxiv_2504_04697.naturalreplaceR`,
  `Papers.arxiv_2504_04697.qZeilberger_naturalreplace`,
  `Papers.arxiv_2504_04697.partial_fraction_naturalreplace`,
  `Papers.arxiv_2504_04697.one_sub_pow_add_pow_two_mul_ne_zero`,
  `Papers.arxiv_2504_04697.f1_naturalreplace`, `Papers.arxiv_2504_04697.f2_naturalreplace`.
* `Papers.arxiv_2504_04697.naturalreplace`.
* `Papers.arxiv_2504_04697.hasSum_naturalreplace_limit`,
  `Papers.arxiv_2504_04697.tsum_naturalreplace_limit`,
  `Papers.arxiv_2504_04697.erratum_naturalreplace_limit_counterexample`.
* `Papers.arxiv_2504_04697.anothernatural`.

## Source correspondence

Corresponds to `main.tex` (`\label{sectionNew}`, lines 141–282):
* `\label{naturalreplace}`: `naturalreplace`.
* Proof certificate, partial fractions, and base evaluations: `naturalreplaceF`,
  `naturalreplaceP1`, `naturalreplaceP2`, `naturalreplaceP3`, `naturalreplaceR`,
  `qZeilberger_naturalreplace`, `f1_naturalreplace`, `f2_naturalreplace`,
  `partial_fraction_naturalreplace`.
* Post-theorem $k \to \infty$ limit: `hasSum_naturalreplace_limit`, `tsum_naturalreplace_limit`,
  `erratum_naturalreplace_limit_counterexample`.
* `\label{anothernatural}`: `anothernatural`.

## Formalization Notes

* In `main.tex` (lines 237–241), the limit display obtained by
  letting $k \to \infty$ leaves the finite upper summation bound $k - 1$ instead of $\infty$.
  Formalized in `erratum_naturalreplace_limit_counterexample` at $q = 1 / 2$ and $k = 1$, with
  the repaired infinite series proved in `hasSum_naturalreplace_limit` and
  `tsum_naturalreplace_limit`.
-/

@[expose] public section

namespace Papers.arxiv_2504_04697

/-! ### Part 1: $q$-Zeilberger Certificate and Algebraic Ingredients -/

section ZeilbergerAlgebra

variable {R K : Type*}

/-- The $q$-hypergeometric summand
$F(n, k) = (-1)^{k - 1} \frac{q^{\binom{k}{2} + (k + 1) n}}{(q; q)_n} \binom{n - 2}{k - 1}_q$
over a field `K`, guarded to `0` for $n < 2$ or $k = 0$. -/
def naturalreplaceF [Field K] (q : K) (n k : ℕ) : K :=
  if n < 2 ∨ k = 0 then 0
  else (-1 : K) ^ (k - 1) * q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
    QAnalogue.qBinom q (n - 2) (k - 1)

/-- Defining formula for `naturalreplaceF`. -/
theorem naturalreplaceF_def [Field K] (q : K) (n k : ℕ) :
    naturalreplaceF q n k =
      if n < 2 ∨ k = 0 then 0
      else (-1 : K) ^ (k - 1) * q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
        QAnalogue.qBinom q (n - 2) (k - 1) :=
  rfl

/-- Vanishing of `naturalreplaceF q n k` for $n < 2$. -/
@[simp]
theorem naturalreplaceF_of_lt_two [Field K] (q : K) {n : ℕ} (hn : n < 2) (k : ℕ) :
    naturalreplaceF q n k = 0 := by
  simp [naturalreplaceF_def, hn]

/-- Vanishing of `naturalreplaceF q n 0`. -/
@[simp]
theorem naturalreplaceF_zero_right [Field K] (q : K) (n : ℕ) :
    naturalreplaceF q n 0 = 0 := by
  simp [naturalreplaceF_def]

/-- First polynomial recurrence coefficient $p_1(n) = q (1 - q^{2 n + 1})$. -/
def naturalreplaceP1 [CommRing R] (q : R) (n : ℕ) : R :=
  q * (1 - q ^ (2 * n + 1))

/-- Defining formula for `naturalreplaceP1`. -/
theorem naturalreplaceP1_def [CommRing R] (q : R) (n : ℕ) :
    naturalreplaceP1 q n = q * (1 - q ^ (2 * n + 1)) :=
  rfl

/-- Second polynomial recurrence coefficient
$p_2(n) = -(1 + q^{n + 1})(1 - q^{n + 2} - q^{2 n + 1} + q^{2 n + 4} - q^{3 n + 4} + q^{4 n + 4})$.
-/
def naturalreplaceP2 [CommRing R] (q : R) (n : ℕ) : R :=
  -(1 + q ^ (n + 1)) *
    (1 - q ^ (n + 2) - q ^ (2 * n + 1) + q ^ (2 * n + 4) - q ^ (3 * n + 4) + q ^ (4 * n + 4))

/-- Defining formula for `naturalreplaceP2`. -/
theorem naturalreplaceP2_def [CommRing R] (q : R) (n : ℕ) :
    naturalreplaceP2 q n =
      -(1 + q ^ (n + 1)) *
        (1 - q ^ (n + 2) - q ^ (2 * n + 1) + q ^ (2 * n + 4) - q ^ (3 * n + 4) +
          q ^ (4 * n + 4)) :=
  rfl

/-- Third polynomial recurrence coefficient $p_3(n) = -q^{3 n + 3} (1 - q^{2 n + 3})$. -/
def naturalreplaceP3 [CommRing R] (q : R) (n : ℕ) : R :=
  -(q ^ (3 * n + 3)) * (1 - q ^ (2 * n + 3))

/-- Defining formula for `naturalreplaceP3`. -/
theorem naturalreplaceP3_def [CommRing R] (q : R) (n : ℕ) :
    naturalreplaceP3 q n = -(q ^ (3 * n + 3)) * (1 - q ^ (2 * n + 3)) :=
  rfl

/-- Rational $q$-Zeilberger certificate $\mathcal{R}(n, k)$ over a field `K`. -/
def naturalreplaceR [Field K] (q : K) (n k : ℕ) : K :=
  (1 - q ^ k) * (q ^ (n + 1) - q ^ k) / (q * (1 - q ^ n) * (1 - q ^ (n + 1))) *
    (q ^ (k + n + 2) + q ^ (k + 2 * n + 1) + q ^ (k + 2 * n + 3) + q ^ (2 * k + 2 * n + 1) -
      q ^ (k + 3 * n + 3) - q ^ (k + 4 * n + 4) - q ^ (2 * k) - q ^ k + q ^ (2 * n + 3) -
      q ^ (3 * n + 3) - q ^ (4 * n + 6) + q ^ (5 * n + 6))

/-- Defining formula for `naturalreplaceR`. -/
theorem naturalreplaceR_def [Field K] (q : K) (n k : ℕ) :
    naturalreplaceR q n k =
      (1 - q ^ k) * (q ^ (n + 1) - q ^ k) / (q * (1 - q ^ n) * (1 - q ^ (n + 1))) *
        (q ^ (k + n + 2) + q ^ (k + 2 * n + 1) + q ^ (k + 2 * n + 3) + q ^ (2 * k + 2 * n + 1) -
          q ^ (k + 3 * n + 3) - q ^ (k + 4 * n + 4) - q ^ (2 * k) - q ^ k + q ^ (2 * n + 3) -
          q ^ (3 * n + 3) - q ^ (4 * n + 6) + q ^ (5 * n + 6)) :=
  rfl

private lemma choose_two_succ (k : ℕ) : (k + 1).choose 2 = k.choose 2 + k := by
  rw [Nat.choose_succ_succ' k 1, Nat.choose_one_right, add_comm]

private lemma qPochhammer_self_ne_zero_of_all [Field K] {q : K}
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (m : ℕ) : TauCeti.qPochhammer q q m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ, ← pow_succ']
    exact mul_ne_zero ih (hq1 m)

private lemma qBinom_mul_one_sub_succ [Field K] {q : K}
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (m r : ℕ) :
    QAnalogue.qBinom q m (r + 1) * (1 - q ^ (r + 1)) =
      (1 - q ^ (m - r)) * QAnalogue.qBinom q m r := by
  by_cases hmr : m < r + 1
  · rw [QAnalogue.qBinom_eq_zero_of_lt q hmr, zero_mul]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hmr) with rfl | hmr'
    · simp
    · rw [QAnalogue.qBinom_eq_zero_of_lt q hmr', mul_zero]
  · have hle1 : r + 1 ≤ m := Nat.le_of_not_lt hmr
    have hle0 : r ≤ m := Nat.le_of_succ_le hle1
    have hm : TauCeti.qPochhammer q q m ≠ 0 := qPochhammer_self_ne_zero_of_all hq1 m
    have hr0 : TauCeti.qPochhammer q q r ≠ 0 := qPochhammer_self_ne_zero_of_all hq1 r
    have hr1 : TauCeti.qPochhammer q q (r + 1) ≠ 0 := qPochhammer_self_ne_zero_of_all hq1 (r + 1)
    have hmr0 : TauCeti.qPochhammer q q (m - r) ≠ 0 := qPochhammer_self_ne_zero_of_all hq1 (m - r)
    have hmr1 : TauCeti.qPochhammer q q (m - (r + 1)) ≠ 0 :=
      qPochhammer_self_ne_zero_of_all hq1 (m - (r + 1))
    rw [QCalculus.qBinom_eq_qPochhammer_div hle1 hr1 hmr1,
      QCalculus.qBinom_eq_qPochhammer_div hle0 hr0 hmr0]
    have h1 : TauCeti.qPochhammer q q (r + 1) =
        TauCeti.qPochhammer q q r * (1 - q ^ (r + 1)) := by
      rw [TauCeti.qPochhammer_succ, ← pow_succ']
    have h2 : TauCeti.qPochhammer q q (m - r) =
        TauCeti.qPochhammer q q (m - (r + 1)) * (1 - q ^ (m - r)) := by
      have hsub : m - r = (m - (r + 1)) + 1 := by omega
      nth_rw 1 [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub]
    have h1r : 1 - q ^ (r + 1) ≠ 0 := hq1 r
    have h1mr : 1 - q ^ (m - r) ≠ 0 := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hle1
      have hsub : m - r = d + 1 := by omega
      rw [hsub]; exact hq1 d
    rw [h1, h2]
    field_simp [hr0, hmr1, h1r, h1mr]

private lemma qBinom_succ_mul_one_sub [Field K] (q : K) (m r : ℕ) :
    QAnalogue.qBinom q (m + 1) r * (1 - q ^ (m + 1 - r)) =
      (1 - q ^ (m + 1)) * QAnalogue.qBinom q m r := by
  have h := congrArg ((1 - q) * ·) (QAnalogue.qBinom_mul_qInt_sub q m r)
  rw [mul_left_comm (1 - q) (QAnalogue.qBinom q (m + 1) r),
    QAnalogue.one_sub_mul_qInt, ← mul_assoc, QAnalogue.one_sub_mul_qInt] at h
  exact h

private lemma naturalreplaceF_step_n [Field K] {q : K}
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) :
    naturalreplaceF q k (n + 1) =
      -(q ^ (n + k)) * (1 - q ^ (k - n - 1)) / (1 - q ^ n) * naturalreplaceF q k n := by
  have hk2 : ¬ k < 2 := by omega
  have hn0 : n ≠ 0 := by omega
  have hn1 : n + 1 ≠ 0 := Nat.succ_ne_zero n
  have hq_k : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_all hq1 k
  have h1n : 1 - q ^ n ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_comm] using hq1 m
  have hqb := qBinom_mul_one_sub_succ hq1 (k - 2) (n - 1)
  have hsub1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hsub2 : k - 2 - (n - 1) = k - n - 1 := by omega
  rw [hsub1, hsub2] at hqb
  rw [naturalreplaceF_def, naturalreplaceF_def]
  simp only [hk2, hn0, hn1, or_self, ↓reduceIte, Nat.add_sub_cancel]
  rw [choose_two_succ n, show n.choose 2 + n + (n + 1 + 1) * k =
      (n.choose 2 + (n + 1) * k) + (n + k) by ring, pow_add,
    show (-1 : K) ^ n = (-1 : K) ^ (n - 1) * (-1) by
      nth_rw 1 [← Nat.sub_add_cancel hn, pow_succ]]
  calc (-1 : K) ^ (n - 1) * (-1) *
        (q ^ (n.choose 2 + (n + 1) * k) * q ^ (n + k)) / TauCeti.qPochhammer q q k *
        QAnalogue.qBinom q (k - 2) n
      = -(q ^ (n + k)) * ((-1 : K) ^ (n - 1) * q ^ (n.choose 2 + (n + 1) * k) /
          TauCeti.qPochhammer q q k) *
          (QAnalogue.qBinom q (k - 2) n * (1 - q ^ n)) / (1 - q ^ n) := by
        field_simp [hq_k, h1n]
    _ = _ := by rw [hqb]; field_simp [hq_k, h1n]

private lemma naturalreplaceF_step_n2 [Field K] {q : K}
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) :
    naturalreplaceF q k (n + 2) =
      q ^ (2 * n + 2 * k + 1) * (1 - q ^ (k - n - 1)) * (1 - q ^ (k - n - 2)) /
        ((1 - q ^ n) * (1 - q ^ (n + 1))) * naturalreplaceF q k n := by
  by_cases hkn1 : k = n + 1
  · subst hkn1
    have hlt : n + 1 - 2 < n + 1 := by omega
    rw [naturalreplaceF_def]
    simp [show ¬ n + 1 < 2 by omega]
  · have hk2 : n + 2 ≤ k := by omega
    have h1 := naturalreplaceF_step_n hq1 (n := n + 1) (by omega) hk2
    have h0 := naturalreplaceF_step_n hq1 hn hk
    rw [h1, h0, show n + 1 + k = n + k + 1 by ring, show k - (n + 1) - 1 = k - n - 2 by omega]
    have h1n : 1 - q ^ n ≠ 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simpa [Nat.add_comm] using hq1 m
    have h1n1 : 1 - q ^ (n + 1) ≠ 0 := hq1 n
    rw [show 2 * n + 2 * k + 1 = (n + k + 1) + (n + k) by ring, pow_add]
    field_simp [h1n, h1n1]
    ring

private lemma naturalreplaceF_step_k [Field K] {q : K}
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {n k : ℕ} (hn : 1 ≤ n) (hk : n + 1 ≤ k) :
    naturalreplaceF q (k + 1) n =
      q ^ (n + 1) * (1 - q ^ (k - 1)) / ((1 - q ^ (k + 1)) * (1 - q ^ (k - n))) *
        naturalreplaceF q k n := by
  have hk2 : ¬ k < 2 := by omega
  have hk12 : ¬ k + 1 < 2 := by omega
  have hn0 : n ≠ 0 := by omega
  have hq_k : TauCeti.qPochhammer q q k ≠ 0 := qPochhammer_self_ne_zero_of_all hq1 k
  have h1k1 : 1 - q ^ (k + 1) ≠ 0 := hq1 k
  have h1kn : 1 - q ^ (k - n) ≠ 0 := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    have hsub : k - n = m + 1 := by omega
    rw [hsub]; exact hq1 m
  have hqb := qBinom_succ_mul_one_sub q (k - 2) (n - 1)
  have hsub1 : k - 2 + 1 = k - 1 := by omega
  have hsub2 : k - 1 - (n - 1) = k - n := by omega
  rw [hsub1, hsub2] at hqb
  rw [naturalreplaceF_def, naturalreplaceF_def]
  simp only [hk2, hk12, hn0, or_self, ↓reduceIte]
  rw [show k + 1 - 2 = k - 1 by omega, TauCeti.qPochhammer_succ q q k, ← pow_succ' q k,
    show n.choose 2 + (n + 1) * (k + 1) = (n.choose 2 + (n + 1) * k) + (n + 1) by ring, pow_add]
  calc (-1 : K) ^ (n - 1) * (q ^ (n.choose 2 + (n + 1) * k) * q ^ (n + 1)) /
        (TauCeti.qPochhammer q q k * (1 - q ^ (k + 1))) * QAnalogue.qBinom q (k - 1) (n - 1)
      = q ^ (n + 1) * ((-1 : K) ^ (n - 1) * q ^ (n.choose 2 + (n + 1) * k) /
          TauCeti.qPochhammer q q k) *
          (QAnalogue.qBinom q (k - 1) (n - 1) * (1 - q ^ (k - n))) /
          ((1 - q ^ (k + 1)) * (1 - q ^ (k - n))) := by
        field_simp [hq_k, h1k1, h1kn]
    _ = _ := by rw [hqb]; field_simp [hq_k, h1k1, h1kn]

private lemma qZeilberger_poly_eq_one [Field K] {q : K} (hq0 : q ≠ 0)
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    naturalreplaceP3 q n =
      naturalreplaceR q n (n + 2) *
        (q ^ (n + 1) * (1 - q ^ n) / ((1 - q ^ (n + 2)) * (1 - q))) := by
  set X : K := q ^ n
  have h1n : 1 - X ≠ 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [X, Nat.add_comm] using hq1 m
  have h1n1 : 1 - q * X ≠ 0 := by simpa [X, pow_succ'] using hq1 n
  have h1n2 : 1 - q ^ 2 * X ≠ 0 := by
    have := hq1 (n + 1)
    rwa [pow_succ', pow_succ', ← mul_assoc, ← pow_two] at this
  have h1q : 1 - q ≠ 0 := by simpa using hq1 0
  rw [naturalreplaceP3_def, naturalreplaceR_def]
  rw [show q ^ (n + 1) = q * X by rw [pow_succ'],
    show q ^ (n + 2) = q ^ 2 * X by rw [pow_add, pow_two]; ring,
    show q ^ (2 * n + 3) = q ^ 3 * X ^ 2 by rw [pow_add, pow_mul]; ring,
    show q ^ (3 * n + 3) = q ^ 3 * X ^ 3 by rw [pow_add, pow_mul]; ring,
    show q ^ (4 * n + 6) = q ^ 6 * X ^ 4 by rw [pow_add, pow_mul]; ring,
    show q ^ (5 * n + 6) = q ^ 6 * X ^ 5 by rw [pow_add, pow_mul]; ring,
    show q ^ (n + 2 + n + 2) = q ^ 4 * X ^ 2 by
      rw [show n + 2 + n + 2 = 2 * n + 4 by ring, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + 2 * n + 1) = q ^ 3 * X ^ 3 by
      rw [show n + 2 + 2 * n + 1 = 3 * n + 3 by ring, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + 2 * n + 3) = q ^ 5 * X ^ 3 by
      rw [show n + 2 + 2 * n + 3 = 3 * n + 5 by ring, pow_add, pow_mul]; ring,
    show q ^ (2 * (n + 2) + 2 * n + 1) = q ^ 5 * X ^ 4 by
      rw [show 2 * (n + 2) + 2 * n + 1 = 4 * n + 5 by ring, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + 3 * n + 3) = q ^ 5 * X ^ 4 by
      rw [show n + 2 + 3 * n + 3 = 4 * n + 5 by ring, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + 4 * n + 4) = q ^ 6 * X ^ 5 by
      rw [show n + 2 + 4 * n + 4 = 5 * n + 6 by ring, pow_add, pow_mul]; ring,
    show q ^ (2 * (n + 2)) = q ^ 4 * X ^ 2 by
      rw [show 2 * (n + 2) = 2 * n + 4 by ring, pow_add, pow_mul]; ring,
    show q ^ n = X from rfl]
  field_simp [hq0, h1n, h1n1, h1n2, h1q]
  ring

private lemma qZeilberger_poly_eq_add [Field K] {q : K} (hq0 : q ≠ 0)
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (n m : ℕ) (hn : 1 ≤ n) :
    naturalreplaceP1 q n * (q ^ (2 * n + 2 * (n + 2 + m) + 1) * (1 - q ^ (m + 1)) * (1 - q ^ m) /
        ((1 - q ^ n) * (1 - q ^ (n + 1)))) +
      naturalreplaceP2 q n * (-(q ^ (n + (n + 2 + m))) * (1 - q ^ (m + 1)) / (1 - q ^ n)) +
      naturalreplaceP3 q n =
      naturalreplaceR q n (n + 2 + m + 1) *
        (q ^ (n + 1) * (1 - q ^ (n + 1 + m)) /
          ((1 - q ^ (n + 2 + m + 1)) * (1 - q ^ (m + 2)))) -
        naturalreplaceR q n (n + 2 + m) := by
  set X : K := q ^ n
  set Y : K := q ^ m
  have h1n : 1 - X ≠ 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [X, Nat.add_comm] using hq1 j
  have h1n1 : 1 - q * X ≠ 0 := by simpa [X, pow_succ'] using hq1 n
  have h1k1 : 1 - q ^ 3 * X * Y ≠ 0 := by
    have hk1 := hq1 (n + 2 + m)
    rwa [show n + 2 + m + 1 = 3 + n + m by ring, pow_add, pow_add] at hk1
  have h1m2 : 1 - q ^ 2 * Y ≠ 0 := by
    have hm2 := hq1 (m + 1)
    rwa [show m + 1 + 1 = 2 + m by ring, pow_add] at hm2
  rw [naturalreplaceP1_def, naturalreplaceP2_def, naturalreplaceP3_def,
    naturalreplaceR_def, naturalreplaceR_def]
  rw [show q ^ (n + 1) = q * X by rw [pow_succ'],
    show q ^ (n + 2) = q ^ 2 * X by rw [pow_add, pow_two]; ring,
    show q ^ (m + 1) = q * Y by rw [pow_succ'],
    show q ^ (m + 2) = q ^ 2 * Y by rw [pow_add, pow_two]; ring,
    show q ^ (n + 2 + m) = q ^ 2 * X * Y by rw [pow_add, pow_add, pow_two]; ring,
    show q ^ (n + 2 + m + 1) = q ^ 3 * X * Y by
      rw [show n + 2 + m + 1 = 3 + n + m by ring, pow_add, pow_add],
    show q ^ (n + 1 + m) = q * X * Y by
      rw [show n + 1 + m = 1 + n + m by ring, pow_add, pow_add, pow_one],
    show q ^ (2 * n + 1) = q * X ^ 2 by rw [pow_add, pow_mul]; ring,
    show q ^ (2 * n + 3) = q ^ 3 * X ^ 2 by rw [pow_add, pow_mul]; ring,
    show q ^ (2 * n + 4) = q ^ 4 * X ^ 2 by rw [pow_add, pow_mul]; ring,
    show q ^ (3 * n + 3) = q ^ 3 * X ^ 3 by rw [pow_add, pow_mul]; ring,
    show q ^ (3 * n + 4) = q ^ 4 * X ^ 3 by rw [pow_add, pow_mul]; ring,
    show q ^ (4 * n + 4) = q ^ 4 * X ^ 4 by rw [pow_add, pow_mul]; ring,
    show q ^ (4 * n + 6) = q ^ 6 * X ^ 4 by rw [pow_add, pow_mul]; ring,
    show q ^ (5 * n + 6) = q ^ 6 * X ^ 5 by rw [pow_add, pow_mul]; ring,
    show q ^ (2 * n + 2 * (n + 2 + m) + 1) = q ^ 5 * X ^ 4 * Y ^ 2 by
      rw [show 2 * n + 2 * (n + 2 + m) + 1 = 4 * n + 2 * m + 5 by ring,
        pow_add, pow_add, pow_mul, pow_mul]; ring,
    show q ^ (n + (n + 2 + m)) = q ^ 2 * X ^ 2 * Y by
      rw [show n + (n + 2 + m) = 2 * n + m + 2 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 1 + n + 2) = q ^ 5 * X ^ 2 * Y by
      rw [show n + 2 + m + 1 + n + 2 = 2 * n + m + 5 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 1 + 2 * n + 1) = q ^ 4 * X ^ 3 * Y by
      rw [show n + 2 + m + 1 + 2 * n + 1 = 3 * n + m + 4 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 1 + 2 * n + 3) = q ^ 6 * X ^ 3 * Y by
      rw [show n + 2 + m + 1 + 2 * n + 3 = 3 * n + m + 6 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (2 * (n + 2 + m + 1) + 2 * n + 1) = q ^ 7 * X ^ 4 * Y ^ 2 by
      rw [show 2 * (n + 2 + m + 1) + 2 * n + 1 = 4 * n + 2 * m + 7 by ring,
        pow_add, pow_add, pow_mul, pow_mul]; ring,
    show q ^ (n + 2 + m + 1 + 3 * n + 3) = q ^ 6 * X ^ 4 * Y by
      rw [show n + 2 + m + 1 + 3 * n + 3 = 4 * n + m + 6 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 1 + 4 * n + 4) = q ^ 7 * X ^ 5 * Y by
      rw [show n + 2 + m + 1 + 4 * n + 4 = 5 * n + m + 7 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (2 * (n + 2 + m + 1)) = q ^ 6 * X ^ 2 * Y ^ 2 by
      rw [show 2 * (n + 2 + m + 1) = 2 * n + 2 * m + 6 by ring,
        pow_add, pow_add, pow_mul, pow_mul]; ring,
    show q ^ (n + 2 + m + n + 2) = q ^ 4 * X ^ 2 * Y by
      rw [show n + 2 + m + n + 2 = 2 * n + m + 4 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 2 * n + 1) = q ^ 3 * X ^ 3 * Y by
      rw [show n + 2 + m + 2 * n + 1 = 3 * n + m + 3 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 2 * n + 3) = q ^ 5 * X ^ 3 * Y by
      rw [show n + 2 + m + 2 * n + 3 = 3 * n + m + 5 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (2 * (n + 2 + m) + 2 * n + 1) = q ^ 5 * X ^ 4 * Y ^ 2 by
      rw [show 2 * (n + 2 + m) + 2 * n + 1 = 4 * n + 2 * m + 5 by ring,
        pow_add, pow_add, pow_mul, pow_mul]; ring,
    show q ^ (n + 2 + m + 3 * n + 3) = q ^ 5 * X ^ 4 * Y by
      rw [show n + 2 + m + 3 * n + 3 = 4 * n + m + 5 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (n + 2 + m + 4 * n + 4) = q ^ 6 * X ^ 5 * Y by
      rw [show n + 2 + m + 4 * n + 4 = 5 * n + m + 6 by ring, pow_add, pow_add, pow_mul]; ring,
    show q ^ (2 * (n + 2 + m)) = q ^ 4 * X ^ 2 * Y ^ 2 by
      rw [show 2 * (n + 2 + m) = 2 * n + 2 * m + 4 by ring,
        pow_add, pow_add, pow_mul, pow_mul]; ring,
    show q ^ n = X from rfl]
  field_simp [hq0, h1n, h1n1, h1k1, h1m2]
  ring

/-- The $q$-Zeilberger creative-telescoping identity for `naturalreplaceF`:
$p_1(n) F(k, n + 2) + p_2(n) F(k, n + 1) + p_3(n) F(k, n) =
\mathcal{R}(n, k + 1) F(k + 1, n) - \mathcal{R}(n, k) F(k, n)$
for all $1 \le n$, $1 \le k$, $q \ne 0$, and $1 - q^{m + 1} \ne 0$. -/
theorem qZeilberger_naturalreplace [Field K] {q : K} (hq0 : q ≠ 0)
    (hq1 : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    naturalreplaceP1 q n * naturalreplaceF q k (n + 2) +
        naturalreplaceP2 q n * naturalreplaceF q k (n + 1) +
        naturalreplaceP3 q n * naturalreplaceF q k n =
      naturalreplaceR q n (k + 1) * naturalreplaceF q (k + 1) n -
        naturalreplaceR q n k * naturalreplaceF q k n := by
  by_cases hkn : k ≤ n
  · have hF0 : ∀ r : ℕ, n ≤ r → naturalreplaceF q k r = 0 := fun r hr ↦ by
      by_cases hk2 : k < 2
      · exact naturalreplaceF_of_lt_two q hk2 r
      · rw [naturalreplaceF_def]
        split_ifs
        · rfl
        · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
    rw [hF0 (n + 2) (by omega), hF0 (n + 1) (by omega), hF0 n le_rfl,
      mul_zero, mul_zero, mul_zero, add_zero, add_zero, mul_zero, sub_zero]
    by_cases hkeq : k = n
    · subst hkeq
      rw [naturalreplaceR_def, sub_self, mul_zero, zero_div, zero_mul, zero_mul]
    · have hklt : k < n := lt_of_le_of_ne hkn hkeq
      have hFk1 : naturalreplaceF q (k + 1) n = 0 := by
        rw [naturalreplaceF_def]
        split_ifs
        · rfl
        · rw [show k + 1 - 2 = k - 1 by omega, QAnalogue.qBinom_eq_zero_of_lt q (by omega),
            mul_zero]
      rw [hFk1, mul_zero]
  · have hle : n + 1 ≤ k := by omega
    rw [naturalreplaceF_step_n2 hq1 hn hle, naturalreplaceF_step_n hq1 hn hle,
      naturalreplaceF_step_k hq1 hn hle]
    by_cases hkn1 : k = n + 1
    · subst hkn1
      have hR0 : naturalreplaceR q n (n + 1) = 0 := by
        rw [naturalreplaceR_def, sub_self, mul_zero, zero_div, zero_mul]
      simp only [Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul,
        zero_div, add_zero, zero_add, hR0, sub_zero]
      rw [qZeilberger_poly_eq_one hq0 hq1 n hn]
      simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 - 1 = n by omega, pow_one]
      ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : n + 2 ≤ k)
      rw [show m + (n + 2) = n + 2 + m by ring]
      have h1 : n + 2 + m - n - 1 = m + 1 := by omega
      have h2 : n + 2 + m - n - 2 = m := by omega
      have h3 : n + 2 + m - 1 = n + 1 + m := by omega
      have h4 : n + 2 + m - n = m + 2 := by omega
      rw [h1, h2, h3, h4]
      have hpoly := qZeilberger_poly_eq_add hq0 hq1 n m hn
      linear_combination naturalreplaceF q (n + 2 + m) n * hpoly

/-- Partial-fraction identity:
$\frac{1}{1 - q} \left( \frac{1}{1 - q^j + q^{2 j}} - \frac{q}{1 - q^{j + 1} + q^{2 (j + 1)}}
\right) = \frac{1 - q^{2 j + 1}}{(1 - q^j + q^{2 j}) (1 - q^{j + 1} + q^{2 (j + 1)})}$. -/
theorem partial_fraction_naturalreplace [Field K] {q : K} {j : ℕ} (hq : 1 - q ≠ 0)
    (hj : 1 - q ^ j + q ^ (2 * j) ≠ 0) (hj1 : 1 - q ^ (j + 1) + q ^ (2 * (j + 1)) ≠ 0) :
    1 / (1 - q) *
        (1 / (1 - q ^ j + q ^ (2 * j)) - q / (1 - q ^ (j + 1) + q ^ (2 * (j + 1)))) =
      (1 - q ^ (2 * j + 1)) /
        ((1 - q ^ j + q ^ (2 * j)) * (1 - q ^ (j + 1) + q ^ (2 * (j + 1)))) := by
  set A : K := q ^ j
  have hj' : 1 - A + A ^ 2 ≠ 0 := by
    simpa [A, pow_mul, mul_comm 2 j] using hj
  have hj1' : 1 - q * A + q ^ 2 * A ^ 2 ≠ 0 := by
    have hq2 : q ^ (2 * (j + 1)) = q ^ 2 * A ^ 2 := by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, pow_mul]; ring
    rwa [pow_succ', hq2] at hj1
  rw [show q ^ (j + 1) = q * A by rw [pow_succ'],
    show q ^ (2 * j) = A ^ 2 by rw [mul_comm, pow_mul],
    show q ^ (2 * (j + 1)) = q ^ 2 * A ^ 2 by
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, pow_add, pow_mul]; ring,
    show q ^ (2 * j + 1) = q * A ^ 2 by rw [pow_succ', mul_comm 2 j, pow_mul]]
  field_simp [hq, hj', hj1']
  ring

end ZeilbergerAlgebra

/-! ### Part 2: Analytic Denominators and $f(1), f(2)$ Base Evaluations -/

section BaseEvaluations

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Nonvanishing of $1 - q^k + q^{2 k}$ for $\lVert q \rVert < 1$ and $1 \le k$. -/
theorem one_sub_pow_add_pow_two_mul_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - q ^ k + q ^ (2 * k) ≠ 0 := by
  intro h
  have hmul : (1 + q ^ k) * (1 - q ^ k + q ^ (2 * k)) = 1 + q ^ (3 * k) := by
    rw [show 2 * k = k + k by ring, show 3 * k = k + k + k by ring, pow_add, pow_add]
    ring
  rw [h, mul_zero] at hmul
  have hq3k : ‖q ^ (3 * k)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have h1 : q ^ (3 * k) = -1 := eq_neg_of_add_eq_zero_right hmul.symm
  rw [h1, norm_neg, norm_one] at hq3k
  exact lt_irrefl 1 hq3k

private lemma one_sub_pow_succ_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    1 - q ^ (m + 1) ≠ 0 := fun h ↦ by
  have hlt : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero m)
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact lt_irrefl 1 hlt

private lemma naturalreplaceF_one_right (q : 𝕜) (n : ℕ) :
    naturalreplaceF q n 1 = if n < 2 then 0 else q ^ (2 * n) / TauCeti.qPochhammer q q n := by
  rw [naturalreplaceF_def]
  by_cases hn : n < 2
  · simp [hn]
  · simp [hn]

private lemma naturalreplaceF_two_right {q : 𝕜} (hq1 : 1 - q ≠ 0) (n : ℕ) :
    naturalreplaceF q n 2 =
      if n < 2 then 0
      else -(q / (1 - q)) * (q ^ (3 * n) / TauCeti.qPochhammer q q n * (1 - q ^ (n - 2))) := by
  rw [naturalreplaceF_def]
  by_cases hn : n < 2
  · simp [hn]
  · simp only [hn, show (2 : ℕ) = 0 ↔ False by decide, or_self, ↓reduceIte,
      show (2 : ℕ) - 1 = 1 by decide, pow_one, show Nat.choose 2 2 = 1 by decide,
      show 2 + 1 = 3 by decide, QAnalogue.qBinom_one_right,
      QCalculus.qInt_eq_one_sub_pow_div (sub_ne_zero.mp hq1).symm]
    rw [pow_add, pow_one]
    ring

private lemma tsum_if_lt_two_eq [CompleteSpace 𝕜] {f : ℕ → 𝕜} (hf : Summable f) :
    (∑' n : ℕ, (if n < 2 then 0 else f n)) = (∑' n : ℕ, f n) - f 0 - f 1 := by
  have hsplit := hf.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
  have hs2 : Summable fun n : ℕ ↦ (if n < 2 then 0 else f n) := by
    rw [← summable_nat_add_iff 2]
    exact (hf.comp_injective (add_left_injective 2)).congr fun m ↦ by
      simp only [Function.comp_apply, show ¬ m + 2 < 2 by omega, ↓reduceIte]
  rw [← hs2.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [show (0 : ℕ) < 2 by decide, ↓reduceIte, show (1 : ℕ) < 2 by decide, zero_add]
  have hshift : (∑' m : ℕ, (if m + 2 < 2 then 0 else f (m + 2))) = ∑' m : ℕ, f (m + 2) :=
    tsum_congr fun m ↦ by simp only [show ¬ m + 2 < 2 by omega, ↓reduceIte]
  rw [hshift, ← hsplit]
  ring

section CompleteBase

variable [CompleteSpace 𝕜]

/-- Closed form for the base $k = 1$ sum
$f(1) = \sum_{n = 2}^\infty F(n, 1) = (q^2; q)_\infty^{-1} - 1 - \frac{q^2}{1 - q}$. -/
theorem f1_naturalreplace {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, naturalreplaceF q n 1) =
      (TauCeti.qPochhammerInf (q ^ 2) q)⁻¹ - 1 - q ^ 2 / (1 - q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hs : Summable fun n : ℕ ↦ (q ^ 2) ^ n / TauCeti.qPochhammer q q n :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq2).summable
  have hcongr : (∑' n : ℕ, naturalreplaceF q n 1) =
      ∑' n : ℕ, (if n < 2 then 0 else (q ^ 2) ^ n / TauCeti.qPochhammer q q n) :=
    tsum_congr fun n ↦ by
      rw [naturalreplaceF_one_right, ← pow_mul]
  rw [hcongr, tsum_if_lt_two_eq hs, QCalculus.tsum_inv_qPochhammer_mul_pow hq hq2]
  simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, pow_one, TauCeti.qPochhammer_one,
    one_div]

/-- Closed form for the base $k = 2$ sum
$f(2) = \sum_{n = 2}^\infty F(n, 2) = \frac{(1 - q)(1 + q)(1 - q^2 - q^3)}{q (q; q)_\infty} -
\frac{1 - q^2 + q^4}{(1 - q) q}$. -/
theorem f2_naturalreplace {q : 𝕜} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, naturalreplaceF q n 2) =
      (1 - q) * (1 + q) * (1 - q ^ 2 - q ^ 3) / (q * TauCeti.qPochhammerInf q q) -
        (1 - q ^ 2 + q ^ 4) / ((1 - q) * q) := by
  have hq1 : 1 - q ≠ 0 := by simpa using one_sub_pow_succ_ne_zero hq 0
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs3 : Summable fun n : ℕ ↦ (q ^ 3) ^ n / TauCeti.qPochhammer q q n :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq3).summable
  have hs4 : Summable fun n : ℕ ↦ (q ^ 4) ^ n / TauCeti.qPochhammer q q n :=
    (QCalculus.hasSum_inv_qPochhammer_mul_pow hq hq4).summable
  have hs3' :
      Summable fun n : ℕ ↦ (if n < 2 then 0 else (q ^ 3) ^ n / TauCeti.qPochhammer q q n) := by
    rw [← summable_nat_add_iff 2]
    exact (hs3.comp_injective (add_left_injective 2)).congr fun m ↦ by
      simp only [Function.comp_apply, show ¬ m + 2 < 2 by omega, ↓reduceIte]
  have hs4' :
      Summable fun n : ℕ ↦ (if n < 2 then 0 else (q ^ 4) ^ n / TauCeti.qPochhammer q q n) := by
    rw [← summable_nat_add_iff 2]
    exact (hs4.comp_injective (add_left_injective 2)).congr fun m ↦ by
      simp only [Function.comp_apply, show ¬ m + 2 < 2 by omega, ↓reduceIte]
  have hterm : ∀ n : ℕ, naturalreplaceF q n 2 =
      -(q / (1 - q)) * ((if n < 2 then 0 else (q ^ 3) ^ n / TauCeti.qPochhammer q q n) -
        (q ^ 2)⁻¹ * (if n < 2 then 0 else (q ^ 4) ^ n / TauCeti.qPochhammer q q n)) := fun n ↦ by
    rw [naturalreplaceF_two_right hq1]
    by_cases hn : n < 2
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hsub : 4 * n = 3 * n + (n - 2) + 2 := by omega
      rw [← pow_mul, ← pow_mul, hsub, pow_add, pow_add]
      field_simp [hq0]
  rw [tsum_congr hterm, tsum_mul_left, hs3'.tsum_sub (hs4'.mul_left _), tsum_mul_left,
    tsum_if_lt_two_eq hs3, tsum_if_lt_two_eq hs4, QCalculus.tsum_inv_qPochhammer_mul_pow hq hq3,
    QCalculus.tsum_inv_qPochhammer_mul_pow hq hq4]
  simp only [pow_zero, TauCeti.qPochhammer_zero, div_one, pow_one, TauCeti.qPochhammer_one,
    one_div]
  have hinf_eq : TauCeti.qPochhammerInf q q =
      (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * TauCeti.qPochhammerInf (q ^ 4) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq q,
      TauCeti.qPochhammerInf_eq_mul_shift hq (q * q),
      TauCeti.qPochhammerInf_eq_mul_shift hq (q * q * q)]
    rw [show q * q = q ^ 2 by ring, show q ^ 2 * q = q ^ 3 by ring, show q ^ 3 * q = q ^ 4 by ring]
    ring
  have hinf3 : TauCeti.qPochhammerInf (q ^ 3) q =
      (1 - q ^ 3) * TauCeti.qPochhammerInf (q ^ 4) q := by
    rw [TauCeti.qPochhammerInf_eq_mul_shift hq (q ^ 3), show q ^ 3 * q = q ^ 4 by ring]
  have h1q2 : 1 - q ^ 2 ≠ 0 := one_sub_pow_succ_ne_zero hq 1
  have h1q3 : 1 - q ^ 3 ≠ 0 := one_sub_pow_succ_ne_zero hq 2
  have hinf4 : TauCeti.qPochhammerInf (q ^ 4) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq4
  rw [hinf3, hinf_eq]
  field_simp [hq0, hq1, h1q2, h1q3, hinf4]
  ring

end CompleteBase

end BaseEvaluations

/-! ### Part 3: First Truncated Pentagonal Variant, Infinite Limit, and Erratum -/

section NaturalReplace

variable {𝕜 : Type*} [NormedField 𝕜]

private lemma three_mul_choose_two_add (j : ℕ) :
    3 * j.choose 2 + j = j * (3 * j - 1) / 2 := by
  have hmul : (3 * j.choose 2 + j) * 2 = j * (3 * j - 1) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [choose_two_succ]
      cases j with
      | zero => simp
      | succ m =>
        have h1 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
        have h2 : 3 * (m + 2) - 1 = 3 * m + 5 := by omega
        rw [h1] at ih
        rw [h2]
        linarith
  exact (Nat.div_eq_of_eq_mul_left zero_lt_two hmul.symm).symm

private lemma choose_two_add_sq_add (k : ℕ) :
    k.choose 2 + k ^ 2 + k = k * (3 * k - 1) / 2 + k := by
  have h2 : 2 * k.choose 2 + k = k ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [choose_two_succ]; linarith
  rw [← three_mul_choose_two_add k]
  omega

private lemma pentagonalExp_succ (k : ℕ) :
    (k + 1) * (3 * (k + 1) - 1) / 2 = k * (3 * k - 1) / 2 + 3 * k + 1 := by
  rw [← three_mul_choose_two_add (k + 1), ← three_mul_choose_two_add k, choose_two_succ]
  omega

private lemma le_pentagonalExp (j : ℕ) : j ≤ j * (3 * j - 1) / 2 := by
  rw [← three_mul_choose_two_add j]
  omega

private lemma sum_naturalreplace_lhs_eq (q : 𝕜) (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    (∑ j ∈ Finset.range k, (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j)) =
      1 + (∑ j ∈ Finset.range k, QSeries.truncatedPentagonalTerm 1 q q j) -
        (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    norm_num [QSeries.truncatedPentagonalTerm_zero, TauCeti.qPochhammer_one]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1), ih (by omega)]
    set k' : ℕ := m + 1
    have hqk : TauCeti.qPochhammer q q k' ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k'
    have hT : QSeries.truncatedPentagonalTerm 1 q q k' =
        (-1 : 𝕜) ^ k' * q ^ (k' * (3 * k' - 1) / 2 + k') * (1 - q ^ (2 * k' + 1)) := by
      rw [QSeries.truncatedPentagonalTerm_def, QSeries.pentagonalTruncPoly_one, one_mul,
        div_self hqk, mul_one,
        show (2 * 1 + 1) * k'.choose 2 + k' = 3 * k'.choose 2 + k' by ring,
        three_mul_choose_two_add k', ← pow_succ' q (2 * k'),
        mul_assoc ((-1 : 𝕜) ^ k'), ← pow_add q (k' * (3 * k' - 1) / 2) k']
    rw [hT, pentagonalExp_succ k', pow_add q (k' * (3 * k' - 1) / 2) k',
      show k' * (3 * k' - 1) / 2 + 3 * k' + 1 =
        k' * (3 * k' - 1) / 2 + k' + (2 * k' + 1) by ring,
      pow_add q (k' * (3 * k' - 1) / 2 + k') (2 * k' + 1),
      pow_add q (k' * (3 * k' - 1) / 2) k', pow_succ (-1 : 𝕜) k']
    ring

section CompleteSection2

variable [CompleteSpace 𝕜]

private lemma summable_tailRatio {q : 𝕜} (hq : ‖q‖ < 1) {k c : ℕ} (hc : 1 ≤ c) :
    Summable fun m : ℕ ↦ (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + c))⁻¹ := by
  have hqkp : ‖q ^ (k + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hqb : Summable fun m : ℕ ↦ ‖(q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : 𝕜) hq hqkp).congr fun m ↦ by
      rw [TauCeti.qPochhammer_zero_left, one_div, inv_mul_eq_div]
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (hqb.mul_right (1 - ‖q‖)⁻¹)).of_norm
  rw [norm_mul, norm_inv]
  have h1q : 1 - ‖q‖ ≤ ‖1 - q ^ (m + c)‖ := by
    have hqpow : ‖q ^ (m + c)‖ ≤ ‖q‖ := by
      rw [norm_pow]; exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    linarith [norm_sub_norm_le (1 : 𝕜) (q ^ (m + c)), norm_one (α := 𝕜)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hq) h1q) (norm_nonneg _)

private lemma qPochhammerInf_mul_tsum_tailRatio {q : 𝕜} (hq : ‖q‖ < 1) {k c : ℕ} (hc : 1 ≤ c) :
    TauCeti.qPochhammerInf q q *
        (∑' m : ℕ, (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + c))⁻¹) =
      ∑' j : ℕ, q ^ (c * j) * TauCeti.qPochhammer q q (k + j) := by
  let z : 𝕜 := q ^ (k + 1)
  let F : ℕ × ℕ → 𝕜 := fun p ↦ (z ^ p.1 / TauCeti.qPochhammer q q p.1) * q ^ ((p.1 + c) * p.2)
  have hz : ‖z‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero k)
  have hsz : Summable fun m : ℕ ↦ ‖z ^ m / TauCeti.qPochhammer q q m‖ :=
    (QCalculus.summable_norm_qBinomial_term (0 : 𝕜) hq hz).congr fun m ↦ by
      rw [TauCeti.qPochhammer_zero_left, one_div, inv_mul_eq_div]
  have hqc : ‖q‖ ^ c < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hsqc : Summable fun j : ℕ ↦ ‖q ^ (c * j)‖ := by
    simpa only [norm_pow, pow_mul] using
      summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) c) hqc
  have hF_norm : Summable fun p : ℕ × ℕ ↦ ‖F p‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (summable_mul_of_summable_norm (f := fun m : ℕ ↦ ‖z ^ m / TauCeti.qPochhammer q q m‖)
        (g := fun j : ℕ ↦ ‖q ^ (c * j)‖)
        (by simpa only [norm_norm] using hsz) (by simpa only [norm_norm] using hsqc))
    dsimp only [F]
    rw [norm_mul, norm_pow, norm_pow, add_mul, pow_add, mul_comm (‖q‖ ^ (p.1 * p.2)), ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)
  have hF : Summable F := hF_norm.of_norm
  have hrow : (∑' p : ℕ × ℕ, F p) =
      ∑' m : ℕ, z ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + c))⁻¹ := by
    rw [hF.tsum_prod]
    refine tsum_congr fun m ↦ ?_
    dsimp only [F]
    rw [tsum_mul_left]
    congr 1
    have hqmc : ‖q ^ (m + c)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [← tsum_geometric_of_norm_lt_one hqmc]
    exact tsum_congr fun j ↦ by rw [← pow_mul]
  have hcol : (∑' p : ℕ × ℕ, F p) =
      ∑' j : ℕ, q ^ (c * j) / TauCeti.qPochhammerInf (z * q ^ j) q := by
    have hF_swap : Summable fun p : ℕ × ℕ ↦ F (p.2, p.1) :=
      (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq F]
    change (∑' p : ℕ × ℕ, F (p.2, p.1)) = _
    rw [hF_swap.tsum_prod]
    refine tsum_congr fun j ↦ ?_
    dsimp only [F]
    have hq_exp : ∀ m : ℕ, (z ^ m / TauCeti.qPochhammer q q m) * q ^ ((m + c) * j) =
        q ^ (c * j) * ((z * q ^ j) ^ m / TauCeti.qPochhammer q q m) := fun m ↦ by
      calc (z ^ m / TauCeti.qPochhammer q q m) * q ^ ((m + c) * j)
          = q ^ (c * j) * (z ^ m * (q ^ j) ^ m / TauCeti.qPochhammer q q m) := by
            rw [add_mul, pow_add, ← pow_mul, mul_comm m j]; ring
        _ = q ^ (c * j) * ((z * q ^ j) ^ m / TauCeti.qPochhammer q q m) := by rw [← mul_pow]
    simp_rw [hq_exp]
    rw [tsum_mul_left]
    have hzj : ‖z * q ^ j‖ < 1 := by
      rw [norm_mul, norm_pow q j]
      exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
    rw [QCalculus.tsum_inv_qPochhammer_mul_pow hq hzj]
    ring
  rw [← hrow, hcol, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  have hzj : ‖z * q ^ j‖ < 1 := by
    rw [norm_mul, norm_pow q j]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  have hne : TauCeti.qPochhammerInf (q * q ^ (k + j)) q ≠ 0 := by
    refine TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq ?_
    rw [← pow_succ', show k + j + 1 = k + 1 + j by ring, pow_add]
    exact hzj
  have hinf := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq q (k + j)
  rw [show z * q ^ j = q * q ^ (k + j) by
    dsimp only [z]; rw [← pow_add, ← pow_succ']; congr 1; ring, hinf]
  field_simp [hne]

omit [CompleteSpace 𝕜] in
private lemma naturalreplace_rhs_term_add {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (1 - q) * (if m + (k + 1) < 2 then 0
      else q ^ (k.choose 2 + (k + 1) * (m + (k + 1))) /
        TauCeti.qPochhammer q q (m + (k + 1)) * QAnalogue.qBinom q (m + (k + 1) - 2) (k - 1)) =
      (q ^ (k.choose 2 + (k + 1) ^ 2) / TauCeti.qPochhammer q q (k - 1)) *
        ((q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹ -
          q * ((q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + (k + 1)))⁻¹)) := by
  have hge2 : ¬ m + (k + 1) < 2 := by omega
  simp only [hge2, ↓reduceIte]
  have hsub1 : m + (k + 1) - 2 = m + (k - 1) := by omega
  have hle : k - 1 ≤ m + (k - 1) := by omega
  have hsub2 : m + (k - 1) - (k - 1) = m := by omega
  rw [hsub1, QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq hle, hsub2]
  have hqm : TauCeti.qPochhammer q q m ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
  have hqk : TauCeti.qPochhammer q q (k - 1) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - 1)
  have hqmk : TauCeti.qPochhammer q q (m + (k - 1)) ≠ 0 :=
    QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + (k - 1))
  have h1mk : 1 - q ^ (m + k) ≠ 0 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simpa [Nat.add_assoc] using one_sub_pow_succ_ne_zero hq (m + d)
  have h1mk1 : 1 - q ^ (m + (k + 1)) ≠ 0 := one_sub_pow_succ_ne_zero hq (m + k)
  have hpoch : TauCeti.qPochhammer q q (m + (k + 1)) =
      TauCeti.qPochhammer q q (m + (k - 1)) * (1 - q ^ (m + k)) * (1 - q ^ (m + (k + 1))) := by
    have heq1 : m + (k + 1) = (m + k) + 1 := by omega
    have heq2 : m + k = (m + (k - 1)) + 1 := by omega
    rw [heq1, TauCeti.qPochhammer_succ, ← pow_succ', ← heq1, heq2, TauCeti.qPochhammer_succ,
      ← pow_succ', ← heq2]
  rw [hpoch, show k.choose 2 + (k + 1) * (m + (k + 1)) =
      (k.choose 2 + (k + 1) ^ 2) + (k + 1) * m by ring, pow_add, pow_mul]
  have hpf : 1 - q = (1 - q ^ (m + (k + 1))) - q * (1 - q ^ (m + k)) := by
    rw [show m + (k + 1) = (m + k) + 1 by omega, pow_succ']
    ring
  field_simp [hqm, hqk, hqmk, h1mk, h1mk1]
  rw [hpf]
  ring

private lemma qPochhammerInf_mul_tsum_naturalreplace {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.qPochhammerInf q q *
        ((1 - q) * ∑' n : ℕ, if n < 2 then 0
          else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
            QAnalogue.qBinom q (n - 2) (k - 1)) =
      q ^ (k.choose 2 + (k + 1) ^ 2) / TauCeti.qPochhammer q q (k - 1) *
        (QSeries.pentagonalTailU 1 q q k - q * QSeries.pentagonalTailV 1 q q k) := by
  let g : ℕ → 𝕜 := fun n ↦ if n < 2 then 0
    else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
      QAnalogue.qBinom q (n - 2) (k - 1)
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_succ_ne_zero hq 0
  have hs_diff : Summable fun m : ℕ ↦
      (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹ -
        q * ((q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + (k + 1)))⁻¹) :=
    (summable_tailRatio hq hk).sub ((summable_tailRatio hq (by omega : 1 ≤ k + 1)).mul_left q)
  have hsg_shift : Summable fun m : ℕ ↦ g (m + (k + 1)) := by
    refine ((hs_diff.mul_left (q ^ (k.choose 2 + (k + 1) ^ 2) /
      TauCeti.qPochhammer q q (k - 1))).mul_left (1 - q)⁻¹).congr fun m ↦ ?_
    have hadd := naturalreplace_rhs_term_add hq hk m
    change (1 - q) * g (m + (k + 1)) = _ at hadd
    rw [← hadd]
    field_simp [h1q]
  have hsg : Summable g := (summable_nat_add_iff (k + 1)).mp hsg_shift
  have hpref_zero : ∑ n ∈ Finset.range (k + 1), g n = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hnk : n < k + 1 := Finset.mem_range.mp hn
    dsimp only [g]
    split_ifs with hn2
    · rfl
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]
  rw [← hsg.sum_add_tsum_nat_add (k + 1), hpref_zero, zero_add]
  have htsum_eq : (1 - q) * ∑' m : ℕ, g (m + (k + 1)) =
      (q ^ (k.choose 2 + (k + 1) ^ 2) / TauCeti.qPochhammer q q (k - 1)) *
        ((∑' m : ℕ, (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹) -
          q * ∑' m : ℕ, (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m *
            (1 - q ^ (m + (k + 1)))⁻¹) := by
    rw [← tsum_mul_left, tsum_congr (naturalreplace_rhs_term_add hq hk), tsum_mul_left,
      (summable_tailRatio hq hk).tsum_sub
        ((summable_tailRatio hq (by omega : 1 ≤ k + 1)).mul_left q),
      tsum_mul_left]
  rw [htsum_eq, mul_left_comm, mul_sub, qPochhammerInf_mul_tsum_tailRatio hq hk,
    mul_left_comm (TauCeti.qPochhammerInf q q) q,
    qPochhammerInf_mul_tsum_tailRatio hq (by omega : 1 ≤ k + 1)]
  simp only [QSeries.pentagonalTailU_def, QSeries.pentagonalTailV_def, one_mul]

/-- The first truncated pentagonal number identity:
for any complete normed field `𝕜`, $\lVert q \rVert < 1$, and $1 \le k$,
$\sum_{j = 0}^{k - 1} (-1)^j q^{j (3 j - 1) / 2} (1 + q^j) =
1 - \frac{(-1)^k q^{k (3 k - 1) / 2}}{1 - q^k + q^{2 k}} +
(q; q)_\infty \Bigl(1 - \frac{(1 - q)(-q)^k}{q (1 - q^k + q^{2 k})}
\sum_{n = 2}^\infty \frac{q^{\binom{k}{2} + (k + 1) n}}{(q; q)_n} \binom{n - 2}{k - 1}_q\Bigr)$. -/
theorem naturalreplace {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range k, (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j) =
      1 - (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ k + q ^ (2 * k)) +
        TauCeti.qPochhammerInf q q *
          (1 - (1 - q) * (-q) ^ k / (q * (1 - q ^ k + q ^ (2 * k))) *
            ∑' n : ℕ, if n < 2 then 0
              else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
                QAnalogue.qBinom q (n - 2) (k - 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_comm m 1, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range m,
        (-1 : 𝕜) ^ (1 + x) * (0 : 𝕜) ^ ((1 + x) * (3 * (1 + x) - 1) / 2) *
          (1 + (0 : 𝕜) ^ (1 + x)) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hexp : (1 + x) * (3 * (1 + x) - 1) / 2 ≠ 0 := by
        have := le_pentagonalExp (1 + x); omega
      simp [zero_pow hexp]
    have hkexp : (1 + m) * (3 * (1 + m) - 1) / 2 ≠ 0 := by
      have := le_pentagonalExp (1 + m); omega
    rw [htail, add_zero, Finset.sum_range_one]
    simp only [pow_zero, one_mul, zero_pow (by omega : 1 + m ≠ 0),
      zero_pow hkexp, zero_pow (by omega : 2 * (1 + m) ≠ 0), neg_zero, mul_zero, zero_div,
      sub_zero, TauCeti.qPochhammerInf_zero_right]
    norm_num
  · have hk0 : k ≠ 0 := by omega
    have hD : 1 - q ^ k + q ^ (2 * k) ≠ 0 := one_sub_pow_add_pow_two_mul_ne_zero hq hk
    have hqk_pred : TauCeti.qPochhammer q q (k - 1) ≠ 0 :=
      QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (k - 1)
    have hU := QSeries.sum_truncatedPentagonalTerm_eq_add_pentagonalTailU 1 q hk hq
    have hA := QSeries.pentagonalTail_relationA 1 q hk hq
    have hS := qPochhammerInf_mul_tsum_naturalreplace hq hk
    have hq_succ : TauCeti.qPochhammer q q k =
        TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k) := by
      have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      nth_rw 1 [hsub, TauCeti.qPochhammer_succ, ← pow_succ', ← hsub]
    have hA' :
        q ^ (2 * k) * (QSeries.pentagonalTailU 1 q q k - q * QSeries.pentagonalTailV 1 q q k) =
          (1 - q ^ k + q ^ (2 * k)) * QSeries.pentagonalTailU 1 q q k -
            TauCeti.qPochhammer q q k := by
      rw [one_mul, show (1 + 1) * k = 2 * k by ring] at hA
      linear_combination -hA
    rw [sum_naturalreplace_lhs_eq q hq hk, hU, one_mul,
      show (-1 : 𝕜) ^ k = -((-1 : 𝕜) ^ (k - 1)) by
        have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        nth_rw 1 [hsub, pow_succ]; ring,
      show (-q) ^ k = (-1 : 𝕜) ^ k * q ^ k by rw [neg_eq_neg_one_mul, mul_pow]]
    have hRHS_rew : TauCeti.qPochhammerInf q q *
          (1 - (1 - q) * ((-1 : 𝕜) ^ k * q ^ k) / (q * (1 - q ^ k + q ^ (2 * k))) *
            ∑' n : ℕ, if n < 2 then 0
              else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
                QAnalogue.qBinom q (n - 2) (k - 1)) =
        TauCeti.qPochhammerInf q q -
          ((-1 : 𝕜) ^ k * q ^ k / (q * (1 - q ^ k + q ^ (2 * k)))) *
            (TauCeti.qPochhammerInf q q * ((1 - q) *
              ∑' n : ℕ, if n < 2 then 0
                else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
                  QAnalogue.qBinom q (n - 2) (k - 1))) := by ring
    rw [hRHS_rew, hS]
    have hq_exp1 : q ^ (k.choose 2 + (k + 1) ^ 2) * q ^ k / (q * q ^ (2 * k)) =
        q ^ (k.choose 2 + k ^ 2 + k) := by
      rw [← pow_add, show k.choose 2 + (k + 1) ^ 2 + k = (k.choose 2 + k ^ 2 + k) + (2 * k + 1)
          by ring, pow_add]
      field_simp [hq0]
      exact pow_succ' q (2 * k)
    have h_step :
        (-1 : 𝕜) ^ k * q ^ k / (q * (1 - q ^ k + q ^ (2 * k))) *
          (q ^ (k.choose 2 + (k + 1) ^ 2) / TauCeti.qPochhammer q q (k - 1) *
            (QSeries.pentagonalTailU 1 q q k - q * QSeries.pentagonalTailV 1 q q k)) =
        (-1 : 𝕜) ^ k * q ^ (k.choose 2 + k ^ 2 + k) /
            (TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k + q ^ (2 * k))) *
          ((1 - q ^ k + q ^ (2 * k)) * QSeries.pentagonalTailU 1 q q k -
            TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k)) := by
      rw [← hq_succ, ← hA']
      have hq2k : q ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hq0
      calc (-1 : 𝕜) ^ k * q ^ k / (q * (1 - q ^ k + q ^ (2 * k))) *
            (q ^ (k.choose 2 + (k + 1) ^ 2) / TauCeti.qPochhammer q q (k - 1) *
              (QSeries.pentagonalTailU 1 q q k - q * QSeries.pentagonalTailV 1 q q k))
          = (-1 : 𝕜) ^ k * (q ^ (k.choose 2 + (k + 1) ^ 2) * q ^ k / (q * q ^ (2 * k))) /
              (TauCeti.qPochhammer q q (k - 1) * (1 - q ^ k + q ^ (2 * k))) *
            (q ^ (2 * k) * (QSeries.pentagonalTailU 1 q q k -
              q * QSeries.pentagonalTailV 1 q q k)) := by
            field_simp [hq0, hq2k, hD, hqk_pred]
        _ = _ := by rw [hq_exp1]
    rw [h_step, show (-1 : 𝕜) ^ k = -((-1 : 𝕜) ^ (k - 1)) by
        have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        nth_rw 1 [hsub, pow_succ]; ring]
    have hq_exp3 : q ^ (k * (3 * k - 1) / 2) = q ^ (k.choose 2 + k ^ 2) := by
      have := choose_two_add_sq_add k
      congr 1
      omega
    rw [hq_exp3, show q ^ (k.choose 2 + k ^ 2 + k) = q ^ (k.choose 2 + k ^ 2) * q ^ k by
      rw [pow_add]]
    field_simp [hqk_pred, hD]
    ring

/-- Convergence (`HasSum` form) of the $k \to \infty$ limit of `naturalreplace` for
$\lVert q \rVert < 1$:
$\sum_{j = 0}^\infty (-1)^j q^{j (3 j - 1) / 2} (1 + q^j) = 1 + (q; q)_\infty$. -/
theorem hasSum_naturalreplace_limit {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun j : ℕ ↦ (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j))
      (1 + TauCeti.qPochhammerInf q q) := by
  let f : ℕ → 𝕜 := fun j ↦ (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j)
  have hs : Summable f := by
    refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 : ℝ))).of_norm
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    have h1q : ‖1 + q ^ j‖ ≤ 2 := by
      have hqj : ‖q ^ j‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
      linarith [norm_add_le (1 : 𝕜) (q ^ j), norm_one (α := 𝕜)]
    have hqpow : ‖q‖ ^ (j * (3 * j - 1) / 2) ≤ ‖q‖ ^ j :=
      pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_pentagonalExp j)
    calc ‖q‖ ^ (j * (3 * j - 1) / 2) * ‖1 + q ^ j‖
        ≤ ‖q‖ ^ j * 2 := mul_le_mul hqpow h1q (norm_nonneg _) (pow_nonneg (norm_nonneg q) j)
      _ = 2 * ‖q‖ ^ j := mul_comm _ _
  have hlim_tp : Filter.Tendsto
      (fun k : ℕ ↦ ∑ j ∈ Finset.range k, QSeries.truncatedPentagonalTerm 1 q q j)
      Filter.atTop (nhds (TauCeti.qPochhammerInf q q)) :=
    (QSeries.hasSum_truncatedPentagonalTerm le_rfl q hq).tendsto_sum_nat
  have hlim_rem : Filter.Tendsto (fun k : ℕ ↦ (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq)
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (le_pentagonalExp k)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, f j)
      Filter.atTop (nhds (1 + TauCeti.qPochhammerInf q q)) := by
    have hcomb := ((tendsto_const_nhds (x := (1 : 𝕜))).add hlim_tp).sub hlim_rem
    rw [sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact (sum_naturalreplace_lhs_eq q hq hk).symm
  have htsum : ∑' j : ℕ, f j = 1 + TauCeti.qPochhammerInf q q :=
    tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlim
  exact htsum ▸ hs.hasSum

/-- Infinite-sum evaluation (`tsum` form) of the $k \to \infty$ limit of `naturalreplace` for
$\lVert q \rVert < 1$:
$\sum_{j = 0}^\infty (-1)^j q^{j (3 j - 1) / 2} (1 + q^j) = 1 + (q; q)_\infty$. -/
theorem tsum_naturalreplace_limit {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' j : ℕ, (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j)) =
      1 + TauCeti.qPochhammerInf q q :=
  (hasSum_naturalreplace_limit hq).tsum_eq

end CompleteSection2

/-- Counterexample witnessing the typographical finite upper limit $k - 1$ in the source
$k \to \infty$ limit display: over $\mathbb{R}$ at $q = 1 / 2$ and $k = 1$, the finite sum
$\sum_{j = 0}^{0} (-1)^j (1 / 2)^{j (3 j - 1) / 2} (1 + (1 / 2)^j)$ evaluates to $2$, whereas
$1 + (1 / 2; 1 / 2)_\infty < 2$. -/
theorem erratum_naturalreplace_limit_counterexample :
    (∑ j ∈ Finset.range 1,
        (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (3 * j - 1) / 2) * (1 + (1 / 2 : ℝ) ^ j)) = 2 ∧
      1 + TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) < 2 ∧
      (∑ j ∈ Finset.range 1,
          (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (3 * j - 1) / 2) * (1 + (1 / 2 : ℝ) ^ j)) ≠
        1 + TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) := by
  have hsum : (∑ j ∈ Finset.range 1,
      (-1 : ℝ) ^ j * (1 / 2 : ℝ) ^ (j * (3 * j - 1) / 2) * (1 + (1 / 2 : ℝ) ^ j)) = 2 := by
    norm_num
  have hq : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hlim : Filter.Tendsto (TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2))
      Filter.atTop (nhds (TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2))) :=
    TauCeti.tendsto_qPochhammer hq (1 / 2)
  have hbd : ∀ m : ℕ, 1 ≤ m → TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) m ≤ 1 / 2 := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction d with
    | zero => norm_num [TauCeti.qPochhammer_one]
    | succ d ih =>
      have hnn : 0 ≤ TauCeti.qPochhammer (1 / 2 : ℝ) (1 / 2) (d + 1) :=
        (TauCeti.qPochhammer_pos (by norm_num) (by norm_num) (by norm_num) (d + 1)).le
      have hfac : 1 - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d + 1) ≤ 1 := by
        have hpos : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (d + 1) := by positivity
        linarith
      rw [show d + 1 + 1 = (d + 1) + 1 by rfl, TauCeti.qPochhammer_succ]
      exact (mul_le_of_le_one_right hnn hfac).trans (ih (by omega))
  have hinf_le : TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) ≤ 1 / 2 :=
    le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨1, hbd⟩)
  have hlt : 1 + TauCeti.qPochhammerInf (1 / 2 : ℝ) (1 / 2) < 2 := by linarith
  exact ⟨hsum, hlt, by linarith⟩

end NaturalReplace

/-! ### Part 4: Second Truncated Pentagonal Variant -/

section AnotherNatural

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- The second truncated pentagonal number identity:
for any complete normed field `𝕜`, $\lVert q \rVert < 1$, and $1 \le k$,
$q^{-k} - q^{-2 k} + \frac{1 - q^{-k} + q^{-2 k}}{(q; q)_\infty}
\Bigl( \frac{(-1)^k q^{k (3 k - 1) / 2}}{1 - q^k + q^{2 k}} - 1 +
\sum_{j = 0}^{k - 1} (-1)^j q^{j (3 j - 1) / 2} (1 + q^j) \Bigr) =
1 + (-1)^{k - 1} \sum_{n = 1}^\infty
\frac{q^{\binom{k}{2} + (k + 1) n}}{(q; q)_n [n + 1]_q} \binom{n - 1}{k - 1}_q$. -/
theorem anothernatural {q : 𝕜} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    q ^ (-(k : ℤ)) - q ^ (-(2 * k : ℤ)) +
        (1 - q ^ (-(k : ℤ)) + q ^ (-(2 * k : ℤ))) / TauCeti.qPochhammerInf q q *
          ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ k + q ^ (2 * k)) - 1 +
            ∑ j ∈ Finset.range k, (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j)) =
      1 + (-1 : 𝕜) ^ (k - 1) *
        ∑' n : ℕ, (if n = 0 then 0
          else q ^ (k.choose 2 + (k + 1) * n) /
            (TauCeti.qPochhammer q q n * QAnalogue.qInt q (n + 1)) *
            QAnalogue.qBinom q (n - 1) (k - 1)) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hzk : (0 : 𝕜) ^ (-(k : ℤ)) = 0 := by
      rw [zpow_neg, zpow_natCast, zero_pow (by omega : k ≠ 0), inv_zero]
    have hz2k : (0 : 𝕜) ^ (-(2 * k : ℤ)) = 0 := by
      rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
        zero_pow (by omega : 2 * k ≠ 0), inv_zero]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsum : (∑ j ∈ Finset.range (m + 1),
        (-1 : 𝕜) ^ j * (0 : 𝕜) ^ (j * (3 * j - 1) / 2) * (1 + (0 : 𝕜) ^ j)) = 2 := by
      rw [Nat.add_comm m 1, Finset.sum_range_add, Finset.sum_range_one]
      have htail : ∑ x ∈ Finset.range m,
          (-1 : 𝕜) ^ (1 + x) * (0 : 𝕜) ^ ((1 + x) * (3 * (1 + x) - 1) / 2) *
            (1 + (0 : 𝕜) ^ (1 + x)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hexp : (1 + x) * (3 * (1 + x) - 1) / 2 ≠ 0 := by
          have := le_pentagonalExp (1 + x); omega
        simp [zero_pow hexp]
      rw [htail, add_zero]
      norm_num
    have htsum : (∑' n : ℕ, if n = 0 then (0 : 𝕜)
        else (0 : 𝕜) ^ ((m + 1).choose 2 + (m + 1 + 1) * n) /
          (TauCeti.qPochhammer 0 0 n * QAnalogue.qInt 0 (n + 1)) *
          QAnalogue.qBinom 0 (n - 1) (m + 1 - 1)) = 0 := by
      have hz : ∀ n : ℕ, (if n = 0 then (0 : 𝕜)
          else (0 : 𝕜) ^ ((m + 1).choose 2 + (m + 1 + 1) * n) /
            (TauCeti.qPochhammer 0 0 n * QAnalogue.qInt 0 (n + 1)) *
            QAnalogue.qBinom 0 (n - 1) (m + 1 - 1)) = 0 := fun n ↦ by
        split_ifs with hn
        · rfl
        · have hexp : (m + 1).choose 2 + (m + 1 + 1) * n ≠ 0 := by
            have : 1 ≤ n := Nat.pos_of_ne_zero hn
            nlinarith
          simp [zero_pow hexp]
      rw [tsum_congr hz, tsum_zero]
    have hkexp : (m + 1) * (3 * (m + 1) - 1) / 2 ≠ 0 := by
      have := le_pentagonalExp (m + 1); omega
    rw [hzk, hz2k, hsum, htsum, zero_pow hkexp]
    simp only [TauCeti.qPochhammerInf_zero_right, sub_zero, add_zero, div_one,
      zero_pow (Nat.succ_ne_zero m), zero_pow (by omega : 2 * (m + 1) ≠ 0), mul_zero, one_mul]
    norm_num
  · let s1 : ℕ → 𝕜 := fun n ↦ if n < 2 then 0
      else q ^ (k.choose 2 + (k + 1) * n) / TauCeti.qPochhammer q q n *
        QAnalogue.qBinom q (n - 2) (k - 1)
    let s2 : ℕ → 𝕜 := fun n ↦ if n = 0 then 0
      else q ^ (k.choose 2 + (k + 1) * n) /
        (TauCeti.qPochhammer q q n * QAnalogue.qInt q (n + 1)) * QAnalogue.qBinom q (n - 1) (k - 1)
    have h1q : 1 - q ≠ 0 := by simpa using one_sub_pow_succ_ne_zero hq 0
    have hshift_term : ∀ n : ℕ, (1 - q) * s1 (n + 1) = q ^ (k + 1) * s2 n := fun n ↦ by
      dsimp only [s1, s2]
      cases n with
      | zero => simp
      | succ m =>
        have hge2 : ¬ m + 1 + 1 < 2 := by omega
        have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
        simp only [hge2, hne0, ↓reduceIte, Nat.add_sub_cancel]
        have hqm1 : TauCeti.qPochhammer q q (m + 1) ≠ 0 :=
          QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (m + 1)
        have hqint : QAnalogue.qInt q (m + 1 + 1) ≠ 0 :=
          QCalculus.qInt_ne_zero_of_norm_lt_one hq (Nat.succ_ne_zero (m + 1))
        have hpoch : TauCeti.qPochhammer q q (m + 1 + 1) =
            TauCeti.qPochhammer q q (m + 1) * ((1 - q) * QAnalogue.qInt q (m + 1 + 1)) := by
          rw [TauCeti.qPochhammer_succ, ← pow_succ', QAnalogue.one_sub_mul_qInt]
        have hexp : k.choose 2 + (k + 1) * (m + 1 + 1) =
            k.choose 2 + (k + 1) * (m + 1) + (k + 1) := by ring
        rw [hpoch, hexp, pow_add, show m + 1 + 1 - 2 = m by omega]
        field_simp [h1q, hqm1, hqint]
    have hs1_shift : Summable fun m : ℕ ↦ s1 (m + (k + 1)) := by
      have hs_diff : Summable fun m : ℕ ↦
          (q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + k))⁻¹ -
            q * ((q ^ (k + 1)) ^ m / TauCeti.qPochhammer q q m * (1 - q ^ (m + (k + 1)))⁻¹) :=
        (summable_tailRatio hq hk).sub ((summable_tailRatio hq (by omega : 1 ≤ k + 1)).mul_left q)
      refine ((hs_diff.mul_left (q ^ (k.choose 2 + (k + 1) ^ 2) /
        TauCeti.qPochhammer q q (k - 1))).mul_left (1 - q)⁻¹).congr fun m ↦ ?_
      have hadd := naturalreplace_rhs_term_add hq hk m
      change (1 - q) * s1 (m + (k + 1)) = _ at hadd
      rw [← hadd]
      field_simp [h1q]
    have hs1 : Summable s1 := (summable_nat_add_iff (k + 1)).mp hs1_shift
    have hs1_eq : (1 - q) * ∑' n : ℕ, s1 n = q ^ (k + 1) * ∑' n : ℕ, s2 n := by
      have hs0 := hs1.tsum_eq_zero_add
      have hz0 : s1 0 = 0 := by simp [s1]
      rw [hz0, zero_add] at hs0
      rw [hs0, ← tsum_mul_left, tsum_congr hshift_term, tsum_mul_left]
    have hnat := naturalreplace hq hk
    have hD : 1 - q ^ k + q ^ (2 * k) ≠ 0 := one_sub_pow_add_pow_two_mul_ne_zero hq hk
    have hinf : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hqk : q ^ k ≠ 0 := pow_ne_zero k hq0
    have hz1 : q ^ (-(k : ℤ)) = (q ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
    have hz2 : q ^ (-(2 * k : ℤ)) = (q ^ (2 * k))⁻¹ := by
      rw [zpow_neg, show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    set S2 : 𝕜 := ∑' n : ℕ, s2 n
    have hsum_eq : (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ k + q ^ (2 * k)) - 1 +
          ∑ j ∈ Finset.range k, (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j) =
        TauCeti.qPochhammerInf q q *
          (1 - (-q) ^ k / (q * (1 - q ^ k + q ^ (2 * k))) * ((1 - q) * ∑' n : ℕ, s1 n)) := by
      rw [hnat]
      ring
    change q ^ (-(k : ℤ)) - q ^ (-(2 * k : ℤ)) +
        (1 - q ^ (-(k : ℤ)) + q ^ (-(2 * k : ℤ))) / TauCeti.qPochhammerInf q q *
          ((-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) / (1 - q ^ k + q ^ (2 * k)) - 1 +
            ∑ j ∈ Finset.range k, (-1 : 𝕜) ^ j * q ^ (j * (3 * j - 1) / 2) * (1 + q ^ j)) =
      1 + (-1 : 𝕜) ^ (k - 1) * S2
    have hD' : 1 - q ^ k + (q ^ k) ^ 2 ≠ 0 := by rwa [← pow_mul, mul_comm k 2]
    rw [hsum_eq, hs1_eq, hz1, hz2,
      show (-q) ^ k = (-1 : 𝕜) ^ k * q ^ k by rw [neg_eq_neg_one_mul, mul_pow],
      show (-1 : 𝕜) ^ k = -((-1 : 𝕜) ^ (k - 1)) by
        have hsub : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        nth_rw 1 [hsub, pow_succ]; ring,
      show q ^ (2 * k) = (q ^ k) ^ 2 by rw [mul_comm, pow_mul],
      show q ^ (k + 1) = q * q ^ k by rw [pow_succ']]
    field_simp [hq0, hqk, hD', hinf]
    ring

end AnotherNatural

end Papers.arxiv_2504_04697
