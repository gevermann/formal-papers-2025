module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Mihalache, Francois Vigneron,
   "Factorization of the quadratic Misiurewicz-Thurston polynomials", arXiv:2506.17662,
   https://arxiv.org/abs/2506.17662. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17662.HyperbolicCenters

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Misiurewicz–Thurston Polynomials and Pre-Periodic Parameters

This module formalizes Section 1.2 ("Pre-periodic or Misiurewicz-Thurston parameters") of Nicolae
Mihalache and François Vigneron, *Factorization of the quadratic Misiurewicz-Thurston polynomials*
(`arXiv:2506.17662`):

- The Misiurewicz–Thurston polynomials $q_{\ell, n}(z) = p_{\ell + n}(z) - p_\ell(z)$
  (`misiurewiczPoly`) and their integer counterparts (`misiurewiczPolyInt`), degree
  $2^{\ell + n - 1}$ ($n \ge 1$), special cases $q_{0, n} = p_n$ and $q_{1, n} = p_n^2$, and
  divisibilities $q_{\ell, k} \mid q_{\ell, n}$ ($k \mid n$) and
  $q_{\ell', n} \mid q_{\ell, n}$ ($\ell' \le \ell$).
- The quotient polynomials $s_{\ell, n}(z) = q_{\ell, n}(z) / q_{\ell - 1, n}(z)$
  (`simpleMisiurewiczQuot`) and Buff's theorem that $s_{\ell, n}$ has simple roots
  (`separable_simpleMisiurewiczQuot`), proved via $2$-adic analysis in the ring of algebraic
  integers.
- The finite sets $\mathrm{Mis}(\ell, n)$ (`misiurewiczPoints`) of Misiurewicz–Thurston points of
  exact pre-period $\ell$ and exact period $n$, including $\mathrm{Mis}(0, n) = \mathrm{Hyp}(n)$
  and $\mathrm{Mis}(1, n) = \emptyset$.
- The reduced Misiurewicz polynomials $m_{\ell, n}(z) = \prod_{r \in \mathrm{Mis}(\ell, n)} (z - r)$
  (`misiurewiczReducedPoly`) and Hutz–Towsley's cardinality formula
  $\lvert \mathrm{Mis}(\ell, n) \rvert = \Phi(\ell, n) \lvert \mathrm{Hyp}(n) \rvert$
  (`card_misiurewiczPoints`).
-/

public section

open Polynomial
open scoped Polynomial

namespace Papers.arxiv_2506_17662

/-! ### Misiurewicz–Thurston polynomials `q_{ℓ, n}` -/

/-- The Misiurewicz–Thurston polynomial $q_{\ell, n}(z) := p_{\ell + n}(z) - p_\ell(z)$ over
$\mathbb{C}$. -/
@[expose] noncomputable def misiurewiczPoly (ℓ n : ℕ) : ℂ[X] :=
  Complex.mandelbrotPoly (ℓ + n) - Complex.mandelbrotPoly ℓ

/-- The integer Misiurewicz–Thurston polynomial $M_{\ell + n} - M_\ell \in \mathbb{Z}[X]$. -/
@[expose] noncomputable def misiurewiczPolyInt (ℓ n : ℕ) : ℤ[X] :=
  Polynomial.mandelbrotPolyInt (ℓ + n) - Polynomial.mandelbrotPolyInt ℓ

/-- Definitional unfolding of `misiurewiczPoly`. -/
theorem misiurewiczPoly_def (ℓ n : ℕ) :
    misiurewiczPoly ℓ n = Complex.mandelbrotPoly (ℓ + n) - Complex.mandelbrotPoly ℓ := rfl

/-- Mapping `misiurewiczPolyInt ℓ n` to $\mathbb{C}[X]$ yields `misiurewiczPoly ℓ n`. -/
@[simp] theorem map_misiurewiczPolyInt_complex (ℓ n : ℕ) :
    (misiurewiczPolyInt ℓ n).map (Int.castRingHom ℂ) = misiurewiczPoly ℓ n := by
  simp [misiurewiczPolyInt, misiurewiczPoly]

/-- For every $\ell \in \mathbb{N}$ and $n \ge 1$, `misiurewiczPolyInt ℓ n` is monic. -/
theorem monic_misiurewiczPolyInt (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misiurewiczPolyInt ℓ n).Monic :=
  Polynomial.monic_mandelbrotPolyInt_sub (by omega : ℓ < ℓ + n)

/-- For every $\ell \in \mathbb{N}$ and $n \ge 1$, `misiurewiczPoly ℓ n` is monic. -/
theorem monic_misiurewiczPoly (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misiurewiczPoly ℓ n).Monic := by
  rw [← map_misiurewiczPolyInt_complex]
  exact (monic_misiurewiczPolyInt ℓ hn).map _

/-- For every $\ell \in \mathbb{N}$ and $n \ge 1$, `misiurewiczPoly ℓ n` is nonzero. -/
theorem misiurewiczPoly_ne_zero (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    misiurewiczPoly ℓ n ≠ 0 :=
  (monic_misiurewiczPoly ℓ hn).ne_zero

/-- For every $\ell \in \mathbb{N}$ and $n \ge 1$, `misiurewiczPoly ℓ n` has degree
$2^{\ell + n - 1}$. -/
theorem natDegree_misiurewiczPoly (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misiurewiczPoly ℓ n).natDegree = 2 ^ (ℓ + n - 1) := by
  rw [← map_misiurewiczPolyInt_complex, (monic_misiurewiczPolyInt ℓ hn).natDegree_map]
  dsimp [misiurewiczPolyInt]
  exact Polynomial.natDegree_mandelbrotPolyInt_sub (by omega : ℓ < ℓ + n)

/-- Evaluating `misiurewiczPoly ℓ n` at $c \in \mathbb{C}$ vanishes iff
$f_c^{[\ell + n]}(0) = f_c^{[\ell]}(0)$. -/
theorem eval_misiurewiczPoly_eq_zero_iff (ℓ n : ℕ) (c : ℂ) :
    (misiurewiczPoly ℓ n).eval c = 0 ↔
      (Complex.quadraticMap c)^[ℓ + n] 0 = (Complex.quadraticMap c)^[ℓ] 0 := by
  simp [misiurewiczPoly_def, sub_eq_zero]

/-- Special case $\ell = 0$ (`eq:hypCase`): $q_{0, n} = p_n$. -/
@[simp] theorem misiurewiczPoly_zero_left (n : ℕ) :
    misiurewiczPoly 0 n = Complex.mandelbrotPoly n := by
  simp [misiurewiczPoly_def]

/-- Special case $\ell = 1$ (`eq:hypCase`): $q_{1, n} = p_n^2$. -/
@[simp] theorem misiurewiczPoly_one_left (n : ℕ) :
    misiurewiczPoly 1 n = (Complex.mandelbrotPoly n) ^ 2 := by
  rw [misiurewiczPoly_def, Nat.add_comm 1 n, Complex.mandelbrotPoly_succ,
    Complex.mandelbrotPoly_one]
  ring

/-! ### Quotient polynomials `s_{ℓ, n}` and Buff's root-simplicity theorem -/

/-- The quotient polynomial $s_{\ell, n}(z) = q_{\ell, n}(z) / q_{\ell - 1, n}(z) =
p_{\ell + n - 1}(z) + p_{\ell - 1}(z)$ for $\ell \ge 1$ (and $1$ for $\ell = 0$). -/
@[expose] noncomputable def simpleMisiurewiczQuot (ℓ n : ℕ) : ℂ[X] :=
  if ℓ = 0 then 1 else Complex.mandelbrotPoly (ℓ + n - 1) + Complex.mandelbrotPoly (ℓ - 1)

/-- At $\ell = 1$, $s_{1, n} = p_n$. -/
@[simp] theorem simpleMisiurewiczQuot_one_left (n : ℕ) :
    simpleMisiurewiczQuot 1 n = Complex.mandelbrotPoly n := by
  simp [simpleMisiurewiczQuot]

/-- For $\ell \ge 1$, $s_{\ell, n} = p_{\ell + n - 1} + p_{\ell - 1}$. -/
theorem simpleMisiurewiczQuot_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    simpleMisiurewiczQuot ℓ n =
      Complex.mandelbrotPoly (ℓ + n - 1) + Complex.mandelbrotPoly (ℓ - 1) := by
  have h0 : ℓ ≠ 0 := by omega
  simp [simpleMisiurewiczQuot, h0]

/-- Difference-of-squares recurrence (`eq:factorDiffSquares`):
$q_{\ell + 1, n} = q_{\ell, n} \cdot s_{\ell + 1, n}$. -/
theorem misiurewiczPoly_succ_left (ℓ n : ℕ) :
    misiurewiczPoly (ℓ + 1) n = misiurewiczPoly ℓ n * simpleMisiurewiczQuot (ℓ + 1) n := by
  rw [simpleMisiurewiczQuot_of_one_le (by omega), misiurewiczPoly_def, misiurewiczPoly_def]
  have h1 : ℓ + 1 + n = (ℓ + n) + 1 := by omega
  rw [h1, Complex.mandelbrotPoly_succ, Complex.mandelbrotPoly_succ]
  simp only [Nat.add_sub_cancel]
  ring

/-- For every $\ell \ge 1$, $q_{\ell, n} = q_{\ell - 1, n} \cdot s_{\ell, n}$. -/
theorem misiurewiczPoly_eq_mul_simpleMisiurewiczQuot {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    misiurewiczPoly ℓ n = misiurewiczPoly (ℓ - 1) n * simpleMisiurewiczQuot ℓ n := by
  rcases Nat.exists_eq_add_of_le hℓ with ⟨m, rfl⟩
  rw [add_comm]
  exact misiurewiczPoly_succ_left m n

/-- For every $\ell \ge 1$ and $n \ge 1$, $s_{\ell, n} = q_{\ell, n} / q_{\ell - 1, n}$ in
$\mathbb{C}[X]$ (`eq:polySimple`). -/
theorem misiurewiczPoly_div_misiurewiczPoly_pred {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    misiurewiczPoly ℓ n / misiurewiczPoly (ℓ - 1) n = simpleMisiurewiczQuot ℓ n := by
  rw [misiurewiczPoly_eq_mul_simpleMisiurewiczQuot hℓ n,
    mul_div_cancel_left₀ _ (misiurewiczPoly_ne_zero (ℓ - 1) hn)]

/-- Divisibility in the first parameter (`MisFactor.tex:229`): for $\ell' \le \ell$,
$q_{\ell', n} \mid q_{\ell, n}$. -/
theorem misiurewiczPoly_dvd_of_le_left {ℓ' ℓ : ℕ} (hℓ : ℓ' ≤ ℓ) (n : ℕ) :
    misiurewiczPoly ℓ' n ∣ misiurewiczPoly ℓ n := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih =>
    rw [misiurewiczPoly_succ_left]
    exact dvd_mul_of_dvd_left ih _

/-- The integer quotient polynomial $s_{\ell, n}(z) = M_{\ell + n - 1}(z) + M_{\ell - 1}(z) \in
$\mathbb{Z}[X]$ for $\ell \ge 1$, and $1$ for $\ell = 0$ (`eq:polySimple`). -/
@[expose] noncomputable def simpleMisiurewiczQuotInt (ℓ n : ℕ) : ℤ[X] :=
  if ℓ = 0 then 1 else Polynomial.mandelbrotPolyInt (ℓ + n - 1) +
    Polynomial.mandelbrotPolyInt (ℓ - 1)

/-- At $\ell = 0$, `simpleMisiurewiczQuotInt 0 n = 1`. -/
@[simp] theorem simpleMisiurewiczQuotInt_zero_left (n : ℕ) :
    simpleMisiurewiczQuotInt 0 n = 1 := by
  simp [simpleMisiurewiczQuotInt]

/-- At $\ell = 1$, `simpleMisiurewiczQuotInt 1 n` equals `mandelbrotPolyInt n`. -/
@[simp] theorem simpleMisiurewiczQuotInt_one_left (n : ℕ) :
    simpleMisiurewiczQuotInt 1 n = Polynomial.mandelbrotPolyInt n := by
  simp [simpleMisiurewiczQuotInt]

/-- For $\ell \ge 1$, `simpleMisiurewiczQuotInt ℓ n` equals
`mandelbrotPolyInt (ℓ + n - 1) + mandelbrotPolyInt (ℓ - 1)`. -/
theorem simpleMisiurewiczQuotInt_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    simpleMisiurewiczQuotInt ℓ n =
      Polynomial.mandelbrotPolyInt (ℓ + n - 1) + Polynomial.mandelbrotPolyInt (ℓ - 1) := by
  have h0 : ℓ ≠ 0 := by omega
  simp [simpleMisiurewiczQuotInt, h0]

/-- Mapping `simpleMisiurewiczQuotInt ℓ n` to $\mathbb{C}[X]$ yields `simpleMisiurewiczQuot ℓ n`. -/
@[simp] theorem map_simpleMisiurewiczQuotInt_complex (ℓ n : ℕ) :
    (simpleMisiurewiczQuotInt ℓ n).map (Int.castRingHom ℂ) = simpleMisiurewiczQuot ℓ n := by
  by_cases hℓ : ℓ = 0
  · subst hℓ
    simp [simpleMisiurewiczQuot]
  · rw [simpleMisiurewiczQuotInt_of_one_le (Nat.one_le_iff_ne_zero.mpr hℓ),
      simpleMisiurewiczQuot_of_one_le (Nat.one_le_iff_ne_zero.mpr hℓ)]
    simp

/-- For every $\ell \ge 1$ and $n \ge 1$, `simpleMisiurewiczQuotInt ℓ n` is monic. -/
theorem monic_simpleMisiurewiczQuotInt {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (simpleMisiurewiczQuotInt ℓ n).Monic := by
  rcases eq_or_lt_of_le hℓ with rfl | hgt
  · rw [simpleMisiurewiczQuotInt_one_left]
    exact Polynomial.monic_mandelbrotPolyInt hn
  · have hlt : (Polynomial.mandelbrotPolyInt (ℓ - 1)).natDegree <
        (Polynomial.mandelbrotPolyInt (ℓ + n - 1)).natDegree := by
      rw [Polynomial.natDegree_mandelbrotPolyInt (by omega),
        Polynomial.natDegree_mandelbrotPolyInt (by omega)]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [simpleMisiurewiczQuotInt_of_one_le hℓ]
    exact (Polynomial.monic_mandelbrotPolyInt (by omega)).add_of_left
      (Polynomial.degree_lt_degree hlt)

/-- For every $\ell, n \in \mathbb{N}$, `simpleMisiurewiczQuot ℓ n` lifts to an integer polynomial
$S \in \mathbb{Z}[X]$ that is monic whenever $\ell \ge 1$ and $n \ge 1$. -/
theorem exists_simpleMisiurewiczQuotInt (ℓ n : ℕ) :
    ∃ S : ℤ[X], (1 ≤ ℓ → 1 ≤ n → S.Monic) ∧
      S.map (Int.castRingHom ℂ) = simpleMisiurewiczQuot ℓ n :=
  ⟨simpleMisiurewiczQuotInt ℓ n,
    fun hℓ hn => monic_simpleMisiurewiczQuotInt hℓ hn,
    map_simpleMisiurewiczQuotInt_complex ℓ n⟩

/-- Difference-of-squares recurrence over $\mathbb{Z}[X]$ (`eq:factorDiffSquares`):
$M_{\ell + 1 + n} - M_{\ell + 1} = (M_{\ell + n} - M_\ell) \cdot s_{\ell + 1, n}$. -/
theorem misiurewiczPolyInt_succ_left (ℓ n : ℕ) :
    misiurewiczPolyInt (ℓ + 1) n = misiurewiczPolyInt ℓ n * simpleMisiurewiczQuotInt (ℓ + 1) n := by
  rw [simpleMisiurewiczQuotInt_of_one_le (by omega), misiurewiczPolyInt, misiurewiczPolyInt]
  have h1 : ℓ + 1 + n = (ℓ + n) + 1 := by omega
  rw [h1, Polynomial.mandelbrotPolyInt_succ, Polynomial.mandelbrotPolyInt_succ]
  simp only [Nat.add_sub_cancel]
  ring

/-- Integer divisibility in the first parameter (`MisFactor.tex:229`): for $\ell' \le \ell$,
$q_{\ell', n} \mid q_{\ell, n}$ in $\mathbb{Z}[X]$. -/
theorem misiurewiczPolyInt_dvd_of_le_left {ℓ' ℓ : ℕ} (hℓ : ℓ' ≤ ℓ) (n : ℕ) :
    misiurewiczPolyInt ℓ' n ∣ misiurewiczPolyInt ℓ n := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => exact dvd_rfl
  | succ k _ ih =>
    rw [misiurewiczPolyInt_succ_left]
    exact dvd_mul_of_dvd_left ih _

/-- For every $\ell \ge 1$ and $n \ge 1$, `simpleMisiurewiczQuot ℓ n` is monic. -/
theorem monic_simpleMisiurewiczQuot {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (simpleMisiurewiczQuot ℓ n).Monic := by
  rw [← map_simpleMisiurewiczQuotInt_complex]
  exact (monic_simpleMisiurewiczQuotInt hℓ hn).map _

/-- For every $\ell \ge 1$ and $n \ge 1$, `simpleMisiurewiczQuot ℓ n` is nonzero. -/
theorem simpleMisiurewiczQuot_ne_zero {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    simpleMisiurewiczQuot ℓ n ≠ 0 :=
  (monic_simpleMisiurewiczQuot hℓ hn).ne_zero

/-- For every $\ell \ge 1$ and $n \ge 1$, `simpleMisiurewiczQuot ℓ n` has degree
$2^{\ell + n - 2}$. -/
theorem natDegree_simpleMisiurewiczQuot {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (simpleMisiurewiczQuot ℓ n).natDegree = 2 ^ (ℓ + n - 2) := by
  rw [← map_simpleMisiurewiczQuotInt_complex, (monic_simpleMisiurewiczQuotInt hℓ hn).natDegree_map]
  rcases eq_or_lt_of_le hℓ with rfl | hgt
  · rw [simpleMisiurewiczQuotInt_one_left, Polynomial.natDegree_mandelbrotPolyInt (by omega)]
    congr 1
    omega
  · have hlt : (Polynomial.mandelbrotPolyInt (ℓ - 1)).natDegree <
        (Polynomial.mandelbrotPolyInt (ℓ + n - 1)).natDegree := by
      rw [Polynomial.natDegree_mandelbrotPolyInt (by omega),
        Polynomial.natDegree_mandelbrotPolyInt (by omega)]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    rw [simpleMisiurewiczQuotInt_of_one_le hℓ,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
      Polynomial.natDegree_mandelbrotPolyInt (by omega)]
    congr 1

private lemma separable_of_forall_root_derivative_ne_zero {P : ℂ[X]} (hP : P ≠ 0)
    (hderiv : ∀ c : ℂ, P.eval c = 0 → P.derivative.eval c ≠ 0) : P.Separable := by
  set g : ℂ[X] := EuclideanDomain.gcd P P.derivative
  have hgP : g ∣ P := EuclideanDomain.gcd_dvd_left P P.derivative
  have hgd : g ∣ P.derivative := EuclideanDomain.gcd_dvd_right P P.derivative
  have hg0 : g ≠ 0 := fun h0 => hP (zero_dvd_iff.mp (h0 ▸ hgP))
  by_cases hdeg : g.natDegree = 0
  · obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have ha0 : a ≠ 0 := fun h0 => hg0 (by rw [← ha, h0, map_zero])
    have hgu : IsUnit g := by
      rw [← ha]
      exact isUnit_C.mpr (Ne.isUnit ha0)
    rcases hgu.exists_left_inv with ⟨w, hw⟩
    refine ⟨w * EuclideanDomain.gcdA P P.derivative, w * EuclideanDomain.gcdB P P.derivative, ?_⟩
    calc
      w * EuclideanDomain.gcdA P P.derivative * P +
          w * EuclideanDomain.gcdB P P.derivative * P.derivative
          = w * (P * EuclideanDomain.gcdA P P.derivative +
              P.derivative * EuclideanDomain.gcdB P P.derivative) := by ring
      _ = w * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab P P.derivative]
      _ = 1 := hw
  · have hdeg_pos : 0 < g.degree := by
      rw [Polynomial.degree_eq_natDegree hg0]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root g hdeg_pos.ne'
    rw [Polynomial.IsRoot] at hc
    exact absurd (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hgd hc)
      (hderiv c (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hgP hc))

private lemma buff_derivative_ne_zero_of_two_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 1 ≤ n) {c : ℂ}
    (hroot : (simpleMisiurewiczQuot ℓ n).eval c = 0) :
    (simpleMisiurewiczQuot ℓ n).derivative.eval c ≠ 0 := by
  set S : ℤ[X] := simpleMisiurewiczQuotInt ℓ n
  have hS_mon : S.Monic := monic_simpleMisiurewiczQuotInt (by omega) hn
  have haeval_c : Polynomial.aeval c S = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map,
      show S.map (algebraMap ℤ ℂ) = S.map (Int.castRingHom ℂ) by rfl,
      map_simpleMisiurewiczQuotInt_complex]
    exact hroot
  have hc_int : IsIntegral ℤ c := ⟨S, hS_mon, haeval_c⟩
  let R := integralClosure ℤ ℂ
  let cR : R := ⟨c, hc_int⟩
  have hspan_ne_top : Ideal.span {(2 : R)} ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    rintro ⟨u, hu⟩
    have huC : (2 : ℂ) * (u : ℂ) = 1 := by
      have h := congr_arg Subtype.val hu
      norm_num at h
      exact h.symm
    have hhalf_int : IsIntegral ℤ ((1 / 2 : ℚ) : ℂ) := by
      have hcast : ((1 / 2 : ℚ) : ℂ) = (u : ℂ) := by
        push_cast
        linear_combination -(1 / 2 : ℂ) * huC
      rw [hcast]
      exact u.2
    obtain ⟨Q, hQ_mon, hQ_eval⟩ := hhalf_int
    set d : ℕ := Q.natDegree
    have hmul := congr_arg (fun z : ℂ => (2 : ℂ) ^ d * z) hQ_eval
    rw [mul_zero, Polynomial.eval₂_eq_sum_range, Finset.mul_sum] at hmul
    have hsplit : ∑ i ∈ Finset.range (d + 1), (2 : ℂ) ^ d *
        ((algebraMap ℤ ℂ) (Q.coeff i) * ((1 / 2 : ℚ) : ℂ) ^ i) =
        (1 : ℂ) + (2 : ℂ) * ((∑ i ∈ Finset.range d,
          (Q.coeff i * (2 : ℤ) ^ (d - 1 - i) : ℤ)) : ℤ) := by
      rw [Finset.sum_range_succ, Int.cast_sum, Finset.mul_sum]
      have htop :
          (2 : ℂ) ^ d * ((algebraMap ℤ ℂ) (Q.coeff d) * ((1 / 2 : ℚ) : ℂ) ^ d) = 1 := by
        have hlc : Q.coeff d = 1 := hQ_mon.leadingCoeff
        rw [hlc, map_one, one_mul]
        push_cast
        rw [← mul_pow]
        norm_num
      rw [htop, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < d := Finset.mem_range.mp hi
      have hexp : d = (d - 1 - i) + 1 + i := by omega
      push_cast
      calc
        (2 : ℂ) ^ d * ((Q.coeff i : ℂ) * ((1 / 2 : ℂ)) ^ i)
            = (2 : ℂ) ^ ((d - 1 - i) + 1 + i) * ((Q.coeff i : ℂ) * ((1 / 2 : ℂ)) ^ i) := by
              rw [← hexp]
        _ = (2 : ℂ) * ((Q.coeff i : ℂ) * (2 : ℂ) ^ (d - 1 - i)) *
              ((2 : ℂ) ^ i * ((1 / 2 : ℂ)) ^ i) := by
              rw [pow_add, pow_add, pow_one]
              ring
        _ = (2 : ℂ) * ((Q.coeff i : ℂ) * (2 : ℂ) ^ (d - 1 - i)) := by
              rw [← mul_pow]
              norm_num
    rw [hsplit] at hmul
    have hZ : (1 : ℤ) + 2 * ∑ i ∈ Finset.range d, Q.coeff i * (2 : ℤ) ^ (d - 1 - i) = 0 := by
      exact_mod_cast hmul
    omega
  obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : R)}) hspan_ne_top
  have : m.IsMaximal := hm_max
  let π : R →+* R ⧸ m := Ideal.Quotient.mk m
  have hπ2 : π 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hm_le (Ideal.subset_span rfl))
  let a : ℕ → R := fun k => Polynomial.aeval cR (Polynomial.mandelbrotPolyInt k)
  let b : ℕ → R := fun k => Polynomial.aeval cR (Polynomial.mandelbrotPolyInt k).derivative
  have ha0 : a 0 = 0 := by simp [a]
  have ha_succ : ∀ k : ℕ, a (k + 1) = (a k) ^ 2 + cR := fun k => by
    simp [a, Polynomial.mandelbrotPolyInt_succ]
  have hb0 : b 0 = 0 := by simp [b]
  have hb_succ : ∀ k : ℕ, b (k + 1) = 2 * a k * b k + 1 := fun k => by
    simp only [b, a, Polynomial.mandelbrotPolyInt_succ, Polynomial.derivative_pow,
      Polynomial.derivative_X, map_add, map_mul, map_one, Polynomial.aeval_C]
    norm_num
  have hπb : ∀ k : ℕ, 1 ≤ k → π (b k) = 1 := by
    intro k hk
    rcases Nat.exists_eq_add_of_le hk with ⟨j, rfl⟩
    rw [add_comm]
    induction j with
    | zero =>
      rw [zero_add, hb_succ 0, ha0, hb0]
      simp
    | succ j _ =>
      rw [Nat.add_succ, hb_succ, map_add, map_mul, map_mul, hπ2, zero_mul, zero_mul,
        map_one, zero_add]
  have hπab : ∀ k : ℕ, π (a k * b k) = π (a k) := by
    intro k
    rcases k with _ | k
    · simp [ha0, hb0]
    · rw [map_mul, hπb (k + 1) (by omega), mul_one]
  have ha_sum : a (ℓ + n - 1) + a (ℓ - 1) = 0 := by
    apply Subtype.ext
    have hval :
        ∀ k : ℕ, ((a k : R) : ℂ) = Polynomial.aeval c (Polynomial.mandelbrotPolyInt k) :=
      fun k => (Polynomial.aeval_algHom_apply R.val cR (Polynomial.mandelbrotPolyInt k)).symm
    change ((a (ℓ + n - 1) : R) : ℂ) + ((a (ℓ - 1) : R) : ℂ) = 0
    rw [hval, hval]
    have hℓ0 : ℓ ≠ 0 := by omega
    simpa [S, simpleMisiurewiczQuotInt, hℓ0] using haeval_c
  have hidx1 : ℓ + n - 1 = (ℓ + n - 2) + 1 := by omega
  have hidx2 : ℓ - 1 = (ℓ - 2) + 1 := by omega
  have ha_sq : a (ℓ + n - 2) ^ 2 + a (ℓ - 2) ^ 2 + 2 * cR = 0 := by
    rw [hidx1, hidx2, ha_succ, ha_succ] at ha_sum
    linear_combination ha_sum
  have hπ_sum_sq : (π (a (ℓ + n - 2)) + π (a (ℓ - 2))) ^ 2 = 0 := by
    have h0 := congr_arg π ha_sq
    simp only [map_add, map_pow, map_mul, hπ2, zero_mul, add_zero, map_zero] at h0
    have htwo_F : (2 : R ⧸ m) = 0 := by
      have : π (2 : R) = (2 : R ⧸ m) := map_ofNat π 2
      rw [← this, hπ2]
    calc
      (π (a (ℓ + n - 2)) + π (a (ℓ - 2))) ^ 2
          = π (a (ℓ + n - 2)) ^ 2 + π (a (ℓ - 2)) ^ 2 +
              (2 : R ⧸ m) * π (a (ℓ + n - 2)) * π (a (ℓ - 2)) := by ring
      _ = 0 := by rw [h0, htwo_F, zero_mul, zero_mul, add_zero]
  have hπ_sum : π (a (ℓ + n - 2)) + π (a (ℓ - 2)) = 0 := eq_zero_of_pow_eq_zero hπ_sum_sq
  let D : R := 1 + a (ℓ + n - 2) * b (ℓ + n - 2) + a (ℓ - 2) * b (ℓ - 2)
  have hπD : π D = 1 := by
    simp only [D, map_add, map_one, hπab]
    rw [add_assoc, hπ_sum, add_zero]
  have hD_ne : D ≠ 0 := fun h0 => one_ne_zero (by rw [← hπD, h0, map_zero])
  have h2D_rel : 2 * D = b (ℓ + n - 1) + b (ℓ - 1) := by
    rw [hidx1, hidx2, hb_succ, hb_succ]
    dsimp [D]
    ring
  have hderiv_val : (simpleMisiurewiczQuot ℓ n).derivative.eval c = 2 * (D : ℂ) := by
    rw [← map_simpleMisiurewiczQuotInt_complex, Polynomial.derivative_map,
      Polynomial.eval_map, show Int.castRingHom ℂ = algebraMap ℤ ℂ from rfl,
      ← Polynomial.aeval_def]
    have hval_b : ∀ k : ℕ, ((b k : R) : ℂ) =
        Polynomial.aeval c (Polynomial.mandelbrotPolyInt k).derivative := fun k =>
      (Polynomial.aeval_algHom_apply R.val cR (Polynomial.mandelbrotPolyInt k).derivative).symm
    have hS_deriv : Polynomial.aeval c S.derivative =
        ((b (ℓ + n - 1) : R) : ℂ) + ((b (ℓ - 1) : R) : ℂ) := by
      rw [hval_b, hval_b]
      have hℓ0 : ℓ ≠ 0 := by omega
      simp [S, simpleMisiurewiczQuotInt, hℓ0]
    rw [hS_deriv]
    have h2D_C := congr_arg Subtype.val h2D_rel
    push_cast at h2D_C
    exact h2D_C.symm
  rw [hderiv_val]
  exact mul_ne_zero (by norm_num) (Subtype.coe_ne_coe.mpr hD_ne)

/-- **Buff's root-simplicity theorem (`eq:polySimple`)**: for every $\ell \ge 1$ and $n \ge 1$,
the quotient polynomial $s_{\ell, n}(z) = q_{\ell, n}(z) / q_{\ell - 1, n}(z)$ has simple roots
(`Polynomial.Separable`). -/
theorem separable_simpleMisiurewiczQuot {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    (simpleMisiurewiczQuot ℓ n).Separable := by
  rcases eq_or_lt_of_le hℓ with rfl | hgt
  · rw [simpleMisiurewiczQuot_one_left]
    exact separable_mandelbrotPoly hn
  · exact separable_of_forall_root_derivative_ne_zero
      (simpleMisiurewiczQuot_ne_zero hℓ hn)
      (fun _ hc => buff_derivative_ne_zero_of_two_le hgt hn hc)

private lemma dvd_of_separable_of_forall_root' {P Q : ℂ[X]} (hP : P.Separable)
    (hroots : ∀ z : ℂ, P.eval z = 0 → Q.eval z = 0) : P ∣ Q := by
  have hP0 : P ≠ 0 := hP.ne_zero
  have hsplit : P = Polynomial.C P.leadingCoeff *
      (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits P).eq_prod_roots
  have hprod_eq : (P.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
      ∏ a ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C a) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, (Polynomial.nodup_roots hP).dedup]
  have hdvd_prod : (∏ a ∈ P.roots.toFinset, (Polynomial.X - Polynomial.C a)) ∣ Q := by
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab =>
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (Ne.isUnit (sub_ne_zero.mpr hab)))
      fun a ha => ?_
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot] at ha
    exact Polynomial.dvd_iff_isRoot.mpr (hroots a ha)
  rw [hsplit, hprod_eq]
  exact (isUnit_C.mpr (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr hP0))).mul_left_dvd.mpr
    hdvd_prod

/-- Divisibility in the second parameter (`MisFactor.tex:229`): whenever $k \mid n$ with
$n \ge 1$, $q_{\ell, k} \mid q_{\ell, n}$ in $\mathbb{C}[X]$. -/
theorem misiurewiczPoly_dvd_of_dvd_right (ℓ : ℕ) {k n : ℕ} (hn : 1 ≤ n) (hkn : k ∣ n) :
    misiurewiczPoly ℓ k ∣ misiurewiczPoly ℓ n := by
  have hk : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn hn
  induction ℓ with
  | zero =>
    simpa only [misiurewiczPoly_zero_left] using mandelbrotPoly_dvd_of_dvd hn hkn
  | succ ℓ ih =>
    rw [misiurewiczPoly_succ_left, misiurewiczPoly_succ_left]
    refine mul_dvd_mul ih ?_
    refine dvd_of_separable_of_forall_root'
      (separable_simpleMisiurewiczQuot (by omega) hk) fun c hc => ?_
    rw [simpleMisiurewiczQuot_of_one_le (by omega),
      show ℓ + 1 + k - 1 = ℓ + k by omega, show ℓ + 1 - 1 = ℓ by omega,
      Polynomial.eval_add, add_eq_zero_iff_eq_neg] at hc
    rw [simpleMisiurewiczQuot_of_one_le (by omega),
      show ℓ + 1 + n - 1 = ℓ + n by omega, show ℓ + 1 - 1 = ℓ by omega,
      Polynomial.eval_add, add_eq_zero_iff_eq_neg]
    simp only [Complex.eval_mandelbrotPoly] at hc ⊢
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hn
      · omega
    have hstep : (Complex.quadraticMap c)^[ℓ + k + 1] 0 =
        (Complex.quadraticMap c)^[ℓ + 1] 0 := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc]
      simp [Complex.quadraticMap_def]
    have hper_y : ∀ j : ℕ, (Complex.quadraticMap c)^[ℓ + k * j + 1] 0 =
        (Complex.quadraticMap c)^[ℓ + 1] 0 := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have hrew : ℓ + k * (j + 1) + 1 = k + (ℓ + k * j + 1) := by ring
        have hrew2 : k + (ℓ + 1) = ℓ + k + 1 := by ring
        rw [hrew, Function.iterate_add_apply, ihj, ← Function.iterate_add_apply, hrew2, hstep]
    rcases Nat.exists_eq_add_of_le hk with ⟨k', rfl⟩
    have hfinal : ∀ j : ℕ, 1 ≤ j →
        (Complex.quadraticMap c)^[ℓ + (1 + k') * j] 0 = -((Complex.quadraticMap c)^[ℓ] 0) := by
      intro j hj
      rcases Nat.exists_eq_add_of_le hj with ⟨r, rfl⟩
      rcases r with _ | r
      · rw [add_zero, mul_one]
        exact hc
      · have hsplit : ℓ + (1 + k') * (1 + (r + 1)) =
            k' + (ℓ + (1 + k') * (1 + r) + 1) := by ring
        have hsplit2 : k' + (ℓ + 1) = ℓ + (1 + k') := by ring
        rw [hsplit, Function.iterate_add_apply, hper_y (1 + r),
          ← Function.iterate_add_apply, hsplit2]
        exact hc
    exact hfinal m hm1

/-- Integer divisibility in the second parameter (`MisFactor.tex:229`): whenever $k \mid n$ with
$n \ge 1$, $q_{\ell, k} \mid q_{\ell, n}$ in $\mathbb{Z}[X]$. -/
theorem misiurewiczPolyInt_dvd_of_dvd_right (ℓ : ℕ) {k n : ℕ} (hn : 1 ≤ n) (hkn : k ∣ n) :
    misiurewiczPolyInt ℓ k ∣ misiurewiczPolyInt ℓ n := by
  have hk : 1 ≤ k := Nat.pos_of_dvd_of_pos hkn hn
  have hm := monic_misiurewiczPolyInt ℓ hk
  have hdvdC : (misiurewiczPolyInt ℓ k).map (Int.castRingHom ℂ) ∣
      (misiurewiczPolyInt ℓ n).map (Int.castRingHom ℂ) := by
    simpa only [map_misiurewiczPolyInt_complex] using misiurewiczPoly_dvd_of_dvd_right ℓ hn hkn
  refine ⟨misiurewiczPolyInt ℓ n /ₘ misiurewiczPolyInt ℓ k, ?_⟩
  have hrem0 : misiurewiczPolyInt ℓ n %ₘ misiurewiczPolyInt ℓ k = 0 := by
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    rw [Polynomial.map_modByMonic _ hm, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hm.map _)).mpr hdvdC
  have hdiv := Polynomial.modByMonic_add_div (misiurewiczPolyInt ℓ n) (misiurewiczPolyInt ℓ k)
  rw [hrem0, zero_add] at hdiv
  exact hdiv.symm

/-! ### Misiurewicz–Thurston points `Mis(ℓ, n)` and reduced polynomials `m_{ℓ, n}` -/

/-- The finite set $\mathrm{Mis}(\ell, n) \subset \mathbb{C}$ of Misiurewicz–Thurston parameters
of exact pre-period $\ell \in \mathbb{N}$ and exact period $n \ge 1$ (`def:mis`). -/
@[expose] noncomputable def misiurewiczPoints (ℓ n : ℕ) : Finset ℂ :=
  if n = 0 then ∅
  else {z ∈ (misiurewiczPoly ℓ n).roots.toFinset |
    (∀ j < ℓ, (misiurewiczPoly j n).eval z ≠ 0) ∧
      ∀ k ∈ n.properDivisors, (misiurewiczPoly ℓ k).eval z ≠ 0}

/-- At $n = 0$, `misiurewiczPoints ℓ 0` is empty. -/
@[simp] theorem misiurewiczPoints_zero_right (ℓ : ℕ) : misiurewiczPoints ℓ 0 = ∅ := by
  simp [misiurewiczPoints]

/-- At $\ell = 0$, $\mathrm{Mis}(0, n) = \mathrm{Hyp}(n)$ (`MisFactor.tex:253`). -/
@[simp] theorem misiurewiczPoints_zero_left (n : ℕ) :
    misiurewiczPoints 0 n = hyperbolicCenters n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · ext z
    simp [misiurewiczPoints, hn0, mandelbrotPoly_ne_zero (by omega : 1 ≤ n),
      (by omega : 1 ≤ n)]

/-- At $\ell = 1$, $\mathrm{Mis}(1, n) = \emptyset$ (`MisFactor.tex:253`). -/
@[simp] theorem misiurewiczPoints_one_left (n : ℕ) : misiurewiczPoints 1 n = ∅ := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    ext z
    simp only [misiurewiczPoints, hn0, ↓reduceIte, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (misiurewiczPoly_ne_zero 1 hn1), Polynomial.IsRoot,
      Finset.notMem_empty, iff_false, not_and]
    intro hz hlt _
    have hz0 : (misiurewiczPoly 0 n).eval z = 0 := by
      simpa [misiurewiczPoly_one_left, misiurewiczPoly_zero_left] using hz
    exact absurd hz0 (hlt 0 Nat.zero_lt_one)

/-- Membership characterization for `misiurewiczPoints ℓ n` when $\ell \ge 1$ (`def:mis`). -/
@[simp] theorem mem_misiurewiczPoints_iff {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) {z : ℂ} :
    z ∈ misiurewiczPoints ℓ n ↔
      1 ≤ n ∧ (misiurewiczPoly ℓ n).eval z = 0 ∧
        (misiurewiczPoly (ℓ - 1) n).eval z ≠ 0 ∧
        ∀ k ∈ n.properDivisors, (misiurewiczPoly ℓ k).eval z ≠ 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    simp only [misiurewiczPoints, hn0, ↓reduceIte, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (misiurewiczPoly_ne_zero ℓ hn1), Polynomial.IsRoot, hn1, true_and]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · intro h
      exact h (ℓ - 1) (by omega)
    · intro hprev j hj h0
      exact hprev (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
        (misiurewiczPoly_dvd_of_le_left (by omega : j ≤ ℓ - 1) n) h0)

private lemma iterate_add_mul_eq_of_isPeriodicPt {α : Type*} {f : α → α} {ℓ n : ℕ} {x : α}
    (hper : Function.IsPeriodicPt f n (f^[ℓ] x)) (m : ℕ) :
    f^[ℓ + n * m] x = f^[ℓ] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrew : ℓ + n * (m + 1) = n + (ℓ + n * m) := by ring
    rw [hrew, Function.iterate_add_apply, ih]
    exact hper.eq

private lemma isPeriodicPt_iterate_of_le {α : Type*} {f : α → α} {ℓ m n : ℕ} {x : α}
    (hℓm : ℓ ≤ m) (hper : Function.IsPeriodicPt f n (f^[ℓ] x)) :
    Function.IsPeriodicPt f n (f^[m] x) := by
  rcases Nat.exists_eq_add_of_le hℓm with ⟨d, rfl⟩
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
    show n + (ℓ + d) = d + (ℓ + n) by ring, Function.iterate_add_apply]
  have h1 : f^[ℓ + n] x = f^[ℓ] x := by
    rw [add_comm, Function.iterate_add_apply]
    exact hper.eq
  rw [h1, ← Function.iterate_add_apply, add_comm]

private lemma period_le_of_le_and_periodic {α : Type*} {f : α → α} {ℓ₁ n₁ ℓ₂ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hℓ : ℓ₁ ≤ ℓ₂) {x : α}
    (hper₁ : Function.IsPeriodicPt f n₁ (f^[ℓ₁] x))
    (hper₂ : Function.IsPeriodicPt f n₂ (f^[ℓ₂] x)) :
    Function.IsPeriodicPt f n₂ (f^[ℓ₁] x) := by
  have hper₁_ℓ₂ : Function.IsPeriodicPt f n₁ (f^[ℓ₂] x) :=
    isPeriodicPt_iterate_of_le hℓ hper₁
  set g : ℕ := Nat.gcd n₁ n₂
  have hg_per : Function.IsPeriodicPt f g (f^[ℓ₂] x) :=
    Function.IsPeriodicPt.gcd hper₁_ℓ₂ hper₂
  obtain ⟨r, hr⟩ : g ∣ n₂ := Nat.gcd_dvd_right n₁ n₂
  set k : ℕ := n₁ * (ℓ₂ + 1)
  have hk_ge : ℓ₂ ≤ ℓ₁ + k := by
    have : 1 * (ℓ₂ + 1) ≤ n₁ * (ℓ₂ + 1) := Nat.mul_le_mul_right _ hn₁
    omega
  have h1 : f^[ℓ₁ + n₂] x = f^[ℓ₁ + n₂ + k] x := by
    have hper_shift : Function.IsPeriodicPt f n₁ (f^[ℓ₁ + n₂] x) :=
      isPeriodicPt_iterate_of_le (by omega) hper₁
    exact (iterate_add_mul_eq_of_isPeriodicPt hper_shift (ℓ₂ + 1)).symm
  have h2 : f^[ℓ₁ + n₂ + k] x = f^[ℓ₁ + k] x := by
    set d : ℕ := ℓ₁ + k - ℓ₂
    have hid1 : ℓ₁ + n₂ + k = d + (ℓ₂ + g * r) := by omega
    have hid2 : ℓ₁ + k = d + ℓ₂ := by omega
    rw [hid1, hid2, Function.iterate_add_apply, iterate_add_mul_eq_of_isPeriodicPt hg_per r,
      ← Function.iterate_add_apply]
  have h3 : f^[ℓ₁ + k] x = f^[ℓ₁] x :=
    iterate_add_mul_eq_of_isPeriodicPt hper₁ (ℓ₂ + 1)
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm, h1, h2, h3]

/-- Misiurewicz–Thurston sets of distinct types $(\ell_1, n_1) \ne (\ell_2, n_2)$ (with
$n_1, n_2 \ge 1$) are pairwise disjoint. -/
theorem misiurewiczPoints_disjoint {ℓ₁ n₁ ℓ₂ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hne : (ℓ₁, n₁) ≠ (ℓ₂, n₂)) :
    Disjoint (misiurewiczPoints ℓ₁ n₁) (misiurewiczPoints ℓ₂ n₂) := by
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  have hmem₁ : (misiurewiczPoly ℓ₁ n₁).eval z = 0 ∧
      (∀ j < ℓ₁, (misiurewiczPoly j n₁).eval z ≠ 0) ∧
      ∀ k ∈ n₁.properDivisors, (misiurewiczPoly ℓ₁ k).eval z ≠ 0 := by
    have hn0 : n₁ ≠ 0 := by omega
    simp only [misiurewiczPoints, hn0, ↓reduceIte, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (misiurewiczPoly_ne_zero ℓ₁ hn₁), Polynomial.IsRoot] at hz₁
    exact hz₁
  have hmem₂ : (misiurewiczPoly ℓ₂ n₂).eval z = 0 ∧
      (∀ j < ℓ₂, (misiurewiczPoly j n₂).eval z ≠ 0) ∧
      ∀ k ∈ n₂.properDivisors, (misiurewiczPoly ℓ₂ k).eval z ≠ 0 := by
    have hn0 : n₂ ≠ 0 := by omega
    simp only [misiurewiczPoints, hn0, ↓reduceIte, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots (misiurewiczPoly_ne_zero ℓ₂ hn₂), Polynomial.IsRoot] at hz₂
    exact hz₂
  have hper₁ : Function.IsPeriodicPt (Complex.quadraticMap z) n₁
      ((Complex.quadraticMap z)^[ℓ₁] 0) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]
    exact (eval_misiurewiczPoly_eq_zero_iff ℓ₁ n₁ z).mp hmem₁.1
  have hper₂ : Function.IsPeriodicPt (Complex.quadraticMap z) n₂
      ((Complex.quadraticMap z)^[ℓ₂] 0) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]
    exact (eval_misiurewiczPoly_eq_zero_iff ℓ₂ n₂ z).mp hmem₂.1
  have hℓ_eq : ℓ₁ = ℓ₂ := by
    rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | heq | hgt
    · exfalso
      have hp := period_le_of_le_and_periodic hn₁ hn₂ (Nat.le_of_lt hlt) hper₁ hper₂
      refine hmem₂.2.1 ℓ₁ hlt ((eval_misiurewiczPoly_eq_zero_iff ℓ₁ n₂ z).mpr ?_)
      rw [add_comm, Function.iterate_add_apply]
      exact hp.eq
    · exact heq
    · exfalso
      have hp := period_le_of_le_and_periodic hn₂ hn₁ (Nat.le_of_lt hgt) hper₂ hper₁
      refine hmem₁.2.1 ℓ₂ hgt ((eval_misiurewiczPoly_eq_zero_iff ℓ₂ n₁ z).mpr ?_)
      rw [add_comm, Function.iterate_add_apply]
      exact hp.eq
  subst hℓ_eq
  have hg_per : Function.IsPeriodicPt (Complex.quadraticMap z) (Nat.gcd n₁ n₂)
      ((Complex.quadraticMap z)^[ℓ₁] 0) :=
    Function.IsPeriodicPt.gcd hper₁ hper₂
  have hg_ev : (misiurewiczPoly ℓ₁ (Nat.gcd n₁ n₂)).eval z = 0 := by
    rw [eval_misiurewiczPoly_eq_zero_iff, add_comm, Function.iterate_add_apply]
    exact hg_per.eq
  have hn_eq : n₁ = n₂ := by
    apply Nat.dvd_antisymm
    · by_contra hnd
      have hprop : Nat.gcd n₁ n₂ ∈ n₁.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_left n₁ n₂,
          Nat.lt_of_le_of_ne (Nat.gcd_le_left n₂ (by omega))
            (fun heq => hnd (heq ▸ Nat.gcd_dvd_right n₁ n₂))⟩
      exact hmem₁.2.2 _ hprop hg_ev
    · by_contra hnd
      have hprop : Nat.gcd n₁ n₂ ∈ n₂.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_right n₁ n₂,
          Nat.lt_of_le_of_ne (Nat.gcd_le_right n₁ (by omega))
            (fun heq => hnd (heq ▸ Nat.gcd_dvd_left n₁ n₂))⟩
      exact hmem₂.2.2 _ hprop hg_ev
  exact hne (Prod.ext rfl hn_eq)

/-- Dynamical characterization of `misiurewiczPoints ℓ n` (`MisFactor.tex:239-240`): for
$\ell \ge 1$ and $n \ge 1$, $c \in \mathrm{Mis}(\ell, n)$ iff $f_c^{[\ell]}(0)$ is a periodic point
of minimal period $n$ and no earlier iterate $f_c^{[j]}(0)$ ($j < \ell$) is periodic. -/
theorem mem_misiurewiczPoints_iff_dynamical {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) {c : ℂ} :
    c ∈ misiurewiczPoints ℓ n ↔
      Function.minimalPeriod (Complex.quadraticMap c) ((Complex.quadraticMap c)^[ℓ] 0) = n ∧
        ∀ j < ℓ, (Complex.quadraticMap c)^[j] 0 ∉ Function.periodicPts (Complex.quadraticMap c)
          := by
  let f : ℂ → ℂ := Complex.quadraticMap c
  change c ∈ misiurewiczPoints ℓ n ↔
    Function.minimalPeriod f (f^[ℓ] 0) = n ∧ ∀ j < ℓ, f^[j] 0 ∉ Function.periodicPts f
  rw [mem_misiurewiczPoints_iff hℓ]
  constructor
  · rintro ⟨_, hq, hprev, hprop⟩
    have hper_n : Function.IsPeriodicPt f n (f^[ℓ] 0) := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]
      exact (eval_misiurewiczPoly_eq_zero_iff ℓ n c).mp hq
    have hpos : 0 < Function.minimalPeriod f (f^[ℓ] 0) :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        (Function.mk_mem_periodicPts (by omega : 0 < n) hper_n)
    have hdvd : Function.minimalPeriod f (f^[ℓ] 0) ∣ n :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper_n
    refine ⟨Nat.dvd_antisymm hdvd ?_, fun j hj hper_pt => ?_⟩
    · by_contra hnot
      have hmem_prop : Function.minimalPeriod f (f^[ℓ] 0) ∈ n.properDivisors :=
        Nat.mem_properDivisors.mpr ⟨hdvd, Nat.lt_of_le_of_ne (Nat.le_of_dvd hn hdvd)
          (fun heq => hnot (heq ▸ dvd_rfl))⟩
      refine hprop _ hmem_prop ((eval_misiurewiczPoly_eq_zero_iff _ _ c).mpr ?_)
      rw [add_comm, Function.iterate_add_apply]
      exact (Function.isPeriodicPt_minimalPeriod f (f^[ℓ] 0)).eq
    · obtain ⟨m, hm_pos, hper_j⟩ := Function.mem_periodicPts.mp hper_pt
      have hper_jn : Function.IsPeriodicPt f n (f^[j] 0) :=
        period_le_of_le_and_periodic (by omega : 1 ≤ m) hn (by omega : j ≤ ℓ) hper_j hper_n
      have hper_prev : Function.IsPeriodicPt f n (f^[ℓ - 1] 0) :=
        isPeriodicPt_iterate_of_le (by omega : j ≤ ℓ - 1) hper_jn
      refine hprev ((eval_misiurewiczPoly_eq_zero_iff (ℓ - 1) n c).mpr ?_)
      rw [add_comm, Function.iterate_add_apply]
      exact hper_prev.eq
  · rintro ⟨hmp, hnonper⟩
    refine ⟨hn, ?_, ?_, ?_⟩
    · rw [eval_misiurewiczPoly_eq_zero_iff, add_comm, Function.iterate_add_apply, ← hmp]
      exact (Function.isPeriodicPt_minimalPeriod f (f^[ℓ] 0)).eq
    · intro hprev0
      have hper_prev : Function.IsPeriodicPt f n (f^[ℓ - 1] 0) := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply, add_comm]
        exact (eval_misiurewiczPoly_eq_zero_iff (ℓ - 1) n c).mp hprev0
      exact hnonper (ℓ - 1) (by omega)
        (Function.mk_mem_periodicPts (by omega : 0 < n) hper_prev)
    · intro k hk hq_k
      rw [eval_misiurewiczPoly_eq_zero_iff, add_comm, Function.iterate_add_apply] at hq_k
      have hdvd := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hq_k
      rw [hmp] at hdvd
      exact Nat.not_le_of_lt (Nat.mem_properDivisors.mp hk).2
        (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hk) hdvd)

/-- Reduced Misiurewicz–Thurston polynomial
$m_{\ell, n}(z) := \prod_{r \in \mathrm{Mis}(\ell, n)} (z - r) \in \mathbb{C}[X]$ (`eq:mis_red`). -/
@[expose] noncomputable def misiurewiczReducedPoly (ℓ n : ℕ) : ℂ[X] :=
  ∏ r ∈ misiurewiczPoints ℓ n, (Polynomial.X - Polynomial.C r)

/-- Definitional unfolding of `misiurewiczReducedPoly`. -/
theorem misiurewiczReducedPoly_def (ℓ n : ℕ) :
    misiurewiczReducedPoly ℓ n = ∏ r ∈ misiurewiczPoints ℓ n, (Polynomial.X - Polynomial.C r) := rfl

/-- At $\ell = 0$, $m_{0, n} = h_n$. -/
@[simp] theorem misiurewiczReducedPoly_zero_left (n : ℕ) :
    misiurewiczReducedPoly 0 n = gleasonPoly n := by
  simp [misiurewiczReducedPoly_def, gleasonPoly_def]

/-- At $\ell = 1$, $m_{1, n} = 1$. -/
@[simp] theorem misiurewiczReducedPoly_one_left (n : ℕ) :
    misiurewiczReducedPoly 1 n = 1 := by
  simp [misiurewiczReducedPoly_def]

/-- Every reduced Misiurewicz polynomial `misiurewiczReducedPoly ℓ n` is monic. -/
theorem monic_misiurewiczReducedPoly (ℓ n : ℕ) : (misiurewiczReducedPoly ℓ n).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r

/-- Every reduced Misiurewicz polynomial `misiurewiczReducedPoly ℓ n` is nonzero. -/
theorem misiurewiczReducedPoly_ne_zero (ℓ n : ℕ) : misiurewiczReducedPoly ℓ n ≠ 0 :=
  (monic_misiurewiczReducedPoly ℓ n).ne_zero

/-- The degree of `misiurewiczReducedPoly ℓ n` equals `(misiurewiczPoints ℓ n).card`. -/
theorem natDegree_misiurewiczReducedPoly (ℓ n : ℕ) :
    (misiurewiczReducedPoly ℓ n).natDegree = (misiurewiczPoints ℓ n).card := by
  rw [misiurewiczReducedPoly_def,
    Polynomial.natDegree_prod _ _ (fun r _ => Polynomial.X_sub_C_ne_zero r)]
  simp

/-- Every reduced Misiurewicz polynomial `misiurewiczReducedPoly ℓ n` has simple roots. -/
theorem separable_misiurewiczReducedPoly (ℓ n : ℕ) : (misiurewiczReducedPoly ℓ n).Separable := by
  rw [misiurewiczReducedPoly_def]
  exact Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h => h

/-- A complex number $z \in \mathbb{C}$ is a root of `misiurewiczReducedPoly ℓ n` iff
$z \in \mathrm{Mis}(\ell, n)$. -/
@[simp] theorem eval_misiurewiczReducedPoly_eq_zero_iff {ℓ n : ℕ} {z : ℂ} :
    (misiurewiczReducedPoly ℓ n).eval z = 0 ↔ z ∈ misiurewiczPoints ℓ n := by
  rw [misiurewiczReducedPoly_def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- For every $\ell \in \mathbb{N}$ and $n \ge 1$, $m_{\ell, n} \mid q_{\ell, n}$ in
$\mathbb{C}[X]$. -/
theorem misiurewiczReducedPoly_dvd_misiurewiczPoly (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    misiurewiczReducedPoly ℓ n ∣ misiurewiczPoly ℓ n := by
  rcases ℓ with _ | ℓ
  · rw [misiurewiczReducedPoly_zero_left, misiurewiczPoly_zero_left,
      mandelbrotPoly_eq_prod_gleasonPoly hn]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)
  · refine dvd_of_separable_of_forall_root' (separable_misiurewiczReducedPoly _ n) fun z hz => ?_
    rw [eval_misiurewiczReducedPoly_eq_zero_iff, mem_misiurewiczPoints_iff (by omega)] at hz
    exact hz.2.1

/-- For every $\ell \ge 1$ and $n \ge 1$, $m_{\ell, n} \mid s_{\ell, n}$ in $\mathbb{C}[X]$. -/
theorem misiurewiczReducedPoly_dvd_simpleMisiurewiczQuot {ℓ n : ℕ} (hℓ : 1 ≤ ℓ) (hn : 1 ≤ n) :
    misiurewiczReducedPoly ℓ n ∣ simpleMisiurewiczQuot ℓ n := by
  have hq_prev_ne : misiurewiczPoly (ℓ - 1) n ≠ 0 := misiurewiczPoly_ne_zero (ℓ - 1) hn
  rw [← mul_dvd_mul_iff_left hq_prev_ne, ← misiurewiczPoly_eq_mul_simpleMisiurewiczQuot hℓ n]
  have hcop : IsCoprime (misiurewiczPoly (ℓ - 1) n) (misiurewiczReducedPoly ℓ n) := by
    rw [misiurewiczReducedPoly_def]
    refine IsCoprime.prod_right fun r hr => IsCoprime.symm ?_
    rw [(Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd, Polynomial.dvd_iff_isRoot,
      Polynomial.IsRoot]
    exact ((mem_misiurewiczPoints_iff hℓ).mp hr).2.2.1
  exact hcop.mul_dvd (misiurewiczPoly_dvd_of_le_left (by omega : ℓ - 1 ≤ ℓ) n)
    (misiurewiczReducedPoly_dvd_misiurewiczPoly ℓ hn)

/-- The multiplicity factor $\Phi(\ell, n)$ in Hutz–Towsley's cardinality formula
(`eq:MisCount`). -/
@[expose] def misiurewiczCountFactor (ℓ n : ℕ) : ℕ :=
  if ℓ = 0 then 1
  else if n ∣ ℓ - 1 then 2 ^ (ℓ - 1) - 1
  else 2 ^ (ℓ - 1)

/-- Definitional unfolding of `misiurewiczCountFactor`. -/
theorem misiurewiczCountFactor_def (ℓ n : ℕ) :
    misiurewiczCountFactor ℓ n =
      if ℓ = 0 then 1
      else if n ∣ ℓ - 1 then 2 ^ (ℓ - 1) - 1
      else 2 ^ (ℓ - 1) := rfl

/-- **Hutz–Towsley cardinality formula (`eq:MisCount`)**: for every $\ell \in \mathbb{N}$ and
$n \ge 1$,
$$\lvert \mathrm{Mis}(\ell, n) \rvert = \Phi(\ell, n) \lvert \mathrm{Hyp}(n) \rvert.$$ -/
theorem card_misiurewiczPoints (ℓ : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (misiurewiczPoints ℓ n).card = misiurewiczCountFactor ℓ n * (hyperbolicCenters n).card := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  rcases ℓ with _ | ℓ
  · simp [misiurewiczCountFactor]
  · rcases ℓ with _ | ℓ
    · simp [misiurewiczCountFactor]
    · set L : ℕ := ℓ + 2
      have hroot_decomp : ∀ m : ℕ, 1 ≤ m →
          (simpleMisiurewiczQuot L m).roots.toFinset =
            ((m.gcd (L - 1)).divisors.biUnion hyperbolicCenters) ∪
              (m.divisors.biUnion (misiurewiczPoints L)) := by
        intro m hm
        ext c
        rw [Multiset.mem_toFinset,
          Polynomial.mem_roots (simpleMisiurewiczQuot_ne_zero (by omega) hm),
          Polynomial.IsRoot, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
        constructor
        · intro hs
          by_cases hprev : (misiurewiczPoly (L - 1) m).eval c = 0
          · left
            have hp_prev : (Complex.mandelbrotPoly (L - 1)).eval c = 0 := by
              rw [misiurewiczPoly_def, Polynomial.eval_sub, sub_eq_zero] at hprev
              rw [simpleMisiurewiczQuot_of_one_le (by omega), Polynomial.eval_add,
                show L + m - 1 = L - 1 + m by omega, hprev] at hs
              have h2 : (2 : ℂ) * (Complex.mandelbrotPoly (L - 1)).eval c = 0 := by
                linear_combination hs
              exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
            have hp_next : (Complex.mandelbrotPoly (L - 1 + m)).eval c = 0 := by
              rw [misiurewiczPoly_def, Polynomial.eval_sub, sub_eq_zero] at hprev
              exact hprev.trans hp_prev
            rw [eval_mandelbrotPoly_eq_zero_iff] at hp_prev hp_next
            have hper_m : Function.IsPeriodicPt (Complex.quadraticMap c) m
                ((Complex.quadraticMap c)^[L - 1] 0) := by
              rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
                add_comm, hp_next, hp_prev]
            have hper_0 : Function.IsPeriodicPt (Complex.quadraticMap c) m 0 := by
              have h1 := hper_m
              rw [hp_prev] at h1
              exact h1
            set d : ℕ := Function.minimalPeriod (Complex.quadraticMap c) 0
            have hd_pos : 0 < d :=
              Function.minimalPeriod_pos_of_mem_periodicPts (by exact ⟨m, by omega, hper_0⟩)
            have hd_dvd_m : d ∣ m := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper_0
            have hd_dvd_L : d ∣ L - 1 := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hp_prev
            refine ⟨d, Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hd_dvd_m hd_dvd_L, ?_⟩,
              (mem_hyperbolicCenters_iff_minimalPeriod hd_pos).mpr rfl⟩
            exact Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (by omega))
          · right
            have hq : (misiurewiczPoly L m).eval c = 0 := by
              rw [misiurewiczPoly_eq_mul_simpleMisiurewiczQuot (by omega) m,
                Polynomial.eval_mul, hs, mul_zero]
            have hper_m : Function.IsPeriodicPt (Complex.quadraticMap c) m
                ((Complex.quadraticMap c)^[L] 0) := by
              rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Function.iterate_add_apply,
                add_comm]
              exact (eval_misiurewiczPoly_eq_zero_iff L m c).mp hq
            set d : ℕ := Function.minimalPeriod (Complex.quadraticMap c)
              ((Complex.quadraticMap c)^[L] 0)
            have hd_pos : 0 < d :=
              Function.minimalPeriod_pos_of_mem_periodicPts (by exact ⟨m, by omega, hper_m⟩)
            have hd_dvd_m : d ∣ m := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper_m
            refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd_m, by omega⟩, ?_⟩
            rw [mem_misiurewiczPoints_iff (by omega)]
            refine ⟨hd_pos, ?_, ?_, ?_⟩
            · rw [eval_misiurewiczPoly_eq_zero_iff, add_comm, Function.iterate_add_apply]
              exact (Function.isPeriodicPt_minimalPeriod _ _).eq
            · intro hprev_d
              exact hprev (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
                (misiurewiczPoly_dvd_of_dvd_right (L - 1) hm hd_dvd_m) hprev_d)
            · intro k hk hq_k
              rw [eval_misiurewiczPoly_eq_zero_iff, add_comm, Function.iterate_add_apply] at hq_k
              have hd_dvd_k := Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hq_k
              obtain ⟨_, hlt⟩ := Nat.mem_properDivisors.mp hk
              exact Nat.not_le_of_lt hlt (Nat.le_of_dvd (Nat.pos_of_mem_properDivisors hk) hd_dvd_k)
        · rintro (⟨k, hk_div, hc_hyp⟩ | ⟨k, hk_div, hc_mis⟩)
          · have hk_dvd := (Nat.mem_divisors.mp hk_div).1
            have hk_dvd_m : k ∣ m := dvd_trans hk_dvd (Nat.gcd_dvd_left _ _)
            have hk_dvd_L : k ∣ L - 1 := dvd_trans hk_dvd (Nat.gcd_dvd_right _ _)
            have hp_L1 : (Complex.mandelbrotPoly (L - 1)).eval c = 0 :=
              Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
                (mandelbrotPoly_dvd_of_dvd (by omega) hk_dvd_L)
                (mem_hyperbolicCenters_iff.mp hc_hyp).2.1
            have hidx : L + m - 1 = (L - 1) + m := by omega
            have hp_Lm1 : (Complex.mandelbrotPoly (L + m - 1)).eval c = 0 := by
              rw [hidx]
              exact Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
                (mandelbrotPoly_dvd_of_dvd (by omega) (dvd_add hk_dvd_L hk_dvd_m))
                (mem_hyperbolicCenters_iff.mp hc_hyp).2.1
            rw [simpleMisiurewiczQuot_of_one_le (by omega), Polynomial.eval_add, hp_Lm1, hp_L1,
              add_zero]
          · have hk_dvd_m : k ∣ m := (Nat.mem_divisors.mp hk_div).1
            obtain ⟨hk_pos, hq_k, hprev_k, _⟩ := (mem_misiurewiczPoints_iff (by omega)).mp hc_mis
            have hq_m : (misiurewiczPoly L m).eval c = 0 :=
              Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero
                (misiurewiczPoly_dvd_of_dvd_right L hm hk_dvd_m) hq_k
            have hprev_m : (misiurewiczPoly (L - 1) m).eval c ≠ 0 := by
              intro hprev_m
              have hper_m : Function.IsPeriodicPt (Complex.quadraticMap c) m
                  ((Complex.quadraticMap c)^[L - 1] 0) := by
                change (Complex.quadraticMap c)^[m] ((Complex.quadraticMap c)^[L - 1] 0) =
                  (Complex.quadraticMap c)^[L - 1] 0
                rw [← Function.iterate_add_apply, add_comm]
                exact (eval_misiurewiczPoly_eq_zero_iff (L - 1) m c).mp hprev_m
              have hper_k : Function.IsPeriodicPt (Complex.quadraticMap c) k
                  ((Complex.quadraticMap c)^[L - 1] 0) := by
                have hstep_k : Function.IsPeriodicPt (Complex.quadraticMap c) k
                    ((Complex.quadraticMap c)^[L] 0) := by
                  change (Complex.quadraticMap c)^[k] ((Complex.quadraticMap c)^[L] 0) =
                    (Complex.quadraticMap c)^[L] 0
                  rw [← Function.iterate_add_apply, add_comm]
                  exact (eval_misiurewiczPoly_eq_zero_iff L k c).mp hq_k
                exact period_le_of_le_and_periodic hm hk_pos (by omega : L - 1 ≤ L)
                  hper_m hstep_k
              refine hprev_k ((eval_misiurewiczPoly_eq_zero_iff (L - 1) k c).mpr ?_)
              rw [add_comm, Function.iterate_add_apply]
              exact hper_k.eq
            rw [misiurewiczPoly_eq_mul_simpleMisiurewiczQuot (by omega) m,
              Polynomial.eval_mul, mul_eq_zero] at hq_m
            exact hq_m.resolve_left hprev_m
      have hcard_id : ∀ m : ℕ, 1 ≤ m →
          ∑ k ∈ m.divisors, (misiurewiczPoints L k).card =
            ∑ k ∈ m.divisors, misiurewiczCountFactor L k * (hyperbolicCenters k).card := by
        intro m hm
        have hm0 : m ≠ 0 := Nat.ne_of_gt hm
        have hLHS_card : ((simpleMisiurewiczQuot L m).roots.toFinset).card = 2 ^ (L + m - 2) := by
          rw [Multiset.toFinset_card_of_nodup
              (Polynomial.nodup_roots (separable_simpleMisiurewiczQuot (by omega) hm)),
            (IsAlgClosed.splits (simpleMisiurewiczQuot L m)).natDegree_eq_card_roots.symm,
            natDegree_simpleMisiurewiczQuot (by omega) hm]
        have hdisj_union : Disjoint
            ((m.gcd (L - 1)).divisors.biUnion hyperbolicCenters)
            (m.divisors.biUnion (misiurewiczPoints L)) := by
          rw [Finset.disjoint_left]
          intro c hc1 hc2
          rw [Finset.mem_biUnion] at hc1 hc2
          obtain ⟨k₁, _, hk₁⟩ := hc1
          obtain ⟨k₂, _, hk₂⟩ := hc2
          have hk₁_pos : 1 ≤ k₁ := (mem_hyperbolicCenters_iff.mp hk₁).1
          have hk₂_pos : 1 ≤ k₂ := ((mem_misiurewiczPoints_iff (by omega)).mp hk₂).1
          have hdisj0 := misiurewiczPoints_disjoint (ℓ₁ := 0) (n₁ := k₁) (ℓ₂ := L) (n₂ := k₂)
            hk₁_pos hk₂_pos (by simp [L])
          rw [misiurewiczPoints_zero_left] at hdisj0
          exact Finset.disjoint_left.mp hdisj0 hk₁ hk₂
        have hdisj_hyp : ((m.gcd (L - 1)).divisors : Set ℕ).PairwiseDisjoint hyperbolicCenters :=
          fun _ _ _ _ hne => hyperbolicCenters_disjoint hne
        have hdisj_mis : (m.divisors : Set ℕ).PairwiseDisjoint (misiurewiczPoints L) :=
          fun a ha b hb hne => misiurewiczPoints_disjoint
            (Nat.pos_of_mem_divisors ha) (Nat.pos_of_mem_divisors hb)
            (fun hpair => hne (Prod.mk.inj hpair).2)
        have hcard_union := congr_arg Finset.card (hroot_decomp m hm)
        rw [hLHS_card, Finset.card_union_of_disjoint hdisj_union,
          Finset.card_biUnion hdisj_hyp, Finset.card_biUnion hdisj_mis] at hcard_union
        have hdeg_m := congr_arg Polynomial.natDegree (mandelbrotPoly_eq_prod_gleasonPoly hm)
        rw [natDegree_mandelbrotPoly hm,
          Polynomial.natDegree_prod _ _ (fun k _ => gleasonPoly_ne_zero k)] at hdeg_m
        simp only [natDegree_gleasonPoly] at hdeg_m
        have hexp : L + m - 2 = (L - 1) + (m - 1) := by dsimp [L]; omega
        have hpow_split : 2 ^ (L + m - 2) = 2 ^ (L - 1) * 2 ^ (m - 1) := by
          rw [hexp, pow_add]
        have hsum_g : ∑ k ∈ (m.gcd (L - 1)).divisors, (hyperbolicCenters k).card =
            ∑ k ∈ m.divisors, (if k ∣ L - 1 then (hyperbolicCenters k).card else 0) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext k
          simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq]
          constructor
          · rintro ⟨⟨hkm, hkL⟩, _⟩
            exact ⟨⟨hkm, hm0⟩, hkL⟩
          · rintro ⟨⟨hkm, _⟩, hkL⟩
            exact ⟨⟨hkm, hkL⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hm)⟩
        have htot : ∑ k ∈ m.divisors,
              ((if k ∣ L - 1 then (hyperbolicCenters k).card else 0) +
                (misiurewiczPoints L k).card) =
            ∑ k ∈ m.divisors,
              ((if k ∣ L - 1 then (hyperbolicCenters k).card else 0) +
                misiurewiczCountFactor L k * (hyperbolicCenters k).card) := by
          rw [Finset.sum_add_distrib, ← hsum_g, ← hcard_union, hpow_split, hdeg_m,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hL0 : L ≠ 0 := by omega
          have hpow_ge : 1 ≤ 2 ^ (L - 1) := Nat.one_le_two_pow
          by_cases hkL : k ∣ L - 1
          · simp [misiurewiczCountFactor, hL0, hkL, Nat.sub_mul,
              Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hpow_ge)]
          · simp [misiurewiczCountFactor, hL0, hkL]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at htot
        exact Nat.add_left_cancel htot
      set g : ℕ → ℤ := fun m =>
        ∑ k ∈ m.divisors, ((misiurewiczPoints L k).card : ℤ)
      have hcard_idZ : ∀ m > 0,
          ∑ k ∈ m.divisors,
            ((misiurewiczCountFactor L k * (hyperbolicCenters k).card : ℕ) : ℤ) = g m := by
        intro m hm
        dsimp [g]
        exact_mod_cast (hcard_id m hm).symm
      have hinv1 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp
        (fun m _ => (rfl : ∑ k ∈ m.divisors, ((misiurewiczPoints L k).card : ℤ) = g m))
        n hn_pos
      have hinv2 := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp hcard_idZ n hn_pos
      have heqZ : ((misiurewiczPoints L n).card : ℤ) =
          ((misiurewiczCountFactor L n * (hyperbolicCenters n).card : ℕ) : ℤ) :=
        hinv1.symm.trans hinv2
      exact_mod_cast heqZ

end Papers.arxiv_2506_17662
