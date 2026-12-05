module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Discrete
public import PaperLib.Algebra.Polynomial.SchinzelComposition
public import Papers.arxiv_2503_07793.Defs
public import Papers.arxiv_2503_07793.Preliminaries

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Section 2 Exact Bridges, Schinzel Lemma 10 Wrapper, and Quadratic Polynomials in $\mathcal{P}$

This module completes the Section 2 verbatim bridges, the Section 3 `τ` and Schinzel Lemma 10
helpers, and the Section 3.1 quadratic theorem of Cung and Duong Hong (`arXiv:2503.07793v1`).
All Section 2 bridges, Section 3 scaling helpers, Lemma 3.2 (`schinzel_lemma_ten_paper`), and
quadratic results (`quadratic_inFactorialSet` and `quadratic_maxPrimeFac_lt`) are proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_07793.padicValNat_factorial_eq_tsum`: Legendre's formula as the infinite
  series $\nu_p(n!) = \sum_{i=0}^{\infty} \lfloor n / p^{i+1} \rfloor$.
- `Papers.arxiv_2503_07793.invCyclotomicPoly_unique`: uniqueness of the reciprocal-cyclotomic
  polynomial $\psi_k(X) \in \mathbb{Z}[X]$ for $k \ge 3$.
- `Papers.arxiv_2503_07793.tendsto_prod_nth_prime_div_sub_one`: divergence of
  $\prod_{i=m}^{n} p_i / (p_i - 1)$ as $n \to \infty$ (Corollary 2.4).
- `Papers.arxiv_2503_07793.schinzel_lemma_ten_paper`: paper-normalized specialization of
  `Polynomial.schinzel_lemma_ten` (Lemma 3.2).
- `Papers.arxiv_2503_07793.inFactorialSet_of_rat_mul_eq`: closure under rational scaling ($\tau$
  reduction).
- `Papers.arxiv_2503_07793.inFactorialSet_of_mul_X_arg`: closure under $X \mapsto c X$ for
  $c \ge 1$.
- `Papers.arxiv_2503_07793.quadratic_inFactorialSet`: every quadratic polynomial
  $P(x) \in \mathbb{Z}[x]$ belongs to $\mathcal{P}$ (Proposition 3.3).
- `Papers.arxiv_2503_07793.quadratic_maxPrimeFac_lt`: every quadratic polynomial
  $P(x) \in \mathbb{Z}[x]$ satisfies $P^+(|P(n)|) < n$ for infinitely many $n \ge 1$.

## Source correspondence

- `main.tex`, Theorem 2.2 (line 60):
  `padicValNat_factorial_eq_tsum`.
- `main.tex`, Section 2 (line 82): `invCyclotomicPoly_unique`.
- `main.tex`, Corollary 2.4 (lines 90–92):
  `tendsto_prod_nth_prime_div_sub_one`.
- `main.tex`, Section 3 (lines 122–133):
  `inFactorialSet_of_rat_mul_eq`, `schinzel_lemma_ten_paper`.
- `main.tex`, Section 3.1, Proposition (lines 137–151):
  `quadratic_inFactorialSet`, `quadratic_maxPrimeFac_lt`.
-/

open scoped BigOperators Polynomial
open Polynomial Finset Filter

namespace Papers.arxiv_2503_07793

public section

/-! ### 1. Section 2 Verbatim Bridges -/

/-- **Legendre's formula** (infinite-series form): for any prime `p` and `n : ℕ`, the `p`-adic
valuation `(n.factorial).factorization p` equals `∑' i : ℕ, n / p ^ (i + 1)`. -/
theorem padicValNat_factorial_eq_tsum (p n : ℕ) (hp : p.Prime) :
    (n.factorial).factorization p = ∑' i : ℕ, n / p ^ (i + 1) := by
  have hlog : Nat.log p n < Nat.log p n + 2 := Nat.lt_add_of_pos_right (by omega)
  rw [factorization_factorial_eq_sum hp hlog]
  have himg : Finset.Ico 1 (Nat.log p n + 2) =
      (Finset.range (Nat.log p n + 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx1, hx2⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [himg, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  refine (tsum_eq_sum (s := Finset.range (Nat.log p n + 1)) fun i hi ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hi
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt (by omega))

/-- Uniqueness of the reciprocal-cyclotomic polynomial `invCyclotomicPoly k` for `k ≥ 3`: any
`ψ : ℤ[X]` satisfying `ψ(z + z⁻¹) * z ^ (k.totient / 2) = Φ_k(z)` for all `z : ℂˣ` equals
`invCyclotomicPoly k`. -/
theorem invCyclotomicPoly_unique {k : ℕ} (hk : 3 ≤ k) {ψ : ℤ[X]}
    (hψ : ∀ z : ℂ, z ≠ 0 →
      (map (Int.castRingHom ℂ) ψ).eval (z + z⁻¹) * z ^ (k.totient / 2) =
        (map (Int.castRingHom ℂ) (Polynomial.cyclotomic k ℤ)).eval z) :
    ψ = invCyclotomicPoly k := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective
      (fun m : ℕ ↦ ((m + 2 : ℕ) : ℂ) + ((m + 2 : ℕ) : ℂ)⁻¹) := by
    intro a b hab
    have ha_pos : (0 : ℝ) < (a + 2 : ℕ) := by positivity
    have hb_pos : (0 : ℝ) < (b + 2 : ℕ) := by positivity
    have hre := congr_arg Complex.re hab
    simp only [Complex.add_re, Complex.natCast_re, Complex.inv_re, Complex.normSq_natCast]
      at hre
    by_contra hne
    have h1 : (((a + 2 : ℕ) : ℝ) * ((b + 2 : ℕ) : ℝ) - 1) *
        (((a + 2 : ℕ) : ℝ) - ((b + 2 : ℕ) : ℝ)) = 0 := by
      have ha0 : ((a + 2 : ℕ) : ℝ) ≠ 0 := ha_pos.ne'
      have hb0 : ((b + 2 : ℕ) : ℝ) ≠ 0 := hb_pos.ne'
      field_simp [ha0, hb0] at hre
      linarith
    have ha2 : (2 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ a + 2)
    have hb2 : (2 : ℝ) ≤ ((b + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b + 2)
    rcases mul_eq_zero.mp h1 with h0 | h0
    · nlinarith
    · exact absurd (sub_eq_zero.mp h0) (by exact_mod_cast (by omega : a + 2 ≠ b + 2))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  simp only [Set.mem_ofPred_eq]
  set z : ℂ := ((m + 2 : ℕ) : ℂ)
  have hz0 : z ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := hψ z hz0
  have h2 := invCyclotomicPoly_eval_complex hk hz0
  exact mul_right_cancel₀ (pow_ne_zero _ hz0) (h1.trans h2.symm)

/-- **Corollary 2.4** (indexed by the `i`-th prime `p_i = Nat.nth Nat.Prime i`): for every
`m : ℕ`, `∏ i ∈ Finset.Icc m n, p_i / (p_i - 1) → ∞` as `n → ∞`. -/
theorem tendsto_prod_nth_prime_div_sub_one (m : ℕ) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∏ i ∈ Finset.Icc m n,
        (Nat.nth Nat.Prime i : ℝ) / ((Nat.nth Nat.Prime i : ℝ) - 1))
      Filter.atTop Filter.atTop := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ht := (tendsto_prod_prime_div_sub_one (Nat.nth Nat.Prime m)).comp hmono.tendsto_atTop
  refine ht.congr fun n ↦ ?_
  simp only [Function.comp_apply]
  have himg : (Finset.Icc (Nat.nth Nat.Prime m) (Nat.nth Nat.Prime n)).filter Nat.Prime =
      (Finset.Icc m n).image (Nat.nth Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hpm, hpn⟩, hp⟩
      refine ⟨Nat.count Nat.Prime p, ⟨?_, ?_⟩, Nat.nth_count hp⟩
      · rw [← hmono.le_iff_le, Nat.nth_count hp]; exact hpm
      · rw [← hmono.le_iff_le, Nat.nth_count hp]; exact hpn
    · rintro ⟨i, ⟨him, hin⟩, rfl⟩
      exact ⟨⟨hmono.monotone him, hmono.monotone hin⟩,
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i⟩
  rw [himg, Finset.prod_image (fun a _ b _ hab ↦ hmono.injective hab)]

/-! ### 2. Lemma 3.2 and Polynomial Scaling Helpers -/

/-- **Lemma 3.2** (Schinzel): if `f : ℤ[X]` has degree `> 2` and strictly positive coefficients,
there exist `h, g : ℤ[X]` with `h.natDegree = f.natDegree - 1`, `0 < h.leadingCoeff`,
`g.natDegree = f.natDegree`, and `g ∣ f.comp h`. -/
theorem schinzel_lemma_ten_paper {f : ℤ[X]} (hd : 2 < f.natDegree) (hpos : HasPositiveCoeffs f) :
    ∃ h g : ℤ[X], h.natDegree = f.natDegree - 1 ∧ 0 < h.leadingCoeff ∧
      g.natDegree = f.natDegree ∧ g ∣ f.comp h :=
  Polynomial.schinzel_lemma_ten hd hpos.2

/-- Rational-scaling (`τ`) reduction for membership in `𝒫`: if `C v * P = C u * Q` and
`C u * Q ∈ 𝒫`, then `P ∈ 𝒫`. -/
theorem inFactorialSet_of_rat_mul_eq {P Q : ℤ[X]} {u v : ℤ}
    (huv : C v * P = C u * Q) (hQ : InFactorialSet (C u * Q)) :
    InFactorialSet P := by
  refine hQ.mono fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, eval_mul, eval_C] at hn ⊢
  have hev := congr_arg (eval (n : ℤ)) huv
  simp only [eval_mul, eval_C] at hev
  exact dvd_trans (dvd_mul_of_dvd_right dvd_rfl v) (hev ▸ hn)

/-- Linear-rescaling helper: if `1 ≤ c` and `P.comp (C (c : ℤ) * X) ∈ 𝒫`, then `P ∈ 𝒫`. -/
theorem inFactorialSet_of_mul_X_arg {P : ℤ[X]} {c : ℕ} (hc : 1 ≤ c)
    (hcomp : InFactorialSet (P.comp (C (c : ℤ) * X))) :
    InFactorialSet P := by
  rw [inFactorialSet_iff_forall_exists] at hcomp ⊢
  intro N
  obtain ⟨n, hnN, hdvd⟩ := hcomp N
  refine ⟨c * n, le_trans hnN (Nat.le_mul_of_pos_left n hc), ?_⟩
  simp only [eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul] at hdvd
  exact dvd_trans hdvd (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial
    (Nat.le_mul_of_pos_left n hc)))

end

/-! ### 3. Proposition 3.3: Quadratic Polynomials Belong to $\mathcal{P}$ -/

private lemma quadratic_posCoeffs_witnesses {P : ℤ[X]} (hdeg : P.natDegree = 2)
    (hpos : HasPositiveCoeffs P) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n := by
  set a : ℤ := P.coeff 2
  set b : ℤ := P.coeff 1
  set c : ℤ := P.coeff 0
  have ha : 0 < a := hpos.2 2 (by omega)
  have hb : 0 < b := hpos.2 1 (by omega)
  have hc : 0 < c := hpos.2 0 (by omega)
  have hP_eq : P = C a * X ^ 2 + C b * X + C c := by
    ext i
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases i with _ | _ | _ | i
    · simp [c]
    · simp [b]
    · simp [a]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  set Q : ℤ[X] := C a * P + C (2 * a) * X + C (b + 1)
  have hQ_eq : Q = C (a * a) * X ^ 2 + C (a * b + 2 * a) * X + C (a * c + b + 1) := by
    calc Q = C a * (C a * X ^ 2 + C b * X + C c) + C (2 * a) * X + C (b + 1) := by
            rw [← hP_eq]
      _ = C (a * a) * X ^ 2 + C (a * b + 2 * a) * X + C (a * c + b + 1) := by
            simp only [map_add, map_mul, map_ofNat, map_one]; ring
  have hPQ : P.comp (P + X) = P * Q := by
    conv_lhs => rw [hP_eq]
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    conv_rhs => rw [hP_eq]
    simp only [Q, hP_eq, map_add, map_mul, map_ofNat, map_one]
    ring
  have hQ_deg : Q.natDegree = 2 := by
    rw [hQ_eq]
    exact natDegree_quadratic (mul_ne_zero ha.ne' ha.ne')
  obtain ⟨q, hq_prime, hq_gt, l, hq_dvd_l⟩ :=
    exists_prime_divisor_poly_gt (by omega : 1 ≤ Q.natDegree) a.toNat
  have hqa : a < (q : ℤ) := by
    have ha_toNat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
    have h1 : (a.toNat : ℤ) < (q : ℤ) := by exact_mod_cast hq_gt
    linarith
  have hq2 : 2 ≤ q := hq_prime.two_le
  intro N
  set M : ℕ := max N (max q (2 * a.toNat + b.toNat + 2))
  set m : ℕ := l + q * M
  have hm_ge_M : M ≤ m := by
    have : M ≤ q * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  have hm_ge_N : N ≤ m := le_trans (le_max_left _ _) hm_ge_M
  have hm_ge_q : q ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_M
  have hm_ge_bound : 2 * a.toNat + b.toNat + 2 ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_M
  have hm_pos : 1 ≤ m := by omega
  have hq_dvd_m : (q : ℤ) ∣ Q.eval (m : ℤ) := by
    have hsub : (m : ℤ) - (l : ℤ) ∣ Q.eval (m : ℤ) - Q.eval (l : ℤ) :=
      sub_dvd_eval_sub (m : ℤ) (l : ℤ) Q
    have hq_sub : (q : ℤ) ∣ (m : ℤ) - (l : ℤ) := by
      refine ⟨(M : ℤ), ?_⟩
      simp only [m, Nat.cast_add, Nat.cast_mul]
      ring
    have hdvd_diff : (q : ℤ) ∣ Q.eval (m : ℤ) - Q.eval (l : ℤ) := dvd_trans hq_sub hsub
    simpa only [sub_add_cancel] using dvd_add hdvd_diff hq_dvd_l
  have hPm_eval : P.eval (m : ℤ) = a * (m : ℤ) ^ 2 + b * (m : ℤ) + c := by
    rw [hP_eq]; simp
  have hQm_eval : Q.eval (m : ℤ) =
      (a * a) * (m : ℤ) ^ 2 + (a * b + 2 * a) * (m : ℤ) + (a * c + b + 1) := by
    rw [hQ_eq]; simp
  have hPm_pos : 0 < P.eval (m : ℤ) := by
    rw [hPm_eval]
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    nlinarith
  have hq_sq_lt_Qm : (q : ℤ) ^ 2 < Q.eval (m : ℤ) := by
    rw [hQm_eval]
    have hqm : (q : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_ge_q
    have hm_nn : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    have h1 : (q : ℤ) ^ 2 ≤ (m : ℤ) ^ 2 := by nlinarith
    have ha1 : (1 : ℤ) ≤ a * a := by nlinarith
    have h2 : (m : ℤ) ^ 2 ≤ (a * a) * (m : ℤ) ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (sq_nonneg (m : ℤ))
    nlinarith
  have hQm_pos : 0 < Q.eval (m : ℤ) := by
    have hq_sq_pos : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
    linarith
  have hQm_lt_qPm : Q.eval (m : ℤ) < (q : ℤ) * P.eval (m : ℤ) := by
    rw [hPm_eval, hQm_eval]
    have hm_bound : 2 * a + b + 2 ≤ (m : ℤ) := by
      have ha_toNat : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha.le
      have hb_toNat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb.le
      have h1 : ((2 * a.toNat + b.toNat + 2 : ℕ) : ℤ) ≤ (m : ℤ) := by
        exact_mod_cast hm_ge_bound
      push_cast at h1
      linarith
    have hm_ge1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
    have hqa1 : (1 : ℤ) ≤ (q : ℤ) - a := by omega
    have hdiff_lead : 1 ≤ a * ((q : ℤ) - a) := by nlinarith
    have h1 : (m : ℤ) ^ 2 ≤ a * ((q : ℤ) - a) * (m : ℤ) ^ 2 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiff_lead (sq_nonneg (m : ℤ))
    have h2 : 2 * a * (m : ℤ) + (b + 2) ≤ (m : ℤ) ^ 2 := by
      calc 2 * a * (m : ℤ) + (b + 2)
        _ ≤ 2 * a * (m : ℤ) + (b + 2) * (m : ℤ) := by nlinarith
        _ = (2 * a + b + 2) * (m : ℤ) := by ring
        _ ≤ (m : ℤ) * (m : ℤ) := by nlinarith
        _ = (m : ℤ) ^ 2 := by ring
    have h3 : 0 ≤ b * ((q : ℤ) - a) * (m : ℤ) :=
      mul_nonneg (mul_nonneg hb.le (by omega)) (by omega)
    have h4 : 0 ≤ c * ((q : ℤ) - a) := mul_nonneg hc.le (by omega)
    have hdiff : (q : ℤ) * (a * (m : ℤ) ^ 2 + b * (m : ℤ) + c) -
        ((a * a) * (m : ℤ) ^ 2 + (a * b + 2 * a) * (m : ℤ) + (a * c + b + 1)) =
        a * ((q : ℤ) - a) * (m : ℤ) ^ 2 + b * ((q : ℤ) - a) * (m : ℤ) +
          c * ((q : ℤ) - a) - (2 * a * (m : ℤ) + b + 1) := by ring
    linarith
  set Pm : ℕ := (P.eval (m : ℤ)).natAbs
  set Qm : ℕ := (Q.eval (m : ℤ)).natAbs
  have hPm_cast : (Pm : ℤ) = P.eval (m : ℤ) := Int.natAbs_of_nonneg hPm_pos.le
  have hQm_cast : (Qm : ℤ) = Q.eval (m : ℤ) := Int.natAbs_of_nonneg hQm_pos.le
  have hq_dvd_Qm : q ∣ Qm := Int.ofNat_dvd.mp (by rw [hQm_cast]; exact hq_dvd_m)
  set r : ℕ := Qm / q
  have hqr : q * r = Qm := Nat.mul_div_cancel' hq_dvd_Qm
  have hq_lt_r : q < r := by
    have h1 : q * q < Qm := by
      have : ((q * q : ℕ) : ℤ) < (Qm : ℤ) := by
        push_cast
        rw [hQm_cast, ← sq]
        exact hq_sq_lt_Qm
      exact_mod_cast this
    rw [← hqr] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hr_lt_Pm : r < Pm := by
    have h1 : q * r < q * Pm := by
      have : ((q * r : ℕ) : ℤ) < ((q * Pm : ℕ) : ℤ) := by
        push_cast; rw [← Nat.cast_mul, hqr, hQm_cast, hPm_cast]; exact hQm_lt_qPm
      exact_mod_cast this
    exact Nat.lt_of_mul_lt_mul_left h1
  set n : ℕ := Pm + m
  have hn_ge_N : N ≤ n := by omega
  have hn_pos : 1 ≤ n := by omega
  have hPm_lt_n : Pm < n := by omega
  have hPn_eq : P.eval (n : ℤ) = ((q * r * Pm : ℕ) : ℤ) := by
    have hn_cast : (n : ℤ) = P.eval (m : ℤ) + (m : ℤ) := by
      simp only [n, Nat.cast_add, hPm_cast]
    rw [hn_cast]
    calc P.eval (P.eval (m : ℤ) + (m : ℤ))
      _ = (P.comp (P + X)).eval (m : ℤ) := by simp [eval_comp]
      _ = (P * Q).eval (m : ℤ) := by rw [hPQ]
      _ = P.eval (m : ℤ) * Q.eval (m : ℤ) := eval_mul
      _ = (Pm : ℤ) * (Qm : ℤ) := by rw [hPm_cast, hQm_cast]
      _ = (Pm : ℤ) * ((q * r : ℕ) : ℤ) := by rw [hqr]
      _ = ((q * r * Pm : ℕ) : ℤ) := by push_cast; ring
  have hPn_ne : P.eval (n : ℤ) ≠ 0 := by
    rw [hPn_eq, Nat.cast_ne_zero]
    have hqrP_pos : 0 < q * r * Pm := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact hqrP_pos.ne'
  have hPn_dvd : P.eval (n : ℤ) ∣ (n.factorial : ℤ) := by
    have hsub : ({q, r, Pm} : Finset ℕ) ⊆ Finset.Icc 1 n := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      rcases hx with rfl | rfl | rfl <;> omega
    have hprod_eq : ∏ i ∈ ({q, r, Pm} : Finset ℕ), i = q * r * Pm := by
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
        Finset.prod_singleton]
      ring
    have hIcc_eq : ∏ i ∈ Finset.Icc 1 n, i = n.factorial := by
      rw [← Finset.prod_Ico_id_eq_factorial n]
      rfl
    have hdvd_nat : q * r * Pm ∣ n.factorial := by
      rw [← hprod_eq, ← hIcc_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ id hsub
    rw [hPn_eq]
    exact Int.ofNat_dvd.mpr hdvd_nat
  have hmax_lt : Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n := by
    have habs : (P.eval (n : ℤ)).natAbs = q * r * Pm := by
      rw [hPn_eq, Int.natAbs_natCast]
    have hm2 : 1 < (P.eval (n : ℤ)).natAbs := by
      rw [habs]
      calc 1 < q := by omega
        _ ≤ q * r := Nat.le_mul_of_pos_right q (by omega)
        _ ≤ q * r * Pm := Nat.le_mul_of_pos_right _ (by omega)
    have hmp_prime : (Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs).Prime :=
      Nat.prime_maxPrimeFac_of_one_lt hm2
    have hmp_dvd : Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs ∣ q * r * Pm := by
      rw [← habs]
      exact Nat.maxPrimeFac_dvd
    rcases hmp_prime.dvd_mul.mp hmp_dvd with h1 | hPm
    · rcases hmp_prime.dvd_mul.mp h1 with hq | hr
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hq) (by omega)
      · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hr) (by omega)
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hPm) hPm_lt_n
  exact ⟨n, hn_ge_N, hn_pos, hPn_ne, hPn_dvd, hmax_lt⟩

private lemma quadratic_witnesses {P : ℤ[X]} (hdeg : P.natDegree = 2) :
    ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      P.eval (n : ℤ) ∣ (n.factorial : ℤ) ∧
      Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n := by
  have hP0 : P ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  by_cases hlead : 0 < P.leadingCoeff
  · obtain ⟨y, hy⟩ := exists_shift_hasPositiveCoeffs hlead
    have hdeg_y : (P.comp (X + C (y : ℤ))).natDegree = 2 := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg]
    intro N
    obtain ⟨m, hmN, hm1, hm_ne, hm_dvd, hm_lt⟩ :=
      quadratic_posCoeffs_witnesses hdeg_y hy N
    refine ⟨m + y, by omega, by omega, ?_, ?_, ?_⟩
    · simpa [eval_comp, eval_add, eval_X, eval_C, Nat.cast_add] using hm_ne
    · simp only [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add] at hm_dvd
      exact dvd_trans hm_dvd (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (by omega)))
    · simpa only [eval_comp, eval_add, eval_X, eval_C, ← Nat.cast_add] using
        lt_of_lt_of_le hm_lt (Nat.le_add_right m y)
  · have hlead_neg : 0 < (-P).leadingCoeff := by
      have hne : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
      rw [leadingCoeff_neg]
      omega
    have hdeg_neg : (-P).natDegree = 2 := by rw [natDegree_neg, hdeg]
    obtain ⟨y, hy⟩ := exists_shift_hasPositiveCoeffs hlead_neg
    have hdeg_y : ((-P).comp (X + C (y : ℤ))).natDegree = 2 := by
      rw [natDegree_comp, natDegree_X_add_C, mul_one, hdeg_neg]
    intro N
    obtain ⟨m, hmN, hm1, hm_ne, hm_dvd, hm_lt⟩ :=
      quadratic_posCoeffs_witnesses hdeg_y hy N
    refine ⟨m + y, by omega, by omega, ?_, ?_, ?_⟩
    · simp only [eval_comp, eval_neg, eval_add, eval_X, eval_C, neg_ne_zero,
        ← Nat.cast_add] at hm_ne
      exact hm_ne
    · simp only [eval_comp, eval_neg, eval_add, eval_X, eval_C, neg_dvd,
        ← Nat.cast_add] at hm_dvd
      exact dvd_trans hm_dvd (Int.ofNat_dvd.mpr (Nat.factorial_dvd_factorial (by omega)))
    · simp only [eval_comp, eval_neg, eval_add, eval_X, eval_C, Int.natAbs_neg,
        ← Nat.cast_add] at hm_lt
      exact lt_of_lt_of_le hm_lt (Nat.le_add_right m y)

public section

/-- **Proposition 3.3**: every quadratic polynomial `P : ℤ[X]` belongs to `𝒫`. -/
theorem quadratic_inFactorialSet {P : ℤ[X]} (hdeg : P.natDegree = 2) :
    InFactorialSet P := by
  rw [inFactorialSet_iff_forall_exists]
  intro N
  obtain ⟨n, hnN, _, _, hdvd, _⟩ := quadratic_witnesses hdeg N
  exact ⟨n, hnN, hdvd⟩

/-- Every quadratic polynomial `P : ℤ[X]` satisfies `Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n`
for infinitely many positive integers `n ≥ 1`. -/
theorem quadratic_maxPrimeFac_lt {P : ℤ[X]} (hdeg : P.natDegree = 2) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ P.eval (n : ℤ) ≠ 0 ∧
      Nat.maxPrimeFac (P.eval (n : ℤ)).natAbs < n} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hn1, hne, _, hlt⟩ := quadratic_witnesses hdeg (N + 1)
  exact ⟨n, ⟨hn1, hne, hlt⟩, by omega⟩

end

end Papers.arxiv_2503_07793
