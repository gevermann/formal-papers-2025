module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Jonathan Chapman and Akshat Mudgal, "Counting 2 x 2 integer matrices with a given determinant",
   arXiv:2509.20259, https://arxiv.org/abs/2509.20259. Original paper copyright (c) 2026
   Jonathan Chapman and Akshat Mudgal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2509_20259.Basic
public import Papers.arxiv_2509_20259.Auxiliary
public import Papers.arxiv_2509_20259.Preliminary
public import Papers.arxiv_2509_20259.CongruenceReduction

import Papers.arxiv_2509_20259.TotientAsymptotics
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Counting $2 \times 2$ Integer Matrices with a Given Determinant: Main Theorems

This module formalizes Lemma 4.1, Main Theorem 1.1, and
Corollary `\eqref{errortermepsilon}` of Chapman and Mudgal (`arXiv:2509.20259`).

## Main declarations

* `exists_abs_approxDetCount_sub_mainTerm_le`:
  Lemma 4.1, proving
  $|\tilde{T}(h, N) - \frac{16}{\zeta(2)} N^2 \sum_{d \mid h} 1/d|
  \ll_\varepsilon N^{1 + \varepsilon}$ for $1 \le h \le 2 N^2$.
* `exists_abs_matrixDetCount_sub_mainTerm_le`, `exists_abs_detCountError_le`:
  Theorem 1.1, proving
  $|T(h, N) - \frac{16}{\zeta(2)} N^2 \sum_{d \mid h} 1/d| = |E_{\ell^\infty}(h, N)|
  \ll_\varepsilon N^\varepsilon (h + N)$ for $1 \le h \le 2 N^2$.
* `exists_abs_detCountError_le_of_le`:
  Corollary `\eqref{errortermepsilon}`, proving
  $|E_{\ell^\infty}(h, N)| \ll_\varepsilon N^{1 + \varepsilon}$ for $1 \le h \le N$.

## Source correspondence

* `Paper_1.tex` (`arXiv:2509.20259`):
  - Exact congruence-sum reduction (`Paper_1.tex`, lines 382--387; see
    `Papers.arxiv_2509_20259.CongruenceReduction`).
  - Lemma 4.1 (`\label{lem4.1}`, `Paper_1.tex`, lines 376--406).
  - Theorem 1.1 (`\label{thm1.1}`, `Paper_1.tex`, lines 214--217, 408).
  - Corollary `\eqref{errortermepsilon}` (`Paper_1.tex`, lines 219--222).
-/

@[expose] public section

namespace Papers.arxiv_2509_20259

/-! ### Lemma 4.1: Asymptotic Evaluation of $\tilde{T}(h, N)$ -/

/-- Positivity of `N` whenever `1 ≤ h ≤ 2 N^2`. -/
private lemma pos_of_le_two_mul_sq {h N : ℕ} (hh : 1 ≤ h) (hhN : h ≤ 2 * N ^ 2) : 1 ≤ N := by
  by_contra hN0; push Not at hN0; have : N = 0 := by omega
  subst this; omega

/-- Divisor bound $\tau(h) \ll_\varepsilon N^\varepsilon$ for $1 \le h \le 2 N^2$. -/
private lemma exists_pos_divisors_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 → (h.divisors.card : ℝ) ≤ C * (N : ℝ) ^ ε := by
  rcases TauCeti.exists_pos_card_divisors_le_rpow (half_pos hε) with ⟨C₀, hC₀, hbound⟩
  refine ⟨C₀ * (2 : ℝ) ^ (ε / 2), by positivity, fun h N hh hhN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast pos_of_le_two_mul_sq hh hhN
  have hrpow : (h : ℝ) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε :=
    calc (h : ℝ) ^ (ε / 2)
        ≤ (2 * (N : ℝ) ^ 2) ^ (ε / 2) :=
          Real.rpow_le_rpow (Nat.cast_nonneg h) (by exact_mod_cast hhN) (le_of_lt (half_pos hε))
      _ = (2 : ℝ) ^ (ε / 2) * ((N : ℝ) ^ (2 : ℝ)) ^ (ε / 2) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]; norm_cast
      _ = (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by
          rw [← Real.rpow_mul (le_of_lt hN_pos)]; ring_nf
  calc (h.divisors.card : ℝ) ≤ C₀ * (h : ℝ) ^ (ε / 2) := hbound h
    _ ≤ C₀ * ((2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hrpow (le_of_lt hC₀)
    _ = C₀ * (2 : ℝ) ^ (ε / 2) * (N : ℝ) ^ ε := by ring

/-- Logarithmic bound $\log(N + 2) + 1 \ll_\varepsilon N^\varepsilon$ for $N \ge 1$. -/
private lemma exists_pos_log_add_two_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ N : ℕ, 1 ≤ N → Real.log ((N : ℝ) + 2) + 1 ≤ C * (N : ℝ) ^ ε := by
  refine ⟨1 / ε + Real.log 3 + 1, by positivity, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_le : Real.log ((N : ℝ) + 2) ≤ Real.log (3 * (N : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_mul : Real.log (3 * (N : ℝ)) = Real.log 3 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by linarith)
  have hlogN : Real.log (N : ℝ) ≤ (1 / ε) * (N : ℝ) ^ ε := by
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
      _ = (1 / ε) * (N : ℝ) ^ ε := by ring
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 (le_of_lt hε)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  nlinarith

/-- Floor-division bounds `N / d ≤ (N : ℝ) / d < N / d + 1` for `1 ≤ d`. -/
private lemma natDiv_le_and_lt_succ (N : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) ∧ (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_lt_iff₀ hd_pos]
  have hlt : N < (N / d + 1) * d := by
    linarith [Nat.lt_div_mul_add (a := N) (b := d) hd, Nat.add_one_mul (N / d) d]
  exact_mod_cast hlt

/-- Splitting `Finset.Icc 1 M` at `1` when `1 ≤ M`. -/
private lemma Icc_one_eq_insert {M : ℕ} (hM : 1 ≤ M) :
    Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
  ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Single-`u` estimate for `∑_{1 ≤ v < u, (u, v) = 1} \tilde{r}_{u,v}(m)` when `2 ≤ u` and `1 ≤ m`.
-/
private lemma abs_sum_coprime_approxLineCount_sub_le {N u m : ℕ} (hu : 2 ≤ u) (hm : 1 ≤ m) :
    |∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        (approxLineCount N u v (m : ℤ) : ℝ) -
      2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ))| ≤
      5 * (m.gcd u : ℝ) * (squarefreeDivisorCount (u / m.gcd u) : ℝ) := by
  set k := m.gcd u
  set q := u / k
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left u (by omega)
  have hku : k ∣ u := Nat.gcd_dvd_right m u
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) hku) hk_pos
  have hq_dvd_u : q ∣ u := Nat.div_dvd_of_dvd hku
  have hq_tot_ne : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq_pos).ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqk_eq : (q : ℝ) * (k : ℝ) = (u : ℝ) := by exact_mod_cast Nat.div_mul_cancel hku
  set card_y : ℕ :=
    ((Finset.Icc (-(N / k : ℕ) : ℤ) (N / k : ℕ)).filter
      (fun y' : ℤ ↦ y'.natAbs.Coprime q)).card
  have hlhs_eq :
      (∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
        (approxLineCount N u v (m : ℤ) : ℝ)) =
        ((u.totient : ℝ) / (q.totient : ℝ)) * (card_y : ℝ) := by
    have hcast :
        ((∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
          approxLineCount N u v (m : ℤ) : ℕ) : ℝ) =
          (((u.totient / q.totient) * card_y : ℕ) : ℝ) :=
      congrArg Nat.cast (sum_coprime_approxLineCount_eq (N := N) hu hm)
    push_cast at hcast
    rwa [Nat.cast_div (Nat.totient_dvd_of_dvd hq_dvd_u) hq_tot_ne] at hcast
  have htau_ge : (1 : ℝ) ≤ (squarefreeDivisorCount q : ℝ) := by
    have h1 : 1 ≤ squarefreeDivisorCount q := by
      rw [squarefreeDivisorCount_def]
      calc 1 = (ArithmeticFunction.moebius 1).natAbs := by simp
        _ ≤ ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d).natAbs :=
            Finset.single_le_sum (f := fun d ↦ (ArithmeticFunction.moebius d).natAbs)
              (fun _ _ ↦ Nat.zero_le _) (Nat.one_mem_divisors.mpr (by omega))
    exact_mod_cast h1
  have hcard_err :
      |(card_y : ℝ) - ((q.totient : ℝ) / (q : ℝ)) * (2 * ((N : ℝ) / (k : ℝ)))| ≤
        5 * (squarefreeDivisorCount q : ℝ) := by
    have h1 := abs_card_coprime_Icc_symm_sub_le hq_pos (N / k)
    have hq_ratio_le : (q.totient : ℝ) / (q : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (q : ℝ))).mpr (by exact_mod_cast Nat.totient_le q)
    have hq_ratio_nonneg : 0 ≤ (q.totient : ℝ) / (q : ℝ) := by positivity
    have h2 :
        |((q.totient : ℝ) / (q : ℝ)) * (2 * ((N / k : ℕ) : ℝ)) -
          ((q.totient : ℝ) / (q : ℝ)) * (2 * ((N : ℝ) / (k : ℝ)))| ≤ 2 := by
      have hrew :
          ((q.totient : ℝ) / (q : ℝ)) * (2 * ((N / k : ℕ) : ℝ)) -
            ((q.totient : ℝ) / (q : ℝ)) * (2 * ((N : ℝ) / (k : ℝ))) =
          2 * ((q.totient : ℝ) / (q : ℝ)) * (((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)) := by ring
      have hbounds := natDiv_le_and_lt_succ N hk_pos
      have hdiff : |((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
      have habs_nn := abs_nonneg (((N / k : ℕ) : ℝ) - (N : ℝ) / (k : ℝ))
      nlinarith
    have htri := abs_sub_le (card_y : ℝ)
      (((q.totient : ℝ) / (q : ℝ)) * (2 * ((N / k : ℕ) : ℝ)))
      (((q.totient : ℝ) / (q : ℝ)) * (2 * ((N : ℝ) / (k : ℝ))))
    linarith
  have hmain_eq :
      ((u.totient : ℝ) / (q.totient : ℝ)) *
        (((q.totient : ℝ) / (q : ℝ)) * (2 * ((N : ℝ) / (k : ℝ)))) =
        2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ)) := by
    rw [← hqk_eq]; field_simp [hq_tot_ne, hq_ne, hk_ne]
  have htot_le := totient_div_totient_div_gcd_le hku (by omega : 1 ≤ u)
  rw [hlhs_eq, ← hmain_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  calc ((u.totient : ℝ) / (q.totient : ℝ)) *
        |(card_y : ℝ) - ((q.totient : ℝ) / (q : ℝ)) * (2 * ((N : ℝ) / (k : ℝ)))|
      ≤ (k : ℝ) * (5 * (squarefreeDivisorCount q : ℝ)) :=
        mul_le_mul htot_le hcard_err (abs_nonneg _) (by positivity)
    _ = 5 * (k : ℝ) * (squarefreeDivisorCount q : ℝ) := by ring

/-- Double-sum bound on `∑_{d ∣ h, d ≤ N} ∑_{2 ≤ u ≤ N/d} 5 * gcd(h/d, u) * τ'(u / gcd(h/d, u))`
in Lemma 4.1. -/
private lemma exists_approxDetCount_error_sum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 2 (N / d),
          5 * (((h / d).gcd u : ℕ) : ℝ) *
            (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ)) ≤
        C * (N : ℝ) ^ (1 + ε) := by
  rcases TauCeti.exists_pos_card_divisors_le_rpow (by positivity : 0 < ε / 4) with
    ⟨C₁, hC₁, hdiv_q⟩
  rcases exists_sum_Icc_gcd_le_rpow (by positivity : 0 < ε / 4) with ⟨C₂, hC₂, hgcd⟩
  rcases exists_pos_divisors_card_le_rpow (by positivity : 0 < ε / 4) with ⟨C₃, hC₃, hdiv_h⟩
  refine ⟨5 * C₁ * C₂ * (2 : ℝ) ^ (ε / 4) * C₃, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hinner_d :
      ∀ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        (∑ u ∈ Finset.Icc 2 (N / d),
          5 * (((h / d).gcd u : ℕ) : ℝ) *
            (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ)) ≤
          5 * C₁ * C₂ * (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (1 + 3 * ε / 4) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
    have hm_pos : 1 ≤ h / d := Nat.div_pos (Nat.le_of_dvd hh hd.1.1) hd_pos
    have hM_ge1 : (1 : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
      (one_le_div (by positivity : (0 : ℝ) < (d : ℝ))).mpr (by exact_mod_cast hd.2)
    have hfloor_eq : ⌊(N : ℝ) / (d : ℝ)⌋₊ = N / d := by
      rw [Nat.floor_eq_iff (by positivity)]
      exact natDiv_le_and_lt_succ N hd_pos
    have hm_rpow : ((h / d : ℕ) : ℝ) ^ (ε / 4) ≤ (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2) := by
      have hm_le : ((h / d : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
        exact_mod_cast le_trans (Nat.div_le_self h d) hhN
      calc ((h / d : ℕ) : ℝ) ^ (ε / 4)
          ≤ (2 * (N : ℝ) ^ 2) ^ (ε / 4) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by positivity)
        _ = (2 : ℝ) ^ (ε / 4) * ((N : ℝ) ^ (2 : ℝ)) ^ (ε / 4) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]; norm_cast
        _ = (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_mul (le_of_lt hN_pos)]; ring_nf
    have hNrpow_inner :
        (N : ℝ) * ((N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2)) = (N : ℝ) ^ (1 + 3 * ε / 4) := by
      have h1 : (N : ℝ) ^ (1 + 3 * ε / 4) = (N : ℝ) * (N : ℝ) ^ (3 * ε / 4) := by
        rw [Real.rpow_add hN_pos, Real.rpow_one]
      rw [h1, ← Real.rpow_add hN_pos]; ring_nf
    calc (∑ u ∈ Finset.Icc 2 (N / d),
          5 * (((h / d).gcd u : ℕ) : ℝ) *
            (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ))
        ≤ ∑ u ∈ Finset.Icc 2 (N / d),
            5 * (C₁ * (N : ℝ) ^ (ε / 4)) * (u.gcd (h / d) : ℝ) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          set q := u / (h / d).gcd u
          have hq_le_N : (q : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast le_trans (Nat.div_le_self u _)
              (le_trans (Finset.mem_Icc.mp hu).2 (Nat.div_le_self N d))
          have htau : (squarefreeDivisorCount q : ℝ) ≤ C₁ * (N : ℝ) ^ (ε / 4) :=
            calc (squarefreeDivisorCount q : ℝ)
                ≤ (q.divisors.card : ℝ) := by
                  exact_mod_cast squarefreeDivisorCount_le_card_divisors q
              _ ≤ C₁ * (q : ℝ) ^ (ε / 4) := hdiv_q q
              _ ≤ C₁ * (N : ℝ) ^ (ε / 4) := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le_N (by positivity)) (le_of_lt hC₁)
          rw [Nat.gcd_comm]
          calc 5 * ((u.gcd (h / d) : ℕ) : ℝ) *
                (squarefreeDivisorCount q : ℝ)
              ≤ 5 * ((u.gcd (h / d) : ℕ) : ℝ) * (C₁ * (N : ℝ) ^ (ε / 4)) := by gcongr
            _ = 5 * (C₁ * (N : ℝ) ^ (ε / 4)) * (u.gcd (h / d) : ℝ) := by ring
      _ = 5 * (C₁ * (N : ℝ) ^ (ε / 4)) *
            ∑ u ∈ Finset.Icc 2 (N / d), (u.gcd (h / d) : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 5 * (C₁ * (N : ℝ) ^ (ε / 4)) *
            ∑ u ∈ Finset.Icc 1 ⌊(N : ℝ) / (d : ℝ)⌋₊, (u.gcd (h / d) : ℝ) := by
          rw [hfloor_eq]
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_left (by omega)) (fun _ _ _ ↦ by positivity))
            (by positivity)
      _ ≤ 5 * (C₁ * (N : ℝ) ^ (ε / 4)) *
            (C₂ * ((N : ℝ) / (d : ℝ)) * ((h / d : ℕ) : ℝ) ^ (ε / 4)) :=
          mul_le_mul_of_nonneg_left (hgcd (h / d) hm_pos ((N : ℝ) / (d : ℝ)) hM_ge1)
            (by positivity)
      _ ≤ 5 * (C₁ * (N : ℝ) ^ (ε / 4)) *
            (C₂ * (N : ℝ) * ((2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 2))) := by
          have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
          have hNd_le : (N : ℝ) / (d : ℝ) ≤ (N : ℝ) := div_le_self (by positivity) hd_ge1
          gcongr
      _ = 5 * C₁ * C₂ * (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (1 + 3 * ε / 4) := by
          rw [← hNrpow_inner]; ring
  have hd_card := hdiv_h h N hh hhN
  have hNrpow : (N : ℝ) ^ (1 + 3 * ε / 4) * (N : ℝ) ^ (ε / 4) = (N : ℝ) ^ (1 + ε) := by
    rw [← Real.rpow_add hN_pos]; ring_nf
  calc (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 2 (N / d),
          5 * (((h / d).gcd u : ℕ) : ℝ) *
            (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ))
      ≤ (h.divisors.card : ℝ) *
          (5 * C₁ * C₂ * (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (1 + 3 * ε / 4)) := by
        refine (Finset.sum_le_sum hinner_d).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    _ ≤ (C₃ * (N : ℝ) ^ (ε / 4)) *
          (5 * C₁ * C₂ * (2 : ℝ) ^ (ε / 4) * (N : ℝ) ^ (1 + 3 * ε / 4)) :=
        mul_le_mul_of_nonneg_right hd_card (by positivity)
    _ = 5 * C₁ * C₂ * (2 : ℝ) ^ (ε / 4) * C₃ * (N : ℝ) ^ (1 + ε) := by
        rw [← hNrpow]; ring

/-- Main-term approximation `|16 N ∑_{d ∣ h, d ≤ N} ∑_{u ≤ N/d} φ(u)/u - detCountMainTerm h N|
≪_ε N^{1 + ε}` (`Paper_1.tex`, lines 393--405). -/
private lemma exists_abs_main_approx_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      |16 * (N : ℝ) *
          (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
            ∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ)) -
        detCountMainTerm h N| ≤ C * (N : ℝ) ^ (1 + ε) := by
  rcases exists_abs_sum_totient_div_sub_le with ⟨C_tot, hC_tot, htot_sum⟩
  rcases exists_pos_divisors_card_le_rpow (half_pos hε) with ⟨C_d1, hC_d1, hdiv_half⟩
  rcases exists_pos_log_add_two_le_rpow (half_pos hε) with ⟨C_log, hC_log, hlog_half⟩
  rcases exists_pos_divisors_card_le_rpow hε with ⟨C_d2, hC_d2, hdiv_full⟩
  refine ⟨16 * (C_tot + 6 / Real.pi ^ 2) * C_log * C_d1 + (96 / Real.pi ^ 2) * C_d2,
    by positivity [Real.pi_pos], fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set M_trunc : ℝ :=
    (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
      ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N), (d : ℝ)⁻¹
  have hpart1 :
      |16 * (N : ℝ) *
          (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
            ∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ)) - M_trunc| ≤
        16 * (C_tot + 6 / Real.pi ^ 2) * C_log * C_d1 * (N : ℝ) ^ (1 + ε) := by
    have hM_rew :
        M_trunc =
          16 * (N : ℝ) *
            ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N), (6 / Real.pi ^ 2) * ((N : ℝ) / (d : ℝ)) := by
      dsimp [M_trunc]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hM_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have hinner :
        ∀ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          |∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ) -
              (6 / Real.pi ^ 2) * ((N : ℝ) / (d : ℝ))| ≤
            (C_tot + 6 / Real.pi ^ 2) * (Real.log ((N : ℝ) + 2) + 1) := by
      intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.1.1 hh
      have h1 := htot_sum (N / d) (Nat.div_pos hd.2 hd_pos)
      have hlog_le : Real.log (((N / d : ℕ) : ℝ) + 2) ≤ Real.log ((N : ℝ) + 2) := by
        refine Real.log_le_log (by positivity) ?_
        have : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N d
        linarith
      have hfloor_diff :
          |(6 / Real.pi ^ 2) * ((N / d : ℕ) : ℝ) - (6 / Real.pi ^ 2) * ((N : ℝ) / (d : ℝ))| ≤
            6 / Real.pi ^ 2 := by
        have h6pi_pos : 0 ≤ 6 / Real.pi ^ 2 := by positivity
        have hbounds := natDiv_le_and_lt_succ N hd_pos
        have hdiff : |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        rw [← mul_sub, abs_mul, abs_of_nonneg h6pi_pos]
        exact (mul_le_mul_of_nonneg_left hdiff h6pi_pos).trans_eq (mul_one _)
      have htri := abs_sub_le
        (∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ))
        ((6 / Real.pi ^ 2) * ((N / d : ℕ) : ℝ))
        ((6 / Real.pi ^ 2) * ((N : ℝ) / (d : ℝ)))
      have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
      have h6pi_nonneg : 0 ≤ 6 / Real.pi ^ 2 := by positivity
      nlinarith
    have hlog := hlog_half N hN
    have hd := hdiv_half h N hh hhN
    have hlog_nonneg : 0 ≤ Real.log ((N : ℝ) + 2) := Real.log_nonneg (by linarith)
    have hNrpow : (N : ℝ) * ((N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (ε / 2)) = (N : ℝ) ^ (1 + ε) := by
      have h1 : (N : ℝ) ^ (1 + ε) = (N : ℝ) * (N : ℝ) ^ ε := by
        rw [Real.rpow_add hN_pos, Real.rpow_one]
      rw [h1, ← Real.rpow_add hN_pos]; ring_nf
    calc 16 * (N : ℝ) *
          |∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
            (∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ) -
              (6 / Real.pi ^ 2) * ((N : ℝ) / (d : ℝ)))|
        ≤ 16 * (N : ℝ) *
            ((h.divisors.card : ℝ) *
              ((C_tot + 6 / Real.pi ^ 2) * (Real.log ((N : ℝ) + 2) + 1))) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (by positivity)
          refine (Finset.sum_le_sum hinner).trans ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ ≤ 16 * (N : ℝ) *
            ((C_d1 * (N : ℝ) ^ (ε / 2)) *
              ((C_tot + 6 / Real.pi ^ 2) * (C_log * (N : ℝ) ^ (ε / 2)))) := by gcongr
      _ = 16 * (C_tot + 6 / Real.pi ^ 2) * C_log * C_d1 * (N : ℝ) ^ (1 + ε) := by
          rw [← hNrpow]; ring
  have hpart2 :
      |M_trunc - detCountMainTerm h N| ≤ (96 / Real.pi ^ 2) * C_d2 * (N : ℝ) ^ (1 + ε) := by
    rw [detCountMainTerm_eq_pi_sq]
    dsimp [M_trunc]
    have hsplit :=
      (Finset.sum_filter_add_sum_filter_not h.divisors (fun d ↦ d ≤ N) (fun d ↦ (d : ℝ)⁻¹)).symm
    have hsub_eq :
        (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
            (∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N), (d : ℝ)⁻¹) -
          (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 * (∑ d ∈ h.divisors, (d : ℝ)⁻¹) =
        -((96 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
            ∑ d ∈ h.divisors.filter (fun d ↦ ¬ d ≤ N), (d : ℝ)⁻¹) := by
      rw [hsplit]; ring
    rw [hsub_eq, abs_neg, abs_of_nonneg (by positivity)]
    have htail_le :
        (∑ d ∈ h.divisors.filter (fun d ↦ ¬ d ≤ N), (d : ℝ)⁻¹) ≤
          (h.divisors.card : ℝ) * (N : ℝ)⁻¹ := by
      calc (∑ d ∈ h.divisors.filter (fun d ↦ ¬ d ≤ N), (d : ℝ)⁻¹)
          ≤ ∑ _d ∈ h.divisors.filter (fun d ↦ ¬ d ≤ N), (N : ℝ)⁻¹ := by
            refine Finset.sum_le_sum fun d hd ↦ ?_
            simp only [Finset.mem_filter, not_le] at hd
            exact inv_anti₀ hN_pos (by exact_mod_cast hd.2.le)
        _ ≤ (h.divisors.card : ℝ) * (N : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
    have hd := hdiv_full h N hh hhN
    have hNrpow : (N : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    calc (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
          ∑ d ∈ h.divisors.filter (fun d ↦ ¬ d ≤ N), (d : ℝ)⁻¹
        ≤ (96 / Real.pi ^ 2) * (N : ℝ) ^ 2 * ((h.divisors.card : ℝ) * (N : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ = (96 / Real.pi ^ 2) * (h.divisors.card : ℝ) * (N : ℝ) := by
          have hne : (N : ℝ) ≠ 0 := hN_pos.ne'; field_simp [hne]
      _ ≤ (96 / Real.pi ^ 2) * (C_d2 * (N : ℝ) ^ ε) * (N : ℝ) := by gcongr
      _ = (96 / Real.pi ^ 2) * C_d2 * (N : ℝ) ^ (1 + ε) := by rw [← hNrpow]; ring
  have htri := abs_sub_le
    (16 * (N : ℝ) * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
      ∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ))
    M_trunc (detCountMainTerm h N)
  linarith

/-- **Lemma 4.1** (`\label{lem4.1}`, `Paper_1.tex`, lines 376--406): for every `ε > 0`, there exists
`C > 0` such that `|\tilde{T}(h, N) - (16 / ζ(2)) N^2 ∑_{d ∣ h} 1/d| ≤ C * N ^ (1 + ε)` for all
`1 ≤ h ≤ 2 N^2`. -/
theorem exists_abs_approxDetCount_sub_mainTerm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      |(approxDetCount h N : ℝ) - detCountMainTerm h N| ≤ C * (N : ℝ) ^ (1 + ε) := by
  rcases exists_pos_divisors_card_le_rpow hε with ⟨C_div, hC_div, hdiv⟩
  rcases exists_approxDetCount_error_sum_le hε with ⟨C_err, hC_err, herr_sum⟩
  rcases exists_abs_main_approx_sub_le hε with ⟨C_main, hC_main, hmain⟩
  refine ⟨16 * C_div + 8 * C_err + C_main, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN : 1 ≤ N := by
    by_contra hN0; push Not at hN0; have : N = 0 := by omega
    subst this; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set M_sum : ℝ :=
    16 * (N : ℝ) *
      ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        ∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ)
  have hsplit_u :
      ∀ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
        (∑ u ∈ Finset.Icc 1 (N / d), (u.totient : ℝ) / (u : ℝ)) =
          1 + ∑ u ∈ Finset.Icc 2 (N / d), (u.totient : ℝ) / (u : ℝ) := by
    intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Icc_one_eq_insert (Nat.div_pos hd.2 (Nat.pos_of_dvd_of_pos hd.1.1 hh)),
      Finset.sum_insert (by simp)]
    simp
  have hdiff_M :
      |(approxDetCount h N : ℝ) - M_sum| ≤
        16 * (N : ℝ) * (h.divisors.card : ℝ) +
          8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
            ∑ u ∈ Finset.Icc 2 (N / d),
              5 * (((h / d).gcd u : ℕ) : ℝ) *
                (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ) := by
    have hM_rew :
        M_sum =
          8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
            (2 * (N : ℝ) +
              ∑ u ∈ Finset.Icc 2 (N / d), 2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ))) := by
      dsimp [M_sum]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [hsplit_u d hd, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun u _ ↦ by ring
    have happ_rew :
        (approxDetCount h N : ℝ) =
          8 * ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
            ∑ u ∈ Finset.Icc 2 (N / d),
              ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
                (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ) := by
      rw [approxDetCount_def]
      push_cast
      refine congrArg (fun x : ℝ ↦ 8 * x) (Finset.sum_congr rfl fun d hd ↦ ?_)
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Icc_one_eq_insert (Nat.div_pos hd.2 (Nat.pos_of_dvd_of_pos hd.1.1 hh)),
        Finset.sum_insert (by simp)]
      simp
    rw [happ_rew, hM_rew, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_nonneg (by positivity)]
    have hterm_d :
        ∀ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          |(∑ u ∈ Finset.Icc 2 (N / d),
              ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
                (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) -
            (2 * (N : ℝ) +
              ∑ u ∈ Finset.Icc 2 (N / d), 2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ)))| ≤
            2 * (N : ℝ) +
              ∑ u ∈ Finset.Icc 2 (N / d),
                5 * (((h / d).gcd u : ℕ) : ℝ) *
                  (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ) := by
      intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      have hm_pos : 1 ≤ h / d :=
        Nat.div_pos (Nat.le_of_dvd hh hd.1.1) (Nat.pos_of_dvd_of_pos hd.1.1 hh)
      have hsub_eq :
          (∑ u ∈ Finset.Icc 2 (N / d),
              ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
                (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) -
            (2 * (N : ℝ) +
              ∑ u ∈ Finset.Icc 2 (N / d), 2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ))) =
          (∑ u ∈ Finset.Icc 2 (N / d),
            ((∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
                (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) -
              2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ)))) - 2 * (N : ℝ) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hsub_eq]
      have htri := abs_sub
        (∑ u ∈ Finset.Icc 2 (N / d),
          ((∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
              (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) -
            2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ))))
        (2 * (N : ℝ))
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))] at htri
      have hsum_abs :
          |∑ u ∈ Finset.Icc 2 (N / d),
            ((∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
                (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) -
              2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ)))| ≤
          ∑ u ∈ Finset.Icc 2 (N / d),
            5 * (((h / d).gcd u : ℕ) : ℝ) *
              (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦
          abs_sum_coprime_approxLineCount_sub_le (Finset.mem_Icc.mp hu).1 hm_pos)
      linarith
    have hsum_d :
        |∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
          ((∑ u ∈ Finset.Icc 2 (N / d),
              ∑ v ∈ (Finset.Ico 1 u).filter (fun v ↦ u.Coprime v),
                (approxLineCount N u v ((h / d : ℕ) : ℤ) : ℝ)) -
            (2 * (N : ℝ) +
              ∑ u ∈ Finset.Icc 2 (N / d), 2 * (N : ℝ) * ((u.totient : ℝ) / (u : ℝ))))| ≤
          2 * (N : ℝ) * (h.divisors.card : ℝ) +
            ∑ d ∈ h.divisors.filter (fun d ↦ d ≤ N),
              ∑ u ∈ Finset.Icc 2 (N / d),
                5 * (((h / d).gcd u : ℕ) : ℝ) *
                  (squarefreeDivisorCount (u / (h / d).gcd u) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_d).trans ?_)
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard_le :
          (((h.divisors.filter (fun d ↦ d ≤ N)).card : ℕ) : ℝ) ≤ (h.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      nlinarith
    linarith
  have hd_bound : 16 * (N : ℝ) * (h.divisors.card : ℝ) ≤ 16 * C_div * (N : ℝ) ^ (1 + ε) := by
    have hd := hdiv h N hh hhN
    have hNrpow : (N : ℝ) * (N : ℝ) ^ ε = (N : ℝ) ^ (1 + ε) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    calc 16 * (N : ℝ) * (h.divisors.card : ℝ)
        ≤ 16 * (N : ℝ) * (C_div * (N : ℝ) ^ ε) := by gcongr
      _ = 16 * C_div * (N : ℝ) ^ (1 + ε) := by rw [← hNrpow]; ring
  have herr_bound := herr_sum h N hh hhN
  have hmain_bound := hmain h N hh hhN
  have htri := abs_sub_le (approxDetCount h N : ℝ) M_sum (detCountMainTerm h N)
  linarith

/-! ### Main Theorem 1.1 and Corollary -/

/-- **Theorem 1.1** (`\label{thm1.1}`, `Paper_1.tex`, lines 214--217, 408): for every `ε > 0`, there
exists `C > 0` such that
`|T(h, N) - (16 / ζ(2)) N^2 ∑_{d ∣ h} 1/d| ≤ C * N ^ ε * (h + N)` for all `1 ≤ h ≤ 2 N^2`. -/
theorem exists_abs_matrixDetCount_sub_mainTerm_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      |(matrixDetCount (h : ℤ) N : ℝ) - detCountMainTerm h N| ≤
        C * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by
  rcases exists_abs_matrixDetCount_sub_approxDetCount_le hε with ⟨C₁, hC₁, hlem31⟩
  rcases exists_abs_approxDetCount_sub_mainTerm_le hε with ⟨C₂, hC₂, hlem41⟩
  refine ⟨C₁ + C₂, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast pos_of_le_two_mul_sq hh hhN
  have h1 := hlem31 h N hh hhN
  have h2 : |(approxDetCount h N : ℝ) - detCountMainTerm h N| ≤
      C₂ * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by
    have hNrpow : (N : ℝ) ^ (1 + ε) = (N : ℝ) ^ ε * (N : ℝ) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one, mul_comm]
    have hN_le : (N : ℝ) ≤ (h : ℝ) + (N : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg h)
    calc |(approxDetCount h N : ℝ) - detCountMainTerm h N|
        ≤ C₂ * (N : ℝ) ^ (1 + ε) := hlem41 h N hh hhN
      _ = C₂ * (N : ℝ) ^ ε * (N : ℝ) := by rw [hNrpow]; ring
      _ ≤ C₂ * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hN_le (by positivity)
  have htri := abs_sub_le (matrixDetCount (h : ℤ) N : ℝ) (approxDetCount h N : ℝ)
    (detCountMainTerm h N)
  linarith

/-- **Theorem 1.1** (error-term form, `Paper_1.tex`, lines 214--217, 408):
for every `ε > 0`, there exists `C > 0` such that
`|E_{\ell^\infty}(h, N)| ≤ C * N ^ ε * (h + N)` for all `1 ≤ h ≤ 2 N^2`. -/
theorem exists_abs_detCountError_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ 2 * N ^ 2 →
      |detCountError h N| ≤ C * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := by
  simpa only [detCountError_def] using exists_abs_matrixDetCount_sub_mainTerm_le hε

/-- **Corollary** (`\eqref{errortermepsilon}`, `Paper_1.tex`, lines 219--222): for every `ε > 0`,
there exists `C > 0` such that `|E_{\ell^\infty}(h, N)| ≤ C * N ^ (1 + ε)` for all
`1 ≤ h ≤ N`. -/
theorem exists_abs_detCountError_le_of_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ h N : ℕ, 1 ≤ h → h ≤ N →
      |detCountError h N| ≤ C * (N : ℝ) ^ (1 + ε) := by
  rcases exists_abs_detCountError_le hε with ⟨C, hC, hbound⟩
  refine ⟨2 * C, by positivity, fun h N hh hhN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast le_trans hh hhN
  have hh2N2 : h ≤ 2 * N ^ 2 := by nlinarith
  have hNrpow : (N : ℝ) ^ ε * (N : ℝ) = (N : ℝ) ^ (1 + ε) := by
    rw [Real.rpow_add hN_pos, Real.rpow_one, mul_comm]
  have hhN_real : (h : ℝ) + (N : ℝ) ≤ 2 * (N : ℝ) := by
    have : (h : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhN
    linarith
  calc |detCountError h N|
      ≤ C * (N : ℝ) ^ ε * ((h : ℝ) + (N : ℝ)) := hbound h N hh hh2N2
    _ ≤ C * (N : ℝ) ^ ε * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hhN_real (by positivity)
    _ = 2 * C * (N : ℝ) ^ (1 + ε) := by rw [← hNrpow]; ring

end Papers.arxiv_2509_20259
