module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: César Bautista-Ramos, "Multiple breaks of
   log-concavity in the independence polynomials of trees", arXiv:2511.00334,
   https://arxiv.org/abs/2511.00334. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00334.Trees
public import Papers.arxiv_2511_00334.AsymptoticSeries
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Estimates for Reflected Independence Polynomials

This module proves the generating-function exact-order equivalences modulo $x^m$ and
modulo $x^{2m+1}$ for the auxiliary binomial power series and the reflected independence
polynomials $R I(S_{2,t})$, $R I(T_{3,t})$, and $R I(TG_{m,t})$, culminating in the exact
asymptotic order $c_k(m,t) = \Theta(2^{(k + \lfloor k/2 \rfloor) t})$ for all $0 \le k \le 2m$.
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_00334.seriesThetaMod_one_add_X_pow_mul`,
  `Papers.arxiv_2511_00334.seriesThetaMod_two_add_X_pow_mul`,
  `Papers.arxiv_2511_00334.seriesThetaMod_two_add_X_pow_mul_one_add_X`: scaled binomial
  generating-function equivalences for $(1 + x)^{ct}$ and $(2 + x)^{ct}$.
* `Papers.arxiv_2511_00334.lemma_comp_i`, `Papers.arxiv_2511_00334.lemma_comp_ii`,
  `Papers.arxiv_2511_00334.lemma_comp_iii`, `Papers.arxiv_2511_00334.lemma_comp_iv`,
  `Papers.arxiv_2511_00334.lemma_comp_v`, `Papers.arxiv_2511_00334.lemma_comp_vi`,
  `Papers.arxiv_2511_00334.lemma_comp_vii`, `Papers.arxiv_2511_00334.lemma_comp_viii`:
  exact-order generating-function equivalences for $(2+x)^t$, $(1 + 2^t x)^m$, $R I(S_{2,t})$,
  $R I(S_{2,t})^3$, $R I(T_{3,t})$, $R I(T_{3,t})^m(x+1)$, and $R I(S_{2,t})^{3m}$.
* `Papers.arxiv_2511_00334.lemma_coeffTG`: exact-order generating-function equivalence for
  $R I(TG_{m,t})$ modulo $x^{2m+1}$.
* `Papers.arxiv_2511_00334.reflectedCoeff_isTheta`: coefficientwise exact order
  $c_k(m,t) = \Theta(2^{(k + \lfloor k/2 \rfloor) t})$ for all $k \le 2m$.

## Source correspondence

* Lemma 2 (`\label{l:comp}`, parts `\label{l:i}`–`\label{l:vi}`, `TreeMultipleBLCarXiv.tex`,
  lines 244–335, `arXiv:2511.00334`): `lemma_comp_i`, `lemma_comp_ii`, `lemma_comp_iii`,
  `lemma_comp_iv`, `lemma_comp_v`, `lemma_comp_vi`, `lemma_comp_vii`, `lemma_comp_viii`.
* Lemma 3 (`\label{l:coeffTG}`, `TreeMultipleBLCarXiv.tex`, lines 338–344, `arXiv:2511.00334`):
  `lemma_coeffTG`, `reflectedCoeff_isTheta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00334

open Asymptotics Filter
open scoped BigOperators

/-! ### Private Power-Series Coefficient and Nonnegativity Helpers -/

private lemma coeff_C_add_C_mul_X_pow (a b : ℝ) (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.C a + PowerSeries.C b * PowerSeries.X) ^ n) =
      (n.choose k : ℝ) * a ^ (n - k) * b ^ k := by
  rw [add_comm, add_pow, map_sum]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      PowerSeries.coeff k
        ((PowerSeries.C b * PowerSeries.X) ^ i * PowerSeries.C a ^ (n - i) *
          (n.choose i : PowerSeries ℝ)) =
        if k = i then (n.choose i : ℝ) * a ^ (n - i) * b ^ i else 0 := by
    intro i _
    have hmul : (PowerSeries.C b * PowerSeries.X) ^ i * PowerSeries.C a ^ (n - i) *
        (n.choose i : PowerSeries ℝ) =
        PowerSeries.X ^ i * PowerSeries.C ((n.choose i : ℝ) * a ^ (n - i) * b ^ i) := by
      calc
        (PowerSeries.C b * PowerSeries.X) ^ i * PowerSeries.C a ^ (n - i) *
            (n.choose i : PowerSeries ℝ) =
            PowerSeries.X ^ i * (PowerSeries.C (n.choose i : ℝ) *
              PowerSeries.C (a ^ (n - i)) * PowerSeries.C (b ^ i)) := by
          rw [mul_pow, ← map_pow, ← map_pow,
            show (n.choose i : PowerSeries ℝ) = PowerSeries.C (n.choose i : ℝ) from
              (map_natCast PowerSeries.C (n.choose i)).symm]
          ring
        _ = PowerSeries.X ^ i * PowerSeries.C ((n.choose i : ℝ) * a ^ (n - i) * b ^ i) := by
          simp only [← map_mul]
    rw [hmul, PowerSeries.coeff_X_pow_mul']
    split_ifs with h1 h2 h2
    · subst h2; simp
    · rw [PowerSeries.coeff_C]
      have hne : k - i ≠ 0 := by omega
      simp [hne]
    · omega
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hk
  · rfl
  · have hlt : n < k := by
      rw [Finset.mem_range] at hk
      omega
    simp [Nat.choose_eq_zero_of_lt hlt]

private lemma coeff_one_add_X_pow (n k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X) ^ n) = (n.choose k : ℝ) := by
  have h := coeff_C_add_C_mul_X_pow 1 1 n k
  simpa using h

private lemma coeff_two_add_X_pow (n k : ℕ) :
    PowerSeries.coeff k ((2 + PowerSeries.X) ^ n) = (n.choose k : ℝ) * (2 : ℝ) ^ (n - k) := by
  have h := coeff_C_add_C_mul_X_pow 2 1 n k
  have h2 : PowerSeries.C (2 : ℝ) + PowerSeries.C 1 * PowerSeries.X = 2 + PowerSeries.X := by
    rw [map_ofNat, map_one, one_mul]
  rw [h2] at h
  simpa using h

private lemma coeff_one_add_two_pow_X_pow (t n k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ n) =
      (n.choose k : ℝ) * (2 : ℝ) ^ (k * t) := by
  have h := coeff_C_add_C_mul_X_pow 1 ((2 : ℝ) ^ t) n k
  rw [map_one] at h
  rw [h, one_pow, mul_one, ← pow_mul, mul_comm t k]

private lemma isEventuallyNonnegSeries_one_add_X_pow (f : ℕ → ℕ) :
    IsEventuallyNonnegSeries (fun t ↦ (1 + PowerSeries.X) ^ f t) := by
  rw [isEventuallyNonnegSeries_iff]
  intro k
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [coeff_one_add_X_pow]
  positivity

private lemma isEventuallyNonnegSeries_two_add_X_pow (f : ℕ → ℕ) :
    IsEventuallyNonnegSeries (fun t ↦ (2 + PowerSeries.X) ^ f t) := by
  rw [isEventuallyNonnegSeries_iff]
  intro k
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [coeff_two_add_X_pow]
  positivity

private lemma isEventuallyNonnegSeries_one_add_two_pow_X_pow (n : ℕ) :
    IsEventuallyNonnegSeries (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ n) := by
  rw [isEventuallyNonnegSeries_iff]
  intro k
  refine Filter.Eventually.of_forall fun t ↦ ?_
  rw [coeff_one_add_two_pow_X_pow]
  positivity

private lemma isEventuallyNonnegSeries_powSeries :
    IsEventuallyNonnegSeries (mkSeries fun k t ↦ (t : ℝ) ^ k) :=
  IsEventuallyNonnegSeries.mkSeries fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity

private lemma isEventuallyNonnegSeries_expSeries (u : ℕ → ℕ) :
    IsEventuallyNonnegSeries (mkSeries fun k t ↦ (2 : ℝ) ^ (u k * t)) :=
  IsEventuallyNonnegSeries.mkSeries fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity

private lemma isEventuallyNonnegSeries_two_pow_C (c : ℕ) :
    IsEventuallyNonnegSeries (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t))) :=
  IsEventuallyNonnegSeries.C (Filter.Eventually.of_forall fun _ ↦ by positivity)

private lemma polySeqToSeries_one_add_X_pow (f : ℕ → ℕ) (t : ℕ) :
    polySeqToSeries (fun s ↦ (Polynomial.X + 1) ^ f s) t = (1 + PowerSeries.X) ^ f t := by
  rw [polySeqToSeries_apply, Polynomial.map_pow, Polynomial.coe_pow, Polynomial.map_add,
    Polynomial.coe_add, Polynomial.map_X, Polynomial.coe_X, Polynomial.map_one,
    Polynomial.coe_one, add_comm]

private lemma polySeqToSeries_two_add_X_pow (f : ℕ → ℕ) (t : ℕ) :
    polySeqToSeries (fun s ↦ (Polynomial.X + 2) ^ f s) t = (2 + PowerSeries.X) ^ f t := by
  have h2 : (((2 : Polynomial ℤ).map (Int.castRingHom ℝ)).toPowerSeries) =
      (2 : PowerSeries ℝ) := by
    rw [show (2 : Polynomial ℤ) = 1 + 1 by norm_num, Polynomial.map_add, Polynomial.coe_add,
      Polynomial.map_one, Polynomial.coe_one, one_add_one_eq_two]
  rw [polySeqToSeries_apply, Polynomial.map_pow, Polynomial.coe_pow, Polynomial.map_add,
    Polynomial.coe_add, Polynomial.map_X, Polynomial.coe_X, h2, add_comm]

private lemma polySeqToSeries_reverse_starlikeTree (t : ℕ) :
    polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t =
      (1 + PowerSeries.X) ^ t + PowerSeries.X * (2 + PowerSeries.X) ^ t := by
  have hfun : (fun s ↦ (starlikeTree s).independencePolynomial.reverse) =
      fun s ↦ (Polynomial.X + 1) ^ s + Polynomial.X * (Polynomial.X + 2) ^ s :=
    funext reverse_independencePolynomial_starlikeTree
  rw [hfun, polySeqToSeries_add, polySeqToSeries_mul, polySeqToSeries_X,
    polySeqToSeries_one_add_X_pow, polySeqToSeries_two_add_X_pow]

private lemma polySeqToSeries_reverse_tTree_three (t : ℕ) :
    polySeqToSeries (fun s ↦ (tTree 3 s).independencePolynomial.reverse) t =
      polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t ^ 3 +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t) := by
  have hfun : (fun s ↦ (tTree 3 s).independencePolynomial.reverse) =
      fun s ↦ (starlikeTree s).independencePolynomial.reverse ^ 3 +
        Polynomial.X ^ 2 * (Polynomial.X + 2) ^ (3 * s) :=
    funext reverse_independencePolynomial_tTree_three
  rw [hfun, polySeqToSeries_add, polySeqToSeries_pow, polySeqToSeries_mul, polySeqToSeries_pow,
    polySeqToSeries_X, polySeqToSeries_two_add_X_pow]

private lemma isEventuallyNonnegSeries_reverse_starlikeTree :
    IsEventuallyNonnegSeries
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse) := by
  have h : (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse) =
      fun t ↦ (1 + PowerSeries.X) ^ t + PowerSeries.X * (2 + PowerSeries.X) ^ t :=
    funext polySeqToSeries_reverse_starlikeTree
  rw [h]
  exact (isEventuallyNonnegSeries_one_add_X_pow id).add
    (IsEventuallyNonnegSeries.X.mul (isEventuallyNonnegSeries_two_add_X_pow id))

private lemma isEventuallyNonnegSeries_reverse_tTree_three :
    IsEventuallyNonnegSeries
      (polySeqToSeries fun t ↦ (tTree 3 t).independencePolynomial.reverse) := by
  have h : (polySeqToSeries fun t ↦ (tTree 3 t).independencePolynomial.reverse) =
      fun t ↦ polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t ^ 3 +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t) :=
    funext polySeqToSeries_reverse_tTree_three
  rw [h]
  exact (isEventuallyNonnegSeries_reverse_starlikeTree.pow 3).add
    ((IsEventuallyNonnegSeries.X.pow 2).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * ·)))

private lemma isBigO_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun t : ℕ ↦ (t : ℝ) ^ a) =O[atTop] fun t : ℕ ↦ (t : ℝ) ^ b := by
  simpa only [zero_mul, pow_zero, mul_one] using
    isBigO_pow_mul_two_pow_of_le (a := a) (b := b) (p := 0) (q := 0) (Or.inr ⟨rfl, hab⟩)

private lemma isBigO_two_pow_of_le {p q : ℕ} (hpq : p ≤ q) :
    (fun t : ℕ ↦ (2 : ℝ) ^ (p * t)) =O[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (q * t) := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact isBigO_refl _ _
  · exact (isLittleO_two_pow_of_lt hlt).isBigO

/-! ### Scaled Binomial Equivalences and Parts (i)–(vi) -/

/-- For any integer multiplier $c \ge 1$, the binomial generating function $(1 + x)^{ct}$ is
asymptotically equivalent modulo $x^m$ to $\sum_{k=0}^\infty t^k x^k$. -/
theorem seriesThetaMod_one_add_X_pow_mul {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    SeriesThetaMod m (fun t ↦ (1 + PowerSeries.X) ^ (c * t))
      (mkSeries fun k t ↦ (t : ℝ) ^ k) := by
  rw [seriesThetaMod_iff]
  intro k _
  simp only [coeff_one_add_X_pow, coeff_mkSeries]
  exact isTheta_choose_mul_pow hc k

/-- For any integer multiplier $c \ge 1$, $(2 + x)^{ct} \asymp 2^{ct}(1 + x)^{ct} \pmod{x^m}$. -/
theorem seriesThetaMod_two_add_X_pow_mul {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    SeriesThetaMod m (fun t ↦ (2 + PowerSeries.X) ^ (c * t))
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t)) := by
  rw [seriesThetaMod_iff]
  intro k _
  simp only [coeff_two_add_X_pow, PowerSeries.coeff_C_mul, coeff_one_add_X_pow]
  have h := (isTheta_rfl (f := fun t : ℕ ↦ ((c * t).choose k : ℝ)) (l := atTop)).mul
    (isTheta_two_pow_mul_sub hc k)
  exact h.trans_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)

/-- Exact-order equivalence $(2 + x)^t \asymp 2^t (1 + x)^t \pmod{x^m}$. -/
theorem lemma_comp_i (m : ℕ) :
    SeriesThetaMod m (fun t ↦ (2 + PowerSeries.X) ^ t)
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ t) * (1 + PowerSeries.X) ^ t) := by
  simpa only [one_mul] using seriesThetaMod_two_add_X_pow_mul le_rfl m

private lemma seriesThetaMod_one_add_X_pow_succ {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    SeriesThetaMod m (fun t ↦ (1 + PowerSeries.X) ^ (c * t + 1))
      (fun t ↦ (1 + PowerSeries.X) ^ (c * t)) := by
  rw [seriesThetaMod_iff]
  intro k _
  simp only [coeff_one_add_X_pow]
  cases k with
  | zero =>
    simp only [Nat.choose_zero_right]
    exact isTheta_rfl
  | succ j =>
    have hEq : (fun t : ℕ ↦ (((c * t + 1).choose (j + 1) : ℕ) : ℝ)) =
        fun t ↦ (((c * t).choose (j + 1) : ℕ) : ℝ) + (((c * t).choose j : ℕ) : ℝ) := by
      funext t
      rw [Nat.choose_succ_succ, add_comm, Nat.cast_add]
    rw [hEq]
    have hO : (fun t : ℕ ↦ (((c * t).choose j : ℕ) : ℝ)) =O[atTop]
        fun t : ℕ ↦ (((c * t).choose (j + 1) : ℕ) : ℝ) :=
      ((isTheta_choose_mul_pow hc j).isBigO.trans
        (isBigO_pow_of_le (Nat.le_succ j))).trans_isTheta
        (isTheta_choose_mul_pow hc (j + 1)).symm
    exact isTheta_add_right_of_isBigO
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _) hO

/-- For any integer multiplier $c \ge 1$, multiplying $(2 + x)^{ct}$ by $(1 + x)$ preserves its
exact asymptotic order modulo $x^m$. -/
theorem seriesThetaMod_two_add_X_pow_mul_one_add_X {c : ℕ} (hc : 1 ≤ c) (m : ℕ) :
    SeriesThetaMod m (fun t ↦ (2 + PowerSeries.X) ^ (c * t) * (1 + PowerSeries.X))
      (fun t ↦ (2 + PowerSeries.X) ^ (c * t)) := by
  have hnn1 : IsEventuallyNonnegSeries (fun _ : ℕ ↦ (1 : PowerSeries ℝ) + PowerSeries.X) :=
    IsEventuallyNonnegSeries.one.add IsEventuallyNonnegSeries.X
  have hnn2 : IsEventuallyNonnegSeries (fun t ↦ (2 + PowerSeries.X) ^ (c * t)) :=
    isEventuallyNonnegSeries_two_add_X_pow (c * ·)
  have hnn3 : IsEventuallyNonnegSeries
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t)) :=
    (isEventuallyNonnegSeries_two_pow_C c).mul (isEventuallyNonnegSeries_one_add_X_pow (c * ·))
  have hstep1 : SeriesThetaMod m
      (fun t ↦ (2 + PowerSeries.X) ^ (c * t) * (1 + PowerSeries.X))
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t + 1)) := by
    have hmul := SeriesThetaMod.mul hnn2 hnn1 hnn3 hnn1
      (seriesThetaMod_two_add_X_pow_mul hc m) (SeriesThetaMod.refl m _)
    have heq : (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t) *
        (1 + PowerSeries.X)) =
        fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t + 1) := by
      funext t; rw [mul_assoc, ← pow_succ]
    rwa [heq] at hmul
  have hstep2 : SeriesThetaMod m
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t + 1))
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (c * t)) * (1 + PowerSeries.X) ^ (c * t)) :=
    SeriesThetaMod.mul (isEventuallyNonnegSeries_two_pow_C c)
      (isEventuallyNonnegSeries_one_add_X_pow (fun t ↦ c * t + 1))
      (isEventuallyNonnegSeries_two_pow_C c)
      (isEventuallyNonnegSeries_one_add_X_pow (c * ·))
      (SeriesThetaMod.refl m _) (seriesThetaMod_one_add_X_pow_succ hc m)
  exact (hstep1.trans hstep2).trans (seriesThetaMod_two_add_X_pow_mul hc m).symm

/-- Multiplying $(2 + x)^t$ by $(1 + x)$ preserves its exact asymptotic order modulo $x^m$. -/
theorem lemma_comp_ii (m : ℕ) :
    SeriesThetaMod m (fun t ↦ (2 + PowerSeries.X) ^ t * (1 + PowerSeries.X))
      (fun t ↦ (2 + PowerSeries.X) ^ t) := by
  simpa only [one_mul] using seriesThetaMod_two_add_X_pow_mul_one_add_X le_rfl m

/-- Multiplying $(1 + 2^t x)^m$ by $(1 + x)$ preserves its exact asymptotic order modulo
$x^{m+1}$. -/
theorem lemma_comp_iii (m : ℕ) :
    SeriesThetaMod (m + 1)
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ m * (1 + PowerSeries.X))
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ m) := by
  rw [seriesThetaMod_iff]
  intro k hk
  have hmul_eq : ∀ t,
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ m * (1 + PowerSeries.X) =
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ m +
        PowerSeries.X ^ 1 * (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ m := by
    intro t; ring
  simp only [hmul_eq, map_add, PowerSeries.coeff_X_pow_mul', coeff_one_add_two_pow_X_pow]
  cases k with
  | zero =>
    simp only [show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero]
    exact isTheta_rfl
  | succ j =>
    have hle : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
    have hpos : (0 : ℝ) < (m.choose (j + 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hk))
    have hmain : (fun t : ℕ ↦ (m.choose (j + 1) : ℝ) * (2 : ℝ) ^ ((j + 1) * t)) =Θ[atTop]
        fun t : ℕ ↦ (2 : ℝ) ^ ((j + 1) * t) :=
      isTheta_const_mul_left hpos.ne' _
    have hO : (fun t : ℕ ↦ (m.choose j : ℝ) * (2 : ℝ) ^ (j * t)) =O[atTop]
        fun t : ℕ ↦ (m.choose (j + 1) : ℝ) * (2 : ℝ) ^ ((j + 1) * t) := by
      have h1 : (fun t : ℕ ↦ (m.choose j : ℝ) * (2 : ℝ) ^ (j * t)) =O[atTop]
          fun t : ℕ ↦ (2 : ℝ) ^ (j * t) :=
        IsBigO.const_mul_left (isBigO_refl _ _) _
      exact (h1.trans (isLittleO_two_pow_of_lt (Nat.lt_succ_self j)).isBigO).trans_isTheta
        hmain.symm
    exact isTheta_add_right_of_isBigO
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hO

/-- Exact-order equivalence $R I(S_{2,t}) \asymp 1 + 2^t x (1 + x)^t \pmod{x^m}$. -/
theorem lemma_comp_iv (m : ℕ) :
    SeriesThetaMod m
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse)
      (fun t ↦ 1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) := by
  have hrew : (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse) =
      fun t ↦ (1 + PowerSeries.X) ^ t + PowerSeries.X * (2 + PowerSeries.X) ^ t :=
    funext polySeqToSeries_reverse_starlikeTree
  rw [hrew]
  have hnnU : IsEventuallyNonnegSeries
      (fun t ↦ PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) := by
    have h : (fun t ↦ PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) =
        fun t ↦ PowerSeries.C ((2 : ℝ) ^ (1 * t)) * PowerSeries.X * (1 + PowerSeries.X) ^ t := by
      funext t; rw [one_mul]
    rw [h]
    exact ((isEventuallyNonnegSeries_two_pow_C 1).mul IsEventuallyNonnegSeries.X).mul
      (isEventuallyNonnegSeries_one_add_X_pow id)
  have hstep1 : SeriesThetaMod m
      (fun t ↦ (1 + PowerSeries.X) ^ t + PowerSeries.X * (2 + PowerSeries.X) ^ t)
      (fun t ↦ (1 + PowerSeries.X) ^ t +
        PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) := by
    have hX := SeriesThetaMod.X_pow_mul (r := 1) (lemma_comp_i m)
    have hX' : SeriesThetaMod m
        (fun t ↦ PowerSeries.X * (2 + PowerSeries.X) ^ t)
        (fun t ↦ PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) := by
      have hl : (fun t ↦ PowerSeries.X ^ 1 * (2 + PowerSeries.X : PowerSeries ℝ) ^ t) =
          fun t ↦ PowerSeries.X * (2 + PowerSeries.X : PowerSeries ℝ) ^ t := by
        funext t; rw [pow_one]
      have hr : (fun t ↦ PowerSeries.X ^ 1 * (PowerSeries.C ((2 : ℝ) ^ t) *
          (1 + PowerSeries.X) ^ t)) =
          fun t ↦ PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t := by
        funext t; ring
      rwa [hl, hr] at hX
    exact SeriesThetaMod.add
      (isEventuallyNonnegSeries_one_add_X_pow id)
      (IsEventuallyNonnegSeries.X.mul (isEventuallyNonnegSeries_two_add_X_pow id))
      (isEventuallyNonnegSeries_one_add_X_pow id) hnnU
      (SeriesThetaMod.refl m _) hX'
  refine hstep1.trans ?_
  rw [seriesThetaMod_iff]
  intro k _
  have hassoc : ∀ t,
      PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t =
        PowerSeries.C ((2 : ℝ) ^ t) * (PowerSeries.X ^ 1 * (1 + PowerSeries.X) ^ t) := by
    intro t; ring
  simp only [map_add, hassoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    coeff_one_add_X_pow, PowerSeries.coeff_one]
  cases k with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, show ¬ (1 ≤ 0) by omega, ↓reduceIte,
      mul_zero, add_zero]
    exact isTheta_rfl
  | succ j =>
    have hle : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel, Nat.succ_ne_zero, zero_add]
    have h1 : (fun t : ℕ ↦ ((t.choose (j + 1) : ℕ) : ℝ)) =Θ[atTop]
        fun t : ℕ ↦ (t : ℝ) ^ (j + 1) * (2 : ℝ) ^ (0 * t) := by
      simpa only [zero_mul, pow_zero, mul_one] using isTheta_choose_pow (j + 1)
    have h2 : (fun t : ℕ ↦ (2 : ℝ) ^ t * ((t.choose j : ℕ) : ℝ)) =Θ[atTop]
        fun t : ℕ ↦ (t : ℝ) ^ j * (2 : ℝ) ^ (1 * t) := by
      have h := (isTheta_rfl (f := fun t : ℕ ↦ (2 : ℝ) ^ t) (l := atTop)).mul
        (isTheta_choose_pow j)
      exact h.trans_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; rw [one_mul, mul_comm])
    have hO : (fun t : ℕ ↦ ((t.choose (j + 1) : ℕ) : ℝ)) =O[atTop]
        fun t : ℕ ↦ (2 : ℝ) ^ t * ((t.choose j : ℕ) : ℝ) :=
      (h1.trans_isLittleO
        (isLittleO_pow_mul_two_pow_of_lt (j + 1) j zero_lt_one)).isBigO.trans_isTheta h2.symm
    exact isTheta_add_left_of_isBigO
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hO

private lemma coeff_two_pow_mul_X_pow_mul_one_add_X_pow (c r k t : ℕ) :
    PowerSeries.coeff k
      (PowerSeries.C ((2 : ℝ) ^ (c * t)) * (PowerSeries.X ^ r * (1 + PowerSeries.X) ^ (c * t))) =
      if r ≤ k then (2 : ℝ) ^ (c * t) * (((c * t).choose (k - r) : ℕ) : ℝ) else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [coeff_one_add_X_pow]
  · simp

private lemma pow_two_pow_mul_X_mul_one_add_X_pow (r t : ℕ) :
    (PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) ^ r =
      PowerSeries.C ((2 : ℝ) ^ (r * t)) *
        (PowerSeries.X ^ r * (1 + PowerSeries.X) ^ (r * t)) := by
  have hc : PowerSeries.C ((2 : ℝ) ^ t) ^ r = PowerSeries.C ((2 : ℝ) ^ (r * t)) := by
    rw [← map_pow, ← pow_mul, mul_comm t r]
  have hp : ((1 + PowerSeries.X : PowerSeries ℝ) ^ t) ^ r =
      (1 + PowerSeries.X : PowerSeries ℝ) ^ (r * t) := by
    rw [← pow_mul, mul_comm t r]
  calc
    (PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) ^ r =
        PowerSeries.C ((2 : ℝ) ^ t) ^ r * PowerSeries.X ^ r *
          ((1 + PowerSeries.X : PowerSeries ℝ) ^ t) ^ r := by
      ring
    _ = PowerSeries.C ((2 : ℝ) ^ (r * t)) *
        (PowerSeries.X ^ r * (1 + PowerSeries.X) ^ (r * t)) := by
      rw [hc, hp]; ring

private lemma seriesThetaMod_cube_mid (m : ℕ) :
    SeriesThetaMod m
      (fun t ↦ ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) +
          (PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) ^ 2) +
        (PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) ^ 3)
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        (PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t) ^ 3) := by
  rw [seriesThetaMod_iff]
  intro k _
  have hU1 : ∀ t, PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t =
      PowerSeries.C ((2 : ℝ) ^ (1 * t)) *
        (PowerSeries.X ^ 1 * (1 + PowerSeries.X) ^ (1 * t)) := by
    intro t; simp only [one_mul, pow_one]; ring
  simp only [map_add, pow_two_pow_mul_X_mul_one_add_X_pow]
  simp only [hU1, coeff_two_pow_mul_X_pow_mul_one_add_X_pow, PowerSeries.coeff_one,
    coeff_one_add_two_pow_X_pow]
  match k with
  | 0 =>
    simp only [↓reduceIte, show ¬ (1 ≤ 0) by omega, show ¬ (2 ≤ 0) by omega,
      show ¬ (3 ≤ 0) by omega, add_zero, Nat.choose_zero_right, Nat.cast_one, zero_mul, pow_zero,
      mul_one]
    exact isTheta_rfl
  | 1 =>
    simp only [Nat.one_ne_zero, ↓reduceIte, le_refl, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, zero_add, show ¬ (2 ≤ 1) by omega, show ¬ (3 ≤ 1) by omega,
      add_zero, Nat.choose_one_right, Nat.cast_ofNat, one_mul]
    exact (isTheta_const_mul_left (by norm_num : (2 : ℝ) ≠ 0) _).symm
  | 2 =>
    simp only [show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, Nat.one_le_ofNat, Nat.reduceSub,
      one_mul, Nat.choose_one_right, le_refl, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, zero_add, show ¬ (3 ≤ 2) by omega, add_zero, Nat.choose_self]
    have hO : (fun t : ℕ ↦ (2 : ℝ) ^ t * (t : ℝ)) =O[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (2 * t) := by
      have ho := isLittleO_pow_mul_two_pow_of_lt 1 0 (by omega : 1 < 2)
      refine ho.isBigO.congr' (Filter.Eventually.of_forall fun _ ↦ ?_)
        (Filter.Eventually.of_forall fun _ ↦ ?_)
      · dsimp only; rw [pow_one, one_mul, mul_comm]
      · simp only [pow_zero, one_mul]
    exact isTheta_add_left_of_isBigO
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) hO
  | j + 3 =>
    have h1le : 1 ≤ j + 3 := by omega
    have h2le : 2 ≤ j + 3 := by omega
    have h3le : 3 ≤ j + 3 := by omega
    have hch0 : Nat.choose 2 (j + 3) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte, h1le, h2le, h3le,
      hch0, Nat.cast_zero, zero_mul, zero_add,
      show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega, Nat.add_sub_cancel]
    have hterm : ∀ (c r : ℕ), 1 ≤ c →
        (fun t : ℕ ↦ (2 : ℝ) ^ (c * t) * (((c * t).choose r : ℕ) : ℝ)) =Θ[atTop]
          fun t : ℕ ↦ (t : ℝ) ^ r * (2 : ℝ) ^ (c * t) := fun c r hc ↦
      ((isTheta_rfl (f := fun t : ℕ ↦ (2 : ℝ) ^ (c * t)) (l := atTop)).mul
        (isTheta_choose_mul_pow hc r)).trans_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have h3 := hterm 3 j (by omega)
    have hO1 : (fun t : ℕ ↦ (2 : ℝ) ^ (1 * t) * (((1 * t).choose (j + 2) : ℕ) : ℝ)) =O[atTop]
        fun t : ℕ ↦ (2 : ℝ) ^ (3 * t) * (((3 * t).choose j : ℕ) : ℝ) :=
      ((hterm 1 (j + 2) le_rfl).trans_isLittleO
        (isLittleO_pow_mul_two_pow_of_lt (j + 2) j (by omega : 1 < 3))).isBigO.trans_isTheta
        h3.symm
    have hO2 : (fun t : ℕ ↦ (2 : ℝ) ^ (2 * t) * (((2 * t).choose (j + 1) : ℕ) : ℝ)) =O[atTop]
        fun t : ℕ ↦ (2 : ℝ) ^ (3 * t) * (((3 * t).choose j : ℕ) : ℝ) :=
      ((hterm 2 (j + 1) (by omega)).trans_isLittleO
        (isLittleO_pow_mul_two_pow_of_lt (j + 1) j (by omega : 2 < 3))).isBigO.trans_isTheta
        h3.symm
    exact isTheta_add_left_of_isBigO
      (Filter.Eventually.of_forall fun _ ↦ by positivity)
      (Filter.Eventually.of_forall fun _ ↦ by positivity) (hO1.add hO2)

/-- Exact-order equivalence
$R I(S_{2,t})^3 \asymp (1 + 2^t x)^2 + x^3 (2 + x)^{3t} \pmod{x^m}$. -/
theorem lemma_comp_v (m : ℕ) :
    SeriesThetaMod m
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3)
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) := by
  let U : ℕ → PowerSeries ℝ :=
    fun t ↦ PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X * (1 + PowerSeries.X) ^ t
  have hU_nn : IsEventuallyNonnegSeries U := by
    have h : U = fun t ↦ PowerSeries.C ((2 : ℝ) ^ (1 * t)) *
        PowerSeries.X * (1 + PowerSeries.X) ^ t := by
      funext t; simp only [U, one_mul]
    rw [h]
    exact ((isEventuallyNonnegSeries_two_pow_C 1).mul IsEventuallyNonnegSeries.X).mul
      (isEventuallyNonnegSeries_one_add_X_pow id)
  have hpow : SeriesThetaMod m
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3)
      (fun t ↦ (1 + U t) ^ 3) := by
    have heq : (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3) =
        fun t ↦ polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t ^ 3 :=
      funext fun t ↦ polySeqToSeries_pow _ 3 t
    rw [heq]
    exact SeriesThetaMod.pow isEventuallyNonnegSeries_reverse_starlikeTree
      (IsEventuallyNonnegSeries.one.add hU_nn) (lemma_comp_iv m) 3
  have hexpand : (fun t ↦ (1 + U t) ^ 3) =
      fun t ↦
        ((1 + PowerSeries.C (3 : ℝ) * U t) + PowerSeries.C (3 : ℝ) * U t ^ 2) + U t ^ 3 := by
    funext t
    have h3 : (3 : PowerSeries ℝ) = PowerSeries.C (3 : ℝ) := (map_ofNat PowerSeries.C 3).symm
    rw [← h3]
    ring
  have hdrop3 : SeriesThetaMod m (fun t ↦ (1 + U t) ^ 3)
      (fun t ↦ ((1 + U t) + U t ^ 2) + U t ^ 3) := by
    rw [hexpand]
    have h3pos : (0 : ℝ) < 3 := by norm_num
    have h1 := SeriesThetaMod.add IsEventuallyNonnegSeries.one
      (hU_nn.const_mul h3pos.le) IsEventuallyNonnegSeries.one hU_nn
      (SeriesThetaMod.refl m _) (SeriesThetaMod.const_mul_left h3pos U)
    have h2 := SeriesThetaMod.add
      (IsEventuallyNonnegSeries.one.add (hU_nn.const_mul h3pos.le))
      ((hU_nn.pow 2).const_mul h3pos.le)
      (IsEventuallyNonnegSeries.one.add hU_nn) (hU_nn.pow 2) h1
      (SeriesThetaMod.const_mul_left h3pos (fun t ↦ U t ^ 2))
    exact SeriesThetaMod.add
      ((IsEventuallyNonnegSeries.one.add (hU_nn.const_mul h3pos.le)).add
        ((hU_nn.pow 2).const_mul h3pos.le))
      (hU_nn.pow 3)
      ((IsEventuallyNonnegSeries.one.add hU_nn).add (hU_nn.pow 2)) (hU_nn.pow 3)
      h2 (SeriesThetaMod.refl m _)
  have htail : SeriesThetaMod m (fun t ↦ U t ^ 3)
      (fun t ↦ PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) := by
    have hX := SeriesThetaMod.X_pow_mul (r := 3)
      (seriesThetaMod_two_add_X_pow_mul (by omega : 1 ≤ 3) m).symm
    have hEq : (fun t ↦ U t ^ 3) =
        fun t ↦ PowerSeries.X ^ 3 *
          (PowerSeries.C ((2 : ℝ) ^ (3 * t)) * (1 + PowerSeries.X) ^ (3 * t)) := by
      funext t; simp only [U, pow_two_pow_mul_X_mul_one_add_X_pow]; ring
    rwa [← hEq] at hX
  have hfinal := SeriesThetaMod.add
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2) (hU_nn.pow 3)
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2)
    ((IsEventuallyNonnegSeries.X.pow 3).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * ·)))
    (SeriesThetaMod.refl m _) htail
  exact ((hpow.trans hdrop3).trans (seriesThetaMod_cube_mid m)).trans hfinal

/-- Exact-order equivalence
$R I(T_{3,t}) \asymp (1 + 2^t x)^2 + x^2 (2 + x)^{3t} \pmod{x^m}$. -/
theorem lemma_comp_vi (m : ℕ) :
    SeriesThetaMod m
      (polySeqToSeries fun t ↦ (tTree 3 t).independencePolynomial.reverse)
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t)) := by
  have hrew : (polySeqToSeries fun t ↦ (tTree 3 t).independencePolynomial.reverse) =
      fun t ↦ polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse ^ 3) t +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t) := by
    funext t
    rw [polySeqToSeries_reverse_tTree_three, polySeqToSeries_pow]
  rw [hrew]
  have hnnB : IsEventuallyNonnegSeries
      (fun t ↦ PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t)) :=
    (IsEventuallyNonnegSeries.X.pow 2).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * ·))
  have hnnS3 : IsEventuallyNonnegSeries
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3) := by
    have heq : (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3) =
        fun t ↦ polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t ^ 3 :=
      funext fun t ↦ polySeqToSeries_pow _ 3 t
    rw [heq]
    exact isEventuallyNonnegSeries_reverse_starlikeTree.pow 3
  have hnnV : IsEventuallyNonnegSeries
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) :=
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2).add
      ((IsEventuallyNonnegSeries.X.pow 3).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * ·)))
  have hstep1 := SeriesThetaMod.add hnnS3 hnnB hnnV hnnB
    (lemma_comp_v m) (SeriesThetaMod.refl m _)
  have hfactor : (fun t ↦ ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t)) =
      fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 2 * ((2 + PowerSeries.X) ^ (3 * t) * (1 + PowerSeries.X)) := by
    funext t; ring
  rw [hfactor] at hstep1
  have hstep2 := SeriesThetaMod.add
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2)
    ((IsEventuallyNonnegSeries.X.pow 2).mul
      ((isEventuallyNonnegSeries_two_add_X_pow (3 * ·)).mul
        (IsEventuallyNonnegSeries.one.add IsEventuallyNonnegSeries.X)))
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2) hnnB
    (SeriesThetaMod.refl m _)
    (SeriesThetaMod.X_pow_mul (r := 2)
      (seriesThetaMod_two_add_X_pow_mul_one_add_X (by omega : 1 ≤ 3) m))
  exact hstep1.trans hstep2

/-! ### Parts (vii)–(viii) and Exact Order of $R I(TG_{m,t})$ -/

private lemma seriesThetaMod_powSeries_mul_expSeries {u : ℕ → ℕ} (hu : StrictMono u) (M : ℕ) :
    SeriesThetaMod M
      (fun t ↦ mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
        mkSeries (fun k s ↦ (2 : ℝ) ^ (u k * s)) t)
      (mkSeries fun k t ↦ (2 : ℝ) ^ (u k * t)) := by
  rw [seriesThetaMod_iff]
  intro k _
  simp only [PowerSeries.coeff_mul, coeff_mkSeries]
  have hmem : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
  have hmax := isTheta_sum_eq_max_term hmem
    (f := fun p t ↦ (t : ℝ) ^ p.1 * (2 : ℝ) ^ (u p.2 * t))
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity)
    (fun p hp ↦ by
      have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rcases eq_or_lt_of_le (show p.2 ≤ k by omega) with hpeq | hplt
      · have hp1 : p.1 = 0 := by omega
        rw [hp1, hpeq]
      · exact (isLittleO_pow_mul_two_pow_of_lt p.1 0 (hu hplt)).isBigO)
  simpa only [pow_zero, one_mul] using hmax

private lemma seriesThetaMod_one_add_two_pow_X_pow_mul_powSeries (n : ℕ) :
    SeriesThetaMod (n + 1)
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ n)
      (fun t ↦ mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ n) := by
  refine SeriesThetaMod.symm ?_
  rw [seriesThetaMod_iff]
  intro k hk
  simp only [PowerSeries.coeff_mul, coeff_mkSeries, coeff_one_add_two_pow_X_pow]
  have hmem : (0, k) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (zero_add k)
  have hpos : (0 : ℝ) < (n.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp hk))
  have hmax := isTheta_sum_eq_max_term hmem
    (f := fun p t ↦ (t : ℝ) ^ p.1 * ((n.choose p.2 : ℝ) * (2 : ℝ) ^ (p.2 * t)))
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by positivity)
    (fun p hp ↦ by
      have hp_eq : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
      rcases eq_or_lt_of_le (show p.2 ≤ k by omega) with hpeq | hplt
      · have hp1 : p.1 = 0 := by omega
        rw [hp1, hpeq]
      · have hmain : (fun t : ℕ ↦ (t : ℝ) ^ 0 * ((n.choose k : ℝ) * (2 : ℝ) ^ (k * t))) =Θ[atTop]
            fun t : ℕ ↦ (t : ℝ) ^ 0 * (2 : ℝ) ^ (k * t) := by
          simpa only [pow_zero, one_mul] using isTheta_const_mul_left hpos.ne' _
        have h1 :
            (fun t : ℕ ↦ (t : ℝ) ^ p.1 * ((n.choose p.2 : ℝ) * (2 : ℝ) ^ (p.2 * t))) =O[atTop]
              fun t : ℕ ↦ (t : ℝ) ^ p.1 * (2 : ℝ) ^ (p.2 * t) := by
          have h := IsBigO.const_mul_left
            (isBigO_refl (fun t : ℕ ↦ (t : ℝ) ^ p.1 * (2 : ℝ) ^ (p.2 * t)) atTop)
            (n.choose p.2 : ℝ)
          refine h.congr' (Filter.Eventually.of_forall fun _ ↦ by ring) Filter.EventuallyEq.rfl
        exact (h1.trans (isLittleO_pow_mul_two_pow_of_lt p.1 0 hplt).isBigO).trans_isTheta
          hmain.symm)
  simpa only [pow_zero, one_mul] using hmax

private lemma coeff_Q_term (m d j k t : ℕ) :
    PowerSeries.coeff k
      ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
        PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t))) =
      if d * j ≤ k then
        ((2 * (m - j)).choose (k - d * j) : ℝ) *
          (2 : ℝ) ^ (((k - d * j) + 3 * j) * t)
      else 0 := by
  have hrew : (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
      PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)) =
      PowerSeries.C ((2 : ℝ) ^ (3 * j * t)) *
        (PowerSeries.X ^ (d * j) *
          (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j))) := by
    ring
  rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [coeff_one_add_two_pow_X_pow]
    have hpow : (2 : ℝ) ^ (3 * j * t) * (2 : ℝ) ^ ((k - d * j) * t) =
        (2 : ℝ) ^ (((k - d * j) + 3 * j) * t) := by
      rw [← pow_add, ← add_mul, add_comm]
    calc
      (2 : ℝ) ^ (3 * j * t) *
          (((2 * (m - j)).choose (k - d * j) : ℝ) * (2 : ℝ) ^ ((k - d * j) * t)) =
          ((2 * (m - j)).choose (k - d * j) : ℝ) *
            ((2 : ℝ) ^ (3 * j * t) * (2 : ℝ) ^ ((k - d * j) * t)) := by
        ring
      _ = ((2 * (m - j)).choose (k - d * j) : ℝ) *
          (2 : ℝ) ^ (((k - d * j) + 3 * j) * t) := by
        rw [hpow]
  · simp

private lemma isEventuallyNonnegSeries_S_term (m d j : ℕ) :
    IsEventuallyNonnegSeries (fun t ↦
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
        PowerSeries.X ^ (d * j) * (2 + PowerSeries.X) ^ (3 * j * t)) :=
  ((isEventuallyNonnegSeries_one_add_two_pow_X_pow _).mul
    (IsEventuallyNonnegSeries.X.pow _)).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * j * ·))

private lemma isEventuallyNonnegSeries_Q_term (m d j : ℕ) :
    IsEventuallyNonnegSeries (fun t ↦
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
        PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t))) :=
  ((isEventuallyNonnegSeries_one_add_two_pow_X_pow (2 * (m - j))).mul
    (IsEventuallyNonnegSeries.X.pow (d * j))).mul (isEventuallyNonnegSeries_two_pow_C (3 * j))

private lemma seriesThetaMod_binomial_summand_to_powSeries_mul (m d j : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
        PowerSeries.X ^ (d * j) * (2 + PowerSeries.X) ^ (3 * j * t))
      (fun t ↦ mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
        ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))) := by
  cases j with
  | zero =>
    simp only [Nat.sub_zero, mul_zero, zero_mul, pow_zero, mul_one, map_one]
    exact seriesThetaMod_one_add_two_pow_X_pow_mul_powSeries (2 * m)
  | succ j' =>
    have h3j : 1 ≤ 3 * (j' + 1) := by omega
    have hstep1 : SeriesThetaMod (2 * m + 1)
        (fun t ↦ (2 + PowerSeries.X) ^ (3 * (j' + 1) * t))
        (fun t ↦ PowerSeries.C ((2 : ℝ) ^ (3 * (j' + 1) * t)) *
          mkSeries (fun k s ↦ (s : ℝ) ^ k) t) := by
      refine (seriesThetaMod_two_add_X_pow_mul h3j (2 * m + 1)).trans ?_
      exact SeriesThetaMod.mul (isEventuallyNonnegSeries_two_pow_C (3 * (j' + 1)))
        (isEventuallyNonnegSeries_one_add_X_pow (3 * (j' + 1) * ·))
        (isEventuallyNonnegSeries_two_pow_C (3 * (j' + 1)))
        isEventuallyNonnegSeries_powSeries
        (SeriesThetaMod.refl _ _) (seriesThetaMod_one_add_X_pow_mul h3j (2 * m + 1))
    have hpref_nn : IsEventuallyNonnegSeries (fun t ↦
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - (j' + 1))) *
          PowerSeries.X ^ (d * (j' + 1))) :=
      (isEventuallyNonnegSeries_one_add_two_pow_X_pow _).mul
        (IsEventuallyNonnegSeries.X.pow _)
    have hmul := SeriesThetaMod.mul hpref_nn
      (isEventuallyNonnegSeries_two_add_X_pow (3 * (j' + 1) * ·))
      hpref_nn
      ((isEventuallyNonnegSeries_two_pow_C (3 * (j' + 1))).mul
        isEventuallyNonnegSeries_powSeries)
      (SeriesThetaMod.refl _ _) hstep1
    have hcomm : (fun t ↦
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - (j' + 1))) *
          PowerSeries.X ^ (d * (j' + 1)) *
          (PowerSeries.C ((2 : ℝ) ^ (3 * (j' + 1) * t)) *
            mkSeries (fun k s ↦ (s : ℝ) ^ k) t)) =
        fun t ↦ mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
          ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - (j' + 1))) *
            PowerSeries.X ^ (d * (j' + 1)) * PowerSeries.C ((2 : ℝ) ^ (3 * (j' + 1) * t))) := by
      funext t; ring
    rwa [hcomm] at hmul

private lemma binom_expand_eq (m d t : ℕ) :
    ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ d * (2 + PowerSeries.X) ^ (3 * t)) ^ m =
      ∑ j ∈ Finset.range (m + 1),
        PowerSeries.C ((m.choose j : ℕ) : ℝ) *
          ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
            PowerSeries.X ^ (d * j) * (2 + PowerSeries.X) ^ (3 * j * t)) := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hch : (m.choose j : PowerSeries ℝ) = PowerSeries.C ((m.choose j : ℕ) : ℝ) := by simp
  have hA : ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2) ^ (m - j) =
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) := by
    rw [← pow_mul]
  have hB : (PowerSeries.X ^ d * (2 + PowerSeries.X : PowerSeries ℝ) ^ (3 * t)) ^ j =
      PowerSeries.X ^ (d * j) * (2 + PowerSeries.X) ^ (3 * j * t) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 3 * t * j = 3 * j * t by ring]
  rw [hch, hA, hB]
  ring

private lemma seriesThetaMod_sum_S_to_powSeries_mul_Q (m d : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (d * j) * (2 + PowerSeries.X) ^ (3 * j * t))
      (fun t ↦ mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
        ∑ j ∈ Finset.range (m + 1),
          (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
            PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t))) := by
  have hsum := SeriesThetaMod.finsetSum (Finset.range (m + 1))
    (fun j _ ↦ isEventuallyNonnegSeries_S_term m d j)
    (fun j _ ↦ isEventuallyNonnegSeries_powSeries.mul (isEventuallyNonnegSeries_Q_term m d j))
    (fun j _ ↦ seriesThetaMod_binomial_summand_to_powSeries_mul m d j)
  have hdist : (fun t ↦ ∑ j ∈ Finset.range (m + 1),
      mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
        ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))) =
      fun t ↦ mkSeries (fun k s ↦ (s : ℝ) ^ k) t *
        ∑ j ∈ Finset.range (m + 1),
          (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
            PowerSeries.X ^ (d * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)) := by
    funext t; rw [Finset.mul_sum]
  rwa [hdist] at hsum

private lemma seriesThetaMod_Q2_sum (m : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (2 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))
      (mkSeries fun k t ↦ (2 : ℝ) ^ ((k + k / 2) * t)) := by
  rw [seriesThetaMod_iff]
  intro k hk
  have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp hk
  simp only [map_sum, coeff_mkSeries]
  let j₀ : ℕ := k / 2
  have hj₀_mem : j₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hj₀_le : 2 * j₀ ≤ k := by omega
  have hch_le : k - 2 * j₀ ≤ 2 * (m - j₀) := by omega
  have hch_pos : (0 : ℝ) < ((2 * (m - j₀)).choose (k - 2 * j₀) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hch_le)
  have hj₀_theta : (fun t ↦ PowerSeries.coeff k
      ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j₀)) *
        PowerSeries.X ^ (2 * j₀) * PowerSeries.C ((2 : ℝ) ^ (3 * j₀ * t)))) =Θ[atTop]
      fun t ↦ (2 : ℝ) ^ ((k + k / 2) * t) := by
    have heq : (fun t ↦ PowerSeries.coeff k
        ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j₀)) *
          PowerSeries.X ^ (2 * j₀) * PowerSeries.C ((2 : ℝ) ^ (3 * j₀ * t)))) =
        fun t ↦ ((2 * (m - j₀)).choose (k - 2 * j₀) : ℝ) * (2 : ℝ) ^ ((k + k / 2) * t) := by
      funext t
      rw [coeff_Q_term m 2 j₀ k t]
      simp only [hj₀_le, ↓reduceIte]
      have hexp : k - 2 * j₀ + 3 * j₀ = k + k / 2 := by omega
      rw [hexp]
    rw [heq]
    exact isTheta_const_mul_left hch_pos.ne' _
  have hmax := isTheta_sum_eq_max_term hj₀_mem
    (f := fun j t ↦ PowerSeries.coeff k
      ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
        PowerSeries.X ^ (2 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t))))
    (fun j _ ↦ (isEventuallyNonnegSeries_iff.mp (isEventuallyNonnegSeries_Q_term m 2 j)) k)
    (fun j _ ↦ by
      by_cases h2j : 2 * j ≤ k
      · have heq : (fun t ↦ PowerSeries.coeff k
            ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
              PowerSeries.X ^ (2 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))) =
            fun t ↦ ((2 * (m - j)).choose (k - 2 * j) : ℝ) * (2 : ℝ) ^ ((k + j) * t) := by
          funext t
          rw [coeff_Q_term m 2 j k t]
          simp only [h2j, ↓reduceIte]
          have hexp : k - 2 * j + 3 * j = k + j := by omega
          rw [hexp]
        rw [heq]
        have h1 : (fun t : ℕ ↦ ((2 * (m - j)).choose (k - 2 * j) : ℝ) *
            (2 : ℝ) ^ ((k + j) * t)) =O[atTop] fun t : ℕ ↦ (2 : ℝ) ^ ((k + j) * t) :=
          IsBigO.const_mul_left (isBigO_refl _ _) _
        have hkj : k + j ≤ k + k / 2 := by omega
        exact (h1.trans (isBigO_two_pow_of_le hkj)).trans_isTheta hj₀_theta.symm
      · have hzero : (fun t ↦ PowerSeries.coeff k
            ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
              PowerSeries.X ^ (2 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))) =
            fun _ ↦ 0 := by
          funext t
          rw [coeff_Q_term m 2 j k t]
          simp only [h2j, ↓reduceIte]
        rw [hzero]
        exact isBigO_zero _ _)
  exact hmax.trans hj₀_theta

private lemma seriesThetaMod_Q3_sum (m : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (3 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))
      (mkSeries fun k t ↦ (2 : ℝ) ^ (k * t)) := by
  rw [seriesThetaMod_iff]
  intro k hk
  have hk_le : k ≤ 2 * m := Nat.lt_succ_iff.mp hk
  simp only [map_sum, coeff_mkSeries]
  have h0_mem : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ m)
  have hch_pos : (0 : ℝ) < ((2 * m).choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk_le)
  have h0_theta : (fun t ↦ PowerSeries.coeff k
      ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - 0)) *
        PowerSeries.X ^ (3 * 0) * PowerSeries.C ((2 : ℝ) ^ (3 * 0 * t)))) =Θ[atTop]
      fun t ↦ (2 : ℝ) ^ (k * t) := by
    have heq : (fun t ↦ PowerSeries.coeff k
        ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - 0)) *
          PowerSeries.X ^ (3 * 0) * PowerSeries.C ((2 : ℝ) ^ (3 * 0 * t)))) =
        fun t ↦ ((2 * m).choose k : ℝ) * (2 : ℝ) ^ (k * t) := by
      funext t
      rw [coeff_Q_term m 3 0 k t]
      simp
    rw [heq]
    exact isTheta_const_mul_left hch_pos.ne' _
  have hmax := isTheta_sum_eq_max_term h0_mem
    (f := fun j t ↦ PowerSeries.coeff k
      ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
        PowerSeries.X ^ (3 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t))))
    (fun j _ ↦ (isEventuallyNonnegSeries_iff.mp (isEventuallyNonnegSeries_Q_term m 3 j)) k)
    (fun j _ ↦ by
      by_cases h3j : 3 * j ≤ k
      · have heq : (fun t ↦ PowerSeries.coeff k
            ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
              PowerSeries.X ^ (3 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))) =
            fun t ↦ ((2 * (m - j)).choose (k - 3 * j) : ℝ) * (2 : ℝ) ^ (k * t) := by
          funext t
          rw [coeff_Q_term m 3 j k t]
          simp only [h3j, ↓reduceIte, Nat.sub_add_cancel h3j]
        rw [heq]
        have h1 : (fun t : ℕ ↦ ((2 * (m - j)).choose (k - 3 * j) : ℝ) *
            (2 : ℝ) ^ (k * t)) =O[atTop] fun t : ℕ ↦ (2 : ℝ) ^ (k * t) :=
          IsBigO.const_mul_left (isBigO_refl _ _) _
        exact h1.trans_isTheta h0_theta.symm
      · have hzero : (fun t ↦ PowerSeries.coeff k
            ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
              PowerSeries.X ^ (3 * j) * PowerSeries.C ((2 : ℝ) ^ (3 * j * t)))) =
            fun _ ↦ 0 := by
          funext t
          rw [coeff_Q_term m 3 j k t]
          simp only [h3j, ↓reduceIte]
        rw [hzero]
        exact isBigO_zero _ _)
  exact hmax.trans h0_theta

/-- Exact-order equivalence
$R I(T_{3,t})^m (x + 1) \asymp \sum_{k=0}^\infty 2^{(k + \lfloor k/2 \rfloor) t} x^k
\pmod{x^{2m+1}}$. -/
theorem lemma_comp_vii (m : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (polySeqToSeries fun t ↦
        (tTree 3 t).independencePolynomial.reverse ^ m * (Polynomial.X + 1))
      (mkSeries fun k t ↦ (2 : ℝ) ^ ((k + k / 2) * t)) := by
  have h1X_nn : IsEventuallyNonnegSeries (fun _ : ℕ ↦ (1 : PowerSeries ℝ) + PowerSeries.X) :=
    IsEventuallyNonnegSeries.one.add IsEventuallyNonnegSeries.X
  have hAB_nn : IsEventuallyNonnegSeries (fun t ↦
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t)) :=
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2).add
      ((IsEventuallyNonnegSeries.X.pow 2).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * ·)))
  have hrew : (polySeqToSeries fun t ↦
        (tTree 3 t).independencePolynomial.reverse ^ m * (Polynomial.X + 1)) =
      fun t ↦ polySeqToSeries (fun s ↦ (tTree 3 s).independencePolynomial.reverse) t ^ m *
        (1 + PowerSeries.X) := by
    funext t
    rw [polySeqToSeries_mul, polySeqToSeries_pow, polySeqToSeries_add, polySeqToSeries_X,
      polySeqToSeries_one, add_comm]
  rw [hrew]
  have hpow := SeriesThetaMod.mul (isEventuallyNonnegSeries_reverse_tTree_three.pow m) h1X_nn
    (hAB_nn.pow m) h1X_nn
    (SeriesThetaMod.pow isEventuallyNonnegSeries_reverse_tTree_three hAB_nn
      (lemma_comp_vi (2 * m + 1)) m)
    (SeriesThetaMod.refl _ _)
  have hbinom : (fun t ↦ ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t)) ^ m * (1 + PowerSeries.X)) =
      fun t ↦ ∑ j ∈ Finset.range (m + 1), PowerSeries.C ((m.choose j : ℕ) : ℝ) *
        (((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (2 * j) * (2 + PowerSeries.X) ^ (3 * j * t)) *
          (1 + PowerSeries.X)) := by
    funext t
    rw [binom_expand_eq m 2 t, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  have hdrop : SeriesThetaMod (2 * m + 1)
      (fun t ↦ ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 2 * (2 + PowerSeries.X) ^ (3 * t)) ^ m * (1 + PowerSeries.X))
      (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (2 * j) * (2 + PowerSeries.X) ^ (3 * j * t)) := by
    rw [hbinom]
    refine SeriesThetaMod.finsetSum (Finset.range (m + 1))
      (fun j _ ↦
        ((isEventuallyNonnegSeries_S_term m 2 j).mul h1X_nn).const_mul (Nat.cast_nonneg _))
      (fun j _ ↦ isEventuallyNonnegSeries_S_term m 2 j) ?_
    intro j hj
    have hpos : (0 : ℝ) < (m.choose j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    refine (SeriesThetaMod.const_mul_left hpos _).trans ?_
    cases j with
    | zero =>
      simp only [Nat.sub_zero, mul_zero, zero_mul, pow_zero, mul_one]
      exact lemma_comp_iii (2 * m)
    | succ j' =>
      have h3j : 1 ≤ 3 * (j' + 1) := by omega
      have hpref_nn : IsEventuallyNonnegSeries (fun t ↦
          (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - (j' + 1))) *
            PowerSeries.X ^ (2 * (j' + 1))) :=
        (isEventuallyNonnegSeries_one_add_two_pow_X_pow _).mul
          (IsEventuallyNonnegSeries.X.pow _)
      have hmul := SeriesThetaMod.mul hpref_nn
        ((isEventuallyNonnegSeries_two_add_X_pow (3 * (j' + 1) * ·)).mul h1X_nn)
        hpref_nn (isEventuallyNonnegSeries_two_add_X_pow (3 * (j' + 1) * ·))
        (SeriesThetaMod.refl _ _)
        (seriesThetaMod_two_add_X_pow_mul_one_add_X h3j (2 * m + 1))
      have heq : (fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^
            (2 * (m - (j' + 1))) * PowerSeries.X ^ (2 * (j' + 1)) *
            (2 + PowerSeries.X) ^ (3 * (j' + 1) * t) * (1 + PowerSeries.X)) =
          fun t ↦ (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - (j' + 1))) *
            PowerSeries.X ^ (2 * (j' + 1)) *
            ((2 + PowerSeries.X) ^ (3 * (j' + 1) * t) * (1 + PowerSeries.X)) := by
        funext t; ring
      rwa [← heq] at hmul
  have hQsum_nn := IsEventuallyNonnegSeries.finsetSum (Finset.range (m + 1))
    (fun j _ ↦ isEventuallyNonnegSeries_Q_term m 2 j)
  have hmulQ := SeriesThetaMod.mul isEventuallyNonnegSeries_powSeries hQsum_nn
    isEventuallyNonnegSeries_powSeries (isEventuallyNonnegSeries_expSeries (fun k ↦ k + k / 2))
    (SeriesThetaMod.refl _ _) (seriesThetaMod_Q2_sum m)
  have hu_mono : StrictMono (fun k : ℕ ↦ k + k / 2) := by
    intro a b hab
    dsimp only
    have hdiv : a / 2 ≤ b / 2 := Nat.div_le_div_right hab.le
    omega
  have hchain :=
    ((hpow.trans hdrop).trans (seriesThetaMod_sum_S_to_powSeries_mul_Q m 2)).trans hmulQ
  exact hchain.trans (seriesThetaMod_powSeries_mul_expSeries hu_mono (2 * m + 1))

/-- Exact-order equivalence
$R I(S_{2,t})^{3m} \asymp \sum_{k=0}^\infty 2^{k t} x^k \pmod{x^{2m+1}}$. -/
theorem lemma_comp_viii (m : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ (3 * m))
      (mkSeries fun k t ↦ (2 : ℝ) ^ (k * t)) := by
  have hAB_nn : IsEventuallyNonnegSeries (fun t ↦
      (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) :=
    (isEventuallyNonnegSeries_one_add_two_pow_X_pow 2).add
      ((IsEventuallyNonnegSeries.X.pow 3).mul (isEventuallyNonnegSeries_two_add_X_pow (3 * ·)))
  have hS3_nn : IsEventuallyNonnegSeries
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3) := by
    have heq : (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ 3) =
        fun t ↦ polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t ^ 3 :=
      funext fun t ↦ polySeqToSeries_pow _ 3 t
    rw [heq]
    exact isEventuallyNonnegSeries_reverse_starlikeTree.pow 3
  have hrew :
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ (3 * m)) =
      fun t ↦
        polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse ^ 3) t ^ m := by
    funext t
    rw [← polySeqToSeries_pow]
    congr 1
    funext s
    rw [pow_mul]
  rw [hrew]
  have hpow := SeriesThetaMod.pow hS3_nn hAB_nn (lemma_comp_v (2 * m + 1)) m
  have hdrop : SeriesThetaMod (2 * m + 1)
      (fun t ↦ ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
        PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) ^ m)
      (fun t ↦ ∑ j ∈ Finset.range (m + 1),
        (1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
          PowerSeries.X ^ (3 * j) * (2 + PowerSeries.X) ^ (3 * j * t)) := by
    have hbinom : (fun t ↦ ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ 2 +
          PowerSeries.X ^ 3 * (2 + PowerSeries.X) ^ (3 * t)) ^ m) =
        fun t ↦ ∑ j ∈ Finset.range (m + 1), PowerSeries.C ((m.choose j : ℕ) : ℝ) *
          ((1 + PowerSeries.C ((2 : ℝ) ^ t) * PowerSeries.X) ^ (2 * (m - j)) *
            PowerSeries.X ^ (3 * j) * (2 + PowerSeries.X) ^ (3 * j * t)) :=
      funext fun t ↦ binom_expand_eq m 3 t
    rw [hbinom]
    refine SeriesThetaMod.finsetSum (Finset.range (m + 1))
      (fun j _ ↦ (isEventuallyNonnegSeries_S_term m 3 j).const_mul (Nat.cast_nonneg _))
      (fun j _ ↦ isEventuallyNonnegSeries_S_term m 3 j) ?_
    intro j hj
    have hpos : (0 : ℝ) < (m.choose j : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    exact SeriesThetaMod.const_mul_left hpos _
  have hRsum_nn := IsEventuallyNonnegSeries.finsetSum (Finset.range (m + 1))
    (fun j _ ↦ isEventuallyNonnegSeries_Q_term m 3 j)
  have hmulR := SeriesThetaMod.mul isEventuallyNonnegSeries_powSeries hRsum_nn
    isEventuallyNonnegSeries_powSeries (isEventuallyNonnegSeries_expSeries id)
    (SeriesThetaMod.refl _ _) (seriesThetaMod_Q3_sum m)
  have hchain :=
    ((hpow.trans hdrop).trans (seriesThetaMod_sum_S_to_powSeries_mul_Q m 3)).trans hmulR
  exact hchain.trans (seriesThetaMod_powSeries_mul_expSeries strictMono_id (2 * m + 1))

/-- Exact-order generating-function equivalence for $R I(TG_{m,t})$ modulo $x^{2m+1}$:
$R I(TG_{m,t}) \asymp \sum_{k=0}^\infty 2^{(k + \lfloor k/2 \rfloor) t} x^k \pmod{x^{2m+1}}$. -/
theorem lemma_coeffTG (m : ℕ) :
    SeriesThetaMod (2 * m + 1)
      (polySeqToSeries fun t ↦ (tgTree m t).independencePolynomial.reverse)
      (mkSeries fun k t ↦ (2 : ℝ) ^ ((k + k / 2) * t)) := by
  have hrew : (polySeqToSeries fun t ↦ (tgTree m t).independencePolynomial.reverse) =
      fun t ↦
        polySeqToSeries (fun s ↦ (tTree 3 s).independencePolynomial.reverse ^ m *
          (Polynomial.X + 1)) t +
        polySeqToSeries (fun s ↦
          (starlikeTree s).independencePolynomial.reverse ^ (3 * m)) t := by
    funext t
    rw [← polySeqToSeries_add]
    congr 1
    funext s
    rw [reverse_independencePolynomial_tgTree, mul_comm (Polynomial.X + 1)]
  rw [hrew]
  have hnn1 : IsEventuallyNonnegSeries
      (polySeqToSeries fun t ↦
        (tTree 3 t).independencePolynomial.reverse ^ m * (Polynomial.X + 1)) := by
    have heq : (polySeqToSeries fun t ↦
          (tTree 3 t).independencePolynomial.reverse ^ m * (Polynomial.X + 1)) =
        fun t ↦ polySeqToSeries (fun s ↦ (tTree 3 s).independencePolynomial.reverse) t ^ m *
          (1 + PowerSeries.X) := by
      funext t
      rw [polySeqToSeries_mul, polySeqToSeries_pow, polySeqToSeries_add, polySeqToSeries_X,
        polySeqToSeries_one, add_comm]
    rw [heq]
    exact (isEventuallyNonnegSeries_reverse_tTree_three.pow m).mul
      (IsEventuallyNonnegSeries.one.add IsEventuallyNonnegSeries.X)
  have hnn2 : IsEventuallyNonnegSeries
      (polySeqToSeries fun t ↦ (starlikeTree t).independencePolynomial.reverse ^ (3 * m)) := by
    have heq : (polySeqToSeries fun t ↦
          (starlikeTree t).independencePolynomial.reverse ^ (3 * m)) =
        fun t ↦ polySeqToSeries (fun s ↦ (starlikeTree s).independencePolynomial.reverse) t ^
          (3 * m) :=
      funext fun t ↦ polySeqToSeries_pow _ (3 * m) t
    rw [heq]
    exact isEventuallyNonnegSeries_reverse_starlikeTree.pow (3 * m)
  have hsum := SeriesThetaMod.add hnn1 hnn2
    (isEventuallyNonnegSeries_expSeries fun k ↦ k + k / 2)
    (isEventuallyNonnegSeries_expSeries id)
    (lemma_comp_vii m) (lemma_comp_viii m)
  refine hsum.trans ?_
  rw [seriesThetaMod_iff]
  intro k _
  simp only [map_add, coeff_mkSeries]
  exact isTheta_add_right_of_isBigO
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (Filter.Eventually.of_forall fun _ ↦ by positivity)
    (isBigO_two_pow_of_le (Nat.le_add_right k (k / 2)))

/-- For every $m \in \mathbb{N}$ and every $k \le 2m$, the reflected independence coefficient
$c_k(m,t)$ of $TG_{m,t}$ satisfies $c_k(m,t) = \Theta(2^{(k + \lfloor k/2 \rfloor) t})$ as
$t \to \infty$. -/
theorem reflectedCoeff_isTheta (m : ℕ) {k : ℕ} (hk : k ≤ 2 * m) :
    (fun t ↦ (reflectedCoeff m t k : ℝ)) =Θ[atTop]
      fun t ↦ (2 : ℝ) ^ ((k + k / 2) * t) := by
  have h := (lemma_coeffTG m).coeff_isTheta (Nat.lt_succ_of_le hk)
  simpa only [coeff_polySeqToSeries, coeff_mkSeries, reflectedCoeff_def] using h

end Papers.arxiv_2511_00334
