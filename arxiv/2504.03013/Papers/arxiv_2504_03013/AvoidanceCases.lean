module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sela Fried, Toufik Mansour, Mark Shattuck,
   "Counting k-ary words by number of adjacency differences of a prescribed size",
   arXiv:2504.03013 (v1), https://arxiv.org/abs/2504.03013. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2504_03013.AvoidanceBijection
public import Papers.arxiv_2504_03013.AvoidanceCounts
public import Papers.arxiv_2504_03013.AvoidancePoly
public import Papers.arxiv_2504_03013.WordAscGF
public import Papers.arxiv_2504_03013.WordDefs

/-!
# Specific Avoidance Cases and Consequences of Theorem 3.3 (Section 3)

This module completes Section 3 of `main.tex` (`arXiv:2504.03013v1`),
re-exporting Corollary 3.1 (`AvoidanceCounts`), Proposition 3.2 (`AvoidanceBijection`), and
Theorem 3.3 and `\eqref{deseq}` (`AvoidancePoly`), and proving:
- Corollary 3.4: counts of words in $\mathcal{J}_n$ with no levels
  ($F_{n+3}$) and with no ascents ($\binom{n+2}{2}$);
- Corollary 3.5: total levels $(n - 1) F_{2n}$ and total ascents
  $\frac{2(n - 1) L_{2n} - 4 F_{2n - 2}}{5}$ across $\mathcal{J}_n$;
- the consequences of `\eqref{deseq}`: no-descent count $\binom{n+2}{2} - n + 1$ and total
  descents $\frac{(n - 1) L_{2n + 1} + 4 F_{2n - 2}}{5}$;
- the Remark inequality $\mathrm{tot}(\mathrm{lev}) > \mathrm{tot}(\mathrm{asc}) >
  \mathrm{tot}(\mathrm{des})$ for all $n \ge 5$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_03013

open scoped Polynomial PowerSeries

/-! ## Private power-series and arithmetic helpers -/

private theorem eq_of_mul_eq_one' {R : Type*} [CommRing R] {P F G : R⟦X⟧}
    (hF : P * F = 1) (hG : P * G = 1) : F = G := by
  calc
    F = 1 * F := (one_mul F).symm
    _ = (G * P) * F := by rw [mul_comm G P, hG]
    _ = G * (P * F) := mul_assoc G P F
    _ = G := by rw [hF, mul_one]

private theorem eq_of_mul_eq' {R : Type*} [CommRing R] {P U F G : R⟦X⟧}
    (hU : U * P = 1) (hFG : P * F = P * G) : F = G := by
  calc
    F = (U * P) * F := by rw [hU, one_mul]
    _ = U * (P * F) := mul_assoc U P F
    _ = U * (P * G) := by rw [hFG]
    _ = (U * P) * G := (mul_assoc U P G).symm
    _ = G := by rw [hU, one_mul]

private theorem coeff_X_pow_mul_eq {R : Type*} [CommSemiring R] (m n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ m * f) =
      if m ≤ n then PowerSeries.coeff (n - m) f else 0 := by
  induction m generalizing n with
  | zero => simp
  | succ r ih =>
    cases n with
    | zero =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp
    | succ t =>
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, ih t]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem coeff_C_mul_X_pow_mul {R : Type*} [CommSemiring R] (c : R) (m n : ℕ) (f : R⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ m * f) =
      if m ≤ n then c * PowerSeries.coeff (n - m) f else 0 := by
  rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_pow_mul_eq]
  split_ifs <;> simp

private theorem one_add_X_unit {R : Type*} [CommRing R] :
    PowerSeries.mk (fun n ↦ (-1 : R) ^ n) * (1 + PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [mul_add, mul_one, mul_comm _ PowerSeries.X, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), pow_succ']
    ring

private theorem one_sub_X_unit {R : Type*} [CommRing R] :
    PowerSeries.mk (fun _ ↦ (1 : R)) * (1 - PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [mul_sub, mul_one, mul_comm _ PowerSeries.X, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    ring

private theorem sum_subtype_eq_filter' {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (f : α → R) :
    (∑ x : { a : α // P a }, f x.1) = ∑ a ∈ Finset.univ.filter P, f a := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ by simp) f]

private theorem two_mul_choose_two_add_two (k : ℕ) :
    2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
  have h := Nat.choose_two_right (k + 2)
  have hsub : k + 2 - 1 = k + 1 := by omega
  have h2 : 2 ∣ (k + 2) * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    · exact ⟨(2 * t + 3) * (t + 1), by ring⟩
  rw [h, hsub]
  exact Nat.mul_div_cancel' h2

private theorem sum_avoids13_zero_stat {n : ℕ} (stat : Word 3 n → ℕ) :
    (∑ w : { w : Word 3 n // Avoids13 w }, (0 : ℤ) ^ stat w.1) =
      ((Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ stat w = 0)).card : ℤ) := by
  rw [sum_subtype_eq_filter' (@Avoids13 n) (fun w ↦ (0 : ℤ) ^ stat w),
    Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h1 : Avoids13 w
  · cases stat w <;> simp [h1]
  · simp [h1]

/-! ## Corollary 3.4: no levels and no ascents -/

/-- Corollary 3.4, first part: for $n \ge 1$, there are $F_{n+3}$
members of $\mathcal{J}_n$ having no levels. -/
theorem card_avoids13_no_lev {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ levCount w = 0)).card =
      Nat.fib (n + 3) := by
  have hgf := jDenom_mul_jGenFun ℤ 0 1
  have hD : jDenom ℤ 0 1 = (1 + PowerSeries.X) * (1 - PowerSeries.X - PowerSeries.X ^ 2) := by
    rw [jDenom_def]
    simp
    ring
  have hN : (1 + PowerSeries.C (1 - (0 : ℤ)) * PowerSeries.X) ^ 3 =
      (1 + PowerSeries.X) * (1 + PowerSeries.X) ^ 2 := by
    simp
    ring
  rw [hD, hN, mul_assoc] at hgf
  have hred : (1 - PowerSeries.X - PowerSeries.X ^ 2) * jGenFun ℤ 0 1 =
      (1 + PowerSeries.X) ^ 2 :=
    eq_of_mul_eq' one_add_X_unit hgf
  have hrec : ∀ m, jPoly ℤ m 0 1 = if m = 0 then 1 else (Nat.fib (m + 3) : ℤ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind k ih =>
      have hc := congrArg (PowerSeries.coeff k) hred
      rw [sub_mul, sub_mul, one_mul, map_sub, map_sub, coeff_jGenFun,
        show PowerSeries.X * jGenFun ℤ 0 1 = PowerSeries.X ^ 1 * jGenFun ℤ 0 1 by rw [pow_one],
        coeff_X_pow_mul_eq, coeff_X_pow_mul_eq,
        show (1 + PowerSeries.X : ℤ⟦X⟧) ^ 2 =
          1 + PowerSeries.C (2 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2 by simp; ring,
        map_add, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow] at hc
      match k with
      | 0 => simp
      | 1 =>
        simp only [Nat.one_ne_zero, ↓reduceIte, le_refl, Nat.sub_self, coeff_jGenFun, jPoly_zero,
          Nat.not_ofNat_le_one, sub_zero, mul_one, zero_add] at hc ⊢
        have hf4 : Nat.fib (1 + 3) = 3 := by decide
        rw [hf4]
        omega
      | 2 =>
        have h1 : jPoly ℤ 1 0 1 = 3 := by
          have := ih 1 (by omega)
          have hf4 : Nat.fib (1 + 3) = 3 := by decide
          simpa [hf4] using this
        simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.one_le_ofNat, Nat.reduceSub,
          coeff_jGenFun, h1, le_refl, Nat.sub_self, jPoly_zero, mul_zero, zero_add,
          Nat.reduceEqDiff] at hc ⊢
        have hf5 : Nat.fib (2 + 3) = 5 := by decide
        rw [hf5]
        omega
      | r + 3 =>
        have h1 : jPoly ℤ (r + 2) 0 1 = (Nat.fib (r + 5) : ℤ) := by
          simpa using ih (r + 2) (by omega)
        have h2 : jPoly ℤ (r + 1) 0 1 = (Nat.fib (r + 4) : ℤ) := by
          simpa using ih (r + 1) (by omega)
        have hne0 : r + 3 ≠ 0 := by omega
        have hne1 : r + 3 ≠ 1 := by omega
        have hne2 : r + 3 ≠ 2 := by omega
        simp only [hne0, hne1, hne2, ↓reduceIte, show 1 ≤ r + 3 by omega, show 2 ≤ r + 3 by omega,
          show r + 3 - 1 = r + 2 by omega, show r + 3 - 2 = r + 1 by omega, coeff_jGenFun, h1, h2,
          mul_zero, add_zero] at hc ⊢
        have hfib : Nat.fib (r + 6) = Nat.fib (r + 4) + Nat.fib (r + 5) := Nat.fib_add_two
        have hfibZ : (Nat.fib (r + 6) : ℤ) = (Nat.fib (r + 4) : ℤ) + (Nat.fib (r + 5) : ℤ) := by
          exact_mod_cast hfib
        linear_combination hc - hfibZ
  have hval : jPoly ℤ n 0 1 = (Nat.fib (n + 3) : ℤ) := by
    have := hrec n
    rw [ite_eq_right_iff.mpr (by omega)] at this
    exact this
  have hcard : jPoly ℤ n 0 1 =
      ((Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ levCount w = 0)).card : ℤ) := by
    simpa [jPoly_def] using sum_avoids13_zero_stat (n := n) levCount
  rw [hcard] at hval
  exact Int.ofNat.inj hval

private theorem one_sub_X_cube_mul_choose (R : Type*) [CommRing R] :
    (1 - PowerSeries.X) ^ 3 * PowerSeries.mk (fun n ↦ (((n + 2).choose 2 : ℕ) : R)) = 1 := by
  have hexp : (1 - PowerSeries.X : R⟦X⟧) ^ 3 =
      1 - PowerSeries.C (3 : R) * PowerSeries.X ^ 1 +
        PowerSeries.C (3 : R) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
    simp [pow_one, map_ofNat]
    ring
  rw [hexp]
  ext n
  rw [sub_mul, add_mul, sub_mul, one_mul, map_sub, map_add, map_sub, PowerSeries.coeff_mk,
    coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul, coeff_X_pow_mul_eq, PowerSeries.coeff_one]
  match n with
  | 0 => simp
  | 1 => simp
  | 2 =>
    have hc4 : (4 : ℕ).choose 2 = 6 := by decide
    simp [hc4]
    ring
  | m + 3 =>
    have hc : ∀ k : ℕ, 2 * ((k + 2).choose 2 : ℤ) = ((k : ℤ) + 2) * ((k : ℤ) + 1) := by
      intro k
      exact_mod_cast two_mul_choose_two_add_two k
    have hZ : (((m + 5).choose 2 : ℕ) : ℤ) - 3 * (((m + 4).choose 2 : ℕ) : ℤ) +
        3 * (((m + 3).choose 2 : ℕ) : ℤ) - (((m + 2).choose 2 : ℕ) : ℤ) = 0 := by
      have h0 := hc m
      have h1 := hc (m + 1)
      have h2 := hc (m + 2)
      have h3 := hc (m + 3)
      push_cast at h0 h1 h2 h3
      linarith
    have hR : (((m + 5).choose 2 : ℕ) : R) - 3 * (((m + 4).choose 2 : ℕ) : R) +
        3 * (((m + 3).choose 2 : ℕ) : R) - (((m + 2).choose 2 : ℕ) : R) = 0 := by
      have := congrArg (Int.cast (R := R)) hZ
      simpa using this
    simp only [show 1 ≤ m + 3 by omega, show 2 ≤ m + 3 by omega, Nat.le_add_left, ↓reduceIte,
      show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega, Nat.add_sub_cancel,
      PowerSeries.coeff_mk, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      show m + 3 + 2 = m + 5 by omega, show m + 2 + 2 = m + 4 by omega,
      show m + 1 + 2 = m + 3 by omega]
    exact hR

/-- Corollary 3.4, second part: for every $n$, there are $\binom{n+2}{2}$
members of $\mathcal{J}_n$ having no ascents. -/
theorem card_avoids13_no_asc (n : ℕ) :
    (Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ ascCount w = 0)).card =
      (n + 2).choose 2 := by
  have hgf := jDenom_mul_jGenFun ℤ 1 0
  have hD : jDenom ℤ 1 0 = (1 - PowerSeries.X) ^ 3 := by
    rw [jDenom_def]
    simp [map_ofNat]
    ring
  rw [hD] at hgf
  have hgf' : (1 - PowerSeries.X) ^ 3 * jGenFun ℤ 1 0 = 1 := by simpa using hgf
  have heq := eq_of_mul_eq_one' hgf' (one_sub_X_cube_mul_choose ℤ)
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  rw [coeff_jGenFun, PowerSeries.coeff_mk] at hcoeff
  have hcard : jPoly ℤ n 1 0 =
      ((Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ ascCount w = 0)).card : ℤ) := by
    simpa [jPoly_def] using sum_avoids13_zero_stat (n := n) ascCount
  rw [hcard] at hcoeff
  exact Int.ofNat.inj hcoeff

/-! ## Corollary 3.5: total levels and total ascents -/

/-- Total number of levels across all members of $\mathcal{J}_n$. -/
def totalJLev (n : ℕ) : ℕ :=
  ∑ w : { w : Word 3 n // Avoids13 w }, levCount w.1

theorem totalJLev_def (n : ℕ) :
    totalJLev n = ∑ w : { w : Word 3 n // Avoids13 w }, levCount w.1 :=
  (rfl)

/-- Total number of ascents across all members of $\mathcal{J}_n$. -/
def totalJAsc (n : ℕ) : ℕ :=
  ∑ w : { w : Word 3 n // Avoids13 w }, ascCount w.1

theorem totalJAsc_def (n : ℕ) :
    totalJAsc n = ∑ w : { w : Word 3 n // Avoids13 w }, ascCount w.1 :=
  (rfl)

/-- Total number of descents across all members of $\mathcal{J}_n$. -/
def totalJDes (n : ℕ) : ℕ :=
  ∑ w : { w : Word 3 n // Avoids13 w }, desCount w.1

theorem totalJDes_def (n : ℕ) :
    totalJDes n = ∑ w : { w : Word 3 n // Avoids13 w }, desCount w.1 :=
  (rfl)

private noncomputable def evalOneJ : (ℤ[X])⟦X⟧ →+* ℤ⟦X⟧ :=
  PowerSeries.map (Polynomial.evalRingHom (1 : ℤ))

private noncomputable def evalDerivOneJ (F : (ℤ[X])⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.eval 1 (Polynomial.derivative (PowerSeries.coeff n F))

private theorem evalDerivOneJ_add (F G : (ℤ[X])⟦X⟧) :
    evalDerivOneJ (F + G) = evalDerivOneJ F + evalDerivOneJ G := by
  ext n; simp [evalDerivOneJ]

private theorem evalDerivOneJ_sub (F G : (ℤ[X])⟦X⟧) :
    evalDerivOneJ (F - G) = evalDerivOneJ F - evalDerivOneJ G := by
  ext n; simp [evalDerivOneJ]

private theorem evalDerivOneJ_mul (F G : (ℤ[X])⟦X⟧) :
    evalDerivOneJ (F * G) = evalDerivOneJ F * evalOneJ G + evalOneJ F * evalDerivOneJ G := by
  ext n
  simp only [evalDerivOneJ, evalOneJ, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, map_sum, Polynomial.derivative_mul, ← Polynomial.coe_evalRingHom,
    map_mul, Finset.sum_add_distrib]

private theorem evalDerivOneJ_one : evalDerivOneJ (1 : (ℤ[X])⟦X⟧) = 0 := by
  ext n
  rw [evalDerivOneJ, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
  split_ifs <;> simp

private theorem evalDerivOneJ_X : evalDerivOneJ (PowerSeries.X : (ℤ[X])⟦X⟧) = 0 := by
  ext n
  rw [evalDerivOneJ, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  split_ifs <;> simp

private theorem evalDerivOneJ_C (p : ℤ[X]) :
    evalDerivOneJ (PowerSeries.C p) =
      PowerSeries.C (Polynomial.eval 1 (Polynomial.derivative p)) := by
  ext n
  cases n with
  | zero => simp [evalDerivOneJ]
  | succ m =>
    rw [evalDerivOneJ, PowerSeries.coeff_mk, PowerSeries.coeff_C, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
    simp

private theorem evalDerivOneJ_pow (F : (ℤ[X])⟦X⟧) (m : ℕ) :
    evalDerivOneJ (F ^ m) = (m : ℤ⟦X⟧) * evalOneJ F ^ (m - 1) * evalDerivOneJ F := by
  induction m with
  | zero => simp [evalDerivOneJ_one]
  | succ r ih =>
    rw [pow_succ, evalDerivOneJ_mul, ih, map_pow]
    cases r with
    | zero => simp
    | succ t =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (evalOneJ F) t]
      ring

private theorem evalOneJ_jGenFun_p :
    evalOneJ (jGenFun ℤ[X] Polynomial.X 1) = jGenFun ℤ 1 1 := by
  ext n
  rw [evalOneJ, PowerSeries.coeff_map, coeff_jGenFun, coeff_jGenFun, jPoly_def, jPoly_def, map_sum]
  simp

private theorem evalOneJ_jGenFun_q :
    evalOneJ (jGenFun ℤ[X] 1 Polynomial.X) = jGenFun ℤ 1 1 := by
  ext n
  rw [evalOneJ, PowerSeries.coeff_map, coeff_jGenFun, coeff_jGenFun, jPoly_def, jPoly_def, map_sum]
  simp

private theorem evalDerivOneJ_jGenFun_p :
    evalDerivOneJ (jGenFun ℤ[X] Polynomial.X 1) =
      PowerSeries.mk (fun n ↦ (totalJLev n : ℤ)) := by
  ext n
  rw [evalDerivOneJ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_jGenFun, jPoly_def,
    totalJLev_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [Polynomial.derivative_X_pow]

private theorem evalDerivOneJ_jGenFun_q :
    evalDerivOneJ (jGenFun ℤ[X] 1 Polynomial.X) =
      PowerSeries.mk (fun n ↦ (totalJAsc n : ℤ)) := by
  ext n
  rw [evalDerivOneJ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, coeff_jGenFun, jPoly_def,
    totalJAsc_def, map_sum, ← Polynomial.coe_evalRingHom, map_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp [Polynomial.derivative_X_pow]

private theorem totalJLev_genFun :
    (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
      PowerSeries.mk (fun n ↦ (totalJLev n : ℤ)) =
      PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 2 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 := by
  have h := congrArg evalDerivOneJ (jDenom_mul_jGenFun ℤ[X] Polynomial.X 1)
  rw [evalDerivOneJ_mul, evalOneJ_jGenFun_p, evalDerivOneJ_jGenFun_p] at h
  have hD1 : evalOneJ (jDenom ℤ[X] Polynomial.X 1) =
      1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [jDenom_def]
    simp [evalOneJ]
    ring
  have hDd : evalDerivOneJ (jDenom ℤ[X] Polynomial.X 1) =
      -PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3 := by
    rw [jDenom_def, evalDerivOneJ_add, evalDerivOneJ_add, evalDerivOneJ_sub, evalDerivOneJ_one,
      evalDerivOneJ_mul, evalDerivOneJ_C, evalDerivOneJ_X,
      evalDerivOneJ_mul, evalDerivOneJ_C, evalDerivOneJ_pow, evalDerivOneJ_X,
      evalDerivOneJ_mul, evalDerivOneJ_C, evalDerivOneJ_pow, evalDerivOneJ_X]
    have hd1 : Polynomial.eval (1 : ℤ) (Polynomial.derivative (3 * Polynomial.X)) = 3 := by
      simp [Polynomial.derivative_mul]
    have hd2 : Polynomial.eval (1 : ℤ) (Polynomial.derivative (3 * Polynomial.X ^ 2 - 2 * 1)) =
        6 := by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    have hd3 : Polynomial.eval (1 : ℤ)
        (Polynomial.derivative (2 * Polynomial.X * 1 - Polynomial.X ^ 3 - 1 ^ 2)) = -1 := by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    rw [hd1, hd2, hd3]
    simp [evalOneJ]
    ring
  have hNd :
      evalDerivOneJ ((1 + PowerSeries.C (1 - Polynomial.X) * PowerSeries.X : (ℤ[X])⟦X⟧) ^ 3) =
        -PowerSeries.C (3 : ℤ) * PowerSeries.X := by
    rw [evalDerivOneJ_pow, evalDerivOneJ_add, evalDerivOneJ_one, zero_add, evalDerivOneJ_mul,
      evalDerivOneJ_C, evalDerivOneJ_X]
    simp [evalOneJ, map_ofNat]
  rw [hD1, hDd, hNd] at h
  have hf1 := jGenFun_one_one ℤ
  have hcomb :
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
        PowerSeries.mk (fun n ↦ (totalJLev n : ℤ)) =
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) *
        (-PowerSeries.C (3 : ℤ) * PowerSeries.X) -
      (-PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3) := by
    linear_combination
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) * h -
      (-PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3) * hf1
  rw [hcomb]
  simp only [map_ofNat]
  ring

private theorem totalJAsc_genFun :
    (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
      PowerSeries.mk (fun n ↦ (totalJAsc n : ℤ)) =
      PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 := by
  have h := congrArg evalDerivOneJ (jDenom_mul_jGenFun ℤ[X] 1 Polynomial.X)
  rw [evalDerivOneJ_mul, evalOneJ_jGenFun_q, evalDerivOneJ_jGenFun_q] at h
  have hD1 : evalOneJ (jDenom ℤ[X] 1 Polynomial.X) =
      1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [jDenom_def]
    simp [evalOneJ]
    ring
  have hDd : evalDerivOneJ (jDenom ℤ[X] 1 Polynomial.X) =
      -PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 := by
    rw [jDenom_def, evalDerivOneJ_add, evalDerivOneJ_add, evalDerivOneJ_sub, evalDerivOneJ_one,
      evalDerivOneJ_mul, evalDerivOneJ_C, evalDerivOneJ_X,
      evalDerivOneJ_mul, evalDerivOneJ_C, evalDerivOneJ_pow, evalDerivOneJ_X,
      evalDerivOneJ_mul, evalDerivOneJ_C, evalDerivOneJ_pow, evalDerivOneJ_X]
    have hd1 : Polynomial.eval (1 : ℤ) (Polynomial.derivative (3 * (1 : ℤ[X]))) = 0 := by simp
    have hd2 : Polynomial.eval (1 : ℤ)
        (Polynomial.derivative (3 * (1 : ℤ[X]) ^ 2 - 2 * Polynomial.X)) = -2 := by
      simp [Polynomial.derivative_mul]
    have hd3 : Polynomial.eval (1 : ℤ)
        (Polynomial.derivative (2 * 1 * Polynomial.X - 1 ^ 3 - Polynomial.X ^ 2)) = 0 := by
      simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
    rw [hd1, hd2, hd3]
    simp [evalOneJ]
  have hNd :
      evalDerivOneJ ((1 + PowerSeries.C ((1 : ℤ[X]) - 1) * PowerSeries.X : (ℤ[X])⟦X⟧) ^ 3) =
        0 := by
    simp [evalDerivOneJ_one]
  rw [hD1, hDd, hNd] at h
  have hf1 := jGenFun_one_one ℤ
  have hcomb :
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
        PowerSeries.mk (fun n ↦ (totalJAsc n : ℤ)) =
      -(-PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2) := by
    linear_combination
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) * h -
      (-PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2) * hf1
  rw [hcomb]
  ring

private theorem fib_even_rec (m : ℕ) :
    (Nat.fib (2 * (m + 2)) : ℤ) =
      3 * (Nat.fib (2 * (m + 1)) : ℤ) - (Nat.fib (2 * m) : ℤ) := by
  have h1 : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := Nat.fib_add_two
  have h2 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := Nat.fib_add_two
  have h3 : Nat.fib (2 * m + 4) = Nat.fib (2 * m + 2) + Nat.fib (2 * m + 3) := Nat.fib_add_two
  have hN : Nat.fib (2 * (m + 2)) + Nat.fib (2 * m) = 3 * Nat.fib (2 * (m + 1)) := by
    rw [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
    omega
  have hZ : (Nat.fib (2 * (m + 2)) : ℤ) + (Nat.fib (2 * m) : ℤ) =
      3 * (Nat.fib (2 * (m + 1)) : ℤ) := by exact_mod_cast hN
  linarith

private theorem lucas_even_rec (m : ℕ) :
    (Nat.lucas (2 * (m + 2)) : ℤ) =
      3 * (Nat.lucas (2 * (m + 1)) : ℤ) - (Nat.lucas (2 * m) : ℤ) := by
  have h1 : Nat.lucas (2 * m + 2) = Nat.lucas (2 * m) + Nat.lucas (2 * m + 1) := Nat.lucas_add_two _
  have h2 : Nat.lucas (2 * m + 3) = Nat.lucas (2 * m + 1) + Nat.lucas (2 * m + 2) :=
    Nat.lucas_add_two _
  have h3 : Nat.lucas (2 * m + 4) = Nat.lucas (2 * m + 2) + Nat.lucas (2 * m + 3) :=
    Nat.lucas_add_two _
  have hN : Nat.lucas (2 * (m + 2)) + Nat.lucas (2 * m) = 3 * Nat.lucas (2 * (m + 1)) := by
    rw [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega]
    omega
  have hZ : (Nat.lucas (2 * (m + 2)) : ℤ) + (Nat.lucas (2 * m) : ℤ) =
      3 * (Nat.lucas (2 * (m + 1)) : ℤ) := by exact_mod_cast hN
  linarith

private theorem sq_rec_kill (f : ℕ → ℤ)
    (hf : ∀ m, f (m + 2) = 3 * f (m + 1) - f m) (m : ℕ) :
    f (m + 4) - 6 * f (m + 3) + 11 * f (m + 2) - 6 * f (m + 1) + f m = 0 := by
  have h0 := hf m
  have h1 := hf (m + 1)
  have h2 := hf (m + 2)
  linarith

private theorem sq_rec_kill_lin (f : ℕ → ℤ)
    (hf : ∀ m, f (m + 2) = 3 * f (m + 1) - f m) (m : ℕ) :
    ((m : ℤ) + 3) * f (m + 4) - 6 * ((m : ℤ) + 2) * f (m + 3) +
      11 * ((m : ℤ) + 1) * f (m + 2) - 6 * (m : ℤ) * f (m + 1) +
      ((m : ℤ) - 1) * f m = 0 := by
  have h0 := hf m
  have h1 := hf (m + 1)
  have h2 := hf (m + 2)
  linear_combination ((m : ℤ) + 3) * h2 - (3 * (m : ℤ) + 3) * h1 + ((m : ℤ) - 1) * h0

private theorem expand_one_sub_three_add_sq :
    (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2 : ℤ⟦X⟧) ^ 2 =
      1 - PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (11 : ℤ) * PowerSeries.X ^ 2 -
        PowerSeries.C (6 : ℤ) * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by
  simp [pow_one, map_ofNat]
  ring

/-- Corollary 3.5, first part: for $n \ge 1$, the total number of levels
in all members of $\mathcal{J}_n$ is $(n - 1) F_{2n}$. -/
theorem totalJLev_eq {n : ℕ} (hn : 1 ≤ n) :
    totalJLev n = (n - 1) * Nat.fib (2 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let G : ℤ⟦X⟧ := PowerSeries.mk fun m ↦ (((m - 1) * Nat.fib (2 * m) : ℕ) : ℤ)
  have hG : (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 * G =
      PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 2 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 := by
    rw [expand_one_sub_three_add_sq]
    ext k
    rw [add_mul, sub_mul, add_mul, sub_mul, one_mul, map_add, map_sub, map_add, map_sub,
      PowerSeries.coeff_mk, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul,
      coeff_X_pow_mul_eq, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    match k with
    | 0 => simp
    | 1 => simp [G]
    | 2 => simp [G, Nat.fib_add_two]
    | 3 => simp [G, Nat.fib_add_two]
    | k + 4 =>
      have hne2 : k + 4 ≠ 2 := by omega
      have hne3 : k + 4 ≠ 3 := by omega
      simp only [G, PowerSeries.coeff_mk, show 1 ≤ k + 4 by omega, show 2 ≤ k + 4 by omega,
        show 3 ≤ k + 4 by omega, Nat.le_add_left, hne2, hne3, ↓reduceIte, mul_zero, sub_zero,
        show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega, Nat.add_sub_cancel]
      cases k with
      | zero => simp [Nat.fib_add_two]
      | succ r =>
        have hkill := sq_rec_kill_lin (fun t ↦ (Nat.fib (2 * t) : ℤ)) fib_even_rec (r + 1)
        simp only [show r + 1 + 4 = r + 5 by omega, show r + 1 + 3 = r + 4 by omega,
          show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega,
          show r + 4 - 1 = r + 3 by omega, show r + 3 - 1 = r + 2 by omega,
          show r + 1 - 1 = r by omega] at hkill ⊢
        push_cast at hkill ⊢
        linear_combination hkill
  have hU : (jGenFun ℤ 1 1) ^ 2 *
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, jGenFun_one_one, one_pow]
  have heq := eq_of_mul_eq' hU (totalJLev_genFun.trans hG.symm)
  have hcoeff := congrArg (PowerSeries.coeff (m + 1)) heq
  simp only [G, PowerSeries.coeff_mk] at hcoeff
  exact Int.ofNat.inj hcoeff

/-- Corollary 3.5, second part (integer form): for $n \ge 1$,
$5 \cdot \mathrm{totalJAsc}(n) = 2(n - 1) L_{2n} - 4 F_{2n - 2}$. -/
theorem five_mul_totalJAsc_eq_int {n : ℕ} (hn : 1 ≤ n) :
    5 * (totalJAsc n : ℤ) =
      2 * ((n : ℤ) - 1) * (Nat.lucas (2 * n) : ℤ) - 4 * (Nat.fib (2 * n - 2) : ℤ) := by
  let b : ℕ → ℤ := fun m ↦
    if m = 0 then 0 else 2 * ((m : ℤ) - 1) * (Nat.lucas (2 * m) : ℤ) - 4 * (Nat.fib (2 * m - 2) : ℤ)
  let G : ℤ⟦X⟧ := PowerSeries.mk b
  have hG : (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 * G =
      PowerSeries.C (10 : ℤ) * PowerSeries.X ^ 2 := by
    rw [expand_one_sub_three_add_sq]
    ext k
    rw [add_mul, sub_mul, add_mul, sub_mul, one_mul, map_add, map_sub, map_add, map_sub,
      PowerSeries.coeff_mk, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul,
      coeff_X_pow_mul_eq, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    match k with
    | 0 => simp [b]
    | 1 => simp [G, b]
    | 2 => simp [G, b, Nat.fib_add_two]
    | 3 => simp [G, b, Nat.fib_add_two]
    | m + 4 =>
      have hne2 : m + 4 ≠ 2 := by omega
      simp only [G, PowerSeries.coeff_mk, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega,
        show 3 ≤ m + 4 by omega, Nat.le_add_left, hne2, ↓reduceIte, mul_zero,
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, Nat.add_sub_cancel]
      cases m with
      | zero => simp [b, Nat.fib_add_two]
      | succ r =>
        have hkl := sq_rec_kill_lin (fun t ↦ (Nat.lucas (2 * t) : ℤ)) lucas_even_rec (r + 1)
        have hkf := sq_rec_kill (fun t ↦ (Nat.fib (2 * t) : ℤ)) fib_even_rec r
        simp only [b, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          show r + 1 ≠ 0 by omega,
          show r + 1 + 4 = r + 5 by omega, show r + 1 + 3 = r + 4 by omega,
          show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega,
          show 2 * (r + 5) - 2 = 2 * (r + 4) by omega,
          show 2 * (r + 4) - 2 = 2 * (r + 3) by omega,
          show 2 * (r + 3) - 2 = 2 * (r + 2) by omega,
          show 2 * (r + 2) - 2 = 2 * (r + 1) by omega,
          show 2 * (r + 1) - 2 = 2 * r by omega] at hkl hkf ⊢
        push_cast at hkl hkf ⊢
        linear_combination 2 * hkl - 4 * hkf
  have h5 : (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 *
      PowerSeries.mk (fun m ↦ 5 * (totalJAsc m : ℤ)) =
      PowerSeries.C (10 : ℤ) * PowerSeries.X ^ 2 := by
    have hsc : PowerSeries.mk (fun m ↦ 5 * (totalJAsc m : ℤ)) =
        PowerSeries.C (5 : ℤ) * PowerSeries.mk (fun m ↦ (totalJAsc m : ℤ)) := by
      ext m; simp
    rw [hsc, ← mul_assoc, mul_comm _ (PowerSeries.C (5 : ℤ)), mul_assoc, totalJAsc_genFun]
    simp only [← mul_assoc, ← map_mul]
    norm_num
  have hU : (jGenFun ℤ 1 1) ^ 2 *
      (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X + PowerSeries.X ^ 2) ^ 2 = 1 := by
    rw [← mul_pow, mul_comm, jGenFun_one_one, one_pow]
  have heq := eq_of_mul_eq' hU (h5.trans hG.symm)
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  simp only [G, b, PowerSeries.coeff_mk, show n ≠ 0 by omega, ↓reduceIte] at hcoeff
  exact hcoeff

/-- Corollary 3.5, second part (natural number form): for $n \ge 1$,
$5 \cdot \mathrm{totalJAsc}(n) = 2(n - 1) L_{2n} - 4 F_{2n - 2}$. -/
theorem five_mul_totalJAsc_eq {n : ℕ} (hn : 1 ≤ n) :
    5 * totalJAsc n = 2 * (n - 1) * Nat.lucas (2 * n) - 4 * Nat.fib (2 * n - 2) := by
  have hZ := five_mul_totalJAsc_eq_int hn
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [← hsub] at hZ
  have hZ' : ((5 * totalJAsc n + 4 * Nat.fib (2 * n - 2) : ℕ) : ℤ) =
      ((2 * (n - 1) * Nat.lucas (2 * n) : ℕ) : ℤ) := by
    push_cast
    linarith
  have hN : 5 * totalJAsc n + 4 * Nat.fib (2 * n - 2) = 2 * (n - 1) * Nat.lucas (2 * n) :=
    Int.ofNat.inj hZ'
  omega

/-- Corollary 3.5, second part (field division form): for $n \ge 1$ over
any field of characteristic zero,
$\mathrm{totalJAsc}(n) = \frac{2(n - 1) L_{2n} - 4 F_{2n - 2}}{5}$. -/
theorem totalJAsc_eq_field {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (totalJAsc n : K) =
      (2 * ((n : K) - 1) * (Nat.lucas (2 * n) : K) - 4 * (Nat.fib (2 * n - 2) : K)) / 5 := by
  have hZ := five_mul_totalJAsc_eq_int hn
  have hK : 5 * (totalJAsc n : K) =
      2 * ((n : K) - 1) * (Nat.lucas (2 * n) : K) - 4 * (Nat.fib (2 * n - 2) : K) := by
    exact_mod_cast hZ
  have h5 : (5 : K) ≠ 0 := by norm_num
  rw [eq_div_iff h5]
  linear_combination hK

/-! ## Consequences of `\eqref{deseq}` and the Remark inequality -/

/-- No-descent count from `\eqref{deseq}` at $p = 1, q = 0$: for $n \ge 1$, there are
$\binom{n+2}{2} - n + 1$ weakly increasing members of $\mathcal{J}_n$. -/
theorem card_avoids13_no_des {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ desCount w = 0)).card =
      (n + 2).choose 2 - n + 1 := by
  have hgf := jLevDesDenom_mul_jLevDesGenFun_sub_one ℤ 1 0
  have hD : jLevDesDenom ℤ 1 0 = (1 - PowerSeries.X) ^ 3 := by
    rw [jLevDesDenom_def]
    simp [map_ofNat]
    ring
  have hN :
      PowerSeries.C (3 : ℤ) * PowerSeries.X +
        PowerSeries.C (3 * (0 : ℤ) - 6 * 1 + 2) * PowerSeries.X ^ 2 +
        PowerSeries.C (3 * (1 : ℤ) ^ 2 + 0 ^ 2 - 3 * 1 * 0 - 2 * 1 + 1) * PowerSeries.X ^ 3 =
      PowerSeries.C (3 : ℤ) * PowerSeries.X - PowerSeries.C (4 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 := by
    norm_num
    ring
  rw [hD, hN] at hgf
  let c : ℕ → ℤ := fun m ↦ if m = 0 then 0 else (((m + 2).choose 2 : ℕ) : ℤ) - (m : ℤ) + 1
  have hc_gf : (1 - PowerSeries.X) ^ 3 * PowerSeries.mk c =
      PowerSeries.C (3 : ℤ) * PowerSeries.X - PowerSeries.C (4 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 := by
    have hexp : (1 - PowerSeries.X : ℤ⟦X⟧) ^ 3 =
        1 - PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 1 +
          PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 := by
      simp [pow_one, map_ofNat]; ring
    rw [hexp]
    ext k
    rw [sub_mul, add_mul, sub_mul, one_mul, map_sub, map_add, map_sub, PowerSeries.coeff_mk,
      coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow_mul, coeff_X_pow_mul_eq,
      map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    match k with
    | 0 => simp [c]
    | 1 => simp [c]
    | 2 =>
      have hc4 : (4 : ℕ).choose 2 = 6 := by decide
      simp [c, hc4]
    | 3 =>
      have hc4 : (4 : ℕ).choose 2 = 6 := by decide
      have hc5 : (5 : ℕ).choose 2 = 10 := by decide
      simp [c, hc4, hc5]
    | m + 4 =>
      have hquad : ∀ t : ℕ, 2 * (((t + 2).choose 2 : ℕ) : ℤ) = ((t : ℤ) + 2) * ((t : ℤ) + 1) := by
        intro t
        exact_mod_cast two_mul_choose_two_add_two t
      have h0 := hquad (m + 1)
      have h1 := hquad (m + 2)
      have h2 := hquad (m + 3)
      have h3 := hquad (m + 4)
      push_cast at h0 h1 h2 h3
      simp only [c, show 1 ≤ m + 4 by omega, show 2 ≤ m + 4 by omega, show 3 ≤ m + 4 by omega,
        show m + 4 ≠ 0 by omega, show m + 4 ≠ 1 by omega, show m + 4 ≠ 2 by omega,
        show m + 4 ≠ 3 by omega, ↓reduceIte, mul_zero, sub_zero, add_zero,
        show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
        show m + 4 - 3 = m + 1 by omega, show m + 3 ≠ 0 by omega, show m + 2 ≠ 0 by omega,
        show m + 1 ≠ 0 by omega, PowerSeries.coeff_mk]
      push_cast
      linarith
  have hU : PowerSeries.mk (fun _ ↦ (1 : ℤ)) ^ 3 * (1 - PowerSeries.X) ^ 3 = 1 := by
    rw [← mul_pow, one_sub_X_unit, one_pow]
  have heq := eq_of_mul_eq' hU (hgf.trans hc_gf.symm)
  have hcoeff := congrArg (PowerSeries.coeff n) heq
  rw [map_sub, coeff_jLevDesGenFun, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (by omega), sub_zero, PowerSeries.coeff_mk] at hcoeff
  simp only [c, show n ≠ 0 by omega, ↓reduceIte] at hcoeff
  have hcard : jLevDesPoly ℤ n 1 0 =
      ((Finset.univ.filter (fun w : Word 3 n ↦ Avoids13 w ∧ desCount w = 0)).card : ℤ) := by
    simpa [jLevDesPoly_def] using sum_avoids13_zero_stat (n := n) desCount
  rw [hcard] at hcoeff
  have hle : n ≤ (n + 2).choose 2 := by
    have heq2 := two_mul_choose_two_add_two n
    nlinarith
  omega

/-- Total descents in $\mathcal{J}_n$ (natural number form): for $n \ge 1$,
$5 \cdot \mathrm{totalJDes}(n) = (n - 1) L_{2n+1} + 4 F_{2n - 2}$. -/
theorem five_mul_totalJDes_eq {n : ℕ} (hn : 1 ≤ n) :
    5 * totalJDes n = (n - 1) * Nat.lucas (2 * n + 1) + 4 * Nat.fib (2 * n - 2) := by
  have hsum : totalJLev n + totalJAsc n + totalJDes n = (n - 1) * Nat.fib (2 * n + 2) := by
    rw [totalJLev_def, totalJAsc_def, totalJDes_def, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    calc
      ∑ w : { w : Word 3 n // Avoids13 w }, (levCount w.1 + ascCount w.1 + desCount w.1)
          = ∑ _w : { w : Word 3 n // Avoids13 w }, (n - 1) :=
            Finset.sum_congr rfl fun w _ ↦ levCount_add_ascCount_add_desCount hn w.1
      _ = (n - 1) * Nat.fib (2 * n + 2) := by
            rw [Finset.sum_const, Finset.card_univ, card_avoids13, smul_eq_mul, mul_comm]
  have hlev := totalJLev_eq hn
  have hasc := five_mul_totalJAsc_eq_int hn
  have hL2n : Nat.lucas (2 * n) = Nat.fib (2 * n - 1) + Nat.fib (2 * n + 1) := by
    have := Nat.lucas_succ_eq_fib_add_fib_add_two (2 * n - 1)
    have h1 : 2 * n - 1 + 1 = 2 * n := by omega
    have h2 : 2 * n - 1 + 2 = 2 * n + 1 := by omega
    rw [h1, h2] at this
    exact this
  have hL2n1 : Nat.lucas (2 * n + 1) = Nat.fib (2 * n) + Nat.fib (2 * n + 2) :=
    Nat.lucas_succ_eq_fib_add_fib_add_two (2 * n)
  have hF2n1 : Nat.fib (2 * n + 1) = Nat.fib (2 * n - 1) + Nat.fib (2 * n) := by
    have := Nat.fib_add_two (n := 2 * n - 1)
    have h1 : 2 * n - 1 + 2 = 2 * n + 1 := by omega
    have h2 : 2 * n - 1 + 1 = 2 * n := by omega
    rw [h1, h2] at this
    exact this
  have hF2n2 : Nat.fib (2 * n + 2) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
  have hrel : 5 * Nat.fib (2 * n + 2) = 5 * Nat.fib (2 * n) + 2 * Nat.lucas (2 * n) +
      Nat.lucas (2 * n + 1) := by
    omega
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hsumZ : (totalJLev n : ℤ) + (totalJAsc n : ℤ) + (totalJDes n : ℤ) =
      ((n : ℤ) - 1) * (Nat.fib (2 * n + 2) : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hsum
    simp only [Nat.cast_add, Nat.cast_mul, hsub] at this
    exact this
  have hlevZ : (totalJLev n : ℤ) = ((n : ℤ) - 1) * (Nat.fib (2 * n) : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hlev
    simp only [Nat.cast_mul, hsub] at this
    exact this
  have hrelZ : 5 * (Nat.fib (2 * n + 2) : ℤ) = 5 * (Nat.fib (2 * n) : ℤ) +
      2 * (Nat.lucas (2 * n) : ℤ) + (Nat.lucas (2 * n + 1) : ℤ) := by
    exact_mod_cast hrel
  have hdesZ : 5 * (totalJDes n : ℤ) =
      ((n : ℤ) - 1) * (Nat.lucas (2 * n + 1) : ℤ) + 4 * (Nat.fib (2 * n - 2) : ℤ) := by
    linear_combination 5 * hsumZ - 5 * hlevZ - hasc + ((n : ℤ) - 1) * hrelZ
  rw [← hsub] at hdesZ
  exact_mod_cast hdesZ

/-- Total descents in $\mathcal{J}_n$ (field division form): for $n \ge 1$ over any field of
characteristic zero,
$\mathrm{totalJDes}(n) = \frac{(n - 1) L_{2n+1} + 4 F_{2n - 2}}{5}$. -/
theorem totalJDes_eq_field {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 1 ≤ n) :
    (totalJDes n : K) =
      (((n : K) - 1) * (Nat.lucas (2 * n + 1) : K) + 4 * (Nat.fib (2 * n - 2) : K)) / 5 := by
  have hN := five_mul_totalJDes_eq hn
  have hK : 5 * (totalJDes n : K) =
      ((n : K) - 1) * (Nat.lucas (2 * n + 1) : K) + 4 * (Nat.fib (2 * n - 2) : K) := by
    have hsub : ((n - 1 : ℕ) : K) = (n : K) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    have := congrArg (Nat.cast (R := K)) hN
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hsub] at this
    exact this
  have h5 : (5 : K) ≠ 0 := by norm_num
  rw [eq_div_iff h5]
  linear_combination hK

/-- Remark at the end of Subsection 3.1: for $n \ge 5$,
$\mathrm{tot}(\mathrm{lev}) > \mathrm{tot}(\mathrm{asc}) > \mathrm{tot}(\mathrm{des})$
over all members of $\mathcal{J}_n$. -/
theorem totalJ_lev_gt_asc_gt_des {n : ℕ} (hn : 5 ≤ n) :
    totalJLev n > totalJAsc n ∧ totalJAsc n > totalJDes n := by
  have hn1 : 1 ≤ n := by omega
  have hlev := totalJLev_eq hn1
  have hasc := five_mul_totalJAsc_eq_int hn1
  have hdes := five_mul_totalJDes_eq hn1
  set k : ℕ := 2 * n - 5
  have hk_pos : 1 ≤ Nat.fib k := Nat.fib_pos.mpr (by omega)
  have hk1_pos : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have h2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  have h5 : Nat.fib (k + 5) = Nat.fib (k + 3) + Nat.fib (k + 4) := Nat.fib_add_two
  have h6 : Nat.fib (k + 6) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
  have h7 : Nat.fib (k + 7) = Nat.fib (k + 5) + Nat.fib (k + 6) := Nat.fib_add_two
  have hL2n : Nat.lucas (2 * n) = Nat.fib (k + 4) + Nat.fib (k + 6) := by
    have := Nat.lucas_succ_eq_fib_add_fib_add_two (k + 4)
    have heq1 : k + 4 + 1 = 2 * n := by omega
    have heq2 : k + 4 + 2 = k + 6 := by omega
    rw [heq1, heq2] at this
    exact this
  have hL2n1 : Nat.lucas (2 * n + 1) = Nat.fib (k + 5) + Nat.fib (k + 7) := by
    have := Nat.lucas_succ_eq_fib_add_fib_add_two (k + 5)
    have heq1 : k + 5 + 1 = 2 * n + 1 := by omega
    have heq2 : k + 5 + 2 = k + 7 := by omega
    rw [heq1, heq2] at this
    exact this
  have hf2n : Nat.fib (2 * n) = Nat.fib (k + 5) := by congr 1; omega
  have hf2n2 : Nat.fib (2 * n - 2) = Nat.fib (k + 3) := by congr 1; omega
  rw [hf2n] at hlev
  rw [hL2n, hf2n2] at hasc
  rw [hL2n1, hf2n2] at hdes
  have hnZ : (4 : ℤ) ≤ (n : ℤ) - 1 := by omega
  have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hlevZ : 5 * (totalJLev n : ℤ) = 5 * ((n : ℤ) - 1) * (Nat.fib (k + 5) : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hlev
    simp only [Nat.cast_mul, hsub] at this
    linarith
  have hdesZ : 5 * (totalJDes n : ℤ) =
      ((n : ℤ) - 1) * ((Nat.fib (k + 5) : ℤ) + (Nat.fib (k + 7) : ℤ)) +
        4 * (Nat.fib (k + 3) : ℤ) := by
    have := congrArg (Nat.cast (R := ℤ)) hdes
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, hsub] at this
    exact this
  have hascZ : 5 * (totalJAsc n : ℤ) =
      2 * ((n : ℤ) - 1) * ((Nat.fib (k + 4) : ℤ) + (Nat.fib (k + 6) : ℤ)) -
        4 * (Nat.fib (k + 3) : ℤ) := by
    simpa [Nat.cast_add] using hasc
  have h1 : 5 * (totalJAsc n : ℤ) < 5 * (totalJLev n : ℤ) := by
    nlinarith
  have h2 : 5 * (totalJDes n : ℤ) < 5 * (totalJAsc n : ℤ) := by
    nlinarith
  exact ⟨by omega, by omega⟩

end Papers.arxiv_2504_03013
