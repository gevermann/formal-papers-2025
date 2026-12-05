module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Altizio, "Zeros of Stern polynomials in the complex plane", arXiv:2511.03847 (v1),
https://arxiv.org/abs/2511.03847. Original paper copyright (c) 2025 David Altizio, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.NumberTheory.ContinuedFractions.SternDiatomic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Stern Polynomials: Definitions, Recurrences, and Continued Fractions

Sections 1 and 2 of David Altizio, *Zeros of Stern polynomials in the complex plane*
(`arXiv:2511.03847v1`), together with the shared geometric regions and continued-fraction ratios
from Section 3.

## Main declarations (in `namespace Papers.arxiv_2511_03847`)

* `Papers.arxiv_2511_03847.sternPoly`: Stern polynomials $S_n(\lambda)$ over any semiring `R`,
  plus Table 1 (`sternPoly_one` through `sternPoly_sixteen`).
* `Papers.arxiv_2511_03847.oddRootSet`,
  `Papers.arxiv_2511_03847.DilcherRootLocationConjecture`,
  `Papers.arxiv_2511_03847.half_max_lt_norm_sternPoly_odd`,
  `Papers.arxiv_2511_03847.one_fourth_lt_norm_of_mem_oddRootSet`: the odd Stern root set
  $\mathcal{S}$, the Dilcher–Kidwai–Tomkins conjecture, and Gawron's disk bound $|z| > 1/4$ on
  $\mathcal{S}$.
* `Papers.arxiv_2511_03847.sternGeom`, `Papers.arxiv_2511_03847.sternGeomPoly`,
  `Papers.arxiv_2511_03847.upperHalfSet`, `Papers.arxiv_2511_03847.lowerHalfSet`,
  `Papers.arxiv_2511_03847.riemannInv`, `Papers.arxiv_2511_03847.extInvSet`,
  `Papers.arxiv_2511_03847.complexInvSet`, `Papers.arxiv_2511_03847.sternDisk`,
  `Papers.arxiv_2511_03847.parabolaValueSet`,
  `Papers.arxiv_2511_03847.parabolaElementSet`, `Papers.arxiv_2511_03847.sternParabola`,
  `Papers.arxiv_2511_03847.sternRatio`, `Papers.arxiv_2511_03847.sternRatioSet`: finite
  geometric sums $(\lambda)_n$, auxiliary half-plane slices, Riemann-sphere inversion,
  $\mathcal{B} = \overline{B}_1[2]$, $V_\alpha$, $E_\alpha$, $E = E_{\pi/12}$, and $z_{a,b}$.
* `Papers.arxiv_2511_03847.sternPoly_two_pow_mul_add`,
  `Papers.arxiv_2511_03847.sternPoly_two_pow_add_sub_two_pow_add_one`,
  `Papers.arxiv_2511_03847.sternBracket`,
  `Papers.arxiv_2511_03847.sternPoly_sternBracket_cons_cons`: Schinzel's dyadic recursion, the
  bracket $[[a_1, \dots, a_t]]$, its surjectivity onto odd integers, and the three-term Stern
  recursion.
* `Papers.arxiv_2511_03847.finGenContFrac`,
  `Papers.arxiv_2511_03847.sternContFracPairs`,
  `Papers.arxiv_2511_03847.eval_sternPoly_sternBracket_div_eq_finGenContFrac`,
  `Papers.arxiv_2511_03847.ratFunc_sternPoly_sternBracket_div_eq_finGenContFrac`:
  Reznick–Schinzel continued fraction representation over any field and unconditionally in
  `RatFunc K`.

## Source correspondence

* `\label{eqn:stern-seq}`, `\label{table:stern-16}`: `Nat.fusc`,
  `Papers.arxiv_2511_03847.sternPoly`,
  `Papers.arxiv_2511_03847.sternPoly_one`–`Papers.arxiv_2511_03847.sternPoly_sixteen`.
* `\label{thm:gawron-generalization}`,
  `\label{conj:location-roots}`:
  `Papers.arxiv_2511_03847.one_fourth_lt_norm_of_mem_oddRootSet`,
  `Papers.arxiv_2511_03847.half_max_lt_norm_sternPoly_odd`,
  `Papers.arxiv_2511_03847.DilcherRootLocationConjecture`.
* `\label{sec:prelims}`, `\label{thm:criterion-nonzero}`:
  `Papers.arxiv_2511_03847.sternGeom`, `Papers.arxiv_2511_03847.sternDisk`,
  `Papers.arxiv_2511_03847.parabolaValueSet`,
  `Papers.arxiv_2511_03847.parabolaElementSet`,
  `Papers.arxiv_2511_03847.sternParabola`, `Papers.arxiv_2511_03847.sternRatio`,
  `Papers.arxiv_2511_03847.sternRatioSet`.
* `\label{prop:basic-patterns}`,
  `\label{cor:special-case-stern}`:
  `Papers.arxiv_2511_03847.eval_zero_sternPoly_of_even`,
  `Papers.arxiv_2511_03847.eval_zero_sternPoly_of_odd`,
  `Papers.arxiv_2511_03847.eval_one_sternPoly`,
  `Papers.arxiv_2511_03847.eval_two_sternPoly`, `Papers.arxiv_2511_03847.sternPoly_two_pow`,
  `Papers.arxiv_2511_03847.sternPoly_two_pow_sub_one`,
  `Papers.arxiv_2511_03847.sternPoly_two_pow_mul_add`,
  `Papers.arxiv_2511_03847.sternPoly_two_pow_add_sub_two_pow_add_one`.
* `\label{eqn:bracket-def}`,
  `\label{thm:stern-cont-frac}`: `Papers.arxiv_2511_03847.sternBracket`,
  `Papers.arxiv_2511_03847.cast_sternBracket_eq_sum`,
  `Papers.arxiv_2511_03847.cast_sternBracket_append_singleton`,
  `Papers.arxiv_2511_03847.exists_sternBracket_of_odd`,
  `Papers.arxiv_2511_03847.exists_sternBracket_two_le_length_of_odd`,
  `Papers.arxiv_2511_03847.sternPoly_sternBracket_pair`,
  `Papers.arxiv_2511_03847.sternPoly_sternBracket_cons_cons`,
  `Papers.arxiv_2511_03847.eval_sternPoly_sternBracket_div_eq_finGenContFrac`,
  `Papers.arxiv_2511_03847.ratFunc_sternPoly_sternBracket_div_eq_finGenContFrac`.

## Formalization notes

None in Sections 1 and 2.
-/

@[expose] public section

namespace Papers.arxiv_2511_03847

open Polynomial

@[elab_as_elim]
private lemma nat_dyadic_ind {P : ℕ → Prop} (h0 : P 0) (h1 : P 1)
    (heven : ∀ m, m ≠ 0 → P m → P (2 * m))
    (hodd : ∀ m, m ≠ 0 → P m → P (m + 1) → P (2 * m + 1)) (n : ℕ) : P n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · simpa using h0
      · exact heven (m + 1) (by omega) (ih (m + 1) (by omega))
    · rcases m with _ | m
      · simpa using h1
      · exact hodd (m + 1) (by omega) (ih (m + 1) (by omega)) (ih (m + 2) (by omega))

/-! ### 1. Stern polynomials and Table 1 -/

/-- The Klavžar–Milutinović–Petr Stern polynomial sequence $S_n(\lambda) \in R[X]$ over a semiring
`R`, defined by $S_0(\lambda) = 0$, $S_1(\lambda) = 1$, $S_{2n}(\lambda) = \lambda S_n(\lambda)$,
and $S_{2n+1}(\lambda) = S_n(\lambda) + S_{n+1}(\lambda)$. -/
noncomputable def sternPoly (R : Type*) [Semiring R] : ℕ → Polynomial R
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then X * sternPoly R ((n + 2) / 2)
    else sternPoly R ((n + 2) / 2) + sternPoly R ((n + 2) / 2 + 1)
termination_by n => n

theorem sternPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    sternPoly R n =
      if n = 0 then 0 else if n = 1 then 1
      else if n % 2 = 0 then X * sternPoly R (n / 2)
      else sternPoly R (n / 2) + sternPoly R (n / 2 + 1) := by
  rcases n with _ | _ | m
  · simp [sternPoly]
  · simp [sternPoly]
  · rw [sternPoly]
    have h0 : m + 1 + 1 ≠ 0 := by omega
    have h1 : m + 1 + 1 ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]

section SternPoly

variable {R : Type*} [Semiring R]

@[simp, grind =] theorem sternPoly_zero : sternPoly R 0 = 0 := by simp [sternPoly]
@[simp, grind =] theorem sternPoly_one : sternPoly R 1 = 1 := by simp [sternPoly]

/-- Even-index recurrence $S_{2n}(\lambda) = \lambda S_n(\lambda)$. -/
@[simp, grind =]
theorem sternPoly_two_mul (n : ℕ) : sternPoly R (2 * n) = X * sternPoly R n := by
  rcases n with _ | k
  · simp
  · have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    have hmod : (2 * k + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    rw [h2, sternPoly]; simp [hmod, hdiv]

/-- Odd-index recurrence $S_{2n+1}(\lambda) = S_n(\lambda) + S_{n+1}(\lambda)$. -/
@[simp, grind =]
theorem sternPoly_two_mul_add_one (n : ℕ) :
    sternPoly R (2 * n + 1) = sternPoly R n + sternPoly R (n + 1) := by
  rcases n with _ | k
  · simp
  · have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    rw [h2, sternPoly]; simp [hdiv]

/-- Ring homomorphisms commute with `sternPoly`: $(S_n).map\,f = S_n$. -/
@[simp, grind =]
theorem map_sternPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    map f (sternPoly R n) = sternPoly S n :=
  nat_dyadic_ind (by simp) (by simp)
    (fun m _ ih ↦ by rw [sternPoly_two_mul, sternPoly_two_mul, Polynomial.map_mul, map_X, ih])
    (fun m _ ih₁ ih₂ ↦ by
      rw [sternPoly_two_mul_add_one, sternPoly_two_mul_add_one, Polynomial.map_add, ih₁, ih₂]) n

private lemma eval_mul_of_map_natCast (x : R) (p q : Polynomial ℕ) :
    eval x (map (Nat.castRingHom R) (p * q)) =
      eval x (map (Nat.castRingHom R) p) * eval x (map (Nat.castRingHom R) q) := by
  rw [eval_map, eval_map, eval_map]
  exact (eval₂RingHom' (Nat.castRingHom R) x (Nat.cast_commute · x)).map_mul p q

/-- Pointwise even-index recurrence $S_{2n}(x) = x S_n(x)$ over any semiring `R`. -/
@[grind =]
theorem eval_sternPoly_two_mul (x : R) (n : ℕ) :
    eval x (sternPoly R (2 * n)) = x * eval x (sternPoly R n) := by
  rw [sternPoly_two_mul, ← map_sternPoly (Nat.castRingHom R) n, ← map_X (Nat.castRingHom R),
    ← Polynomial.map_mul, eval_mul_of_map_natCast]; simp

/-- Pointwise odd-index recurrence $S_{2n+1}(x) = S_n(x) + S_{n+1}(x)$ over any semiring `R`. -/
@[grind =]
theorem eval_sternPoly_two_mul_add_one (x : R) (n : ℕ) :
    eval x (sternPoly R (2 * n + 1)) = eval x (sternPoly R n) + eval x (sternPoly R (n + 1)) := by
  rw [sternPoly_two_mul_add_one, eval_add]

private lemma map_eval_sternPoly {S : Type*} [Semiring S] (f : R →+* S) (x : R) (n : ℕ) :
    f (eval x (sternPoly R n)) = eval (f x) (sternPoly S n) :=
  nat_dyadic_ind (by simp) (by simp)
    (fun m _ ih ↦ by rw [eval_sternPoly_two_mul, eval_sternPoly_two_mul, _root_.map_mul, ih])
    (fun m _ ih₁ ih₂ ↦ by
      rw [eval_sternPoly_two_mul_add_one, eval_sternPoly_two_mul_add_one, _root_.map_add, ih₁, ih₂])
    n

@[simp, grind =]
theorem aeval_sternPoly_int {A : Type*} [Semiring A] [Algebra ℤ A] (x : A) (n : ℕ) :
    aeval x (sternPoly ℤ n) = eval x (sternPoly A n) := by
  rw [← map_sternPoly (algebraMap ℤ A) n, eval_map_algebraMap]

/-- For even $n$, the constant coefficient of $S_n(\lambda)$ is $0$. -/
theorem coeff_zero_sternPoly_of_even {n : ℕ} (hn : Even n) : (sternPoly R n).coeff 0 = 0 := by
  rcases hn with ⟨m, rfl⟩; rw [← two_mul, sternPoly_two_mul, coeff_X_mul_zero]

/-- For odd $n$, the constant coefficient of $S_n(\lambda)$ is $1$. -/
theorem coeff_zero_sternPoly_of_odd {n : ℕ} (hn : Odd n) : (sternPoly R n).coeff 0 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases hn with ⟨m, rfl⟩
    rcases m with _ | m
    · simp
    · rw [sternPoly_two_mul_add_one, coeff_add]
      rcases Nat.even_or_odd (m + 1) with hm | hm
      · rw [coeff_zero_sternPoly_of_even hm, ih (m + 1 + 1) (by omega) hm.add_one, zero_add]
      · rw [ih (m + 1) (by omega) hm, coeff_zero_sternPoly_of_even hm.add_one, add_zero]

/-- Over any nontrivial semiring `R`, $S_n(\lambda) \neq 0$ whenever $n \neq 0$. -/
theorem sternPoly_ne_zero [Nontrivial R] {n : ℕ} (hn : n ≠ 0) : sternPoly R n ≠ 0 := by
  revert hn
  refine nat_dyadic_ind (fun h ↦ absurd rfl h) (by simp)
    (fun m hm ih _ ↦ ?_) (fun m _ _ _ _ hzero ↦ ?_) n
  · rw [sternPoly_two_mul]
    exact fun hmul ↦ ih hm (by
      ext k
      simpa [coeff_X_mul] using congrArg (fun p ↦ p.coeff (k + 1)) hmul)
  · have hc := congrArg (fun p ↦ p.coeff 0) hzero
    rw [coeff_zero_sternPoly_of_odd ⟨m, rfl⟩, coeff_zero] at hc
    exact one_ne_zero hc

/-- Every coefficient of $S_n \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_sternPoly_int_nonneg (n k : ℕ) : 0 ≤ (sternPoly ℤ n).coeff k := by
  rw [← map_sternPoly (Nat.castRingHom ℤ) n, coeff_map, Nat.coe_castRingHom]
  exact Nat.cast_nonneg _

/-! #### Table 1: $S_1(\lambda)$ through $S_{16}(\lambda)$ -/

/-- Explicit Stern polynomial $S_2(\lambda) = \lambda$ over any semiring `R`. -/
@[simp, grind =] theorem sternPoly_two : sternPoly R 2 = X := by
  simpa using sternPoly_two_mul (R := R) 1
/-- Explicit Stern polynomial $S_3(\lambda) = 1 + \lambda$ over any semiring `R`. -/
@[simp, grind =] theorem sternPoly_three : sternPoly R 3 = 1 + X := by
  simpa using sternPoly_two_mul_add_one (R := R) 1
/-- Explicit Stern polynomial $S_4(\lambda) = \lambda^2$ over any semiring `R`. -/
theorem sternPoly_four : sternPoly R 4 = X ^ 2 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, sternPoly_two_mul, sternPoly_two, sq]
/-- Explicit Stern polynomial $S_5(\lambda) = 1 + 2\lambda$ over any semiring `R`. -/
theorem sternPoly_five : sternPoly R 5 = 1 + 2 * X := by
  rw [← map_sternPoly (Nat.castRingHom R) 5, show (5 : ℕ) = 2 * 2 + 1 by rfl,
    sternPoly_two_mul_add_one, sternPoly_two, sternPoly_three,
    show (X : Polynomial ℕ) + (1 + X) = 1 + 2 * X by ring]; simp
/-- Explicit Stern polynomial $S_6(\lambda) = \lambda + \lambda^2$ over any semiring `R`. -/
theorem sternPoly_six : sternPoly R 6 = X + X ^ 2 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, sternPoly_two_mul, sternPoly_three, mul_add, mul_one, sq]
/-- Explicit Stern polynomial $S_7(\lambda) = 1 + \lambda + \lambda^2$ over any semiring `R`. -/
theorem sternPoly_seven : sternPoly R 7 = 1 + X + X ^ 2 := by
  rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, sternPoly_two_mul_add_one, sternPoly_three, sternPoly_four]
/-- Explicit Stern polynomial $S_8(\lambda) = \lambda^3$ over any semiring `R`. -/
theorem sternPoly_eight : sternPoly R 8 = X ^ 3 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, sternPoly_two_mul, sternPoly_four, ← pow_succ']
/-- Explicit Stern polynomial $S_9(\lambda) = 1 + 2\lambda + \lambda^2$ over any semiring `R`. -/
theorem sternPoly_nine : sternPoly R 9 = 1 + 2 * X + X ^ 2 := by
  rw [show (9 : ℕ) = 2 * 4 + 1 by rfl, sternPoly_two_mul_add_one, sternPoly_four, sternPoly_five,
    add_comm]
/-- Explicit Stern polynomial $S_{10}(\lambda) = \lambda + 2\lambda^2$ over any semiring `R`. -/
theorem sternPoly_ten : sternPoly R 10 = X + 2 * X ^ 2 := by
  rw [← map_sternPoly (Nat.castRingHom R) 10, show (10 : ℕ) = 2 * 5 by rfl, sternPoly_two_mul,
    sternPoly_five, show (X : Polynomial ℕ) * (1 + 2 * X) = X + 2 * X ^ 2 by ring]; simp
/-- Explicit Stern polynomial $S_{11}(\lambda) = 1 + 3\lambda + \lambda^2$ over any semiring `R`. -/
theorem sternPoly_eleven : sternPoly R 11 = 1 + 3 * X + X ^ 2 := by
  rw [← map_sternPoly (Nat.castRingHom R) 11, show (11 : ℕ) = 2 * 5 + 1 by rfl,
    sternPoly_two_mul_add_one, sternPoly_five, sternPoly_six,
    show (1 + 2 * (X : Polynomial ℕ)) + (X + X ^ 2) = 1 + 3 * X + X ^ 2 by ring]; simp
/-- Explicit Stern polynomial $S_{12}(\lambda) = \lambda^2 + \lambda^3$ over any semiring `R`. -/
theorem sternPoly_twelve : sternPoly R 12 = X ^ 2 + X ^ 3 := by
  rw [show (12 : ℕ) = 2 * 6 by rfl, sternPoly_two_mul, sternPoly_six, mul_add, ← sq, ← pow_succ']
/-- Explicit Stern polynomial $S_{13}(\lambda) = 1 + 2\lambda + 2\lambda^2$ over any semiring `R`.
-/
theorem sternPoly_thirteen : sternPoly R 13 = 1 + 2 * X + 2 * X ^ 2 := by
  rw [← map_sternPoly (Nat.castRingHom R) 13, show (13 : ℕ) = 2 * 6 + 1 by rfl,
    sternPoly_two_mul_add_one, sternPoly_six, sternPoly_seven,
    show ((X : Polynomial ℕ) + X ^ 2) + (1 + X + X ^ 2) = 1 + 2 * X + 2 * X ^ 2 by ring]; simp
/-- Explicit Stern polynomial $S_{14}(\lambda) = \lambda + \lambda^2 + \lambda^3$ over any semiring
`R`. -/
theorem sternPoly_fourteen : sternPoly R 14 = X + X ^ 2 + X ^ 3 := by
  rw [← map_sternPoly (Nat.castRingHom R) 14, show (14 : ℕ) = 2 * 7 by rfl, sternPoly_two_mul,
    sternPoly_seven, show (X : Polynomial ℕ) * (1 + X + X ^ 2) = X + X ^ 2 + X ^ 3 by ring]; simp
/-- Explicit Stern polynomial $S_{15}(\lambda) = 1 + \lambda + \lambda^2 + \lambda^3$ over any
semiring `R`. -/
theorem sternPoly_fifteen : sternPoly R 15 = 1 + X + X ^ 2 + X ^ 3 := by
  rw [show (15 : ℕ) = 2 * 7 + 1 by rfl, sternPoly_two_mul_add_one, sternPoly_seven, sternPoly_eight]
/-- Explicit Stern polynomial $S_{16}(\lambda) = \lambda^4$ over any semiring `R`. -/
theorem sternPoly_sixteen : sternPoly R 16 = X ^ 4 := by
  rw [show (16 : ℕ) = 2 * 8 by rfl, sternPoly_two_mul, sternPoly_eight, ← pow_succ']

end SternPoly

/-! ### 2. Odd root set $\mathcal{S}$, Dilcher's conjecture, and Theorem 1 -/

section OddRootSet

/-- Over any semiring `R`, $S_n(0) = 0$ whenever $n$ is even. -/
theorem eval_zero_sternPoly_of_even {R : Type*} [Semiring R] {n : ℕ} (hn : Even n) :
    eval 0 (sternPoly R n) = 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_sternPoly_of_even hn]

/-- Over any semiring `R`, $S_n(0) = 1$ whenever $n$ is odd. -/
theorem eval_zero_sternPoly_of_odd {R : Type*} [Semiring R] {n : ℕ} (hn : Odd n) :
    eval 0 (sternPoly R n) = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_sternPoly_of_odd hn]

@[simp, grind =]
theorem eval_star_sternPoly (z : ℂ) (n : ℕ) :
    eval (starRingEnd ℂ z) (sternPoly ℂ n) = starRingEnd ℂ (eval z (sternPoly ℂ n)) :=
  (map_eval_sternPoly (starRingEnd ℂ) z n).symm

/-- The odd Stern root set $\mathcal{S} = \{z \in \mathbb{C} : S_n(z) = 0 \text{ for odd } n\}$. -/
def oddRootSet : Set ℂ := {z : ℂ | ∃ n : ℕ, Odd n ∧ eval z (sternPoly ℂ n) = 0}
theorem oddRootSet_def : oddRootSet = {z : ℂ | ∃ n : ℕ, Odd n ∧ eval z (sternPoly ℂ n) = 0} := rfl
@[simp, grind =] theorem mem_oddRootSet_iff {z : ℂ} :
    z ∈ oddRootSet ↔ ∃ n : ℕ, Odd n ∧ eval z (sternPoly ℂ n) = 0 := Iff.rfl

/-- The odd Stern root set $\mathcal{S}$ is invariant under complex conjugation. -/
theorem star_mem_oddRootSet {z : ℂ} (hz : z ∈ oddRootSet) : starRingEnd ℂ z ∈ oddRootSet := by
  rcases mem_oddRootSet_iff.mp hz with ⟨n, hn, hroot⟩
  exact mem_oddRootSet_iff.mpr ⟨n, hn, by rw [eval_star_sternPoly, hroot, _root_.map_zero]⟩

/-- Zero is never in $\mathcal{S}$ because $S_n(0) = 1$ for odd $n$. -/
theorem zero_notMem_oddRootSet : (0 : ℂ) ∉ oddRootSet := fun h0 ↦ by
  rcases mem_oddRootSet_iff.mp h0 with ⟨n, hn, hroot⟩
  exact one_ne_zero ((eval_zero_sternPoly_of_odd hn).symm.trans hroot)

/-- Every zero $z$ of $S_n$ ($n \neq 0$) lies in $\mathcal{S}$ or satisfies $\mathrm{Even}(n)$ and
$z = 0$. -/
theorem mem_oddRootSet_or_eq_zero_of_eval_eq_zero {n : ℕ} (hn : n ≠ 0) {z : ℂ}
    (hz : eval z (sternPoly ℂ n) = 0) : z ∈ oddRootSet ∨ (Even n ∧ z = 0) := by
  revert hn hz
  refine nat_dyadic_ind (fun h _ ↦ absurd rfl h)
    (fun _ hz ↦ Or.inl (mem_oddRootSet_iff.mpr ⟨1, odd_one, hz⟩))
    (fun m hm ih _ hz ↦ ?_)
    (fun m _ _ _ _ hz ↦ Or.inl (mem_oddRootSet_iff.mpr ⟨2 * m + 1, ⟨m, rfl⟩, hz⟩)) n
  rw [eval_sternPoly_two_mul] at hz
  exact (mul_eq_zero.mp hz).elim (fun hz0 ↦ Or.inr ⟨⟨m, by omega⟩, hz0⟩) fun hm0 ↦
    (ih hm hm0).imp id fun ⟨_, hz0⟩ ↦ ⟨⟨m, by omega⟩, hz0⟩

/-- Conjecture of Dilcher, Kidwai, and Tomkins (2017): every $z \in \mathcal{S}$ satisfies
$\mathrm{Re}(z) < 1$. -/
def DilcherRootLocationConjecture : Prop := ∀ z ∈ oddRootSet, z.re < 1
theorem dilcherRootLocationConjecture_def :
    DilcherRootLocationConjecture = ∀ z ∈ oddRootSet, z.re < 1 := rfl
@[simp] theorem dilcherRootLocationConjecture_iff :
    DilcherRootLocationConjecture ↔ ∀ z ∈ oddRootSet, z.re < 1 := Iff.rfl

private lemma half_max_lt_norm_add_of_lt {u v : ℂ} (h : ‖u‖ < 1 / 2 * ‖v‖) :
    0 < 1 / 2 * max ‖u‖ ‖v‖ ∧ 1 / 2 * max ‖u‖ ‖v‖ < ‖u + v‖ := by
  have hv : 0 < ‖v‖ := by linarith [norm_nonneg u]
  have htri : ‖v‖ ≤ ‖u + v‖ + ‖u‖ := by
    have hsub := norm_sub_le (u + v) u; rwa [add_sub_cancel_left] at hsub
  rw [max_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- Stronger inductive lower bound inside $|z| \le 1/4$: for every $n \ge 1$,
$0 < \frac{1}{2} \max\{|S_n(z)|, |S_{n+1}(z)|\} < |S_{2n+1}(z)|$. -/
theorem half_max_lt_norm_sternPoly_odd {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) {n : ℕ} (hn : 1 ≤ n) :
    0 < 1 / 2 * max ‖eval z (sternPoly ℂ n)‖ ‖eval z (sternPoly ℂ (n + 1))‖ ∧
      1 / 2 * max ‖eval z (sternPoly ℂ n)‖ ‖eval z (sternPoly ℂ (n + 1))‖ <
        ‖eval z (sternPoly ℂ (2 * n + 1))‖ := by
  revert hn
  refine nat_dyadic_ind (fun h ↦ by omega) (fun _ ↦ ?_) (fun k hk ih _ ↦ ?_)
    (fun k hk ih _ _ ↦ ?_) n
  · have hmax : max ‖eval z (sternPoly ℂ 1)‖ ‖eval z (sternPoly ℂ 2)‖ = 1 := by
      simp only [sternPoly_one, eval_one, norm_one, sternPoly_two, eval_X]
      exact max_eq_left (by linarith)
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + z‖ + ‖z‖ := by
      have hsub := norm_sub_le ((1 : ℂ) + z) z; rwa [add_sub_cancel_right, norm_one] at hsub
    change 0 < 1 / 2 * max ‖eval z (sternPoly ℂ 1)‖ ‖eval z (sternPoly ℂ 2)‖ ∧
      1 / 2 * max ‖eval z (sternPoly ℂ 1)‖ ‖eval z (sternPoly ℂ 2)‖ < ‖eval z (sternPoly ℂ 3)‖
    rw [hmax, sternPoly_three, eval_add, eval_one, eval_X]; exact ⟨by norm_num, by linarith⟩
  · obtain ⟨_, hih⟩ := ih (by omega)
    have hbk : ‖eval z (sternPoly ℂ k)‖ < 2 * ‖eval z (sternPoly ℂ (2 * k + 1))‖ := by
      linarith [le_max_left ‖eval z (sternPoly ℂ k)‖ ‖eval z (sternPoly ℂ (k + 1))‖]
    have hb2k : ‖eval z (sternPoly ℂ (2 * k))‖ < 1 / 2 * ‖eval z (sternPoly ℂ (2 * k + 1))‖ := by
      rw [eval_sternPoly_two_mul, norm_mul]
      linarith [mul_le_mul_of_nonneg_right hz (norm_nonneg (eval z (sternPoly ℂ k)))]
    rw [eval_sternPoly_two_mul_add_one z (2 * k)]; exact half_max_lt_norm_add_of_lt hb2k
  · obtain ⟨_, hih⟩ := ih (by omega)
    have hbk1 : ‖eval z (sternPoly ℂ (k + 1))‖ < 2 * ‖eval z (sternPoly ℂ (2 * k + 1))‖ := by
      linarith [le_max_right ‖eval z (sternPoly ℂ k)‖ ‖eval z (sternPoly ℂ (k + 1))‖]
    have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    have hnext : ‖eval z (sternPoly ℂ (2 * k + 1 + 1))‖ <
        1 / 2 * ‖eval z (sternPoly ℂ (2 * k + 1))‖ := by
      rw [hsucc, eval_sternPoly_two_mul, norm_mul]
      linarith [mul_le_mul_of_nonneg_right hz (norm_nonneg (eval z (sternPoly ℂ (k + 1))))]
    obtain ⟨hp, hlt⟩ := half_max_lt_norm_add_of_lt hnext
    rw [max_comm] at hp hlt
    rw [eval_sternPoly_two_mul_add_one z (2 * k + 1), add_comm (eval z (sternPoly ℂ (2 * k + 1)))]
    exact ⟨hp, hlt⟩

/-- Gawron's complex disk bound: every root $z \in \mathcal{S}$ of an odd Stern polynomial satisfies
$|z| > 1/4$. -/
theorem one_fourth_lt_norm_of_mem_oddRootSet {z : ℂ} (hz : z ∈ oddRootSet) : 1 / 4 < ‖z‖ := by
  by_contra hle; push Not at hle
  rcases mem_oddRootSet_iff.mp hz with ⟨m, ⟨k, rfl⟩, hroot⟩
  rcases k with _ | k
  · simp at hroot
  · obtain ⟨hpos, hlt⟩ := half_max_lt_norm_sternPoly_odd hle (n := k + 1) (by omega)
    rw [hroot, norm_zero] at hlt; linarith

end OddRootSet

/-! ### 3. Finite geometric sums, complex regions, and Stern continued-fraction ratios -/

noncomputable section SharedRegions

/-- Finite geometric sum $(\lambda)_n = \sum_{k=0}^{n-1} \lambda^k$ over a semiring `R`. -/
def sternGeom (R : Type*) [Semiring R] (x : R) (n : ℕ) : R := ∑ k ∈ Finset.range n, x ^ k
/-- Polynomial finite geometric sum $(\lambda)_n = \sum_{k=0}^{n-1} X^k \in R[X]$. -/
def sternGeomPoly (R : Type*) [Semiring R] (n : ℕ) : Polynomial R := ∑ k ∈ Finset.range n, X ^ k

theorem sternGeom_def (R : Type*) [Semiring R] (x : R) (n : ℕ) :
    sternGeom R x n = ∑ k ∈ Finset.range n, x ^ k := rfl
theorem sternGeomPoly_def (R : Type*) [Semiring R] (n : ℕ) :
    sternGeomPoly R n = ∑ k ∈ Finset.range n, X ^ k := rfl

section GeomSemiring

variable {R : Type*} [Semiring R]

@[simp, grind =] theorem sternGeom_zero (x : R) : sternGeom R x 0 = 0 := by simp [sternGeom_def]
@[simp, grind =] theorem sternGeom_one (x : R) : sternGeom R x 1 = 1 := by simp [sternGeom_def]
@[simp, grind =] theorem sternGeom_one_left (n : ℕ) : sternGeom R 1 n = n := by simp [sternGeom_def]
@[simp, grind =] theorem sternGeomPoly_zero : sternGeomPoly R 0 = 0 := by simp [sternGeomPoly_def]
@[simp, grind =] theorem sternGeomPoly_one : sternGeomPoly R 1 = 1 := by simp [sternGeomPoly_def]

/-- Right-step recurrence $(x)_{n+1} = (x)_n + x^n$. -/
theorem sternGeom_succ (x : R) (n : ℕ) : sternGeom R x (n + 1) = sternGeom R x n + x ^ n := by
  rw [sternGeom_def, sternGeom_def, Finset.sum_range_succ]

/-- Left-step Horner recurrence $(x)_{n+1} = 1 + x (x)_n$. -/
theorem sternGeom_succ' (x : R) (n : ℕ) : sternGeom R x (n + 1) = 1 + x * sternGeom R x n := by
  rw [sternGeom_def, sternGeom_def, Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  simp [pow_succ']

/-- Evaluation at $0$: $(0)_n = 1$ for every $n \neq 0$. -/
theorem sternGeom_zero_left {n : ℕ} (hn : n ≠ 0) : sternGeom R 0 n = 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨m, rfl⟩; rw [sternGeom_succ', zero_mul, add_zero]

/-- Right-step recurrence for `sternGeomPoly`: $(\lambda)_{n+1} = (\lambda)_n + X^n$. -/
theorem sternGeomPoly_succ (n : ℕ) : sternGeomPoly R (n + 1) = sternGeomPoly R n + X ^ n := by
  rw [sternGeomPoly_def, sternGeomPoly_def, Finset.sum_range_succ]

@[simp, grind =]
theorem eval_sternGeomPoly (x : R) (n : ℕ) : eval x (sternGeomPoly R n) = sternGeom R x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sternGeomPoly_succ, sternGeom_succ, eval_add, ih, eval_X_pow]

@[simp, grind =]
theorem map_sternGeomPoly {S : Type*} [Semiring S] (f : R →+* S) (n : ℕ) :
    map f (sternGeomPoly R n) = sternGeomPoly S n := by
  rw [sternGeomPoly_def, sternGeomPoly_def, Polynomial.map_sum]; simp

end GeomSemiring

/-- Telescoping product $(x - 1) (x)_n = x^n - 1$ over any ring `R`. -/
theorem mul_sub_one_sternGeom {R : Type*} [Ring R] (x : R) (n : ℕ) :
    (x - 1) * sternGeom R x n = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sternGeom_succ, mul_add, ih, sub_mul, one_mul, pow_succ']; abel

/-- Right telescoping product $(x)_n (x - 1) = x^n - 1$ over any ring `R`. -/
theorem sternGeom_mul_sub_one {R : Type*} [Ring R] (x : R) (n : ℕ) :
    sternGeom R x n * (x - 1) = x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sternGeom_succ, add_mul, ih, mul_sub, mul_one, pow_succ]; abel

/-- Closed-form geometric sum $(x)_n = (x^n - 1) / (x - 1)$ over any field when $x \neq 1$. -/
theorem sternGeom_eq_div {K : Type*} [Field K] {x : K} (hx : x ≠ 1) (n : ℕ) :
    sternGeom K x n = (x ^ n - 1) / (x - 1) := by
  rw [eq_div_iff (sub_ne_zero.mpr hx), sternGeom_mul_sub_one]

@[simp, grind =] theorem star_sternGeom (z : ℂ) (n : ℕ) :
    starRingEnd ℂ (sternGeom ℂ z n) = sternGeom ℂ (starRingEnd ℂ z) n := by
  rw [sternGeom_def, sternGeom_def, _root_.map_sum]; simp

/-- Upper half-plane slice $S^+ = S \cap \{w \in \mathbb{C} : \mathrm{Im}(w) \ge 0\}$. -/
def upperHalfSet (S : Set ℂ) : Set ℂ := {w ∈ S | 0 ≤ w.im}
/-- Lower half-plane slice $S^- = S \cap \{w \in \mathbb{C} : \mathrm{Im}(w) \le 0\}$. -/
def lowerHalfSet (S : Set ℂ) : Set ℂ := {w ∈ S | w.im ≤ 0}

theorem upperHalfSet_def (S : Set ℂ) : upperHalfSet S = {w ∈ S | 0 ≤ w.im} := rfl
theorem lowerHalfSet_def (S : Set ℂ) : lowerHalfSet S = {w ∈ S | w.im ≤ 0} := rfl
@[simp, grind =] theorem mem_upperHalfSet_iff {S : Set ℂ} {w : ℂ} :
    w ∈ upperHalfSet S ↔ w ∈ S ∧ 0 ≤ w.im := Iff.rfl
@[simp, grind =] theorem mem_lowerHalfSet_iff {S : Set ℂ} {w : ℂ} :
    w ∈ lowerHalfSet S ↔ w ∈ S ∧ w.im ≤ 0 := Iff.rfl

/-- Every subset $S \subseteq \mathbb{C}$ satisfies $S^+ \cup S^- = S$. -/
theorem upperHalfSet_union_lowerHalfSet (S : Set ℂ) : upperHalfSet S ∪ lowerHalfSet S = S := by
  ext w; simp only [Set.mem_union, mem_upperHalfSet_iff, mem_lowerHalfSet_iff]
  exact ⟨by rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw,
    fun hw ↦ (le_total 0 w.im).imp (⟨hw, ·⟩) (⟨hw, ·⟩)⟩

/-- Reciprocal involution $w \mapsto w^{-1}$ on $\hat{\mathbb{C}} = \mathrm{OnePoint}\,\mathbb{C}$,
exchanging $\infty$ and $0$. -/
def riemannInv (p : OnePoint ℂ) : OnePoint ℂ :=
  p.elim ((0 : ℂ) : OnePoint ℂ)
    (fun z : ℂ ↦ if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ))

theorem riemannInv_def (p : OnePoint ℂ) :
    riemannInv p = p.elim ((0 : ℂ) : OnePoint ℂ)
      (fun z : ℂ ↦ if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)) := rfl
@[simp, grind =]
theorem riemannInv_infty : riemannInv OnePoint.infty = ((0 : ℂ) : OnePoint ℂ) := rfl
@[simp, grind =]
theorem riemannInv_zero : riemannInv ((0 : ℂ) : OnePoint ℂ) = OnePoint.infty := by
  change (if (0 : ℂ) = 0 then OnePoint.infty else (((0 : ℂ)⁻¹ : ℂ) : OnePoint ℂ)) = OnePoint.infty
  simp

/-- On finite nonzero points $z \in \mathbb{C}^\times$, `riemannInv` agrees with inversion. -/
theorem riemannInv_coe_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    riemannInv (z : OnePoint ℂ) = ((z⁻¹ : ℂ) : OnePoint ℂ) := by
  change (if z = 0 then OnePoint.infty else ((z⁻¹ : ℂ) : OnePoint ℂ)) = ((z⁻¹ : ℂ) : OnePoint ℂ)
  simp [hz]

/-- Riemann-sphere inversion is an involution on $\hat{\mathbb{C}}$. -/
@[simp, grind =]
theorem riemannInv_involutive (p : OnePoint ℂ) : riemannInv (riemannInv p) = p := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · subst hz; simp
    · rw [riemannInv_coe_of_ne_zero hz, riemannInv_coe_of_ne_zero (inv_ne_zero hz), inv_inv]

/-- Elementwise reciprocal $U^{-1} = \{w^{-1} : w \in U\} \subseteq \hat{\mathbb{C}}$. -/
def extInvSet (U : Set (OnePoint ℂ)) : Set (OnePoint ℂ) := riemannInv '' U
theorem extInvSet_def (U : Set (OnePoint ℂ)) : extInvSet U = riemannInv '' U := rfl
@[simp, grind =] theorem mem_extInvSet_iff {U : Set (OnePoint ℂ)} {p : OnePoint ℂ} :
    p ∈ extInvSet U ↔ riemannInv p ∈ U := by
  rw [extInvSet_def, Set.mem_image]
  exact ⟨by rintro ⟨q, hq, rfl⟩; simpa using hq,
    fun hp ↦ ⟨riemannInv p, hp, riemannInv_involutive p⟩⟩

/-- Elementwise complex reciprocal $S^{-1} = \{w^{-1} : w \in S\} \subseteq \mathbb{C}$. -/
def complexInvSet (S : Set ℂ) : Set ℂ := Inv.inv '' S
theorem complexInvSet_def (S : Set ℂ) : complexInvSet S = Inv.inv '' S := rfl
@[simp, grind =] theorem mem_complexInvSet_iff {S : Set ℂ} {w : ℂ} :
    w ∈ complexInvSet S ↔ w⁻¹ ∈ S := by
  rw [complexInvSet_def, Set.mem_image]
  exact ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hw ↦ ⟨w⁻¹, hw, inv_inv w⟩⟩

/-- The closed disk $\mathcal{B} = \overline{B}_1[2] = \{w \in \mathbb{C} : |w - 2| \le 1\}$. -/
def sternDisk : Set ℂ := Metric.closedBall (2 : ℂ) 1
theorem sternDisk_def : sternDisk = Metric.closedBall (2 : ℂ) 1 := rfl
@[simp, grind =] theorem mem_sternDisk_iff {z : ℂ} : z ∈ sternDisk ↔ ‖z - 2‖ ≤ 1 := by
  rw [sternDisk_def, Metric.mem_closedBall, dist_eq_norm]

/-- Every $z \in \mathcal{B}$ satisfies $1 \le \mathrm{Re}(z)$. -/
theorem one_le_re_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) : 1 ≤ z.re := by
  have hre := (Complex.abs_re_le_norm (z - 2)).trans (mem_sternDisk_iff.mp hz)
  rw [Complex.sub_re, Complex.re_ofNat] at hre; linarith [(abs_le.mp hre).1]
/-- Every $z \in \mathcal{B}$ satisfies $\mathrm{Re}(z) \le 3$. -/
theorem re_le_three_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) : z.re ≤ 3 := by
  have hre := (Complex.abs_re_le_norm (z - 2)).trans (mem_sternDisk_iff.mp hz)
  rw [Complex.sub_re, Complex.re_ofNat] at hre; linarith [(abs_le.mp hre).2]
/-- Every $z \in \mathcal{B}$ satisfies $1 \le |z|$. -/
theorem one_le_norm_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) : 1 ≤ ‖z‖ :=
  ((one_le_re_of_mem_sternDisk hz).trans (le_abs_self z.re)).trans (Complex.abs_re_le_norm z)
/-- Every $z \in \mathcal{B}$ satisfies $|z| \le 3$. -/
theorem norm_le_three_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) : ‖z‖ ≤ 3 := by
  have htri : ‖z‖ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := by simpa using norm_add_le (z - 2) (2 : ℂ)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  linarith [mem_sternDisk_iff.mp hz]
/-- No element of $\mathcal{B}$ vanishes: $z \in \mathcal{B} \implies z \neq 0$. -/
theorem ne_zero_of_mem_sternDisk {z : ℂ} (hz : z ∈ sternDisk) : z ≠ 0 := by
  rintro rfl; have h1 := one_le_norm_of_mem_sternDisk hz; rw [norm_zero] at h1; linarith

@[grind =] theorem star_mem_sternDisk_iff {z : ℂ} :
    starRingEnd ℂ z ∈ sternDisk ↔ z ∈ sternDisk := by
  rw [mem_sternDisk_iff, mem_sternDisk_iff]
  have hmap : starRingEnd ℂ z - 2 = starRingEnd ℂ (z - 2) := by rw [map_sub, map_ofNat]
  rw [hmap, Complex.norm_conj]

/-- Parabola Theorem value set $V_\alpha = \{w \in \mathbb{C} :
\mathrm{Re}(w e^{-i\alpha}) \ge -\frac{1}{2} \cos \alpha\}$. -/
def parabolaValueSet (α : ℝ) : Set ℂ :=
  {w : ℂ | -(1 / 2) * Real.cos α ≤ (w * Complex.exp (-(α : ℂ) * Complex.I)).re}
theorem parabolaValueSet_def (α : ℝ) :
    parabolaValueSet α =
      {w : ℂ | -(1 / 2) * Real.cos α ≤ (w * Complex.exp (-(α : ℂ) * Complex.I)).re} := rfl
@[simp, grind =] theorem mem_parabolaValueSet_iff {α : ℝ} {w : ℂ} :
    w ∈ parabolaValueSet α ↔
      -(1 / 2) * Real.cos α ≤ (w * Complex.exp (-(α : ℂ) * Complex.I)).re := Iff.rfl
/-- Parabola Theorem element set $E_\alpha = \{a \in \mathbb{C} :
|a| - \mathrm{Re}(a e^{-2i\alpha}) \le \frac{1}{2} \cos^2 \alpha\}$. -/
def parabolaElementSet (α : ℝ) : Set ℂ :=
  {a : ℂ | ‖a‖ - (a * Complex.exp (-(2 * α : ℂ) * Complex.I)).re ≤ 1 / 2 * Real.cos α ^ 2}
theorem parabolaElementSet_def (α : ℝ) :
    parabolaElementSet α =
      {a : ℂ | ‖a‖ - (a * Complex.exp (-(2 * α : ℂ) * Complex.I)).re ≤
        1 / 2 * Real.cos α ^ 2} := rfl
@[simp, grind =] theorem mem_parabolaElementSet_iff {α : ℝ} {a : ℂ} :
    a ∈ parabolaElementSet α ↔
      ‖a‖ - (a * Complex.exp (-(2 * α : ℂ) * Complex.I)).re ≤ 1 / 2 * Real.cos α ^ 2 := Iff.rfl
/-- Specialization $E = E_{\pi/12}$ of the parabola element set at angle $\alpha = \pi / 12$. -/
def sternParabola : Set ℂ := parabolaElementSet (Real.pi / 12)
theorem sternParabola_def : sternParabola = parabolaElementSet (Real.pi / 12) := rfl
theorem mem_sternParabola_iff {a : ℂ} :
    a ∈ sternParabola ↔ a ∈ parabolaElementSet (Real.pi / 12) := Iff.rfl
/-- Stern continued-fraction ratio $z_{a,b} = z^a / ((z)_a (z)_b) \in \mathbb{C}$. -/
def sternRatio (z : ℂ) (a b : ℕ) : ℂ := z ^ a / (sternGeom ℂ z a * sternGeom ℂ z b)
theorem sternRatio_def (z : ℂ) (a b : ℕ) :
    sternRatio z a b = z ^ a / (sternGeom ℂ z a * sternGeom ℂ z b) := rfl
theorem sternRatio_apply (z : ℂ) (a b : ℕ) :
    sternRatio z a b = z ^ a / (sternGeom ℂ z a * sternGeom ℂ z b) := rfl
@[simp, grind =] theorem star_sternRatio (z : ℂ) (a b : ℕ) :
    starRingEnd ℂ (sternRatio z a b) = sternRatio (starRingEnd ℂ z) a b := by
  rw [sternRatio_def, sternRatio_def]; simp
/-- The set $\mathcal{A}_z = \{z_{a,b} : a \ge 1, b \ge 1\}$ of Stern ratios. -/
def sternRatioSet (z : ℂ) : Set ℂ := {w : ℂ | ∃ a ≥ 1, ∃ b ≥ 1, w = sternRatio z a b}
theorem sternRatioSet_def (z : ℂ) :
    sternRatioSet z = {w : ℂ | ∃ a ≥ 1, ∃ b ≥ 1, w = sternRatio z a b} := rfl
@[simp, grind =] theorem mem_sternRatioSet_iff {z w : ℂ} :
    w ∈ sternRatioSet z ↔ ∃ a ≥ 1, ∃ b ≥ 1, w = sternRatio z a b := Iff.rfl

end SharedRegions

/-! ### 4. Section 2 recurrences, bracket representation, and continued fractions -/

section Section2Semiring

open PaperLib

variable {R : Type*} [Semiring R]

private lemma eval_one_sternPoly_nat (n : ℕ) : eval 1 (sternPoly ℕ n) = Nat.fusc n :=
  nat_dyadic_ind (by simp) (by simp)
    (fun m _ ih ↦ by rw [eval_sternPoly_two_mul, one_mul, Nat.fusc_two_mul, ih])
    (fun m _ ih₁ ih₂ ↦ by rw [eval_sternPoly_two_mul_add_one, Nat.fusc_two_mul_add_one, ih₁, ih₂]) n

/-- Evaluation at $\lambda = 1$ recovers the classical Stern sequence: $S_n(1) = s_n$. -/
@[simp, grind =]
theorem eval_one_sternPoly (n : ℕ) : eval 1 (sternPoly R n) = (Nat.fusc n : R) := by
  simpa [eval_one_sternPoly_nat] using (map_eval_sternPoly (Nat.castRingHom R) 1 n).symm

private lemma eval_two_sternPoly_nat (n : ℕ) : eval 2 (sternPoly ℕ n) = n :=
  nat_dyadic_ind (by simp) (by simp) (fun m _ ih ↦ by rw [eval_sternPoly_two_mul, ih])
    (fun m _ ih₁ ih₂ ↦ by rw [eval_sternPoly_two_mul_add_one, ih₁, ih₂]; omega) n

/-- Evaluation at $\lambda = 2$ recovers the index $n$: $S_n(2) = n$. -/
@[simp, grind =] theorem eval_two_sternPoly (n : ℕ) : eval 2 (sternPoly R n) = (n : R) := by
  simpa [eval_two_sternPoly_nat] using (map_eval_sternPoly (Nat.castRingHom R) 2 n).symm
/-- At powers of two, $S_{2^r}(\lambda) = \lambda^r$. -/
@[simp, grind =] theorem sternPoly_two_pow (r : ℕ) : sternPoly R (2 ^ r) = X ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ', sternPoly_two_mul, ih, pow_succ']
/-- At Mersenne indices $2^r - 1$, $S_{2^r - 1}(\lambda) = (\lambda)_r$. -/
theorem sternPoly_two_pow_sub_one (r : ℕ) : sternPoly R (2 ^ r - 1) = sternGeomPoly R r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h1 : 2 ^ (r + 1) - 1 = 2 * (2 ^ r - 1) + 1 := by rw [pow_succ']; omega
    rw [h1, sternPoly_two_mul_add_one, show 2 ^ r - 1 + 1 = 2 ^ r by omega, ih, sternPoly_two_pow,
      sternGeomPoly_succ]
/-- Pointwise evaluation at Mersenne indices: $S_{2^r - 1}(x) = (x)_r$. -/
theorem eval_sternPoly_two_pow_sub_one (x : R) (r : ℕ) :
    eval x (sternPoly R (2 ^ r - 1)) = sternGeom R x r := by
  rw [sternPoly_two_pow_sub_one, eval_sternGeomPoly]

private lemma sternPoly_two_pow_mul_add_nat {k m r : ℕ} (hr : r ≤ 2 ^ k) :
    sternPoly ℕ (2 ^ k * m + r) =
      sternPoly ℕ (2 ^ k - r) * sternPoly ℕ m + sternPoly ℕ r * sternPoly ℕ (m + 1) := by
  induction k generalizing m r with
  | zero =>
    rcases (by simp at hr; omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp
  | succ k ih =>
    rcases Nat.even_or_odd' r with ⟨q, rfl | rfl⟩
    · have hq : q ≤ 2 ^ k := by rw [pow_succ'] at hr; omega
      have h1 : 2 ^ (k + 1) * m + 2 * q = 2 * (2 ^ k * m + q) := by rw [pow_succ']; ring
      have h2 : 2 ^ (k + 1) - 2 * q = 2 * (2 ^ k - q) := by rw [pow_succ']; omega
      rw [h1, h2, sternPoly_two_mul, sternPoly_two_mul, sternPoly_two_mul, ih hq]; ring
    · have hq : q < 2 ^ k := by rw [pow_succ'] at hr; omega
      have h1 : 2 ^ (k + 1) * m + (2 * q + 1) = 2 * (2 ^ k * m + q) + 1 := by rw [pow_succ']; ring
      have h2 : 2 ^ (k + 1) - (2 * q + 1) = 2 * (2 ^ k - (q + 1)) + 1 := by rw [pow_succ']; omega
      have h3 : 2 ^ k * m + q + 1 = 2 ^ k * m + (q + 1) := by omega
      have h4 : 2 ^ k - (q + 1) + 1 = 2 ^ k - q := by omega
      rw [h1, h2, sternPoly_two_mul_add_one, sternPoly_two_mul_add_one, sternPoly_two_mul_add_one,
        h3, h4, ih (by omega), ih (by omega)]; ring

/-- Schinzel's dyadic recursion: for $0 \le r < 2^k$,
$S_{2^k m + r}(\lambda) = S_{2^k - r}(\lambda) S_m(\lambda) + S_r(\lambda) S_{m+1}(\lambda)$. -/
theorem sternPoly_two_pow_mul_add {k m r : ℕ} (hr : r < 2 ^ k) :
    sternPoly R (2 ^ k * m + r) =
      sternPoly R (2 ^ k - r) * sternPoly R m + sternPoly R r * sternPoly R (m + 1) := by
  rw [← map_sternPoly (Nat.castRingHom R) (2 ^ k * m + r),
    sternPoly_two_pow_mul_add_nat (le_of_lt hr)]; simp

/-- Two-term special case $S_{2^{a+b} - 2^b + 1}(\lambda) = (\lambda)_a (\lambda)_b + \lambda^a$ for
$a, b \ge 1$. -/
theorem sternPoly_two_pow_add_sub_two_pow_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sternPoly R (2 ^ (a + b) - 2 ^ b + 1) = sternGeomPoly R a * sternGeomPoly R b + X ^ a := by
  have ha2 : 2 ≤ 2 ^ a := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ha)
  have hb1 : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
  have hidx : 2 ^ (a + b) - 2 ^ b + 1 = 2 ^ b * (2 ^ a - 1) + 1 := by
    rw [add_comm a b, pow_add, Nat.mul_sub_one]
  have hm1 : 2 ^ a - 1 + 1 = 2 ^ a := by omega
  have hnat : sternPoly ℕ (2 ^ (a + b) - 2 ^ b + 1) =
      sternGeomPoly ℕ a * sternGeomPoly ℕ b + X ^ a := by
    rw [hidx, sternPoly_two_pow_mul_add hb1, hm1, sternPoly_two_pow_sub_one,
      sternPoly_two_pow_sub_one, sternPoly_one, sternPoly_two_pow]; ring
  rw [← map_sternPoly (Nat.castRingHom R), hnat]; simp

/-- Pointwise evaluation $S_{2^{a+b} - 2^b + 1}(x) = (x)_a (x)_b + x^a$ for $a, b \ge 1$. -/
theorem eval_sternPoly_two_pow_add_sub_two_pow_add_one (x : R) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    eval x (sternPoly R (2 ^ (a + b) - 2 ^ b + 1)) = sternGeom R x a * sternGeom R x b + x ^ a := by
  rw [sternPoly_two_pow_add_sub_two_pow_add_one ha hb, eval_add, eval_X_pow,
    ← map_sternGeomPoly (Nat.castRingHom R) a, ← map_sternGeomPoly (Nat.castRingHom R) b,
    ← Polynomial.map_mul, eval_mul_of_map_natCast]; simp

end Section2Semiring

section SternBracket

/-- Alternating power-of-two bracket $[[a_1, \dots, a_t]]$, defined by $[[\,]] = 1$ and
$[[a_1, \dots, a_t]] = 2^{a_1 + \dots + a_t} - [[a_2, \dots, a_t]]$. -/
def sternBracket : List ℕ → ℕ
  | [] => 1
  | a :: as => 2 ^ (a :: as).sum - sternBracket as

theorem sternBracket_def (as : List ℕ) :
    sternBracket as = match as with
      | [] => 1
      | a :: rest => 2 ^ (a :: rest).sum - sternBracket rest := by cases as <;> rfl
@[simp, grind =] theorem sternBracket_nil : sternBracket [] = 1 := rfl
/-- Head recursion $[[a_1, \dots, a_t]] = 2^{a_1 + \dots + a_t} - [[a_2, \dots, a_t]]$. -/
@[simp, grind =] theorem sternBracket_cons (a : ℕ) (as : List ℕ) :
    sternBracket (a :: as) = 2 ^ (a :: as).sum - sternBracket as := rfl
/-- Single-entry bracket value $[[a]] = 2^a - 1$. -/
@[grind =] theorem sternBracket_singleton (a : ℕ) : sternBracket [a] = 2 ^ a - 1 := by simp

/-- Two-entry bracket value $[[a, b]] = 2^{a+b} - 2^b + 1$. -/
theorem sternBracket_pair (a b : ℕ) : sternBracket [a, b] = 2 ^ (a + b) - 2 ^ b + 1 := by
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hab : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [sternBracket_cons, sternBracket_singleton, List.sum_cons, List.sum_cons, List.sum_nil,
    add_zero]; omega
/-- Two-entry bracket polynomial identity $S_{[[a, b]]}(\lambda) = (\lambda)_a (\lambda)_b +
\lambda^a$ for $a, b \ge 1$. -/
theorem sternPoly_sternBracket_pair {R : Type*} [Semiring R] {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sternPoly R (sternBracket [a, b]) = sternGeomPoly R a * sternGeomPoly R b + X ^ a := by
  rw [sternBracket_pair, sternPoly_two_pow_add_sub_two_pow_add_one ha hb]
/-- Upper bound $[[a_1, \dots, a_t]] \le 2^{a_1 + \dots + a_t}$. -/
theorem sternBracket_le_two_pow_sum (as : List ℕ) : sternBracket as ≤ 2 ^ as.sum := by
  cases as <;> [simp; exact Nat.sub_le _ _]

private lemma sternBracket_le_two_pow_cons (a : ℕ) (rest : List ℕ) :
    sternBracket rest ≤ 2 ^ (a :: rest).sum :=
  (sternBracket_le_two_pow_sum rest).trans
    (Nat.pow_le_pow_right (by omega) (by rw [List.sum_cons]; omega))

/-- For every list of positive integers, $1 \le [[a_1, \dots, a_t]]$. -/
theorem one_le_sternBracket {as : List ℕ} (has : ∀ x ∈ as, 1 ≤ x) : 1 ≤ sternBracket as := by
  rcases as with _ | ⟨a, rest⟩
  · simp
  · have ha2 : 2 ≤ 2 ^ a :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (has a List.mem_cons_self))
    have hle := sternBracket_le_two_pow_sum rest
    have hpow : 2 * 2 ^ rest.sum ≤ 2 ^ (a :: rest).sum := by
      rw [List.sum_cons, pow_add]; exact Nat.mul_le_mul_right _ ha2
    have hpos : 1 ≤ 2 ^ rest.sum := Nat.one_le_two_pow
    rw [sternBracket_cons]; omega
/-- For every nonempty list of positive integers, $[[a_1, \dots, a_t]] < 2^{a_1 + \dots + a_t}$. -/
theorem sternBracket_lt_two_pow_sum {as : List ℕ} (hne : as ≠ []) (has : ∀ x ∈ as, 1 ≤ x) :
    sternBracket as < 2 ^ as.sum := by
  rcases as with _ | ⟨a, rest⟩
  · contradiction
  · have h1 := one_le_sternBracket (fun x hx ↦ has x (List.mem_cons_of_mem a hx))
    have hpos : 1 ≤ 2 ^ (a :: rest).sum := Nat.one_le_two_pow
    rw [sternBracket_cons]; omega

/-- Every positive-integer bracket $[[a_1, \dots, a_t]]$ is odd. -/
theorem odd_sternBracket {as : List ℕ} (has : ∀ x ∈ as, 1 ≤ x) : Odd (sternBracket as) := by
  induction as with
  | nil => exact odd_one
  | cons a rest ih =>
    have ha : 1 ≤ a := has a List.mem_cons_self
    obtain ⟨v, hv⟩ := ih (fun x hx ↦ has x (List.mem_cons_of_mem a hx))
    have hsum : 1 ≤ (a :: rest).sum := by rw [List.sum_cons]; omega
    have hpow : 2 ^ (a :: rest).sum = 2 * 2 ^ ((a :: rest).sum - 1) := by
      have hs := pow_succ' 2 ((a :: rest).sum - 1); rwa [Nat.sub_add_cancel hsum] at hs
    have hle := sternBracket_le_two_pow_cons a rest
    rw [sternBracket_cons]; exact ⟨2 ^ ((a :: rest).sum - 1) - v - 1, by omega⟩

/-- Alternating-sum formula $[[a_1, \dots, a_t]] = \sum_{i=0}^{t-1} (-1)^i 2^{a_{i+1}+\dots+a_t} +
(-1)^t$ in $\mathbb{Z}$. -/
theorem cast_sternBracket_eq_sum {as : List ℕ} (has : ∀ x ∈ as, 1 ≤ x) :
    (sternBracket as : ℤ) =
      (∑ i ∈ Finset.range as.length, (-1 : ℤ) ^ i * (2 : ℤ) ^ (as.drop i).sum) +
        (-1 : ℤ) ^ as.length := by
  induction as with
  | nil => simp
  | cons a rest ih =>
    rw [sternBracket_cons, Nat.cast_sub (sternBracket_le_two_pow_cons a rest), Nat.cast_pow,
      Nat.cast_ofNat, ih (fun x hx ↦ has x (List.mem_cons_of_mem a hx)), List.length_cons,
      Finset.sum_range_succ']
    have hsum : ∑ k ∈ Finset.range rest.length,
        (-1 : ℤ) ^ (k + 1) * (2 : ℤ) ^ ((a :: rest).drop (k + 1)).sum =
        -(∑ k ∈ Finset.range rest.length, (-1 : ℤ) ^ k * (2 : ℤ) ^ (rest.drop k).sum) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [List.drop_succ_cons, pow_succ']; ring
    rw [hsum, List.drop_zero, pow_zero, one_mul, pow_succ']; ring

/-- Tail recursion $[[a_1, \dots, a_t, a]] = 2^a [[a_1, \dots, a_t]] + (-1)^{t+1}$ in
$\mathbb{Z}$. -/
theorem cast_sternBracket_append_singleton {as : List ℕ} {a : ℕ} (has : ∀ x ∈ as ++ [a], 1 ≤ x) :
    (sternBracket (as ++ [a]) : ℤ) =
      (2 : ℤ) ^ a * (sternBracket as : ℤ) + (-1 : ℤ) ^ (as.length + 1) := by
  induction as with
  | nil => simp [Nat.cast_sub (Nat.one_le_two_pow (n := a))]; ring
  | cons b rest ih =>
    have hih := ih (fun x hx ↦ has x (List.mem_cons_of_mem b hx))
    have hsum : (b :: (rest ++ [a])).sum = (b :: rest).sum + a := by
      simp [List.sum_append, add_assoc]
    rw [List.cons_append, sternBracket_cons,
      Nat.cast_sub (sternBracket_le_two_pow_cons b (rest ++ [a])), sternBracket_cons,
      Nat.cast_sub (sternBracket_le_two_pow_cons b rest), hih, hsum, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, List.length_cons, pow_succ']; ring

private lemma exists_sternBracket_aux {n : ℕ} (hn : Odd n) :
    ∃ as : List ℕ, (∀ a ∈ as, 1 ≤ a) ∧ sternBracket as = n ∧
      (n = 1 → as = []) ∧ (1 < n → as.sum = Nat.log 2 n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Odd.pos hn)) with rfl | h1lt
    · exact ⟨[], by simp, rfl, fun _ ↦ rfl, fun h ↦ absurd h (lt_irrefl 1)⟩
    · set L := Nat.log 2 n
      have hL1 : 1 ≤ L := Nat.le_log_of_pow_le (by omega) (by omega)
      have hpow_ne : 2 ^ L ≠ n := fun heq ↦ by
        have hp : 2 ^ L = 2 * 2 ^ (L - 1) := by
          have hs := pow_succ' 2 (L - 1); rwa [Nat.sub_add_cancel hL1] at hs
        exact (Nat.not_even_iff_odd.mpr hn) (heq ▸ ⟨2 ^ (L - 1), by omega⟩)
      have hpow_lt : 2 ^ L < n := lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) hpow_ne
      have hn_lt : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) n
      let n' := 2 ^ (L + 1) - n
      have hn'_lt_pow : n' < 2 ^ L := by
        change 2 ^ (L + 1) - n < 2 ^ L; rw [pow_succ'] at hn_lt ⊢; omega
      have hn'_odd : Odd n' := by
        rcases hn with ⟨k, hk⟩
        refine ⟨2 ^ L - k - 1, ?_⟩
        change 2 ^ (L + 1) - n = 2 * (2 ^ L - k - 1) + 1; rw [pow_succ'] at hn_lt ⊢; omega
      obtain ⟨as', has', hbr', hnil', hsum'⟩ := ih n' (hn'_lt_pow.trans hpow_lt) hn'_odd
      have has'_sum_lt : as'.sum < L + 1 := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Odd.pos hn'_odd)) with hn'1 | hn'1
        · rw [hnil' hn'1.symm]; simp
        · rw [hsum' hn'1]; have := Nat.log_lt_of_lt_pow (by omega) hn'_lt_pow; omega
      refine ⟨(L + 1 - as'.sum) :: as', fun x hx ↦ ?_, ?_, fun _ ↦ by omega, fun _ ↦ ?_⟩
      · exact (List.mem_cons.mp hx).elim (by omega) (has' x)
      · rw [sternBracket_cons, List.sum_cons, Nat.sub_add_cancel (le_of_lt has'_sum_lt), hbr']
        omega
      · rw [List.sum_cons, Nat.sub_add_cancel (le_of_lt has'_sum_lt)]

/-- Every odd integer $n$ can be represented as $[[a_1, \dots, a_t]]$ with $a_i \ge 1$. -/
theorem exists_sternBracket_of_odd {n : ℕ} (hn : Odd n) :
    ∃ as : List ℕ, (∀ a ∈ as, 1 ≤ a) ∧ sternBracket as = n :=
  let ⟨as, has, hbr, _, _⟩ := exists_sternBracket_aux hn; ⟨as, has, hbr⟩

/-- Every odd integer $n \ge 3$ can be represented as $[[a_1, \dots, a_t]]$ with $t \ge 2$ and
$a_i \ge 1$. -/
theorem exists_sternBracket_two_le_length_of_odd {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) :
    ∃ as : List ℕ, 2 ≤ as.length ∧ (∀ a ∈ as, 1 ≤ a) ∧ sternBracket as = n := by
  obtain ⟨as, has, rfl⟩ := exists_sternBracket_of_odd hn
  match as with
  | [] => simp at h3
  | [a] =>
    rw [sternBracket_singleton] at h3
    have ha2 : 2 ≤ a := by
      by_contra hlt; have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : a ≤ 1); omega
    refine ⟨[a - 1, 1], by simp, fun x hx ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
    · rw [sternBracket_pair, sternBracket_singleton, Nat.sub_add_cancel (by omega)]
      have h2le : 2 ≤ 2 ^ a :=
        le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ a))
      omega
  | a₁ :: a₂ :: rest => exact ⟨a₁ :: a₂ :: rest, by simp, has, rfl⟩

/-- Three-term Stern polynomial recursion:
$S_{[[a_1, a_2, \dots, a_t]]}(\lambda) = (\lambda)_{a_1} S_{[[a_2, \dots, a_t]]}(\lambda) +
\lambda^{a_1} S_{[[a_3, \dots, a_t]]}(\lambda)$. -/
theorem sternPoly_sternBracket_cons_cons {R : Type*} [Semiring R] {a₁ a₂ : ℕ} {as : List ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (has : ∀ x ∈ as, 1 ≤ x) :
    sternPoly R (sternBracket (a₁ :: a₂ :: as)) =
      sternGeomPoly R a₁ * sternPoly R (sternBracket (a₂ :: as)) +
        X ^ a₁ * sternPoly R (sternBracket as) := by
  have ha₁2 : 2 ≤ 2 ^ a₁ := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ha₁)
  have ha₂2 : 2 ≤ 2 ^ a₂ := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) ha₂)
  have hn''_le := sternBracket_le_two_pow_sum as
  have hn''_pos := one_le_sternBracket has
  have hk_pow : 2 * 2 ^ as.sum ≤ 2 ^ (a₂ :: as).sum := by
    rw [List.sum_cons, pow_add]; exact Nat.mul_le_mul_right _ ha₂2
  have hn''_lt : sternBracket as < 2 ^ (a₂ :: as).sum := by omega
  have hidx : sternBracket (a₁ :: a₂ :: as) =
      2 ^ (a₂ :: as).sum * (2 ^ a₁ - 1) + sternBracket as := by
    rw [sternBracket_cons, sternBracket_cons, List.sum_cons, add_comm a₁ (a₂ :: as).sum, pow_add,
      Nat.mul_sub_one]
    have := Nat.le_mul_of_pos_right (2 ^ (a₂ :: as).sum) (by omega : 0 < 2 ^ a₁); omega
  have hm1 : 2 ^ a₁ - 1 + 1 = 2 ^ a₁ := by omega
  have hnat : sternPoly ℕ (sternBracket (a₁ :: a₂ :: as)) =
      sternGeomPoly ℕ a₁ * sternPoly ℕ (sternBracket (a₂ :: as)) +
        X ^ a₁ * sternPoly ℕ (sternBracket as) := by
    rw [hidx, sternPoly_two_pow_mul_add hn''_lt, hm1, sternPoly_two_pow_sub_one,
      sternPoly_two_pow, ← sternBracket_cons]; ring
  rw [← map_sternPoly (Nat.castRingHom R), hnat]; simp

/-- Pointwise evaluation of the three-term Stern polynomial recursion over any semiring. -/
theorem eval_sternPoly_sternBracket_cons_cons {R : Type*} [Semiring R] (x : R) {a₁ a₂ : ℕ}
    {as : List ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (has : ∀ x ∈ as, 1 ≤ x) :
    eval x (sternPoly R (sternBracket (a₁ :: a₂ :: as))) =
      sternGeom R x a₁ * eval x (sternPoly R (sternBracket (a₂ :: as))) +
        x ^ a₁ * eval x (sternPoly R (sternBracket as)) := by
  rw [sternPoly_sternBracket_cons_cons ha₁ ha₂ has, eval_add,
    ← map_sternGeomPoly (Nat.castRingHom R) a₁,
    ← map_sternPoly (Nat.castRingHom R) (sternBracket (a₂ :: as)), ← Polynomial.map_mul,
    eval_mul_of_map_natCast, ← map_sternPoly (Nat.castRingHom R) (sternBracket as),
    ← map_X (Nat.castRingHom R), ← Polynomial.map_pow, ← Polynomial.map_mul,
    eval_mul_of_map_natCast]; simp [eval_X_pow]

end SternBracket

section ContinuedFraction

/-- Finite generalized continued fraction $b_0 + \mathbf{K}(a_j \mid b_j)$ over a field `K`. -/
def finGenContFrac {K : Type*} [Field K] (b₀ : K) : List (K × K) → K
  | [] => b₀
  | (a, b) :: rest => b₀ + a / finGenContFrac b rest
theorem finGenContFrac_def {K : Type*} [Field K] (b₀ : K) (pairs : List (K × K)) :
    finGenContFrac b₀ pairs =
      match pairs with | [] => b₀ | (a, b) :: rest => b₀ + a / finGenContFrac b rest := by
  cases pairs <;> rfl
@[simp, grind =] theorem finGenContFrac_nil {K : Type*} [Field K] (b₀ : K) :
    finGenContFrac b₀ [] = b₀ := rfl
@[simp, grind =] theorem finGenContFrac_cons {K : Type*} [Field K] (b₀ a b : K)
    (rest : List (K × K)) : finGenContFrac b₀ ((a, b) :: rest) = b₀ + a / finGenContFrac b rest :=
  rfl
/-- Partial numerator/denominator list $[(x^{a_1}, (x)_{a_2}), \dots, (x^{a_{t-1}}, (x)_{a_t})]$. -/
def sternContFracPairs {K : Type*} [Semiring K] (x : K) : ℕ → List ℕ → List (K × K)
  | _, [] => []
  | a, b :: bs => (x ^ a, sternGeom K x b) :: sternContFracPairs x b bs
theorem sternContFracPairs_def {K : Type*} [Semiring K] (x : K) (a : ℕ) (bs : List ℕ) :
    sternContFracPairs x a bs = match bs with
      | [] => [] | b :: rest => (x ^ a, sternGeom K x b) :: sternContFracPairs x b rest := by
  cases bs <;> rfl
@[simp, grind =] theorem sternContFracPairs_nil {K : Type*} [Semiring K] (x : K) (a : ℕ) :
    sternContFracPairs x a [] = [] := rfl
@[simp, grind =]
theorem sternContFracPairs_cons {K : Type*} [Semiring K] (x : K) (a b : ℕ) (bs : List ℕ) :
    sternContFracPairs x a (b :: bs) = (x ^ a, sternGeom K x b) :: sternContFracPairs x b bs := rfl

/-- Reznick–Schinzel continued fraction at $x \in K$ when all intermediate denominators are
nonzero. -/
theorem eval_sternPoly_sternBracket_div_eq_finGenContFrac {K : Type*} [Field K] (x : K)
    {a₁ a₂ : ℕ} {as : List ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (has : ∀ m ∈ as, 1 ≤ m)
    (hden : ∀ k ≤ as.length, eval x (sternPoly K (sternBracket ((a₂ :: as).drop k))) ≠ 0) :
    eval x (sternPoly K (sternBracket (a₁ :: a₂ :: as))) /
        eval x (sternPoly K (sternBracket (a₂ :: as))) =
      finGenContFrac (sternGeom K x a₁) (sternContFracPairs x a₁ (a₂ :: as)) := by
  induction as generalizing a₁ a₂ with
  | nil =>
    have hd0 : eval x (sternPoly K (sternBracket [a₂])) ≠ 0 := by simpa using hden 0 le_rfl
    rw [eval_sternPoly_sternBracket_cons_cons x ha₁ ha₂ (by simp), sternBracket_nil, sternPoly_one,
      eval_one, mul_one, add_div, mul_div_cancel_right₀ _ hd0, sternBracket_singleton,
      eval_sternPoly_two_pow_sub_one]; simp
  | cons a₃ rest ih =>
    have hd0 : eval x (sternPoly K (sternBracket (a₂ :: a₃ :: rest))) ≠ 0 := by
      simpa using hden 0 (Nat.zero_le _)
    have hih := ih ha₂ (has a₃ List.mem_cons_self) (fun m hm ↦ has m (List.mem_cons_of_mem a₃ hm))
      (fun k hk ↦ by simpa using hden (k + 1) (Nat.succ_le_succ hk))
    rw [eval_sternPoly_sternBracket_cons_cons x ha₁ ha₂ has, add_div,
      mul_div_cancel_right₀ _ hd0, sternContFracPairs_cons, finGenContFrac_cons, ← hih,
      div_div_eq_mul_div]

private lemma eval_X_sternPoly_ratFunc {K : Type*} [Field K] (n : ℕ) :
    eval (algebraMap (Polynomial K) (RatFunc K) X) (sternPoly (RatFunc K) n) =
      algebraMap (Polynomial K) (RatFunc K) (sternPoly K n) :=
  nat_dyadic_ind (by simp) (by simp)
    (fun m _ ih ↦ by rw [eval_sternPoly_two_mul, sternPoly_two_mul, _root_.map_mul, ih])
    (fun m _ ih₁ ih₂ ↦ by
      rw [eval_sternPoly_two_mul_add_one, sternPoly_two_mul_add_one, _root_.map_add, ih₁, ih₂]) n

/-- Unconditional Reznick–Schinzel continued fraction identity in `RatFunc K` for every sequence
$a_1, a_2, \dots, a_t$ ($t \ge 2$) of positive integers. -/
theorem ratFunc_sternPoly_sternBracket_div_eq_finGenContFrac {K : Type*} [Field K]
    {a₁ a₂ : ℕ} {as : List ℕ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (has : ∀ m ∈ as, 1 ≤ m) :
    algebraMap (Polynomial K) (RatFunc K) (sternPoly K (sternBracket (a₁ :: a₂ :: as))) /
        algebraMap (Polynomial K) (RatFunc K) (sternPoly K (sternBracket (a₂ :: as))) =
      finGenContFrac
        (sternGeom (RatFunc K) (algebraMap (Polynomial K) (RatFunc K) X) a₁)
        (sternContFracPairs (algebraMap (Polynomial K) (RatFunc K) X) a₁ (a₂ :: as)) := by
  rw [← eval_X_sternPoly_ratFunc, ← eval_X_sternPoly_ratFunc]
  refine eval_sternPoly_sternBracket_div_eq_finGenContFrac _ ha₁ ha₂ has fun k _ ↦ ?_
  rw [eval_X_sternPoly_ratFunc]
  have hpos : ∀ m ∈ (a₂ :: as).drop k, 1 ≤ m := fun m hm ↦
    (List.mem_cons.mp (List.mem_of_mem_drop hm)).elim (· ▸ ha₂) (has m)
  have hne : sternBracket ((a₂ :: as).drop k) ≠ 0 := by have := one_le_sternBracket hpos; omega
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
    (sternPoly_ne_zero hne)

end ContinuedFraction

end Papers.arxiv_2511_03847
