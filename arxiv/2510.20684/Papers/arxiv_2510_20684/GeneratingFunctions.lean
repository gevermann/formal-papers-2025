module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Funani Sinethemba, Ndiweni Odilo, Nkonkobe
   Sithembele, "Higher Order r-Dowling polynomials", arXiv:2510.20684,
   https://arxiv.org/abs/2510.20684. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20684.GeneralizedStirling
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Barred Preferential Arrangements, Generalized Bell Polynomials, and Cesàro Integrals

Core generating-function identities, shift/differential recurrences over arbitrary commutative
rings, higher-order degenerate $r$-Dowling polynomials $D^{\lambda, x}_{m, r}(n; \alpha)$,
barred preferential arrangement counts $P_{n, l}$, and Callan's / Cesàro's contour integral
representation for *Higher Order $r$-Dowling polynomials* (`arXiv:2510.20684`).

## Main declarations

- `Papers.arxiv_2510_20684.barredPreferential`,
  `Papers.arxiv_2510_20684.barredPreferentialEGF_mul_pow_eq_one`: closed form and generating
  function $(2 - e^z)^{-(l+1)}$ for barred preferential arrangements (`Dowling.tex:113-118`).
- `Papers.arxiv_2510_20684.genBell`, `Papers.arxiv_2510_20684.genBellEGF_eq`,
  `Papers.arxiv_2510_20684.genBellEGF_erratum_counterexample`: generalized Bell polynomials
  $B_n(x, \alpha, \beta, r)$, their corrected exponential generating function, and counterexamples
  to the misprinted formula (`Dowling.tex:181-190`).
- `Papers.arxiv_2510_20684.genBell_add_r`, `Papers.arxiv_2510_20684.genBell_succ_shift`,
  `Papers.arxiv_2510_20684.genBell_succ_rec`, `Papers.arxiv_2510_20684.genBell_succ_split`:
  additive shift and recurrence relations unifying Sections 2 and 4.
- `Papers.arxiv_2510_20684.higherDowling`, `Papers.arxiv_2510_20684.higherDowling_eq_genBell`,
  `Papers.arxiv_2510_20684.higherDowlingEGF_eq`: higher-order degenerate $r$-Dowling
  polynomials $D^{\lambda, x}_{m, r}(n; \alpha)$ and their formal EGF (`Dowling.tex:528-545`).
- `Papers.arxiv_2510_20684.cesaro_integral_eq`: Callan's / Cesàro's integral identity
  $\mathrm{Im} \int_0^\pi e^{j e^{i\theta}} \sin(n\theta)\,d\theta =
  \frac{\pi}{2}\frac{j^n}{n!}$ for real $j$ and $n \ge 1$ (`Dowling.tex:286, 513`).

## Formalization Notes

- `Dowling.tex:115` prints $\binom{l + k - 1}{k}$ in the closed form for $P_{n, l}$, which
  disagrees with the $l + 1$ sections of $l$ bars (`Dowling.tex:108, 113`) and the generating
  function $(2 - e^z)^{-(l+1)}$ (`Dowling.tex:118`); the corrected factor is $\binom{l + k}{k}$.
- `Dowling.tex:188` prints a stray $rz$ and omits $x$ in the EGF of $B_n(x, \alpha, \beta, r)$; the
  true EGF is $e_\alpha^r(z) \exp\bigl(x \frac{e_\alpha^\beta(z) - 1}{\beta}\bigr)$.
-/

public section

namespace Papers.arxiv_2510_20684

open Finset PowerSeries

/-! ### Barred preferential arrangements (`Dowling.tex:113-118`) -/

/-- Number of barred preferential arrangements of $[n]$ with $l$ bars (inducing $l + 1$
sections): $P_{n, l} = \sum_{k=0}^n S(n, k)\, k!\, \binom{l + k}{k}$. -/
def barredPreferential (n l : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * k.factorial * (l + k).choose k

/-- Unfolding identity for `barredPreferential`. -/
theorem barredPreferential_def (n l : ℕ) :
    barredPreferential n l =
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k * k.factorial * (l + k).choose k := by
  rfl

@[simp, grind =] theorem barredPreferential_zero_left (l : ℕ) :
    barredPreferential 0 l = 1 := by
  simp [barredPreferential_def]

@[simp, grind =] theorem barredPreferential_one_left (l : ℕ) :
    barredPreferential 1 l = l + 1 := by
  simp [barredPreferential_def, Finset.sum_range_succ, Nat.stirlingSecond_self]

/-- Counterexample to the printed `Dowling.tex:115` binomial factor $\binom{l+k-1}{k}$ at both
$(n, l) = (1, 1)$ ($1 \ne 2$) and $(n, l) = (1, 0)$ ($0 \ne 1$). -/
theorem barredPreferential_erratum_counterexample :
    (∑ k ∈ Finset.range 2, Nat.stirlingSecond 1 k * k.factorial * (1 + k - 1).choose k) ≠
        barredPreferential 1 1 ∧
      (∑ k ∈ Finset.range 2, Nat.stirlingSecond 1 k * k.factorial * (0 + k - 1).choose k) ≠
        barredPreferential 1 0 := by
  decide

/-- Formal exponential generating function $\sum_{n=0}^{\infty} P_{n, l} \frac{X^n}{n!}$. -/
def barredPreferentialEGF (R : Type*) [CommRing R] [Algebra ℚ R] (l : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R ((barredPreferential n l : ℚ) / (n.factorial : ℚ))

/-- Unfolding identity for `barredPreferentialEGF`. -/
theorem barredPreferentialEGF_def (R : Type*) [CommRing R] [Algebra ℚ R] (l : ℕ) :
    barredPreferentialEGF R l =
      PowerSeries.mk fun n ↦ algebraMap ℚ R ((barredPreferential n l : ℚ) / (n.factorial : ℚ)) := by
  rfl

@[simp, grind =] theorem coeff_barredPreferentialEGF {R : Type*} [CommRing R] [Algebra ℚ R]
    (l n : ℕ) :
    coeff n (barredPreferentialEGF R l) =
      algebraMap ℚ R ((barredPreferential n l : ℚ) / (n.factorial : ℚ)) := by
  simp [barredPreferentialEGF_def]

/-- Compositional representation
$\sum_{n=0}^{\infty} P_{n, l} \frac{X^n}{n!} = (1 - X)^{-(l + 1)}\big|_{X \mapsto e^X - 1}$. -/
theorem barredPreferentialEGF_eq_subst {R : Type*} [CommRing R] [Algebra ℚ R] (l : ℕ) :
    barredPreferentialEGF R l = ((invOneSubPow R (l + 1)).val).subst (exp R - 1) := by
  ext n
  rw [coeff_barredPreferentialEGF, coeff_subst' HasSubst.exp_sub_one]
  have hvanish : ∀ d : ℕ, n < d →
      coeff d (invOneSubPow R (l + 1)).val • coeff n ((exp R - 1) ^ d) = 0 := fun d hd ↦ by
    rw [exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul,
      coeff_stirlingSecondPow, Nat.stirlingSecond_eq_zero_of_lt hd, Nat.cast_zero, zero_div,
      map_zero, smul_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) fun d hd ↦ by
    rw [Function.mem_support, ne_eq] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra! hle
    exact hd (hvanish d hle)]
  have hq : ((barredPreferential n l : ℚ) / (n.factorial : ℚ)) =
      ∑ k ∈ Finset.range (n + 1),
        ((l + k).choose k : ℚ) * (k.factorial : ℚ) *
          ((Nat.stirlingSecond n k : ℚ) / (n.factorial : ℚ)) := by
    rw [barredPreferential_def, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  rw [hq, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hch : (l + k).choose l = (l + k).choose k := by
    rw [add_comm, Nat.choose_symm_add]
  simp only [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_stirlingSecondPow,
    smul_eq_mul, hch, map_mul, map_natCast, mul_assoc]

/-- Exponential generating function identity (`Dowling.tex:118`):
$(2 - e^X)^{l + 1} \sum_{n=0}^\infty P_{n, l} \frac{X^n}{n!} = 1$ in $R\llbracket X \rrbracket$. -/
theorem barredPreferentialEGF_mul_pow_eq_one {R : Type*} [CommRing R] [Algebra ℚ R] (l : ℕ) :
    (2 - exp R) ^ (l + 1) * barredPreferentialEGF R l = 1 := by
  rw [barredPreferentialEGF_eq_subst]
  have hone : ((1 : R⟦X⟧)).subst (exp R - 1) = 1 := by
    rw [← coe_substAlgHom HasSubst.exp_sub_one (R := R), map_one]
  have hsubst1 : ((1 - X : R⟦X⟧) ^ (l + 1)).subst (exp R - 1) = (2 - exp R) ^ (l + 1) := by
    rw [subst_pow HasSubst.exp_sub_one, subst_sub HasSubst.exp_sub_one, hone,
      subst_X HasSubst.exp_sub_one]
    ring_nf
  have hmul := congrArg (PowerSeries.subst (exp R - 1)) ((invOneSubPow R (l + 1)).inv_val)
  rw [invOneSubPow_inv_eq_one_sub_pow, subst_mul HasSubst.exp_sub_one, hsubst1, hone] at hmul
  exact hmul

/-! ### Generalized Bell polynomials (`Dowling.tex:181-190`) -/

section GenBellRing

variable {A : Type*} [CommRing A]

/-- Corcino--Corcino generalized Bell polynomials
$B_n(x, \alpha, \beta, r) = \sum_{k=0}^n S(n, k; \alpha, \beta, r) x^k$
over any commutative ring $A$. -/
def genBell (x α β r : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), genStirling α β r n k * x ^ k

/-- Unfolding identity for `genBell`. -/
theorem genBell_def (x α β r : A) (n : ℕ) :
    genBell x α β r n = ∑ k ∈ Finset.range (n + 1), genStirling α β r n k * x ^ k := by
  rfl

@[simp, grind =] theorem genBell_zero (x α β r : A) :
    genBell x α β r 0 = 1 := by
  simp [genBell_def]

@[simp, grind =] theorem genBell_one (x α β r : A) :
    genBell x α β r 1 = r + x := by
  simp [genBell_def, Finset.sum_range_succ]

@[simp, grind =] theorem genBell_zero_x (α β r : A) (n : ℕ) :
    genBell (0 : A) α β r n = degenerateDescFactorial α r n := by
  rw [genBell_def, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    simp [zero_pow hk0]
  · simp

/-- Extended-range summation identity: for $n \le N$, the sum may run up to $N$. -/
theorem genBell_eq_sum_of_le (x α β r : A) {n N : ℕ} (hn : n ≤ N) :
    genBell x α β r n = ∑ k ∈ Finset.range (N + 1), genStirling α β r n k * x ^ k := by
  rw [genBell_def, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (n + 1)) (Nat.succ_le_succ hn)]
  have hzero :
      ∑ k ∈ Finset.Ico (n + 1) (N + 1), genStirling α β r n k * x ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [genStirling_eq_zero_of_lt α β r (Nat.succ_le_iff.mp (Finset.mem_Ico.mp hk).1), zero_mul]
  rw [hzero, add_zero]

/-- Ring homomorphisms preserve `genBell`. -/
theorem RingHom.map_genBell {B : Type*} [CommRing B] (f : A →+* B) (x α β r : A) (n : ℕ) :
    f (genBell x α β r n) = genBell (f x) (f α) (f β) (f r) n := by
  simp [genBell_def, map_sum, RingHom.map_genStirling]

end GenBellRing

section GenBellEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating function $\sum_{n=0}^{\infty} B_n(x, \alpha, \beta, r)
\frac{X^n}{n!}$ in $R\llbracket X \rrbracket$. -/
def genBellEGF (x α β r : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • genBell x α β r n

/-- Unfolding identity for `genBellEGF`. -/
theorem genBellEGF_def (x α β r : R) :
    genBellEGF x α β r = PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • genBell x α β r n := by
  rfl

@[simp, grind =] theorem coeff_genBellEGF (x α β r : R) (n : ℕ) :
    coeff n (genBellEGF x α β r) = (n.factorial : ℚ)⁻¹ • genBell x α β r n := by
  simp [genBellEGF_def]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `genBellEGF`. -/
@[simp] theorem map_genBellEGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (x α β r : R) :
    map f (genBellEGF x α β r) = genBellEGF (f x) (f α) (f β) (f r) := by
  ext n
  simp [Algebra.smul_def, RingHom.map_rat_algebraMap, RingHom.map_genBell]

private lemma hasSubst_C_mul_degExpSubOneDiv (x α β : R) :
    HasSubst (C x * degExpSubOneDiv α β) :=
  HasSubst.of_constantCoeff_zero' (by simp)

/-- Corrected exponential generating function identity (`Dowling.tex:188`):
$\sum_{n=0}^\infty B_n(x, \alpha, \beta, r)\frac{X^n}{n!} =
e_\alpha^r(X) \exp\bigl(x \frac{e_\alpha^\beta(X) - 1}{\beta}\bigr)$ in
$R\llbracket X \rrbracket$. -/
theorem genBellEGF_eq (x α β r : R) :
    genBellEGF x α β r =
      PowerSeries.degExp α r * (exp R).subst (C x * degExpSubOneDiv α β) := by
  ext n
  have hs : HasSubst (C x * degExpSubOneDiv α β) := hasSubst_C_mul_degExpSubOneDiv x α β
  rw [coeff_genBellEGF, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_subst' hs]
  have hvanish : ∀ d : ℕ, n < d →
      ∀ m ≤ n, coeff d (exp R) • coeff m ((C x * degExpSubOneDiv α β) ^ d) = 0 :=
    fun d hd m hm ↦ by
      have hpow_zero : coeff m (degExpSubOneDiv α β ^ d) = 0 := by
        have hord := le_order_pow_of_constantCoeff_eq_zero d (constantCoeff_degExpSubOneDiv α β)
        exact coeff_of_lt_order m (lt_of_lt_of_le (Nat.cast_lt.mpr (lt_of_le_of_lt hm hd)) hord)
      rw [mul_pow, ← map_pow C x d, coeff_C_mul, hpow_zero, mul_zero, smul_zero]
  have hfin : ∑ m ∈ Finset.range (n + 1),
      coeff m (PowerSeries.degExp α r) *
        finsum (fun d ↦ coeff d (exp R) • coeff (n - m) ((C x * degExpSubOneDiv α β) ^ d)) =
      ∑ m ∈ Finset.range (n + 1),
        coeff m (PowerSeries.degExp α r) *
          ∑ d ∈ Finset.range (n + 1),
            coeff d (exp R) • coeff (n - m) ((C x * degExpSubOneDiv α β) ^ d) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    refine finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1)) fun d hd ↦ ?_
    rw [Function.mem_support, ne_eq] at hd
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra! hle
    exact hd (hvanish d hle (n - m) (Nat.sub_le n m))
  rw [hfin]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hdiag :
      (∑ d ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        coeff m (PowerSeries.degExp α r) *
          (coeff d (exp R) • coeff (n - m) ((C x * degExpSubOneDiv α β) ^ d))) =
        ∑ d ∈ Finset.range (n + 1),
          x ^ d * coeff n (genStirlingEGF α β r d) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [genStirlingEGF_eq, coeff_smul, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsmul_mul : ∀ m ∈ Finset.range (n + 1),
        coeff m (PowerSeries.degExp α r) *
          (coeff d (exp R) • coeff (n - m) ((C x * degExpSubOneDiv α β) ^ d)) =
        x ^ d * ((d.factorial : ℚ)⁻¹ •
          (coeff m (PowerSeries.degExp α r) * coeff (n - m) (degExpSubOneDiv α β ^ d))) := by
      intro m _
      rw [mul_pow, ← map_pow C x d, coeff_C_mul, coeff_exp, smul_eq_mul, Algebra.smul_def,
        one_div]
      ring
    rw [Finset.sum_congr rfl hsmul_mul, ← Finset.mul_sum, ← Finset.smul_sum]
  rw [hdiag, genBell_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [coeff_genStirlingEGF, Algebra.smul_def, Algebra.smul_def]
  ring

/-- Multiplicative shift law in the `genBellEGF` domain:
$G(x, \alpha, \beta, r + s) = e_\alpha^r(X)\, G(x, \alpha, \beta, s)$. -/
theorem genBellEGF_add (x α β r s : R) :
    genBellEGF x α β (r + s) = PowerSeries.degExp α r * genBellEGF x α β s := by
  rw [genBellEGF_eq, genBellEGF_eq, degExp_add, mul_assoc]

private lemma cast_succ_mul_inv_factorial_rat (n : ℕ) :
    ((n + 1 : ℕ) : R) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul]
  congr 1
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- Formal derivative identity `d⁄dX (degExp α r) = C r * degExp α (r - α)`. -/
theorem derivative_degExp (α r : R) :
    d⁄dX (PowerSeries.degExp α r) = C r * PowerSeries.degExp α (r - α) := by
  ext n
  have hfac : degenerateDescFactorial α r (n + 1) = r * degenerateDescFactorial α (r - α) n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [degenerateDescFactorial_succ α r (n + 1), ih, degenerateDescFactorial_succ α (r - α) n]
      push_cast; ring
  have hc := cast_succ_mul_inv_factorial_rat (R := R) n
  rw [coeff_derivative, coeff_C_mul, coeff_degExp, coeff_degExp, Algebra.smul_def, Algebra.smul_def,
    hfac]
  push_cast at hc ⊢
  linear_combination r * degenerateDescFactorial α (r - α) n * hc

/-- Counterexample to the printed `Dowling.tex:188` formula
$e_\alpha^r(X) \exp\bigl(r X + \frac{e_\alpha^\beta(X) - 1}{\beta}\bigr)$ (which prints a stray
$r X$ and omits $x$):
1. At $(x, \alpha, \beta, r) = (1, 0, 1, 1)$, `[X^1] genBellEGF = 2` whereas the printed series has
   `X^1`-coefficient `3` (isolating the stray $r X$).
2. At $(x, \alpha, \beta, r) = (3, 0, 1, 0)$, `[X^1] genBellEGF = 3` whereas the printed series has
   `X^1`-coefficient `1` (isolating the omitted factor $x$). -/
theorem genBellEGF_erratum_counterexample :
    coeff 1 (genBellEGF (1 : ℚ) 0 1 1) = 2 ∧
      coeff 1
        (PowerSeries.degExp (0 : ℚ) 1 *
          (exp ℚ).subst (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) = 3 ∧
      coeff 1
        (PowerSeries.degExp (0 : ℚ) 1 *
          (exp ℚ).subst (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) ≠
        coeff 1 (genBellEGF (1 : ℚ) 0 1 1) ∧
      coeff 1 (genBellEGF (3 : ℚ) 0 1 0) = 3 ∧
      coeff 1
        (PowerSeries.degExp (0 : ℚ) 0 *
          (exp ℚ).subst (C (0 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) = 1 ∧
      coeff 1
        (PowerSeries.degExp (0 : ℚ) 0 *
          (exp ℚ).subst (C (0 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) ≠
        coeff 1 (genBellEGF (3 : ℚ) 0 1 0) := by
  have hs1 : HasSubst (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hc1 : coeff 1 (genBellEGF (1 : ℚ) 0 1 1) = 2 := by
    simp [coeff_genBellEGF, genBell_one]; norm_num
  have hc2 : coeff 1 (genBellEGF (3 : ℚ) 0 1 0) = 3 := by
    simp [coeff_genBellEGF, genBell_one]
  have hp1 : coeff 1
      (PowerSeries.degExp (0 : ℚ) 1 *
        (exp ℚ).subst (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) = 3 := by
    have hd := congrArg (coeff 0) (Derivation.leibniz (d⁄dX) (PowerSeries.degExp (0 : ℚ) 1)
      ((exp ℚ).subst (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)))
    have hdsum : d⁄dX (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1) =
        1 + PowerSeries.degExp (0 : ℚ) 1 := by
      rw [map_add, derivative_degExpSubOneDiv, sub_zero]
      congr 1
      ext n; cases n <;> simp
    have hdeg1 : d⁄dX (PowerSeries.degExp (0 : ℚ) 1) = PowerSeries.degExp (0 : ℚ) 1 := by
      simpa using derivative_degExp (0 : ℚ) 1
    have hcc : constantCoeff ((exp ℚ).subst (C (1 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs1, finsum_eq_single _ 0]
      · simp
      · intro d hd0; simp [coeff_zero_eq_constantCoeff, zero_pow hd0]
    rw [coeff_derivative, smul_eq_mul, smul_eq_mul,
      derivative_subst hs1, derivative_exp, hdsum, hdeg1] at hd
    simp only [Nat.cast_zero, zero_add, mul_one, map_add, coeff_zero_eq_constantCoeff_apply,
      map_mul, constantCoeff_degExp, hcc, PowerSeries.constantCoeff_one] at hd
    linarith
  have hp2 : coeff 1
      (PowerSeries.degExp (0 : ℚ) 0 *
        (exp ℚ).subst (C (0 : ℚ) * X + degExpSubOneDiv (0 : ℚ) 1)) = 1 := by
    have hgen := genBellEGF_eq (1 : ℚ) 0 1 0
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul] at hgen ⊢
    rw [← hgen]
    simp [coeff_genBellEGF, genBell_one]
  exact ⟨hc1, hp1, by linarith, hc2, hp2, by linarith⟩

/-- Formal derivative ODE for `genBellEGF`:
$\frac{d}{dX} G(x, \alpha, m, r) =
r\, G(x, \alpha, m, r - \alpha) + x\, G(x, \alpha, m, m + r - \alpha)$. -/
theorem derivative_genBellEGF (x α m r : R) :
    d⁄dX (genBellEGF x α m r) =
      C r * genBellEGF x α m (r - α) + C x * genBellEGF x α m (m + r - α) := by
  have hs : HasSubst (C x * degExpSubOneDiv α m) := hasSubst_C_mul_degExpSubOneDiv x α m
  rw [genBellEGF_eq, genBellEGF_eq, genBellEGF_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    derivative_degExp, derivative_subst hs, derivative_exp, Derivation.leibniz, derivative_C,
    smul_zero, add_zero, smul_eq_mul, derivative_degExpSubOneDiv]
  have hcomb : PowerSeries.degExp α r * PowerSeries.degExp α (m - α) =
      PowerSeries.degExp α (m + r - α) := by
    rw [← degExp_add]
    congr 1; ring
  calc PowerSeries.degExp α r *
        ((exp R).subst (C x * degExpSubOneDiv α m) * (C x * PowerSeries.degExp α (m - α))) +
      (exp R).subst (C x * degExpSubOneDiv α m) * (C r * PowerSeries.degExp α (r - α))
      = C r * (PowerSeries.degExp α (r - α) * (exp R).subst (C x * degExpSubOneDiv α m)) +
          C x * ((PowerSeries.degExp α r * PowerSeries.degExp α (m - α)) *
            (exp R).subst (C x * degExpSubOneDiv α m)) := by ring
    _ = C r * (PowerSeries.degExp α (r - α) * (exp R).subst (C x * degExpSubOneDiv α m)) +
          C x * (PowerSeries.degExp α (m + r - α) *
            (exp R).subst (C x * degExpSubOneDiv α m)) := by rw [hcomb]

/-- Linear ODE for `genBellEGF`:
$(1 + \alpha X) \frac{d}{dX} G(x, \alpha, m, r) =
(r + x\, e_\alpha^m(X))\, G(x, \alpha, m, r)$. -/
theorem one_add_C_mul_X_mul_derivative_genBellEGF (x α m r : R) :
    (1 + C α * X) * d⁄dX (genBellEGF x α m r) =
      C r * genBellEGF x α m r + C x * PowerSeries.degExp α m * genBellEGF x α m r := by
  have hs : HasSubst (C x * degExpSubOneDiv α m) := hasSubst_C_mul_degExpSubOneDiv x α m
  rw [genBellEGF_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst hs,
    derivative_exp, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]
  have he := one_add_C_mul_X_mul_derivative_degExp α r
  have hd := one_add_C_mul_X_mul_derivative_degExpSubOneDiv α m
  calc (1 + C α * X) * (PowerSeries.degExp α r *
          ((exp R).subst (C x * degExpSubOneDiv α m) * (C x * d⁄dX (degExpSubOneDiv α m))) +
        (exp R).subst (C x * degExpSubOneDiv α m) * d⁄dX (PowerSeries.degExp α r))
      = ((1 + C α * X) * d⁄dX (PowerSeries.degExp α r)) *
          (exp R).subst (C x * degExpSubOneDiv α m) +
        C x * ((1 + C α * X) * d⁄dX (degExpSubOneDiv α m)) *
          (PowerSeries.degExp α r * (exp R).subst (C x * degExpSubOneDiv α m)) := by ring
    _ = C r * (PowerSeries.degExp α r * (exp R).subst (C x * degExpSubOneDiv α m)) +
          C x * PowerSeries.degExp α m *
            (PowerSeries.degExp α r * (exp R).subst (C x * degExpSubOneDiv α m)) := by
          rw [he, hd]; ring

end GenBellEGF

/-! ### Ring-generic shift and recurrence identities for `genBell` -/

section GenBellIdentities

private lemma genBell_add_r_algebra {R : Type*} [CommRing R] [Algebra ℚ R] (x α β r s : R)
    (n : ℕ) :
    genBell x α β (r + s) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * degenerateDescFactorial α r j * genBell x α β s (n - j) := by
  have hcn := congrArg (coeff n) (genBellEGF_add x α β r s)
  rw [coeff_genBellEGF, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcn
  have hcancel : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hlhs : genBell x α β (r + s) n =
      (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • genBell x α β (r + s) n) := by
    rw [Algebra.smul_def]
    linear_combination -genBell x α β (r + s) n * hcancel
  rw [hlhs, hcn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_degExp, coeff_genBellEGF, Algebra.smul_def, Algebra.smul_def]
  have hinv : (j.factorial : ℚ)⁻¹ * ((n - j).factorial : ℚ)⁻¹ =
      (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) := by
    have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hj0, hnj0, hn0]; linarith
  have hfac : (n.factorial : R) * (algebraMap ℚ R (j.factorial : ℚ)⁻¹ *
      algebraMap ℚ R ((n - j).factorial : ℚ)⁻¹) = (n.choose j : R) := by
    rw [← map_mul, hinv, map_mul, map_natCast, ← mul_assoc, hcancel, one_mul]
  linear_combination degenerateDescFactorial α r j * genBell x α β s (n - j) * hfac

/-- Additive shift identity in $r$ over any commutative ring $A$:
$B_n(x, \alpha, \beta, r + s) = \sum_{j=0}^n \binom{n}{j} (r)_{j, \alpha}\,
B_{n - j}(x, \alpha, \beta, s)$. -/
theorem genBell_add_r {A : Type*} [CommRing A] (x α β r s : A) (n : ℕ) :
    genBell x α β (r + s) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : A) * degenerateDescFactorial α r j * genBell x α β s (n - j) := by
  let ι : MvPolynomial (Fin 5) ℤ →+* MvPolynomial (Fin 5) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  let x₀ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 2
  let x₃ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 3
  let x₄ : MvPolynomial (Fin 5) ℤ := MvPolynomial.X 4
  have hQ := genBell_add_r_algebra (ι x₀) (ι x₁) (ι x₂) (ι x₃) (ι x₄) n
  have hZ : genBell x₀ x₁ x₂ (x₃ + x₄) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : MvPolynomial (Fin 5) ℤ) * degenerateDescFactorial x₁ x₃ j *
          genBell x₀ x₁ x₂ x₄ (n - j) := by
    apply hinj
    simpa only [map_add, map_mul, map_sum, map_natCast, RingHom.map_genBell,
      RingHom.map_degenerateDescFactorial] using hQ
  let φ : MvPolynomial (Fin 5) ℤ →+* A :=
    MvPolynomial.eval₂Hom (Int.castRingHom A) ![x, α, β, r, s]
  have hφ := congrArg φ hZ
  have h0 : φ x₀ = x := MvPolynomial.eval₂Hom_X' _ _ 0
  have h1 : φ x₁ = α := MvPolynomial.eval₂Hom_X' _ _ 1
  have h2 : φ x₂ = β := MvPolynomial.eval₂Hom_X' _ _ 2
  have h3 : φ x₃ = r := MvPolynomial.eval₂Hom_X' _ _ 3
  have h4 : φ x₄ = s := MvPolynomial.eval₂Hom_X' _ _ 4
  simpa only [map_add, map_mul, map_sum, map_natCast, RingHom.map_genBell,
    RingHom.map_degenerateDescFactorial, h0, h1, h2, h3, h4] using hφ

private lemma genBell_succ_shift_algebra {R : Type*} [CommRing R] [Algebra ℚ R] (x α m r : R)
    (n : ℕ) :
    genBell x α m r (n + 1) =
      r * genBell x α m (r - α) n + x * genBell x α m (m + r - α) n := by
  have hcn := congrArg (coeff n) (derivative_genBellEGF x α m r)
  rw [coeff_derivative, map_add, coeff_C_mul, coeff_C_mul, coeff_genBellEGF, coeff_genBellEGF,
    coeff_genBellEGF, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at hcn
  have hcancel : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hc := cast_succ_mul_inv_factorial_rat (R := R) n
  push_cast at hc
  have h1 : (n.factorial : R) *
      (((n : R) + 1) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹) = 1 := by
    rw [hc, hcancel]
  have hlhs_eq : (n.factorial : R) *
      (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * genBell x α m r (n + 1) * ((n : R) + 1)) =
      genBell x α m r (n + 1) := by
    calc (n.factorial : R) *
          (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * genBell x α m r (n + 1) * ((n : R) + 1))
        = (n.factorial : R) * (((n : R) + 1) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹) *
            genBell x α m r (n + 1) := by ring
      _ = genBell x α m r (n + 1) := by rw [h1, one_mul]
  have hrhs_eq : (n.factorial : R) *
      (r * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m (r - α) n) +
        x * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m (m + r - α) n)) =
      r * genBell x α m (r - α) n + x * genBell x α m (m + r - α) n := by
    calc (n.factorial : R) *
          (r * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m (r - α) n) +
            x * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m (m + r - α) n))
        = r * ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            genBell x α m (r - α) n +
          x * ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            genBell x α m (m + r - α) n := by ring
      _ = r * genBell x α m (r - α) n + x * genBell x α m (m + r - α) n := by
          simp only [hcancel, mul_one]
  rw [← hlhs_eq, ← hrhs_eq]
  exact congrArg ((n.factorial : R) * ·) hcn

/-- Shifted-parameter recurrence for `genBell` over any commutative ring $A$:
$B_{n+1}(x, \alpha, m, r) =
r\, B_n(x, \alpha, m, r - \alpha) + x\, B_n(x, \alpha, m, m + r - \alpha)$. -/
theorem genBell_succ_shift {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r (n + 1) =
      r * genBell x α m (r - α) n + x * genBell x α m (m + r - α) n := by
  let ι : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  let x₀ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let x₃ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have hQ := genBell_succ_shift_algebra (ι x₀) (ι x₁) (ι x₂) (ι x₃) n
  have hZ : genBell x₀ x₁ x₂ x₃ (n + 1) =
      x₃ * genBell x₀ x₁ x₂ (x₃ - x₁) n + x₀ * genBell x₀ x₁ x₂ (x₂ + x₃ - x₁) n := by
    apply hinj
    simpa only [map_add, map_sub, map_mul, RingHom.map_genBell] using hQ
  let φ : MvPolynomial (Fin 4) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) ![x, α, m, r]
  have hφ := congrArg φ hZ
  have h0 : φ x₀ = x := MvPolynomial.eval₂Hom_X' _ _ 0
  have h1 : φ x₁ = α := MvPolynomial.eval₂Hom_X' _ _ 1
  have h2 : φ x₂ = m := MvPolynomial.eval₂Hom_X' _ _ 2
  have h3 : φ x₃ = r := MvPolynomial.eval₂Hom_X' _ _ 3
  simpa only [map_add, map_sub, map_mul, RingHom.map_genBell, h0, h1, h2, h3] using hφ

private lemma genBell_succ_rec_algebra {R : Type*} [CommRing R] [Algebra ℚ R] (x α m r : R)
    (n : ℕ) :
    genBell x α m r (n + 1) =
      (r - (n : R) * α) * genBell x α m r n +
        x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * degenerateDescFactorial α m k * genBell x α m r (n - k) := by
  have hcn := congrArg (coeff n) (one_add_C_mul_X_mul_derivative_genBellEGF x α m r)
  have hlhs_coeff :
      coeff n ((1 + C α * X) * d⁄dX (genBellEGF x α m r)) =
        ((n + 1 : ℕ) : R) * coeff (n + 1) (genBellEGF x α m r) +
          (n : R) * α * coeff n (genBellEGF x α m r) := by
    rw [add_mul, one_mul, mul_assoc]
    cases n with
    | zero =>
      simp only [map_add, coeff_C_mul, coeff_zero_X_mul, mul_zero, add_zero, coeff_derivative,
        zero_add, Nat.cast_one, Nat.cast_zero, zero_mul]
      ring
    | succ k =>
      simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative]
      push_cast; ring
  have hdeg : PowerSeries.degExp α m * genBellEGF x α m r = genBellEGF x α m (m + r) := by
    rw [genBellEGF_add]
  have hcancel : (n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  have hc := cast_succ_mul_inv_factorial_rat (R := R) n
  have h1 : (n.factorial : R) *
      (((n + 1 : ℕ) : R) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹) = 1 := by
    rw [hc, hcancel]
  rw [hlhs_coeff, map_add, coeff_C_mul, mul_assoc (C x), hdeg, coeff_C_mul] at hcn
  simp only [coeff_genBellEGF, Algebra.smul_def] at hcn
  have hmul := congrArg ((n.factorial : R) * ·) hcn
  have hlhs_eq : (n.factorial : R) *
      (((n + 1 : ℕ) : R) * (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * genBell x α m r (n + 1)) +
        (n : R) * α * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m r n)) =
      genBell x α m r (n + 1) + (n : R) * α * genBell x α m r n := by
    calc (n.factorial : R) *
          (((n + 1 : ℕ) : R) *
              (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ * genBell x α m r (n + 1)) +
            (n : R) * α * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m r n))
        = (n.factorial : R) * (((n + 1 : ℕ) : R) * algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹) *
              genBell x α m r (n + 1) +
            (n : R) * α * ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
              genBell x α m r n := by ring
      _ = genBell x α m r (n + 1) + (n : R) * α * genBell x α m r n := by
          rw [h1, hcancel, one_mul, mul_one]
  have hrhs_eq : (n.factorial : R) *
      (r * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m r n) +
        x * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m (m + r) n)) =
      r * genBell x α m r n + x * genBell x α m (m + r) n := by
    calc (n.factorial : R) *
          (r * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m r n) +
            x * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * genBell x α m (m + r) n))
        = r * ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) * genBell x α m r n +
          x * ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹) *
            genBell x α m (m + r) n := by ring
      _ = r * genBell x α m r n + x * genBell x α m (m + r) n := by
          simp only [hcancel, mul_one]
  rw [hlhs_eq, hrhs_eq, genBell_add_r] at hmul
  linear_combination hmul

/-- Binomial recurrence for `genBell` over any commutative ring $A$:
$B_{n+1}(x, \alpha, m, r) = (r - n\alpha)\, B_n(x, \alpha, m, r) +
x \sum_{k=0}^n \binom{n}{k} (m)_{k, \alpha}\, B_{n - k}(x, \alpha, m, r)$. -/
theorem genBell_succ_rec {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r (n + 1) =
      (r - (n : A) * α) * genBell x α m r n +
        x * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : A) * degenerateDescFactorial α m k * genBell x α m r (n - k) := by
  let ι : MvPolynomial (Fin 4) ℤ →+* MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective ι := MvPolynomial.map_injective _ Int.cast_injective
  let x₀ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 0
  let x₁ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 1
  let x₂ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 2
  let x₃ : MvPolynomial (Fin 4) ℤ := MvPolynomial.X 3
  have hQ := genBell_succ_rec_algebra (ι x₀) (ι x₁) (ι x₂) (ι x₃) n
  have hZ : genBell x₀ x₁ x₂ x₃ (n + 1) =
      (x₃ - (n : MvPolynomial (Fin 4) ℤ) * x₁) * genBell x₀ x₁ x₂ x₃ n +
        x₀ * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : MvPolynomial (Fin 4) ℤ) * degenerateDescFactorial x₁ x₂ k *
            genBell x₀ x₁ x₂ x₃ (n - k) := by
    apply hinj
    simpa only [map_add, map_sub, map_mul, map_sum, map_natCast, RingHom.map_genBell,
      RingHom.map_degenerateDescFactorial] using hQ
  let φ : MvPolynomial (Fin 4) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) ![x, α, m, r]
  have hφ := congrArg φ hZ
  have h0 : φ x₀ = x := MvPolynomial.eval₂Hom_X' _ _ 0
  have h1 : φ x₁ = α := MvPolynomial.eval₂Hom_X' _ _ 1
  have h2 : φ x₂ = m := MvPolynomial.eval₂Hom_X' _ _ 2
  have h3 : φ x₃ = r := MvPolynomial.eval₂Hom_X' _ _ 3
  simpa only [map_add, map_sub, map_mul, map_sum, map_natCast, RingHom.map_genBell,
    RingHom.map_degenerateDescFactorial, h0, h1, h2, h3] using hφ

/-- Split recurrence for `genBell` over any commutative ring $A$:
$B_{n+1}(x, \alpha, m, r) = r\, B_n(x, \alpha, m, r - \alpha) +
x \sum_{j=0}^n \binom{n}{j} (m + r - \alpha)_{j, \alpha}\, B_{n - j}(x, \alpha, m, 0)$. -/
theorem genBell_succ_split {A : Type*} [CommRing A] (x α m r : A) (n : ℕ) :
    genBell x α m r (n + 1) =
      r * genBell x α m (r - α) n +
        x * ∑ j ∈ Finset.range (n + 1),
          (n.choose j : A) * degenerateDescFactorial α (m + r - α) j * genBell x α m 0 (n - j) := by
  rw [genBell_succ_shift]
  have h := genBell_add_r x α m (m + r - α) 0 n
  rw [add_zero] at h
  rw [h]

end GenBellIdentities

/-! ### Higher-order degenerate $r$-Dowling polynomials (`Dowling.tex:450-545`) -/

section HigherDowlingRing

variable {A : Type*} [CommRing A]

/-- Higher-order degenerate $r$-Dowling polynomials
$D^{\lambda, x}_{m, r}(n; \alpha) = \sum_{k=0}^n (\lambda x)^k S(n, k; \alpha, m, r)$
over any commutative ring $A$. -/
def higherDowling (lam x α m r : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), (lam * x) ^ k * genStirling α m r n k

/-- Unfolding identity for `higherDowling`. -/
theorem higherDowling_def (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r n =
      ∑ k ∈ Finset.range (n + 1), (lam * x) ^ k * genStirling α m r n k := by
  rfl

/-- Equivalence $D^{\lambda, x}_{m, r}(n; \alpha) = B_n(\lambda x, \alpha, m, r)$. -/
theorem higherDowling_eq_genBell (lam x α m r : A) (n : ℕ) :
    higherDowling lam x α m r n = genBell (lam * x) α m r n := by
  rw [higherDowling_def, genBell_def]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

@[simp, grind =] theorem higherDowling_zero (lam x α m r : A) :
    higherDowling lam x α m r 0 = 1 := by
  rw [higherDowling_eq_genBell, genBell_zero]

@[simp, grind =] theorem higherDowling_one (lam x α m r : A) :
    higherDowling lam x α m r 1 = r + lam * x := by
  rw [higherDowling_eq_genBell, genBell_one]

/-- Ring homomorphisms preserve `higherDowling`. -/
theorem RingHom.map_higherDowling {B : Type*} [CommRing B] (f : A →+* B)
    (lam x α m r : A) (n : ℕ) :
    f (higherDowling lam x α m r n) =
      higherDowling (f lam) (f x) (f α) (f m) (f r) n := by
  rw [higherDowling_eq_genBell, higherDowling_eq_genBell, RingHom.map_genBell, map_mul]

end HigherDowlingRing

section HigherDowlingEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating function
$\sum_{n=0}^\infty D^{\lambda, x}_{m, r}(n; \alpha) \frac{X^n}{n!}$. -/
def higherDowlingEGF (lam x α m r : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • higherDowling lam x α m r n

/-- Unfolding identity for `higherDowlingEGF`. -/
theorem higherDowlingEGF_def (lam x α m r : R) :
    higherDowlingEGF lam x α m r =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • higherDowling lam x α m r n := by
  rfl

@[simp, grind =] theorem coeff_higherDowlingEGF (lam x α m r : R) (n : ℕ) :
    coeff n (higherDowlingEGF lam x α m r) =
      (n.factorial : ℚ)⁻¹ • higherDowling lam x α m r n := by
  simp [higherDowlingEGF_def]

/-- Equivalence `higherDowlingEGF lam x α m r = genBellEGF (lam * x) α m r`. -/
theorem higherDowlingEGF_eq_genBellEGF (lam x α m r : R) :
    higherDowlingEGF lam x α m r = genBellEGF (lam * x) α m r := by
  ext n
  rw [coeff_higherDowlingEGF, coeff_genBellEGF, higherDowling_eq_genBell]

/-- Formal EGF identity (`Dowling.tex:528, 533`):
$\sum_{n=0}^\infty D^{\lambda, x}_{m, r}(n; \alpha) \frac{X^n}{n!} =
e_\alpha^r(X) \exp\bigl(x\lambda \frac{e_\alpha^m(X) - 1}{m}\bigr)$ in $R\llbracket X \rrbracket$.
-/
theorem higherDowlingEGF_eq (lam x α m r : R) :
    higherDowlingEGF lam x α m r =
      PowerSeries.degExp α r * (exp R).subst (C (lam * x) * degExpSubOneDiv α m) := by
  rw [higherDowlingEGF_eq_genBellEGF, genBellEGF_eq]

end HigherDowlingEGF

/-! ### Callan's / Cesàro's integral formula (`Dowling.tex:286, 513`) -/

private lemma integral_cos_int_mul {c : ℤ} (hc : c ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((c : ℝ) * θ) = 0 := by
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t : ℝ ↦ Real.sin ((c : ℝ) * t) / (c : ℝ))
        (Real.cos ((c : ℝ) * θ)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (c : ℝ) * t) (c : ℝ) θ := by
      simpa using ((hasDerivAt_id θ).const_mul (c : ℝ))
    simpa [hcR] using (h1.sin).div_const (c : ℝ)
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.cos ((c : ℝ) * θ))
      MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.sin_int_mul_pi]

/-- Trigonometric orthogonality on $[0, \pi]$ for $k \in \mathbb{N}$ and $n \ge 1$:
$\int_0^\pi \sin(k\theta)\sin(n\theta)\,d\theta = \frac{\pi}{2}\delta_{k, n}$. -/
theorem integral_sin_mul_sin (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      if k = n then Real.pi / 2 else 0 := by
  have htwo : ∀ θ : ℝ, 2 * (Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      Real.cos (((k : ℤ) - n : ℤ) * θ) - Real.cos (((k : ℤ) + n : ℤ) * θ) := fun θ ↦ by
    push_cast
    simpa [mul_assoc, sub_mul, add_mul] using Real.two_mul_sin_mul_sin ((k : ℝ) * θ) ((n : ℝ) * θ)
  have hint1 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((k : ℤ) - n : ℤ) * θ))
      MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (((k : ℤ) + n : ℤ) * θ))
      MeasureTheory.volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  have hadd_ne : (k : ℤ) + n ≠ 0 := by omega
  have h2int : 2 * (∫ θ in (0 : ℝ)..Real.pi, Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (((k : ℤ) - n : ℤ) * θ)) -
        ∫ θ in (0 : ℝ)..Real.pi, Real.cos (((k : ℤ) + n : ℤ) * θ) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint1 hint2]
    exact intervalIntegral.integral_congr fun θ _ ↦ htwo θ
  rw [integral_cos_int_mul hadd_ne, sub_zero] at h2int
  split_ifs with hkn
  · subst hkn
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h2int
    linarith
  · have hsub_ne : (k : ℤ) - n ≠ 0 := by omega
    rw [integral_cos_int_mul hsub_ne] at h2int
    linarith

/-- Callan's / Cesàro's integral identity (`Dowling.tex:286, 513`):
for all $j \in \mathbb{R}$ and $n \ge 1$,
$\mathrm{Im} \int_0^\pi e^{j e^{i\theta}} \sin(n\theta)\,d\theta =
\frac{\pi}{2}\frac{j^n}{n!}$. -/
theorem cesaro_integral_eq (j : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ θ in (0 : ℝ)..Real.pi,
      Complex.exp ((j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
        (Real.sin ((n : ℝ) * θ) : ℂ)).im =
      Real.pi / 2 * (j ^ n / (n.factorial : ℝ)) := by
  let f : ℝ → ℂ := fun θ ↦
    Complex.exp ((j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * (Real.sin ((n : ℝ) * θ) : ℂ)
  have hf_cont : Continuous f := by fun_prop
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 Real.pi :=
    hf_cont.intervalIntegrable 0 Real.pi
  have him_comm :
      (∫ θ in (0 : ℝ)..Real.pi, f θ).im = ∫ θ in (0 : ℝ)..Real.pi, (f θ).im := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.intervalIntegral_comp_comm hf_int).symm
  let g : ℕ → ℝ → ℝ := fun k θ ↦
    (j ^ k / (k.factorial : ℝ)) * (Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ))
  have hterm_im : ∀ k : ℕ, ∀ θ : ℝ,
      (((j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k / (k.factorial : ℂ) *
        (Real.sin ((n : ℝ) * θ) : ℂ)).im = g k θ := fun k θ ↦ by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) ^ k =
        Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have hre : ((j : ℂ) ^ k / (k.factorial : ℂ)) * (Real.sin ((n : ℝ) * θ) : ℂ) =
        (((j ^ k / (k.factorial : ℝ)) * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) := by
      push_cast; rfl
    have hsplit : ((j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k / (k.factorial : ℂ) *
        (Real.sin ((n : ℝ) * θ) : ℂ) =
        (((j ^ k / (k.factorial : ℝ)) * Real.sin ((n : ℝ) * θ) : ℝ) : ℂ) *
          Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I) := by
      rw [mul_pow, hexp]
      linear_combination (Complex.exp (((k : ℝ) * θ : ℝ) * Complex.I)) * hre
    rw [hsplit, Complex.im_ofReal_mul, Complex.exp_mul_I]
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add]
    dsimp only [g]
    ring
  have hsum_pt : ∀ θ : ℝ, ∑' k : ℕ, g k θ = (f θ).im := fun θ ↦ by
    have hexp_sum :=
      (NormedSpace.expSeries_div_hasSum_exp ((j : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).mul_right
        (Real.sin ((n : ℝ) * θ) : ℂ)
    rw [← Complex.exp_eq_exp_ℂ] at hexp_sum
    have him_sum := Complex.imCLM.hasSum hexp_sum
    simp only [Complex.imCLM_apply] at him_sum
    exact (him_sum.congr_fun fun k ↦ (hterm_im k θ).symm).tsum_eq
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 Real.pi)
  have hg_int : ∀ k : ℕ, MeasureTheory.Integrable (g k) μ := fun k ↦ by
    have hc : Continuous (g k) := by fun_prop
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg_bound : ∀ k : ℕ, ∫ θ, ‖g k θ‖ ∂μ ≤ Real.pi * (|j| ^ k / (k.factorial : ℝ)) := fun k ↦ by
    have hconst : MeasureTheory.Integrable (fun _ : ℝ ↦ |j| ^ k / (k.factorial : ℝ)) μ :=
      ((continuous_const : Continuous (fun _ : ℝ ↦ |j| ^ k / (k.factorial : ℝ))).integrableOn_Icc
        (a := 0) (b := Real.pi)).mono_set Set.Ioc_subset_Icc_self
    have hle : ∀ θ : ℝ, ‖g k θ‖ ≤ |j| ^ k / (k.factorial : ℝ) := fun θ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_mul]
      have hss : |Real.sin ((k : ℝ) * θ)| * |Real.sin ((n : ℝ) * θ)| ≤ 1 := by
        calc |Real.sin ((k : ℝ) * θ)| * |Real.sin ((n : ℝ) * θ)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hk0 : (0 : ℝ) ≤ |j| ^ k / (k.factorial : ℝ) :=
        div_nonneg (pow_nonneg (abs_nonneg j) k) (Nat.cast_nonneg _)
      exact mul_le_of_le_one_right hk0 hss
    have hint_le : ∫ θ, ‖g k θ‖ ∂μ ≤ ∫ _ : ℝ, |j| ^ k / (k.factorial : ℝ) ∂μ :=
      MeasureTheory.integral_mono (hg_int k).norm hconst hle
    have hmeas : ∫ _ : ℝ, |j| ^ k / (k.factorial : ℝ) ∂μ =
        Real.pi * (|j| ^ k / (k.factorial : ℝ)) := by
      rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
        Real.volume_real_Ioc_of_le Real.pi_pos.le, sub_zero, smul_eq_mul]
    linarith
  have hg_summable : Summable fun k : ℕ ↦ ∫ θ, ‖g k θ‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
      hg_bound ((Real.summable_pow_div_factorial |j|).mul_left Real.pi)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hg_int hg_summable
  rw [him_comm, intervalIntegral.integral_of_le Real.pi_pos.le]
  have hf_eq_tsum : (∫ θ in Set.Ioc 0 Real.pi, (f θ).im) =
      ∫ θ, (∑' k : ℕ, g k θ) ∂μ := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (hsum_pt θ).symm
  rw [hf_eq_tsum, ← htsum_int]
  have hterm_int : ∀ k : ℕ, (∫ θ, g k θ ∂μ) =
      if k = n then Real.pi / 2 * (j ^ n / (n.factorial : ℝ)) else 0 := fun k ↦ by
    change (∫ θ in Set.Ioc 0 Real.pi,
      (j ^ k / (k.factorial : ℝ)) * (Real.sin ((k : ℝ) * θ) * Real.sin ((n : ℝ) * θ))) = _
    rw [← intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_const_mul,
      integral_sin_mul_sin k hn]
    split_ifs with hkn
    · subst hkn; ring
    · simp
  simp_rw [hterm_int]
  exact tsum_ite_eq n _

end Papers.arxiv_2510_20684
