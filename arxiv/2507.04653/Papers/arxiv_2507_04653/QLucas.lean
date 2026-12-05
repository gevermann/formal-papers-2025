module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lin-Yue Li, Rong-Hua Wang, "$q$-Congruences
   for Z.-W. Sun's generalized polynomials $w^{(α)}_k(x)$", arXiv:2507.04653,
   https://arxiv.org/abs/2507.04653v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_04653/README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.BigOperators.Finsupp.Fin
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial

import PaperLib.Algebra.QuantumGroup.QuantumInteger.Binomial
import PaperLib.RingTheory.HabiroRing.Cyclotomic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.QuantumGroups.QuantumInteger.Laurent.Lucas

/-!
# Asymmetric Laurent $q$-Analogues, Cyclotomic Divisibility, and Sagan's $q$-Lucas Theorem

This module develops the Laurent-polynomial $q$-analogue infrastructure for Li and Wang
(`arXiv:2507.04653v1`), proved under standard Lean axioms over $\mathbb{Z}[T, T^{-1}]$ (where $T^1$
represents $q$) and the univariate polynomial ring $(\mathbb{Z}[T, T^{-1}])[X]$ (where $X$
represents $x$).

## Main declarations

- `Papers.arxiv_2507_04653.laurentQInt`: asymmetric signed $q$-integers
  $[n]_q = (1 - q^n)/(1 - q)$ in $\mathbb{Z}[T, T^{-1}]$, together with symmetry cancellation
  identities and $q = 1$ specialization.
- `Papers.arxiv_2507_04653.laurentSubSq`, `Papers.arxiv_2507_04653.polyLaurSubSq`, and
  `Papers.arxiv_2507_04653.polyLaurEvalOne`: the $q \mapsto q^2$ ring endomorphisms on
  $\mathbb{Z}[T, T^{-1}]$ and $(\mathbb{Z}[T, T^{-1}])[X]$, and coefficientwise specialization
  $q \mapsto 1$ from $(\mathbb{Z}[T, T^{-1}])[X]$ to $\mathbb{Z}[X]$.
- `Papers.arxiv_2507_04653.laurentCyclotomic` and
  `Papers.arxiv_2507_04653.irreducible_cyclotomic_int`: cyclotomic polynomials $\Phi_d(q)$
  embedded into $\mathbb{Z}[T, T^{-1}]$, irreducibility of $\Phi_d$ in $\mathbb{Z}[X]$, parity
  substitution rules (Lemma 3.1), cancellation of $2$, and pairwise-coprime product divisibility
  over $\mathbb{Z}[T, T^{-1}]$ and $(\mathbb{Z}[T, T^{-1}])[X]$.
- `Papers.arxiv_2507_04653.laurentQBinom`, `Papers.arxiv_2507_04653.intBinom`: signed
  asymmetric $q$-binomial coefficients $\begin{bmatrix} n \\ k \end{bmatrix}_q$ in
  $\mathbb{Z}[T, T^{-1}]$ and two-sided integer binomial coefficients $\binom{a}{s} \in \mathbb{Z}$.
- `Papers.arxiv_2507_04653.laurentQBinom_lucas`: Sagan's $q$-Lucas congruence modulo $\Phi_d(q)$
  for all integer indices $a, b, s, t \in \mathbb{Z}$ with $0 \le b, t \le d - 1$.

## Source correspondence

- Section 1, lines 190–198 & 214–218 of `arXiv:2507.04653v1`: `laurentQInt`, `laurentQBinom`,
  `irreducible_cyclotomic_int`.
- Section 2, line 296 & Lemma 2.3: `laurentQInt_eq_prod_laurentCyclotomic`,
  `laurentQBinom_lucas`.
- Section 3, Lemma 3.1: `laurentCyclotomic_dvd_subSq_of_odd`,
  `laurentSubSq_laurentCyclotomic_of_even`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_04653

open scoped Polynomial LaurentPolynomial

/-! ### 1. Asymmetric Laurent $q$-integers and $q \mapsto q^2$ substitution -/

/-- The asymmetric signed $q$-integer $[n]_q = (1 - q^n) / (1 - q)$ in $\mathbb{Z}[T, T^{-1}]$,
where $q = T^1$. -/
noncomputable def laurentQInt (n : ℤ) : ℤ[T;T⁻¹] :=
  QAnalogue.signedQInt (LaurentPolynomial.genericUnit ℤ) n

/-- Explicit unfolding of `laurentQInt` in terms of `QAnalogue.signedQInt`. -/
lemma laurentQInt_def (n : ℤ) :
    laurentQInt n = QAnalogue.signedQInt (LaurentPolynomial.genericUnit ℤ) n := rfl

@[simp, grind =]
lemma laurentQInt_zero : laurentQInt 0 = 0 := by
  simp [laurentQInt_def]

@[simp, grind =]
lemma laurentQInt_one : laurentQInt 1 = 1 := by
  simp [laurentQInt_def]

/-- For $n \in \mathbb{N}$, `laurentQInt n` is the Laurent embedding of `QAnalogue.polyQInt ℤ n`. -/
lemma laurentQInt_natCast (n : ℕ) :
    laurentQInt (n : ℤ) = (QAnalogue.polyQInt ℤ n).toLaurent := by
  rw [laurentQInt_def, QAnalogue.signedQInt_natCast, QAnalogue.polyQInt_def,
    QAnalogue.map_qInt Polynomial.toLaurent, Polynomial.toLaurent_X,
    LaurentPolynomial.genericUnit_val]

/-- Defining telescoping identity $(1 - q) [n]_q = 1 - q^n$ in $\mathbb{Z}[T, T^{-1}]$. -/
lemma one_sub_T_mul_laurentQInt (n : ℤ) :
    (1 - LaurentPolynomial.T 1) * laurentQInt n = 1 - LaurentPolynomial.T n := by
  simpa [laurentQInt_def] using
    QAnalogue.one_sub_mul_signedQInt (LaurentPolynomial.genericUnit ℤ) n

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ in $\mathbb{Z}[T, T^{-1}]$. -/
lemma laurentQInt_mul_T_sub_one (n : ℤ) :
    laurentQInt n * (LaurentPolynomial.T 1 - 1) = LaurentPolynomial.T n - 1 := by
  simpa [laurentQInt_def] using
    QAnalogue.signedQInt_mul_sub_one (LaurentPolynomial.genericUnit ℤ) n

/-- Addition rule $[m + n]_q = [m]_q + q^m [n]_q$ in $\mathbb{Z}[T, T^{-1}]$. -/
lemma laurentQInt_add (m n : ℤ) :
    laurentQInt (m + n) = laurentQInt m + LaurentPolynomial.T m * laurentQInt n := by
  simpa [laurentQInt_def] using
    QAnalogue.signedQInt_add (LaurentPolynomial.genericUnit ℤ) m n

/-- Negation rule $[-n]_q = -q^{-n} [n]_q$ in $\mathbb{Z}[T, T^{-1}]$. -/
lemma laurentQInt_neg (n : ℤ) :
    laurentQInt (-n) = -LaurentPolynomial.T (-n) * laurentQInt n := by
  have h := QAnalogue.signedQInt_neg (LaurentPolynomial.genericUnit ℤ) n
  simp only [laurentQInt_def, LaurentPolynomial.genericUnit_zpow_val, neg_mul] at h ⊢
  exact h

/-- General reflection cancellation $[k]_q q^a + [-k]_q q^{a + k} = 0$ for all $k, a \in \mathbb{Z}$
in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentQInt_mul_T_add_neg (k a : ℤ) :
    laurentQInt k * LaurentPolynomial.T a +
      laurentQInt (-k) * LaurentPolynomial.T (a + k) = 0 := by
  have h1 : laurentQInt (-k) * LaurentPolynomial.T (a + k) =
      -(laurentQInt k * LaurentPolynomial.T a) := by
    rw [laurentQInt_neg, neg_mul, neg_mul, mul_comm (LaurentPolynomial.T (-k)) (laurentQInt k),
      mul_assoc, ← LaurentPolynomial.T_add, show -k + (a + k) = a by ring]
  rw [h1, add_neg_cancel]

/-- Odd reflection cancellation $[2b + 1]_q q^{-1 - b} + [-2b - 1]_q q^b = 0$. -/
theorem laurentQInt_odd_symm_cancel (b : ℤ) :
    laurentQInt (2 * b + 1) * LaurentPolynomial.T (-1 - b) +
      laurentQInt (-2 * b - 1) * LaurentPolynomial.T b = 0 := by
  have h := laurentQInt_mul_T_add_neg (2 * b + 1) (-1 - b)
  rwa [show -(2 * b + 1) = -2 * b - 1 by ring,
    show -1 - b + (2 * b + 1) = b by ring] at h

/-- Even reflection cancellation $[2(b + 1)]_q q^{-b - 2} + [-2(b + 1)]_q q^b = 0$. -/
theorem laurentQInt_even_symm_cancel (b : ℤ) :
    laurentQInt (2 * (b + 1)) * LaurentPolynomial.T (-b - 2) +
      laurentQInt (-2 * (b + 1)) * LaurentPolynomial.T b = 0 := by
  have h := laurentQInt_mul_T_add_neg (2 * (b + 1)) (-b - 2)
  rwa [show -(2 * (b + 1)) = -2 * (b + 1) by ring,
    show -b - 2 + 2 * (b + 1) = b by ring] at h

/-- Specialization of `laurentQInt n` at $q = 1 \in \mathbb{Z}^\times$ recovers $n$. -/
@[simp, grind =]
theorem laurentEval_one_laurentQInt (n : ℤ) :
    TauCeti.laurentEval (1 : ℤˣ) (laurentQInt n) = n := by
  have h := QAnalogue.map_signedQInt (TauCeti.laurentEval (1 : ℤˣ)).toRingHom
    (LaurentPolynomial.genericUnit ℤ) n
  have hu : Units.map (TauCeti.laurentEval (1 : ℤˣ)).toRingHom.toMonoidHom
      (LaurentPolynomial.genericUnit ℤ) = (1 : ℤˣ) := by
    ext
    simp
  simpa [laurentQInt_def, hu] using h

/-- The ring endomorphism $q \mapsto q^2$ on $\mathbb{Z}[T, T^{-1}]$, sending
$T^m \mapsto T^{2m}$. -/
noncomputable def laurentSubSq : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (2 : ℤ))).toRingHom

/-- Explicit unfolding of `laurentSubSq`. -/
lemma laurentSubSq_def :
    laurentSubSq =
      (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (2 : ℤ))).toRingHom := rfl

@[simp, grind =]
lemma laurentSubSq_T (m : ℤ) :
    laurentSubSq (LaurentPolynomial.T m) = LaurentPolynomial.T (2 * m) := by
  change AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (2 : ℤ))
    (LaurentPolynomial.T m) = LaurentPolynomial.T (2 * m)
  rw [LaurentPolynomial.mapDomainAlgHom_mulRight_T, mul_comm]

/-- `laurentSubSq` fixes constant Laurent polynomials `C c`. -/
@[grind =]
lemma laurentSubSq_C (c : ℤ) :
    laurentSubSq (LaurentPolynomial.C c) = LaurentPolynomial.C c := by
  change AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (2 : ℤ))
    (LaurentPolynomial.C c) = LaurentPolynomial.C c
  rw [LaurentPolynomial.C_eq_algebraMap, AlgHom.commutes]

/-- Compatibility of `laurentSubSq` with `Polynomial.toLaurent` and `Polynomial.expand ℤ 2`. -/
@[simp, grind =]
lemma laurentSubSq_toLaurent (p : ℤ[X]) :
    laurentSubSq p.toLaurent = (Polynomial.expand ℤ 2 p).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, map_mul, laurentSubSq_C, laurentSubSq_T,
      Polynomial.expand_monomial, Polynomial.toLaurent_C_mul_T, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm (n : ℤ) 2]

/-- Substituting $q \mapsto q^2$ in `laurentQInt k` gives $[k]_{q^2}$. -/
lemma laurentSubSq_laurentQInt (k : ℤ) :
    laurentSubSq (laurentQInt k) =
      QAnalogue.signedQInt (LaurentPolynomial.genericUnit ℤ ^ 2) k := by
  have h := QAnalogue.map_signedQInt laurentSubSq (LaurentPolynomial.genericUnit ℤ) k
  have hu : Units.map laurentSubSq.toMonoidHom (LaurentPolynomial.genericUnit ℤ) =
      LaurentPolynomial.genericUnit ℤ ^ 2 := by
    ext
    simp [sq, ← LaurentPolynomial.T_add]
  rwa [← laurentQInt_def, hu] at h

/-- Specialization of `laurentSubSq f` at $q = 1 \in \mathbb{Z}^\times$ agrees with specialization
of `f` at $q = 1$. -/
@[simp, grind =]
lemma laurentEval_one_laurentSubSq (f : ℤ[T;T⁻¹]) :
    TauCeti.laurentEval (1 : ℤˣ) (laurentSubSq f) = TauCeti.laurentEval (1 : ℤˣ) f := by
  have h := DFunLike.congr_fun
    (TauCeti.laurentEval_comp_mapDomainAlgHom_mulRight (R := ℤ) (1 : ℤˣ) 2) f
  rw [AlgHom.comp_apply, one_zpow] at h
  exact h

/-- The coefficientwise lift of `laurentSubSq` ($q \mapsto q^2$) to $(\mathbb{Z}[T, T^{-1}])[X]$. -/
noncomputable def polyLaurSubSq : (ℤ[T;T⁻¹])[X] →+* (ℤ[T;T⁻¹])[X] :=
  Polynomial.mapRingHom laurentSubSq

/-- Explicit unfolding of `polyLaurSubSq`. -/
lemma polyLaurSubSq_def : polyLaurSubSq = Polynomial.mapRingHom laurentSubSq := rfl

@[simp, grind =]
lemma polyLaurSubSq_C (f : ℤ[T;T⁻¹]) :
    polyLaurSubSq (Polynomial.C f) = Polynomial.C (laurentSubSq f) := by
  simp [polyLaurSubSq_def]

@[simp, grind =]
lemma polyLaurSubSq_X :
    polyLaurSubSq Polynomial.X = Polynomial.X := by
  simp [polyLaurSubSq_def]

@[simp, grind =]
lemma coeff_polyLaurSubSq (P : (ℤ[T;T⁻¹])[X]) (i : ℕ) :
    (polyLaurSubSq P).coeff i = laurentSubSq (P.coeff i) := by
  simp [polyLaurSubSq_def]

/-- Coefficientwise specialization at $q = 1 \in \mathbb{Z}^\times$, mapping
$(\mathbb{Z}[T, T^{-1}])[X] \to \mathbb{Z}[X]$. -/
noncomputable def polyLaurEvalOne : (ℤ[T;T⁻¹])[X] →+* ℤ[X] :=
  Polynomial.mapRingHom (TauCeti.laurentEval (1 : ℤˣ)).toRingHom

/-- Explicit unfolding of `polyLaurEvalOne`. -/
lemma polyLaurEvalOne_def :
    polyLaurEvalOne = Polynomial.mapRingHom (TauCeti.laurentEval (1 : ℤˣ)).toRingHom := rfl

@[simp, grind =]
lemma polyLaurEvalOne_C (f : ℤ[T;T⁻¹]) :
    polyLaurEvalOne (Polynomial.C f) = Polynomial.C (TauCeti.laurentEval (1 : ℤˣ) f) := by
  simp [polyLaurEvalOne_def]

@[simp, grind =]
lemma polyLaurEvalOne_X :
    polyLaurEvalOne Polynomial.X = Polynomial.X := by
  simp [polyLaurEvalOne_def]

@[simp, grind =]
lemma coeff_polyLaurEvalOne (P : (ℤ[T;T⁻¹])[X]) (i : ℕ) :
    (polyLaurEvalOne P).coeff i = TauCeti.laurentEval (1 : ℤˣ) (P.coeff i) := by
  simp [polyLaurEvalOne_def]

@[simp, grind =]
lemma polyLaurEvalOne_polyLaurSubSq (P : (ℤ[T;T⁻¹])[X]) :
    polyLaurEvalOne (polyLaurSubSq P) = polyLaurEvalOne P := by
  ext i
  simp [coeff_polyLaurEvalOne, coeff_polyLaurSubSq, laurentEval_one_laurentSubSq]

/-! ### 2. Cyclotomic polynomials, parity substitution, and coprime product divisibility -/

/-- The $d$-th cyclotomic polynomial $\Phi_d(q)$ embedded in $\mathbb{Z}[T, T^{-1}]$. -/
noncomputable def laurentCyclotomic (d : ℕ) : ℤ[T;T⁻¹] :=
  (Polynomial.cyclotomic d ℤ).toLaurent

/-- Explicit unfolding of `laurentCyclotomic`. -/
lemma laurentCyclotomic_def (d : ℕ) :
    laurentCyclotomic d = (Polynomial.cyclotomic d ℤ).toLaurent := rfl

/-- Irreducibility of the cyclotomic polynomial $\Phi_d(X)$ in $\mathbb{Z}[X]$ for $d \ge 1$. -/
theorem irreducible_cyclotomic_int {d : ℕ} (hd : 1 ≤ d) :
    Irreducible (Polynomial.cyclotomic d ℤ) :=
  Polynomial.cyclotomic.irreducible hd

/-- Cyclotomic factorization $[n]_q = \prod_{d \mid n,\, d > 1} \Phi_d(q)$ in
$\mathbb{Z}[T, T^{-1}]$ for $n \ge 1$. -/
theorem laurentQInt_eq_prod_laurentCyclotomic {n : ℕ} (hn : 1 ≤ n) :
    laurentQInt (n : ℤ) = ∏ d ∈ n.divisors.erase 1, laurentCyclotomic d := by
  rw [laurentQInt_natCast, QAnalogue.polyQInt_eq_prod_cyclotomic ℤ hn, map_prod]
  rfl

/-- If $d \mid n$ and $d > 1$, then $\Phi_d(q) \mid [n]_q$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentCyclotomic_dvd_laurentQInt {d n : ℕ} (hd : d ∣ n) (hd1 : 1 < d) :
    laurentCyclotomic d ∣ laurentQInt (n : ℤ) := by
  rw [laurentCyclotomic_def, laurentQInt_natCast]
  exact map_dvd Polynomial.toLaurent (QAnalogue.cyclotomic_dvd_polyQInt ℤ hd (by omega))

/-- For odd $d > 1$, $\Phi_d(X)$ divides $\Phi_d(X^2)$ in $\mathbb{Z}[X]$. -/
theorem cyclotomic_dvd_expand_two_of_odd {d : ℕ} (hd1 : 1 < d) (hd : Odd d) :
    Polynomial.cyclotomic d ℤ ∣ Polynomial.expand ℤ 2 (Polynomial.cyclotomic d ℤ) := by
  have hd_pos : 0 < d := lt_trans zero_lt_one hd1
  have hndvd : ¬ 2 ∣ d := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd] at hd
    exact hd
  have _ : NeZero d := .of_pos hd_pos
  rw [Polynomial.cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two hndvd ℤ]
  exact dvd_mul_left _ _

/-- For odd $d > 1$, $\Phi_d(q)$ divides $\Phi_d(q^2)$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentCyclotomic_dvd_subSq_of_odd {d : ℕ} (hd1 : 1 < d) (hd : Odd d) :
    laurentCyclotomic d ∣ laurentSubSq (laurentCyclotomic d) := by
  rw [laurentCyclotomic_def, laurentSubSq_toLaurent]
  exact map_dvd Polynomial.toLaurent (cyclotomic_dvd_expand_two_of_odd hd1 hd)

/-- For even $d$, $\Phi_d(X^2) = \Phi_{2d}(X)$ in $\mathbb{Z}[X]$. -/
theorem expand_two_cyclotomic_of_even {d : ℕ} (hd : Even d) :
    Polynomial.expand ℤ 2 (Polynomial.cyclotomic d ℤ) = Polynomial.cyclotomic (2 * d) ℤ := by
  rw [even_iff_two_dvd] at hd
  rw [Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two hd ℤ, mul_comm]

/-- For even $d$, $\Phi_d(q^2) = \Phi_{2d}(q)$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentSubSq_laurentCyclotomic_of_even {d : ℕ} (hd : Even d) :
    laurentSubSq (laurentCyclotomic d) = laurentCyclotomic (2 * d) := by
  rw [laurentCyclotomic_def, laurentSubSq_toLaurent, expand_two_cyclotomic_of_even hd,
    laurentCyclotomic_def]

/-! #### Monic Laurent divisibility, cancellation of `2`, and coprime products -/

private lemma isCoprime_X_pow_of_eval_zero_isUnit {f : ℤ[X]} (hf : IsUnit (f.eval 0)) (m : ℕ) :
    IsCoprime f (Polynomial.X ^ m) := by
  refine IsCoprime.pow_right ?_
  obtain ⟨u, hu⟩ := hf
  have hdiv : Polynomial.X ∣ f - Polynomial.C (f.eval 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self]
  obtain ⟨q, hq⟩ := hdiv
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ), -Polynomial.C (↑u⁻¹ : ℤ) * q, ?_⟩
  have h1 : Polynomial.C (↑u⁻¹ : ℤ) * Polynomial.C (f.eval 0) = 1 := by
    rw [← map_mul, ← hu, Units.inv_mul, map_one]
  have hf_eq : f - q * Polynomial.X = Polynomial.C (f.eval 0) := by
    linear_combination hq
  calc
    Polynomial.C (↑u⁻¹ : ℤ) * f + -Polynomial.C (↑u⁻¹ : ℤ) * q * Polynomial.X
      = Polynomial.C (↑u⁻¹ : ℤ) * (f - q * Polynomial.X) := by ring
    _ = Polynomial.C (↑u⁻¹ : ℤ) * Polynomial.C (f.eval 0) := by rw [hf_eq]
    _ = 1 := h1

private lemma isUnit_eval_zero_cyclotomic {d : ℕ} (hd : 1 ≤ d) :
    IsUnit ((Polynomial.cyclotomic d ℤ).eval 0) := by
  have h := congrArg (Polynomial.eval (0 : ℤ))
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  rw [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega : d ≠ 0), Polynomial.eval_one, zero_sub] at h
  have hmem : d ∈ d.divisors := Nat.mem_divisors_self d (by omega)
  have hdvd : (Polynomial.cyclotomic d ℤ).eval 0 ∣ (-1 : ℤ) := by
    rw [← h]
    exact Finset.dvd_prod_of_mem (fun i ↦ (Polynomial.cyclotomic i ℤ).eval 0) hmem
  exact isUnit_of_dvd_unit hdvd isUnit_one.neg

private lemma toLaurent_dvd_toLaurent_iff {f h : ℤ[X]} (hf0 : IsUnit (f.eval 0)) :
    f.toLaurent ∣ h.toLaurent ↔ f ∣ h := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, map_dvd Polynomial.toLaurent⟩
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow u
  have hmul : (h * Polynomial.X ^ m).toLaurent = (f * g).toLaurent := by
    rw [map_mul, Polynomial.toLaurent_X_pow, hu, mul_assoc, ← hg, map_mul]
  have hpoly : f ∣ h * Polynomial.X ^ m :=
    ⟨g, Polynomial.toLaurent_injective hmul⟩
  exact (isCoprime_X_pow_of_eval_zero_isUnit hf0 m).dvd_of_dvd_mul_right hpoly

/-- A constant Laurent polynomial `C d` divides `P ∈ (ℤ[T;T⁻¹])[X]` if and only if `d` divides
every coefficient of `P` in `ℤ[T;T⁻¹]`. -/
theorem C_dvd_iff_forall_dvd_coeff (d : ℤ[T;T⁻¹]) (P : (ℤ[T;T⁻¹])[X]) :
    Polynomial.C d ∣ P ↔ ∀ i : ℕ, d ∣ P.coeff i := by
  classical
  refine ⟨fun ⟨Q, hQ⟩ i ↦ ?_, fun h ↦ ?_⟩
  · rw [hQ, Polynomial.coeff_C_mul]
    exact dvd_mul_right d (Q.coeff i)
  · choose q hq using h
    refine ⟨∑ i ∈ P.support, Polynomial.C (q i) * Polynomial.X ^ i, ?_⟩
    conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul, ← hq i]

/-- If `f ∈ ℤ[X]` is monic and `f ∣ 2 * g` in `ℤ[X]`, then `f ∣ g` in `ℤ[X]`. -/
private lemma dvd_of_monic_dvd_two_mul {f g : ℤ[X]} (hf : f.Monic) (h : f ∣ 2 * g) :
    f ∣ g := by
  obtain ⟨u, hu⟩ := h
  have hmod2 : Polynomial.map (Int.castRingHom (ZMod 2)) (f * u) = 0 := by
    rw [← hu, Polynomial.map_mul, Polynomial.map_ofNat]
    have h2 : (2 : (ZMod 2)[X]) = 0 :=
      (Nat.cast_two (R := (ZMod 2)[X])).symm.trans (CharP.cast_eq_zero (ZMod 2)[X] 2)
    rw [h2, zero_mul]
  rw [Polynomial.map_mul] at hmod2
  have hreg : IsRegular (Polynomial.map (Int.castRingHom (ZMod 2)) f) :=
    (hf.map (Int.castRingHom (ZMod 2))).isRegular
  have hu0 : Polynomial.map (Int.castRingHom (ZMod 2)) u = 0 := by
    have hmul0 :
        Polynomial.map (Int.castRingHom (ZMod 2)) f *
          Polynomial.map (Int.castRingHom (ZMod 2)) u =
        Polynomial.map (Int.castRingHom (ZMod 2)) f * 0 := by
      simpa using hmod2
    exact hreg.left hmul0
  have heven : ∀ i : ℕ, 2 ∣ u.coeff i := fun i ↦ by
    have hi := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff i) hu0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at hi
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] at hi
  choose v hv using heven
  let V : ℤ[X] := ∑ i ∈ u.support, Polynomial.C (v i) * Polynomial.X ^ i
  have hu_eq : u = 2 * V := by
    conv_lhs => rw [u.as_sum_support_C_mul_X_pow]
    have hC2 : (2 : ℤ[X]) = Polynomial.C 2 := map_ofNat Polynomial.C 2
    rw [hC2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul, ← hv i]
  refine ⟨V, ?_⟩
  have hcancel : (2 : ℤ[X]) * g = (2 : ℤ[X]) * (f * V) := by
    calc
      (2 : ℤ[X]) * g = f * u := hu
      _ = (2 : ℤ[X]) * (f * V) := by rw [hu_eq]; ring
  have h2ne : (2 : ℤ[X]) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h0
    norm_num at hc
  exact mul_left_cancel₀ h2ne hcancel

/-- For every $d \ge 1$, $\Phi_d(q)$ cancels factors of $2$ in $\mathbb{Z}[T, T^{-1}]$:
if $\Phi_d(q) \mid 2 L$, then $\Phi_d(q) \mid L$. -/
theorem laurentCyclotomic_dvd_of_dvd_two_mul {d : ℕ} (hd : 1 ≤ d) {L : ℤ[T;T⁻¹]}
    (h : laurentCyclotomic d ∣ 2 * L) : laurentCyclotomic d ∣ L := by
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow L
  have hshift : (Polynomial.cyclotomic d ℤ).toLaurent ∣ (2 * g).toLaurent := by
    have h2 : (2 : ℤ[X]).toLaurent = (2 : ℤ[T;T⁻¹]) := map_ofNat Polynomial.toLaurent 2
    rw [map_mul, h2, hg, ← mul_assoc]
    exact dvd_mul_of_dvd_left h (LaurentPolynomial.T m)
  have hpoly : Polynomial.cyclotomic d ℤ ∣ 2 * g :=
    (toLaurent_dvd_toLaurent_iff (isUnit_eval_zero_cyclotomic hd)).mp hshift
  have hdvd_g : Polynomial.cyclotomic d ℤ ∣ g :=
    dvd_of_monic_dvd_two_mul (Polynomial.cyclotomic.monic d ℤ) hpoly
  have hdvd_Lg : laurentCyclotomic d ∣ L * LaurentPolynomial.T m := by
    rw [← hg, laurentCyclotomic_def]
    exact map_dvd Polynomial.toLaurent hdvd_g
  obtain ⟨u, hu⟩ := hdvd_Lg
  refine ⟨u * LaurentPolynomial.T (-m), ?_⟩
  calc
    L = L * LaurentPolynomial.T m * LaurentPolynomial.T (-m) := by
      rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = laurentCyclotomic d * (u * LaurentPolynomial.T (-m)) := by
      rw [hu, mul_assoc]

/-- Coefficientwise cancellation of $2$ modulo $\Phi_d(q)$ in $(\mathbb{Z}[T, T^{-1}])[X]$ for
$d \ge 1$. -/
theorem C_laurentCyclotomic_dvd_of_dvd_two_mul {d : ℕ} (hd : 1 ≤ d) {P : (ℤ[T;T⁻¹])[X]}
    (h : Polynomial.C (laurentCyclotomic d) ∣ 2 * P) :
    Polynomial.C (laurentCyclotomic d) ∣ P := by
  rw [C_dvd_iff_forall_dvd_coeff] at h ⊢
  intro i
  refine laurentCyclotomic_dvd_of_dvd_two_mul hd ?_
  have hi := h i
  have hC2 : (2 : (ℤ[T;T⁻¹])[X]) = Polynomial.C 2 := map_ofNat Polynomial.C 2
  rwa [hC2, Polynomial.coeff_C_mul] at hi

/-- Product divisibility for distinct cyclotomic polynomials in $\mathbb{Z}[X]$: if $S$ is a finite
set of positive integers and $\Phi_d(X) \mid h$ for all $d \in S$, then
$(\prod_{d \in S} \Phi_d(X)) \mid h$ in $\mathbb{Z}[X]$. -/
theorem prod_cyclotomic_dvd_of_forall_dvd {S : Finset ℕ} (hS : ∀ d ∈ S, 1 ≤ d) {h : ℤ[X]}
    (hdvd : ∀ d ∈ S, Polynomial.cyclotomic d ℤ ∣ h) :
    (∏ d ∈ S, Polynomial.cyclotomic d ℤ) ∣ h := by
  have hmonic : (∏ d ∈ S, Polynomial.cyclotomic d ℤ).Monic :=
    Polynomial.monic_prod_of_monic S _ fun d hd ↦
      have _ := hS d hd
      Polynomial.cyclotomic.monic d ℤ
  rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hmonic.isPrimitive]
  rw [Polynomial.map_prod]
  have hcop : Set.Pairwise (S : Set ℕ) fun d₁ d₂ ↦
      IsCoprime (Polynomial.map (Int.castRingHom ℚ) (Polynomial.cyclotomic d₁ ℤ))
        (Polynomial.map (Int.castRingHom ℚ) (Polynomial.cyclotomic d₂ ℤ)) := by
    intro d₁ _ d₂ _ hne
    rw [Polynomial.map_cyclotomic_int, Polynomial.map_cyclotomic_int]
    exact Polynomial.cyclotomic.isCoprime_rat hne
  exact Finset.prod_dvd_of_coprime hcop fun d hd ↦
    Polynomial.map_dvd (Int.castRingHom ℚ) (hdvd d hd)

/-- Product divisibility for distinct cyclotomic polynomials in $\mathbb{Z}[T, T^{-1}]$: if $S$ is a
finite set of positive integers and $\Phi_d(q) \mid L$ for all $d \in S$, then
$(\prod_{d \in S} \Phi_d(q)) \mid L$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem prod_laurentCyclotomic_dvd_of_forall_dvd {S : Finset ℕ} (hS : ∀ d ∈ S, 1 ≤ d)
    {L : ℤ[T;T⁻¹]} (hdvd : ∀ d ∈ S, laurentCyclotomic d ∣ L) :
    (∏ d ∈ S, laurentCyclotomic d) ∣ L := by
  obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow L
  have hpoly : ∀ d ∈ S, Polynomial.cyclotomic d ℤ ∣ g := by
    intro d hd
    rw [← toLaurent_dvd_toLaurent_iff (isUnit_eval_zero_cyclotomic (hS d hd)), hg,
      ← laurentCyclotomic_def]
    exact dvd_mul_of_dvd_left (hdvd d hd) (LaurentPolynomial.T m)
  have hprod_g : (∏ d ∈ S, Polynomial.cyclotomic d ℤ) ∣ g :=
    prod_cyclotomic_dvd_of_forall_dvd hS hpoly
  have hprod_L : (∏ d ∈ S, laurentCyclotomic d) ∣ L * LaurentPolynomial.T m := by
    have heq : (∏ d ∈ S, laurentCyclotomic d) =
        (∏ d ∈ S, Polynomial.cyclotomic d ℤ).toLaurent := by
      rw [map_prod]
      rfl
    rw [heq, ← hg]
    exact map_dvd Polynomial.toLaurent hprod_g
  obtain ⟨u, hu⟩ := hprod_L
  refine ⟨u * LaurentPolynomial.T (-m), ?_⟩
  calc
    L = L * LaurentPolynomial.T m * LaurentPolynomial.T (-m) := by
      rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = (∏ d ∈ S, laurentCyclotomic d) * (u * LaurentPolynomial.T (-m)) := by
      rw [hu, mul_assoc]

/-- Coefficientwise product divisibility for distinct cyclotomic polynomials in
$(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem C_prod_laurentCyclotomic_dvd_of_forall_dvd {S : Finset ℕ} (hS : ∀ d ∈ S, 1 ≤ d)
    {P : (ℤ[T;T⁻¹])[X]} (hdvd : ∀ d ∈ S, Polynomial.C (laurentCyclotomic d) ∣ P) :
    Polynomial.C (∏ d ∈ S, laurentCyclotomic d) ∣ P := by
  rw [C_dvd_iff_forall_dvd_coeff]
  intro i
  refine prod_laurentCyclotomic_dvd_of_forall_dvd hS fun d hd ↦ ?_
  exact (C_dvd_iff_forall_dvd_coeff _ _).mp (hdvd d hd) i

/-- Direct criterion for divisibility by $[n]_q$ ($n \ge 1$) in $(\mathbb{Z}[T, T^{-1}])[X]$:
if $\Phi_d(q) \mid P(x; q)$ for every divisor $d > 1$ of $n$, then $[n]_q \mid P(x; q)$. -/
theorem C_laurentQInt_dvd_of_forall_cyclotomic_dvd {n : ℕ} (hn : 1 ≤ n) {P : (ℤ[T;T⁻¹])[X]}
    (hdvd : ∀ d : ℕ, d ∣ n → 1 < d → Polynomial.C (laurentCyclotomic d) ∣ P) :
    Polynomial.C (laurentQInt (n : ℤ)) ∣ P := by
  rw [laurentQInt_eq_prod_laurentCyclotomic hn]
  refine C_prod_laurentCyclotomic_dvd_of_forall_dvd (fun d hd ↦ ?_) fun d hd ↦ ?_
  · have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hd).2
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdiv hn
    omega
  · obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hmem
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
    exact hdvd d hd_dvd (by omega)

/-- Direct criterion for divisibility by the alternating cyclotomic modulus
$\prod_{d \mid n,\, d > 1\text{ odd}} \Phi_d(q) \cdot
\prod_{d \mid n,\, d > 1\text{ even}} \Phi_d(q^2)$ in $(\mathbb{Z}[T, T^{-1}])[X]$. -/
theorem C_odd_even_cyclotomic_prod_dvd_of_forall_dvd {n : ℕ} (hn : 1 ≤ n) {P : (ℤ[T;T⁻¹])[X]}
    (hodd : ∀ d : ℕ, d ∣ n → 1 < d → Odd d → Polynomial.C (laurentCyclotomic d) ∣ P)
    (heven : ∀ d : ℕ, d ∣ n → 1 < d → Even d →
      Polynomial.C (laurentSubSq (laurentCyclotomic d)) ∣ P) :
    Polynomial.C
      ((∏ d ∈ (n.divisors.erase 1).filter Odd, laurentCyclotomic d) *
        (∏ d ∈ (n.divisors.erase 1).filter Even, laurentSubSq (laurentCyclotomic d))) ∣ P := by
  classical
  let S_odd := (n.divisors.erase 1).filter Odd
  let S_even := ((n.divisors.erase 1).filter Even).image (2 * ·)
  have hdisj : Disjoint S_odd S_even := by
    rw [Finset.disjoint_left]
    intro x hx_odd hx_even
    have hxo : Odd x := (Finset.mem_filter.mp hx_odd).2
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx_even
    exact (Nat.not_even_iff_odd.mpr hxo) ⟨d, two_mul d⟩
  have heven_rewrite :
      ∏ d ∈ (n.divisors.erase 1).filter Even, laurentSubSq (laurentCyclotomic d) =
        ∏ m ∈ S_even, laurentCyclotomic m := by
    rw [Finset.prod_image (fun d₁ _ d₂ _ h ↦ by omega)]
    refine Finset.prod_congr rfl fun d hd ↦ ?_
    exact laurentSubSq_laurentCyclotomic_of_even (Finset.mem_filter.mp hd).2
  change Polynomial.C
    ((∏ d ∈ S_odd, laurentCyclotomic d) *
      (∏ d ∈ (n.divisors.erase 1).filter Even, laurentSubSq (laurentCyclotomic d))) ∣ P
  rw [heven_rewrite, ← Finset.prod_union hdisj]
  refine C_prod_laurentCyclotomic_dvd_of_forall_dvd (fun m hm ↦ ?_) fun m hm ↦ ?_
  · rcases Finset.mem_union.mp hm with hm_odd | hm_even
    · have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_filter.mp hm_odd).1).2
      exact Nat.pos_of_dvd_of_pos hdiv hn
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm_even
      have hdiv := Nat.dvd_of_mem_divisors (Finset.mem_erase.mp (Finset.mem_filter.mp hd).1).2
      have hd_pos := Nat.pos_of_dvd_of_pos hdiv hn
      omega
  · rcases Finset.mem_union.mp hm with hm_odd | hm_even
    · obtain ⟨her, hmo⟩ := Finset.mem_filter.mp hm_odd
      obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp her
      have hdiv := Nat.dvd_of_mem_divisors hmem
      have hm_pos := Nat.pos_of_dvd_of_pos hdiv hn
      exact hodd m hdiv (by omega) hmo
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm_even
      obtain ⟨her, hde⟩ := Finset.mem_filter.mp hd
      obtain ⟨hne1, hmem⟩ := Finset.mem_erase.mp her
      have hdiv := Nat.dvd_of_mem_divisors hmem
      have hd_pos := Nat.pos_of_dvd_of_pos hdiv hn
      rw [← laurentSubSq_laurentCyclotomic_of_even hde]
      exact heven d hdiv (by omega) hde

/-- Evaluating the alternating cyclotomic product
$\prod_{d \mid n,\, d > 1\text{ odd}} \Phi_d(q) \cdot
\prod_{d \mid n,\, d > 1\text{ even}} \Phi_d(q^2)$ at $q = 1 \in \mathbb{Z}^\times$ yields $n$
for every $n \ge 1$. -/
theorem laurentEval_one_odd_even_cyclotomic_prod {n : ℕ} (hn : 1 ≤ n) :
    TauCeti.laurentEval (1 : ℤˣ)
        ((∏ d ∈ (n.divisors.erase 1).filter Odd, laurentCyclotomic d) *
          (∏ d ∈ (n.divisors.erase 1).filter Even, laurentSubSq (laurentCyclotomic d))) =
      (n : ℤ) := by
  classical
  rw [map_mul, map_prod, map_prod]
  have heven :
      (∏ d ∈ (n.divisors.erase 1).filter Even,
        TauCeti.laurentEval (1 : ℤˣ) (laurentSubSq (laurentCyclotomic d))) =
      ∏ d ∈ (n.divisors.erase 1).filter Even,
        TauCeti.laurentEval (1 : ℤˣ) (laurentCyclotomic d) :=
    Finset.prod_congr rfl fun d _ ↦ laurentEval_one_laurentSubSq _
  rw [heven]
  have hpart :
      (n.divisors.erase 1).filter Even = (n.divisors.erase 1).filter (fun d ↦ ¬ Odd d) := by
    ext d
    simp [Nat.not_odd_iff_even]
  rw [hpart, Finset.prod_filter_mul_prod_filter_not, ← map_prod,
    ← laurentQInt_eq_prod_laurentCyclotomic hn, laurentEval_one_laurentQInt]

/-! #### Cyclotomic congruences for powers of $q$ and $q$-integers -/

/-- For any $d \in \mathbb{N}$ and $a \in \mathbb{Z}$, $\Phi_d(q) \mid q^{a d} - 1$ in
$\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentCyclotomic_dvd_T_mul_sub_one (d : ℕ) (a : ℤ) :
    laurentCyclotomic d ∣ LaurentPolynomial.T (a * d) - 1 := by
  have hdvd_one : laurentCyclotomic d ∣ LaurentPolynomial.T d - 1 := by
    have h := Polynomial.cyclotomic.dvd_X_pow_sub_one d ℤ
    have hL := map_dvd Polynomial.toLaurent h
    simpa [laurentCyclotomic_def] using hL
  rcases le_or_gt 0 a with ha | ha
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ha
    have hpow : (LaurentPolynomial.T ((k : ℤ) * d) - 1 : ℤ[T;T⁻¹]) =
        (LaurentPolynomial.T d) ^ k - (1 : ℤ[T;T⁻¹]) ^ k := by
      rw [LaurentPolynomial.T_pow, one_pow]
    rw [hpow]
    exact dvd_trans hdvd_one (sub_dvd_pow_sub_pow (LaurentPolynomial.T d) (1 : ℤ[T;T⁻¹]) k)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨(-a).toNat, by omega⟩
    subst hk
    have hpos : (LaurentPolynomial.T ((k : ℤ) * d) - 1 : ℤ[T;T⁻¹]) =
        (LaurentPolynomial.T d) ^ k - (1 : ℤ[T;T⁻¹]) ^ k := by
      rw [LaurentPolynomial.T_pow, one_pow]
    have hdvd_pos : laurentCyclotomic d ∣ LaurentPolynomial.T ((k : ℤ) * d) - 1 := by
      rw [hpos]
      exact dvd_trans hdvd_one (sub_dvd_pow_sub_pow (LaurentPolynomial.T d) (1 : ℤ[T;T⁻¹]) k)
    obtain ⟨u, hu⟩ := hdvd_pos
    refine ⟨-(LaurentPolynomial.T (-(k : ℤ) * d) * u), ?_⟩
    have hinv :
        (LaurentPolynomial.T (-(k : ℤ) * d) *
          LaurentPolynomial.T ((k : ℤ) * d) : ℤ[T;T⁻¹]) = 1 := by
      rw [← LaurentPolynomial.T_add, show -(k : ℤ) * d + (k : ℤ) * d = 0 by ring,
        LaurentPolynomial.T_zero]
    calc
      LaurentPolynomial.T (-(k : ℤ) * d) - 1
        = -(LaurentPolynomial.T (-(k : ℤ) * d) * (LaurentPolynomial.T ((k : ℤ) * d) - 1)) := by
          linear_combination hinv
      _ = laurentCyclotomic d * -(LaurentPolynomial.T (-(k : ℤ) * d) * u) := by
          rw [hu]
          ring

/-- For even $d \ge 2$, $\Phi_d(q^2) = \Phi_{2d}(q)$ divides $q^d + 1$ in $\mathbb{Z}[T, T^{-1}]$,
so $q^d \equiv -1 \pmod{\Phi_d(q^2)}$. -/
theorem laurentSubSq_cyclotomic_dvd_T_add_one_of_even {d : ℕ} (hd1 : 1 ≤ d) (hde : Even d) :
    laurentSubSq (laurentCyclotomic d) ∣ LaurentPolynomial.T d + 1 := by
  rw [laurentSubSq_laurentCyclotomic_of_even hde, laurentCyclotomic_def]
  have hd_pos : 0 < d := by omega
  have h2d_pos : 0 < 2 * d := by omega
  have hprod2 : ∏ i ∈ (2 * d).divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ (2 * d) - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2d_pos ℤ
  have hprod1 : ∏ i ∈ d.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ d - 1 :=
    Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ
  have hsub : d.divisors ⊆ (2 * d).divisors :=
    Nat.divisors_subset_of_dvd h2d_pos.ne' (dvd_mul_left d 2)
  have hmem : 2 * d ∈ (2 * d).divisors \ d.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_rfl, h2d_pos.ne'⟩, ?_⟩
    rintro ⟨hdvd, _⟩
    have hle := Nat.le_of_dvd hd_pos hdvd
    omega
  have hsdiff := Finset.prod_sdiff hsub (f := fun i ↦ Polynomial.cyclotomic i ℤ)
  rw [hprod2, hprod1] at hsdiff
  have hfac : (Polynomial.X ^ (2 * d) - 1 : ℤ[X]) =
      (Polynomial.X ^ d + 1) * (Polynomial.X ^ d - 1) := by
    rw [mul_comm (2 : ℕ) d, pow_mul]
    ring
  rw [hfac] at hsdiff
  have hne : (Polynomial.X ^ d - 1 : ℤ[X]) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : ℤ) hd_pos.ne').ne_zero
  have heq : ∏ i ∈ (2 * d).divisors \ d.divisors, Polynomial.cyclotomic i ℤ =
      Polynomial.X ^ d + 1 := mul_right_cancel₀ hne hsdiff
  have hdvd_poly : Polynomial.cyclotomic (2 * d) ℤ ∣ Polynomial.X ^ d + 1 := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ hmem
  simpa using map_dvd Polynomial.toLaurent hdvd_poly

/-- Periodicity of $q$-integers modulo $\Phi_d(q)$: for $d > 1$ and $a, b \in \mathbb{Z}$,
$\Phi_d(q) \mid [a d + b]_q - [b]_q$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentCyclotomic_dvd_laurentQInt_add_mul {d : ℕ} (hd : 1 < d) (a b : ℤ) :
    laurentCyclotomic d ∣ laurentQInt (a * d + b) - laurentQInt b := by
  have hmul : laurentQInt (a * d) =
      laurentQInt (d : ℤ) *
        QAnalogue.signedQInt (LaurentPolynomial.genericUnit ℤ ^ (d : ℤ)) a := by
    have h := QAnalogue.signedQInt_mul (LaurentPolynomial.genericUnit ℤ) (d : ℤ) a
    rwa [mul_comm (d : ℤ) a, ← laurentQInt_def, ← laurentQInt_def] at h
  have hdvd_d : laurentCyclotomic d ∣ laurentQInt (d : ℤ) :=
    laurentCyclotomic_dvd_laurentQInt dvd_rfl hd
  have hdvd_ad : laurentCyclotomic d ∣ laurentQInt (a * d) := by
    rw [hmul]
    exact dvd_mul_of_dvd_left hdvd_d _
  have hdvd_T : laurentCyclotomic d ∣ LaurentPolynomial.T (a * d) - 1 :=
    laurentCyclotomic_dvd_T_mul_sub_one d a
  have hdiff : laurentQInt (a * d + b) - laurentQInt b =
      laurentQInt (a * d) + (LaurentPolynomial.T (a * d) - 1) * laurentQInt b := by
    rw [laurentQInt_add]
    ring
  rw [hdiff]
  exact dvd_add hdvd_ad (dvd_mul_of_dvd_left hdvd_T (laurentQInt b))

/-! ### 3. Signed asymmetric $q$-binomial coefficients and two-sided $\binom{a}{s}$ -/

/-- Two-sided integer binomial coefficient $\binom{a}{s} \in \mathbb{Z}$ for $a, s \in \mathbb{Z}$,
equal to `Ring.choose a s.toNat` for $s \ge 0$ and $0$ for $s < 0$. -/
def intBinom (a s : ℤ) : ℤ :=
  if s < 0 then 0 else Ring.choose a s.toNat

/-- Explicit unfolding of `intBinom`. -/
lemma intBinom_def (a s : ℤ) :
    intBinom a s = if s < 0 then 0 else Ring.choose a s.toNat := rfl

@[simp, grind =]
lemma intBinom_of_neg (a : ℤ) {s : ℤ} (hs : s < 0) :
    intBinom a s = 0 := by
  rw [intBinom_def, ite_eq_left hs]

@[simp, grind =]
lemma intBinom_natCast (a : ℤ) (s : ℕ) :
    intBinom a (s : ℤ) = Ring.choose a s := by
  rw [intBinom_def, ite_eq_right (not_lt.mpr (Int.natCast_nonneg s)), Int.toNat_natCast]

/-- For natural indices `a, s`, `intBinom a s` equals `(a.choose s : ℤ)`. -/
@[grind =]
lemma intBinom_natCast_natCast (a s : ℕ) :
    intBinom (a : ℤ) (s : ℤ) = (a.choose s : ℤ) := by
  rw [intBinom_natCast, Ring.choose_natCast]

@[simp, grind =]
lemma intBinom_zero_right (a : ℤ) : intBinom a 0 = 1 := by
  simpa using intBinom_natCast a 0

/-- Vanishing of `intBinom (a : ℤ) s` outside $0 \le s \le a$ for $a \in \mathbb{N}$. -/
lemma intBinom_natCast_eq_zero_of_gt (a : ℕ) {s : ℤ} (hs : (a : ℤ) < s) :
    intBinom (a : ℤ) s = 0 := by
  have hs0 : 0 ≤ s := by omega
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  rw [intBinom_natCast_natCast, Nat.choose_eq_zero_of_lt (by omega)]
  rfl

/-- Signed asymmetric $q$-binomial coefficient $\begin{bmatrix} n \\ k \end{bmatrix}_q$ in
$\mathbb{Z}[T, T^{-1}]$ for $n, k \in \mathbb{Z}$, vanishing for $k < 0$, agreeing with
`(QAnalogue.polyQBinom ℤ n m).toLaurent` for $n, m \in \mathbb{N}$, and given for negative upper
index $n = -(m' + 1)$ and $m \in \mathbb{N}$ by
$(-1)^m q^{-(m' + 1) m - \binom{m}{2}} \begin{bmatrix} m' + m \\ m \end{bmatrix}_q$. -/
noncomputable def laurentQBinom (n k : ℤ) : ℤ[T;T⁻¹] :=
  if k < 0 then 0
  else
    let m := k.toNat
    match n with
    | Int.ofNat m' => (QAnalogue.polyQBinom ℤ m' m).toLaurent
    | Int.negSucc m' =>
      (-1 : ℤ[T;T⁻¹]) ^ m *
        LaurentPolynomial.T (-((m' + 1 : ℕ) : ℤ) * (m : ℤ) - (m.choose 2 : ℤ)) *
        (QAnalogue.polyQBinom ℤ (m' + m) m).toLaurent

/-- Explicit unfolding of `laurentQBinom`. -/
lemma laurentQBinom_def (n k : ℤ) :
    laurentQBinom n k =
      if k < 0 then 0
      else
        let m := k.toNat
        match n with
        | Int.ofNat m' => (QAnalogue.polyQBinom ℤ m' m).toLaurent
        | Int.negSucc m' =>
          (-1 : ℤ[T;T⁻¹]) ^ m *
            LaurentPolynomial.T (-((m' + 1 : ℕ) : ℤ) * (m : ℤ) - (m.choose 2 : ℤ)) *
            (QAnalogue.polyQBinom ℤ (m' + m) m).toLaurent := rfl

@[simp, grind =]
lemma laurentQBinom_of_neg (n : ℤ) {k : ℤ} (hk : k < 0) :
    laurentQBinom n k = 0 := by
  rw [laurentQBinom_def, ite_eq_left hk]

@[simp, grind =]
lemma laurentQBinom_natCast_natCast (n k : ℕ) :
    laurentQBinom (n : ℤ) (k : ℤ) = (QAnalogue.polyQBinom ℤ n k).toLaurent := by
  rw [laurentQBinom_def, ite_eq_right (not_lt.mpr (Int.natCast_nonneg k)), Int.toNat_natCast]

lemma laurentQBinom_negSucc_natCast (m' m : ℕ) :
    laurentQBinom (Int.negSucc m') (m : ℤ) =
      (-1 : ℤ[T;T⁻¹]) ^ m *
        LaurentPolynomial.T (-((m' + 1 : ℕ) : ℤ) * (m : ℤ) - (m.choose 2 : ℤ)) *
        (QAnalogue.polyQBinom ℤ (m' + m) m).toLaurent := by
  rw [laurentQBinom_def, ite_eq_right (not_lt.mpr (Int.natCast_nonneg m)), Int.toNat_natCast]

@[simp, grind =]
lemma laurentQBinom_zero_right (n : ℤ) :
    laurentQBinom n 0 = 1 := by
  cases n with
  | ofNat m' =>
    simpa using laurentQBinom_natCast_natCast m' 0
  | negSucc m' =>
    simpa using laurentQBinom_negSucc_natCast m' 0

/-- Vanishing of `laurentQBinom n k` when $0 \le n < k$. -/
lemma laurentQBinom_eq_zero_of_lt {n k : ℤ} (hn : 0 ≤ n) (hlt : n < k) :
    laurentQBinom n k = 0 := by
  obtain ⟨n₀, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  obtain ⟨k₀, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
  rw [laurentQBinom_natCast_natCast, QAnalogue.polyQBinom_def,
    QAnalogue.qBinom_eq_zero_of_lt _ (by omega : n₀ < k₀), map_zero]

private lemma two_mul_choose_two_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ih]
    push_cast
    ring

private lemma choose_two_int_eq (m : ℕ) :
    (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) / 2 := by
  have h := two_mul_choose_two_int m
  omega

private lemma choose_succ_two_int (m : ℕ) :
    ((m + 1).choose 2 : ℤ) = (m.choose 2 : ℤ) + (m : ℤ) := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
  exact add_comm (m : ℤ) (m.choose 2 : ℤ)

private lemma sum_Icc_one_eq_choose_two (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℤ) = ((m + 1).choose 2 : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih, choose_succ_two_int (m + 1)]

/-- Bridge between the asymmetric `laurentQBinom n k` in $\mathbb{Z}[T, T^{-1}]$ ($q = T^1$) and
the symmetric `TauCeti.signedLaurentQuantumBinomial n k` under $v \mapsto T^1$ ($q = v^2$):
`laurentSubSq (laurentQBinom n k) = T (k * (n - k)) * signedLaurentQuantumBinomial n k`. -/
private theorem laurentSubSq_laurentQBinom (n : ℤ) (k : ℕ) :
    laurentSubSq (laurentQBinom n (k : ℤ)) =
      LaurentPolynomial.T ((k : ℤ) * (n - (k : ℤ))) *
        TauCeti.signedLaurentQuantumBinomial n k := by
  cases n with
  | ofNat m' =>
    rw [Int.ofNat_eq_natCast, laurentQBinom_natCast_natCast, laurentSubSq_toLaurent,
      Polynomial.expand_eq_comp_X_pow, TauCeti.signedLaurentQuantumBinomial_natCast]
    rcases lt_or_ge m' k with hlt | hge
    · rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt, Polynomial.zero_comp,
        map_zero, TauCeti.laurentQuantumBinomial_eq_zero_of_lt hlt, mul_zero]
    · have hexp : (k : ℤ) * ((m' : ℤ) - (k : ℤ)) = ((k * (m' - k) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hge]
      rw [hexp, TauCeti.T_mul_laurentQuantumBinomial_eq_toLaurent_polyQBinom]
  | negSucc m' =>
    rw [laurentQBinom_negSucc_natCast, Int.negSucc_eq,
      TauCeti.signedLaurentQuantumBinomial_neg_succ, map_mul, map_mul, map_pow, map_neg, map_one,
      laurentSubSq_T, laurentSubSq_toLaurent, Polynomial.expand_eq_comp_X_pow]
    have hbridge := TauCeti.T_mul_laurentQuantumBinomial_eq_toLaurent_polyQBinom (m' + k) k
    have hsub : m' + k - k = m' := Nat.add_sub_cancel m' k
    rw [hsub] at hbridge
    rw [← hbridge]
    have hexp :
        2 * (-((m' + 1 : ℕ) : ℤ) * (k : ℤ) - (k.choose 2 : ℤ)) + ((k * m' : ℕ) : ℤ) =
          (k : ℤ) * (-((m' : ℤ) + 1) - (k : ℤ)) := by
      have h2 := two_mul_choose_two_int k
      push_cast
      linarith
    calc
      (-1 : ℤ[T;T⁻¹]) ^ k *
          LaurentPolynomial.T (2 * (-((m' + 1 : ℕ) : ℤ) * (k : ℤ) - (k.choose 2 : ℤ))) *
          (LaurentPolynomial.T ((k * m' : ℕ) : ℤ) * TauCeti.laurentQuantumBinomial (m' + k) k)
        = (-1 : ℤ[T;T⁻¹]) ^ k *
            (LaurentPolynomial.T (2 * (-((m' + 1 : ℕ) : ℤ) * (k : ℤ) - (k.choose 2 : ℤ))) *
              LaurentPolynomial.T ((k * m' : ℕ) : ℤ)) *
            TauCeti.laurentQuantumBinomial (m' + k) k := by ring
      _ = LaurentPolynomial.T ((k : ℤ) * (-((m' : ℤ) + 1) - (k : ℤ))) *
            ((-1 : ℤ[T;T⁻¹]) ^ k * TauCeti.laurentQuantumBinomial (m' + k) k) := by
          rw [← LaurentPolynomial.T_add, hexp]
          ring

/-- Specialization of `laurentQBinom n k` at $q = 1 \in \mathbb{Z}^\times$ yields the integer
binomial coefficient `intBinom n k`. -/
@[simp, grind =]
theorem laurentEval_one_laurentQBinom (n k : ℤ) :
    TauCeti.laurentEval (1 : ℤˣ) (laurentQBinom n k) = intBinom n k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [laurentQBinom_of_neg n hk, intBinom_of_neg n hk, map_zero]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [← laurentEval_one_laurentSubSq, laurentSubSq_laurentQBinom, map_mul,
      TauCeti.laurentEval_T, one_zpow, Units.val_one, one_mul,
      TauCeti.laurentEval_one_signedLaurentQuantumBinomial (R := ℤ), intBinom_natCast,
      Int.cast_id]

private lemma polyQBinom_toLaurent_mul_prod_laurentQInt (m' k : ℕ) :
    (QAnalogue.polyQBinom ℤ m' k).toLaurent * ∏ j ∈ Finset.Icc 1 k, laurentQInt (j : ℤ) =
      ∏ j ∈ Finset.Icc 1 k, laurentQInt ((m' : ℤ) - (j : ℤ) + 1) := by
  have hfac : ∀ r : ℕ, ∏ j ∈ Finset.Icc 1 r, laurentQInt (j : ℤ) =
      (QAnalogue.polyQFactorial ℤ r).toLaurent := fun r ↦ by
    rw [QAnalogue.polyQFactorial_def, QAnalogue.qFactorial_eq_prod_Icc, map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [laurentQInt_natCast, QAnalogue.polyQInt_def]
  rcases lt_or_ge m' k with hlt | hge
  · rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt, map_zero, zero_mul]
    symm
    refine Finset.prod_eq_zero (i := m' + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ?_
    rw [show (m' : ℤ) - ((m' + 1 : ℕ) : ℤ) + 1 = 0 by push_cast; ring, laurentQInt_zero]
  · have hId := congrArg Polynomial.toLaurent
      (QAnalogue.qBinom_mul_qFactorial_mul_qFactorial (Polynomial.X : ℤ[X]) hge)
    simp only [← QAnalogue.polyQBinom_def, ← QAnalogue.polyQFactorial_def, map_mul] at hId
    rw [hfac k]
    have hsplit : (QAnalogue.polyQFactorial ℤ m').toLaurent =
        (QAnalogue.polyQFactorial ℤ (m' - k)).toLaurent *
          ∏ j ∈ Finset.Icc 1 k, laurentQInt ((m' : ℤ) - (j : ℤ) + 1) := by
      rw [← hfac m', ← hfac (m' - k)]
      have hbij : ∏ j ∈ Finset.Icc 1 k, laurentQInt ((m' : ℤ) - (j : ℤ) + 1) =
          ∏ i ∈ Finset.Icc (m' - k + 1) m', laurentQInt (i : ℤ) := by
        refine Finset.prod_bij (fun j _ ↦ m' + 1 - j)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
          (fun i hi ↦ ⟨m' + 1 - i, by rw [Finset.mem_Icc] at hi ⊢; omega,
            by rw [Finset.mem_Icc] at hi; omega⟩)
          (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)
      have hunion : Finset.Icc 1 m' =
          Finset.Icc 1 (m' - k) ∪ Finset.Icc (m' - k + 1) m' := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m' - k)) (Finset.Icc (m' - k + 1) m') := by
        rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
      rw [hbij, hunion, Finset.prod_union hdisj]
    rw [hsplit] at hId
    have hreg : (QAnalogue.polyQFactorial ℤ (m' - k)).toLaurent ≠ 0 :=
      Polynomial.toLaurent_ne_zero.mpr (QAnalogue.monic_polyQFactorial ℤ (m' - k)).ne_zero
    exact mul_right_cancel₀ hreg (by linear_combination hId)

/-- Fundamental defining product identity for `laurentQBinom`: for every $n \in \mathbb{Z}$ and
$k \in \mathbb{N}$,
$\begin{bmatrix} n \\ k \end{bmatrix}_q \prod_{j = 1}^k [j]_q = \prod_{j = 1}^k [n - j + 1]_q$
in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentQBinom_mul_prod_laurentQInt (n : ℤ) (k : ℕ) :
    laurentQBinom n (k : ℤ) * ∏ j ∈ Finset.Icc 1 k, laurentQInt (j : ℤ) =
      ∏ j ∈ Finset.Icc 1 k, laurentQInt (n - (j : ℤ) + 1) := by
  cases n with
  | ofNat m' =>
    rw [Int.ofNat_eq_natCast, laurentQBinom_natCast_natCast]
    exact polyQBinom_toLaurent_mul_prod_laurentQInt m' k
  | negSucc m' =>
    rw [laurentQBinom_negSucc_natCast, Int.negSucc_eq, mul_assoc,
      polyQBinom_toLaurent_mul_prod_laurentQInt (m' + k) k]
    have hreflect :
        ∏ j ∈ Finset.Icc 1 k, laurentQInt (-((m' : ℤ) + 1) - (j : ℤ) + 1) =
          (-1 : ℤ[T;T⁻¹]) ^ k *
            (∏ j ∈ Finset.Icc 1 k, LaurentPolynomial.T (-((m' : ℤ) + (j : ℤ)))) *
            ∏ j ∈ Finset.Icc 1 k, laurentQInt ((m' : ℤ) + (j : ℤ)) := by
      have hterm : ∀ j ∈ Finset.Icc 1 k,
          laurentQInt (-((m' : ℤ) + 1) - (j : ℤ) + 1) =
            (-1 : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-((m' : ℤ) + (j : ℤ))) *
              laurentQInt ((m' : ℤ) + (j : ℤ)) := fun j _ ↦ by
        rw [show -((m' : ℤ) + 1) - (j : ℤ) + 1 = -((m' : ℤ) + (j : ℤ)) by ring, laurentQInt_neg]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hrev :
        ∏ j ∈ Finset.Icc 1 k, laurentQInt (((m' + k : ℕ) : ℤ) - (j : ℤ) + 1) =
          ∏ j ∈ Finset.Icc 1 k, laurentQInt ((m' : ℤ) + (j : ℤ)) :=
      Finset.prod_bij (fun j _ ↦ k + 1 - j)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun i hi ↦ ⟨k + 1 - i, by rw [Finset.mem_Icc] at hi ⊢; omega,
          by rw [Finset.mem_Icc] at hi; omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; congr 1; omega)
    have hTprod :
        ∏ j ∈ Finset.Icc 1 k, (LaurentPolynomial.T (-((m' : ℤ) + (j : ℤ))) : ℤ[T;T⁻¹]) =
          LaurentPolynomial.T (-((m' + 1 : ℕ) : ℤ) * (k : ℤ) - (k.choose 2 : ℤ)) := by
      rw [← LaurentPolynomial.T_sum]
      congr 1
      have hsum : ∑ j ∈ Finset.Icc 1 k, (-((m' : ℤ) + (j : ℤ))) =
          -(k : ℤ) * (m' : ℤ) - ∑ j ∈ Finset.Icc 1 k, (j : ℤ) := by
        simp only [neg_add_rev, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
      rw [hsum, sum_Icc_one_eq_choose_two, choose_succ_two_int]
      push_cast
      ring
    rw [hreflect, hTprod, hrev]

/-- Denominator-cleared product formula in terms of $1 - q^r$: for all $n \in \mathbb{Z}$ and
$k \in \mathbb{N}$,
$\begin{bmatrix} n \\ k \end{bmatrix}_q \prod_{j = 1}^k (1 - q^j) =
\prod_{j = 1}^k (1 - q^{n - j + 1})$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentQBinom_mul_prod_one_sub_T (n : ℤ) (k : ℕ) :
    laurentQBinom n (k : ℤ) *
        (∏ j ∈ Finset.Icc 1 k, (1 - LaurentPolynomial.T (j : ℤ))) =
      ∏ j ∈ Finset.Icc 1 k, (1 - LaurentPolynomial.T (n - (j : ℤ) + 1)) := by
  have h1 : ∏ j ∈ Finset.Icc 1 k, (1 - LaurentPolynomial.T (j : ℤ)) =
      (1 - LaurentPolynomial.T 1) ^ k * ∏ j ∈ Finset.Icc 1 k, laurentQInt (j : ℤ) := by
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        (1 - LaurentPolynomial.T (j : ℤ)) =
          (1 - LaurentPolynomial.T 1) * laurentQInt (j : ℤ) :=
      fun j _ ↦ (one_sub_T_mul_laurentQInt (j : ℤ)).symm
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel]
  have h2 : ∏ j ∈ Finset.Icc 1 k, (1 - LaurentPolynomial.T (n - (j : ℤ) + 1)) =
      (1 - LaurentPolynomial.T 1) ^ k *
        ∏ j ∈ Finset.Icc 1 k, laurentQInt (n - (j : ℤ) + 1) := by
    have hterm : ∀ j ∈ Finset.Icc 1 k,
        (1 - LaurentPolynomial.T (n - (j : ℤ) + 1)) =
          (1 - LaurentPolynomial.T 1) * laurentQInt (n - (j : ℤ) + 1) :=
      fun j _ ↦ (one_sub_T_mul_laurentQInt (n - (j : ℤ) + 1)).symm
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [h1, h2, ← mul_assoc, mul_comm (laurentQBinom n (k : ℤ)), mul_assoc,
    laurentQBinom_mul_prod_laurentQInt]

/-! ### 4. Sagan's $q$-Lucas Theorem -/

/-- Root-of-unity evaluation identity underlying Sagan's $q$-Lucas theorem: at
$v = \exp(\pi i / d) \in \mathbb{C}^\times$ (so $v^2 = \exp(2\pi i / d)$ is a primitive $d$-th
root of unity), `laurentSubSq (laurentQBinom (a * d + b) (s * d + t))` and
`C (Ring.choose a s) * laurentSubSq (laurentQBinom b t)` evaluate to the same complex number. -/
private lemma laurentEval_subSq_laurentQBinom_lucas {d : ℕ} (hd : 1 < d) (a : ℤ) (s : ℕ)
    {b t : ℕ} (hb : b < d) (ht : t < d) :
    let v : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (d : ℂ)))
      (Complex.exp_ne_zero _)
    TauCeti.laurentEval v (laurentSubSq (laurentQBinom (a * (d : ℤ) + (b : ℤ)) (s * d + t : ℕ))) =
      TauCeti.laurentEval v
        (LaurentPolynomial.C (Ring.choose a s) *
          laurentSubSq (laurentQBinom (b : ℤ) (t : ℤ))) := by
  intro v
  have hd_pos : 0 < d := lt_trans zero_lt_one hd
  have hv_sq : (v : ℂ) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := by
    change (Complex.exp (Real.pi * Complex.I / (d : ℂ))) ^ 2 = _
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have hprim : IsPrimitiveRoot ((v : ℂ) ^ 2) d := by
    rw [hv_sq]
    exact Complex.isPrimitiveRoot_exp d hd_pos.ne'
  have hv2d : (v : ℂ) ^ (2 * (d : ℤ)) = 1 := by
    have h1 : (v : ℂ) ^ (2 * d) = 1 := by
      rw [pow_mul]
      exact hprim.pow_eq_one
    exact_mod_cast h1
  have hv0 : (v : ℂ) ≠ 0 := v.ne_zero
  rw [laurentSubSq_laurentQBinom, map_mul, TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val,
    TauCeti.laurentEval_signedLaurentQuantumBinomial_mul_add_mul_add hprim a s hb ht]
  rw [map_mul, AlgHom.apply_laurentPolynomial_C, eq_intCast, laurentSubSq_laurentQBinom, map_mul,
    TauCeti.laurentEval_T, Units.val_zpow_eq_zpow_val,
    TauCeti.signedLaurentQuantumBinomial_natCast, TauCeti.laurentEval_laurentQuantumBinomial]
  obtain ⟨u_even, hu_even⟩ := Int.even_mul_succ_self (s : ℤ)
  have hexp_diff :
      (((s * d + t : ℕ) : ℤ) * (a * (d : ℤ) + (b : ℤ) - ((s * d + t : ℕ) : ℤ)) +
        ((d : ℤ) * ((s : ℤ) * (b : ℤ) - a * (t : ℤ)) + (a + 1) * (s : ℤ) * (d : ℤ) ^ 2)) =
      (t : ℤ) * ((b : ℤ) - (t : ℤ)) +
        (2 * (d : ℤ)) * (a * (s : ℤ) * (d : ℤ) + (s : ℤ) * (d : ℤ) - u_even * (d : ℤ) +
          (s : ℤ) * ((b : ℤ) - (t : ℤ))) := by
    push_cast
    linear_combination -((d : ℤ) ^ 2) * hu_even
  have hzpow :
      (v : ℂ) ^ (((s * d + t : ℕ) : ℤ) * (a * (d : ℤ) + (b : ℤ) - ((s * d + t : ℕ) : ℤ))) *
        (v : ℂ) ^ ((d : ℤ) * ((s : ℤ) * (b : ℤ) - a * (t : ℤ)) +
          (a + 1) * (s : ℤ) * (d : ℤ) ^ 2) =
      (v : ℂ) ^ ((t : ℤ) * ((b : ℤ) - (t : ℤ))) := by
    rw [← zpow_add₀ hv0, hexp_diff, zpow_add₀ hv0,
      zpow_mul (v : ℂ) (2 * (d : ℤ)), hv2d, one_zpow, mul_one]
  calc
    (v : ℂ) ^ (((s * d + t : ℕ) : ℤ) * (a * (d : ℤ) + (b : ℤ) - ((s * d + t : ℕ) : ℤ))) *
        ((v : ℂ) ^ ((d : ℤ) * ((s : ℤ) * (b : ℤ) - a * (t : ℤ)) +
            (a + 1) * (s : ℤ) * (d : ℤ) ^ 2) *
          TauCeti.quantumBinomial (v : ℂ) b t * ((Ring.choose a s : ℤ) : ℂ))
      = ((v : ℂ) ^ (((s * d + t : ℕ) : ℤ) * (a * (d : ℤ) + (b : ℤ) - ((s * d + t : ℕ) : ℤ))) *
          (v : ℂ) ^ ((d : ℤ) * ((s : ℤ) * (b : ℤ) - a * (t : ℤ)) +
            (a + 1) * (s : ℤ) * (d : ℤ) ^ 2)) *
          TauCeti.quantumBinomial (v : ℂ) b t * ((Ring.choose a s : ℤ) : ℂ) := by ring
    _ = ((Ring.choose a s : ℤ) : ℂ) *
          ((v : ℂ) ^ ((t : ℤ) * ((b : ℤ) - (t : ℤ))) *
            TauCeti.quantumBinomial (v : ℂ) b t) := by
        rw [hzpow]
        ring

/-- **Sagan's $q$-Lucas Theorem**: for any integer $d > 1$ and any integers $a, b, s, t \in
\mathbb{Z}$ with $0 \le b \le d - 1$ and $0 \le t \le d - 1$,
$\begin{bmatrix} a d + b \\ s d + t \end{bmatrix}_q \equiv \binom{a}{s}
\begin{bmatrix} b \\ t \end{bmatrix}_q \pmod{\Phi_d(q)}$ in $\mathbb{Z}[T, T^{-1}]$. -/
theorem laurentQBinom_lucas {d : ℕ} (hd : 1 < d) (a : ℤ) {b : ℤ} (hb0 : 0 ≤ b)
    (hbd : b ≤ (d : ℤ) - 1) (s : ℤ) {t : ℤ} (ht0 : 0 ≤ t) (htd : t ≤ (d : ℤ) - 1) :
    laurentCyclotomic d ∣
      laurentQBinom (a * (d : ℤ) + b) (s * (d : ℤ) + t) -
        LaurentPolynomial.C (intBinom a s) * laurentQBinom b t := by
  rcases lt_or_ge s 0 with hs | hs
  · have hsdt : s * (d : ℤ) + t < 0 := by nlinarith
    rw [laurentQBinom_of_neg _ hsdt, intBinom_of_neg a hs, map_zero, zero_mul, sub_zero]
    exact dvd_zero _
  · obtain ⟨s₀, rfl⟩ := Int.eq_ofNat_of_zero_le hs
    obtain ⟨b₀, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
    obtain ⟨t₀, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
    have hb_lt : b₀ < d := by omega
    have ht_lt : t₀ < d := by omega
    have hd_pos : 0 < d := lt_trans zero_lt_one hd
    rw [intBinom_natCast,
      show (s₀ : ℤ) * (d : ℤ) + (t₀ : ℤ) = ((s₀ * d + t₀ : ℕ) : ℤ) by push_cast; ring]
    let diff : ℤ[T;T⁻¹] :=
      laurentQBinom (a * (d : ℤ) + (b₀ : ℤ)) ((s₀ * d + t₀ : ℕ) : ℤ) -
        LaurentPolynomial.C (Ring.choose a s₀) * laurentQBinom (b₀ : ℤ) (t₀ : ℤ)
    obtain ⟨m, g, hg⟩ := LaurentPolynomial.exists_T_pow diff
    let v : ℂˣ := Units.mk0 (Complex.exp (Real.pi * Complex.I / (d : ℂ)))
      (Complex.exp_ne_zero _)
    let ζ : ℂˣ := v ^ (2 : ℤ)
    have hζ_val : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) := by
      rw [Units.val_zpow_eq_zpow_val, zpow_ofNat, sq]
      change Complex.exp (Real.pi * Complex.I / (d : ℂ)) *
        Complex.exp (Real.pi * Complex.I / (d : ℂ)) = _
      rw [← Complex.exp_add]
      congr 1
      ring
    have hprim : IsPrimitiveRoot (ζ : ℂ) d := by
      rw [hζ_val]
      exact Complex.isPrimitiveRoot_exp d hd_pos.ne'
    have heval_diff : TauCeti.laurentEval ζ diff = 0 := by
      have hcomp := DFunLike.congr_fun
        (TauCeti.laurentEval_comp_mapDomainAlgHom_mulRight (R := ℤ) v 2) diff
      rw [AlgHom.comp_apply] at hcomp
      change TauCeti.laurentEval v (laurentSubSq diff) = TauCeti.laurentEval ζ diff at hcomp
      rw [← hcomp]
      have hdiff_sub : laurentSubSq diff =
          laurentSubSq (laurentQBinom (a * (d : ℤ) + (b₀ : ℤ)) ((s₀ * d + t₀ : ℕ) : ℤ)) -
            LaurentPolynomial.C (Ring.choose a s₀) *
              laurentSubSq (laurentQBinom (b₀ : ℤ) (t₀ : ℤ)) := by
        simp [diff, map_sub, map_mul]
      rw [hdiff_sub, map_sub, laurentEval_subSq_laurentQBinom_lucas hd a s₀ hb_lt ht_lt, sub_self]
    have haeval_g : Polynomial.aeval (ζ : ℂ) g = 0 := by
      have h1 := congrArg (TauCeti.laurentEval ζ) hg
      rw [map_mul, heval_diff, zero_mul, TauCeti.laurentEval_eq_eval₂,
        LaurentPolynomial.eval₂_toLaurent] at h1
      rwa [Polynomial.aeval_def]
    have hdvd_g : Polynomial.cyclotomic d ℤ ∣ g := by
      rw [Polynomial.cyclotomic_eq_minpoly hprim hd_pos]
      exact minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hd_pos) haeval_g
    have hdvd_shift : laurentCyclotomic d ∣ diff * LaurentPolynomial.T m := by
      rw [← hg, laurentCyclotomic_def]
      exact map_dvd Polynomial.toLaurent hdvd_g
    obtain ⟨u, hu⟩ := hdvd_shift
    refine ⟨u * LaurentPolynomial.T (-m), ?_⟩
    calc
      diff = diff * LaurentPolynomial.T m * LaurentPolynomial.T (-m) := by
        rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
      _ = laurentCyclotomic d * (u * LaurentPolynomial.T (-m)) := by
        rw [hu, mul_assoc]

end Papers.arxiv_2507_04653
