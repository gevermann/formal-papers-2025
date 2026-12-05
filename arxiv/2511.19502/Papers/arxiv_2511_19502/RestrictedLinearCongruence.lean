module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Udvas Acharjee, N. Uday Kiran, "Some
   Generalizations of Totient Function with Elementary Symmetric Sums", arXiv:2511.19502,
   https://arxiv.org/abs/2511.19502. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Polynomial.ModularRoots.PolynomialTotient
public import Papers.arxiv_2511_19502.ModTwoFilter
public import Papers.arxiv_2511_19502.StrongSymmetricTotient
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Units

/-!
# Solutions of Restricted Linear Congruences over Homogeneous Polynomial Systems

This module formalizes Section 4 of Udvas Acharjee and N. Uday Kiran, *Some Generalizations of
Totient Function with Elementary Symmetric Sums* (`arXiv:2511.19502`), solving linear
congruences $\sum_{i=1}^k a_i x_i \equiv b \pmod n$ restricted by strong coprimality
$\gcd(f(\mathbf{x}), n) = 1$ for every $f \in F$ in a finite system of homogeneous integer
polynomials.

## Main declarations

- `Papers.arxiv_2511_19502.linearForm`, `Papers.arxiv_2511_19502.linearForm_def`,
  `Papers.arxiv_2511_19502.linearForm_isHomogeneous`,
  `Papers.arxiv_2511_19502.linearForm_eval₂`,
  `Papers.arxiv_2511_19502.linearForm_ones`: homogeneous degree-1 multivariate integer linear
  form $\sum_i a_i X_i$, its evaluation API, and specialization $e_1 = \sum_i X_i$.
- `Papers.arxiv_2511_19502.restrictedLinearCongCount`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_def`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_zero`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_one`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_eq_card_zmod`: solution count $g_k(b, n)$
  of $\sum_i a_i x_i \equiv b \pmod n$ with $\gcd(f(x), n) = 1$ for all $f \in F$, guarded to
  $0$ at $n = 0$.
- `Papers.arxiv_2511_19502.restrictedLinearCongCount_eq_of_unit_mul`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_eq_gcd`: unit-scaling invariance and
  reduction $g_k(b, n) = g_k(\gcd(b, n), n)$ for homogeneous polynomial systems.
- `Papers.arxiv_2511_19502.restrictedLinearCongCount_mul_totient`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_eq_div_totient`,
  `Papers.arxiv_2511_19502.cast_restrictedLinearCongCount_eq_div_totient`: exact identity
  $g_k(b, n) \varphi(n) = \phi_{F \cup \{a \cdot X\}}(n)$ when $\gcd(b, n) = 1$.
- `Papers.arxiv_2511_19502.restrictedLinearCongCount_ones_two_eq_div_totient`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_ones_two_odd`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_ones_two_two_pow`: quotient formula,
  repaired odd-$n$ Euler product formula, and exact $n = 2^l$ closed form for
  $x_1 + \dots + x_k \equiv m \pmod n$ subject to $\gcd(e_2(x), n) = 1$.
- `Papers.arxiv_2511_19502.erratum_four_counterexample_k2_n3`,
  `Papers.arxiv_2511_19502.erratum_four_counterexample_k3_n3`: compiling counterexamples at
  $(k, n) = (2, 3)$ and $(3, 3)$ to the unamended odd-$n$ expression in the first example of
  Section 4.
- `Papers.arxiv_2511_19502.restrictedLinearCongCount_ones_two_fifteen_witness`,
  `Papers.arxiv_2511_19502.restrictedLinearCongCount_ones_two_eight_witness`: exact evaluations
  at $(k, m, n) = (3, 7, 15)$ and $(4, 5, 8)$ verifying non-degenerate composite and power-of-two
  instances.

## Source correspondence

Corresponds to Section 4 of `main.tex`:
- Equation `\label{eqn: lin_cong}`: `linearForm`, `restrictedLinearCongCount`.
- Theorem `\label{thm: even}`: `restrictedLinearCongCount_eq_gcd`.
- Theorem `\label{thm:rest_lin_cong}`: `restrictedLinearCongCount_mul_totient`,
  `restrictedLinearCongCount_eq_div_totient`, `cast_restrictedLinearCongCount_eq_div_totient`.
- First example (odd-$n$ and $2^l$ formulas for $e_2$-restricted unit-coefficient congruences):
  `restrictedLinearCongCount_ones_two_eq_div_totient`, `restrictedLinearCongCount_ones_two_odd`,
  `restrictedLinearCongCount_ones_two_two_pow`.
- Concluding remark on Lucas's theorem modulo $2$ and second example ($N_k(\{3\}, 2)$): formalized
  in `Papers.arxiv_2511_19502.ModTwoFilter` (`esymmZeroCount_singleton_two_eq_sum_land`,
  `esymmZeroCount_three_two`).

## Formalization Notes

- In the first example of Section 4, dividing the odd-$n$ product formula for $\phi_{\{1, 2\}}(n)$
  by $\varphi(n) = n \prod_{p \mid n} (1 - 1/p)$ yields
  $n^{k-1} \prod_{p \mid n} (1 - 1/p + h_k(p)/p^{k-1})$ for $k \ge 2$ (using the repaired
  `hFactor k p`), whereas `main.tex` prints $n^{k-1} \prod (1/p - 1/p^2 + h_k(p)/p^k)$. At
  $(k, m, n) = (2, 1, 3)$ and $(3, 1, 3)$ (where `sourceHFactor` and `hFactor` coincide), the
  actual solution counts are $1$ and $6$ while the printed formula yields $1/3$ and $2$
  (`erratum_four_counterexample_k2_n3`, `erratum_four_counterexample_k3_n3`).
- In `\label{thm: even}`, the proof text in `main.tex` relies on scaling the solution tuple (rather
  than the coefficient tuple) by a unit in $(\mathbb{Z}/n\mathbb{Z})^\times$ lifting $b/d \bmod
  n/d$; `zmod_intCast_eq_unit_mul_gcd` supplies this exact unit lift via
  `ZMod.eq_unit_mul_divisor`.
-/

@[expose] public section

namespace Papers.arxiv_2511_19502

open Finset PaperLib

/-! ### Linear Forms and Restricted Linear Congruence Counts -/

/-- The homogeneous degree-1 multivariate integer polynomial $\sum_{i=0}^{k-1} a_i X_i$. -/
noncomputable def linearForm {k : ℕ} (a : Fin k → ℤ) : MvPolynomial (Fin k) ℤ :=
  ∑ i : Fin k, MvPolynomial.C (a i) * MvPolynomial.X i

/-- Definitional unfolding of `linearForm`. -/
lemma linearForm_def {k : ℕ} (a : Fin k → ℤ) :
    linearForm a = ∑ i : Fin k, MvPolynomial.C (a i) * MvPolynomial.X i := rfl

/-- Every `linearForm a` is homogeneous of degree `1`. -/
lemma linearForm_isHomogeneous {k : ℕ} (a : Fin k → ℤ) :
    (linearForm a).IsHomogeneous 1 := by
  rw [linearForm_def]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦
    MvPolynomial.isHomogeneous_C_mul_X (a i) i

/-- Evaluation of `linearForm a` in any commutative ring `R` via `Int.castRingHom R`. -/
@[simp, grind =]
lemma linearForm_eval₂ {R : Type*} [CommRing R] {k : ℕ} (a : Fin k → ℤ) (x : Fin k → R) :
    (linearForm a).eval₂ (Int.castRingHom R) x = ∑ i, (a i : R) * x i := by
  rw [linearForm_def, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, eq_intCast]

/-- For the all-ones coefficient vector, `linearForm` equals the first elementary symmetric
polynomial `MvPolynomial.esymm (Fin k) ℤ 1`. -/
lemma linearForm_ones (k : ℕ) :
    linearForm (fun _ : Fin k ↦ 1) = MvPolynomial.esymm (Fin k) ℤ 1 := by
  rw [linearForm_def, MvPolynomial.esymm_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_one, one_mul]

/-- The number $g_k(b, n)$ of solutions $x \in (\mathbb{Z}/n\mathbb{Z})^k$ to the linear
congruence $\sum_i a_i x_i \equiv b \pmod n$ satisfying $\gcd(f(x), n) = 1$ for every $f \in F$,
guarded to $0$ at $n = 0$. -/
noncomputable def restrictedLinearCongCount (k : ℕ) (F : Finset (MvPolynomial (Fin k) ℤ))
    (a : Fin k → ℤ) (b : ℤ) (n : ℕ) : ℕ :=
  if hn : n = 0 then 0
  else
    have : NeZero n := ⟨hn⟩
    ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
      (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
        ∑ i, (a i : ZMod n) * x i = (b : ZMod n)).card

/-- Definitional unfolding of `restrictedLinearCongCount`. -/
lemma restrictedLinearCongCount_def (k : ℕ) (F : Finset (MvPolynomial (Fin k) ℤ))
    (a : Fin k → ℤ) (b : ℤ) (n : ℕ) :
    restrictedLinearCongCount k F a b n =
      if hn : n = 0 then 0
      else
        have : NeZero n := ⟨hn⟩
        ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
          (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
            ∑ i, (a i : ZMod n) * x i = (b : ZMod n)).card := rfl

/-- At modulus $n = 0$, `restrictedLinearCongCount` vanishes by convention. -/
@[simp, grind =]
lemma restrictedLinearCongCount_zero (k : ℕ) (F : Finset (MvPolynomial (Fin k) ℤ))
    (a : Fin k → ℤ) (b : ℤ) :
    restrictedLinearCongCount k F a b 0 = 0 := by
  rw [restrictedLinearCongCount_def, dite_eq_left rfl]

/-- Filtered-cardinality characterization of `restrictedLinearCongCount` over `Fin k → ZMod n`
when `[NeZero n]`. -/
lemma restrictedLinearCongCount_eq_card_zmod (k : ℕ) (F : Finset (MvPolynomial (Fin k) ℤ))
    (a : Fin k → ℤ) (b : ℤ) {n : ℕ} [NeZero n] :
    restrictedLinearCongCount k F a b n =
      ((Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
        (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
          ∑ i, (a i : ZMod n) * x i = (b : ZMod n)).card := by
  rw [restrictedLinearCongCount_def, dite_eq_right (NeZero.ne n)]

/-- At modulus $n = 1$, every tuple satisfies both the congruence and coprimality constraints,
so `restrictedLinearCongCount k F a b 1 = 1`. -/
@[simp, grind =]
lemma restrictedLinearCongCount_one (k : ℕ) (F : Finset (MvPolynomial (Fin k) ℤ))
    (a : Fin k → ℤ) (b : ℤ) :
    restrictedLinearCongCount k F a b 1 = 1 := by
  rw [restrictedLinearCongCount_eq_card_zmod]
  have hsub :
      ((Finset.univ : Finset (Fin k → ZMod 1)).filter fun x ↦
        (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod 1)) x).val 1) ∧
          ∑ i, (a i : ZMod 1) * x i = (b : ZMod 1)) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ ↦ ⟨fun _ _ ↦ Nat.coprime_one_right _, Subsingleton.elim _ _⟩
  rw [hsub, Finset.card_univ, Fintype.card_fun, ZMod.card, one_pow]

/-! ### Reduction to $\gcd(b, n)$ and Division by $\varphi(n)$ -/

private lemma zmod_intCast_eq_unit_mul_gcd {n : ℕ} [NeZero n] (b : ℤ) :
    ∃ u : (ZMod n)ˣ, (b : ZMod n) = (u : ZMod n) * ((Int.gcd b n : ℕ) : ZMod n) := by
  obtain ⟨d, hdn, u₀, hu₀, hbu⟩ := ZMod.eq_unit_mul_divisor (b : ZMod n)
  let u : (ZMod n)ˣ := hu₀.unit
  have hbu' : (b : ZMod n) = (u : ZMod n) * (d : ZMod n) := by
    simpa [u, hu₀.unit_spec] using hbu
  have hd_dvd_iff : ∀ {c : ℕ}, c ∣ n → (c ∣ d ↔ c ∣ (b : ZMod n).val) := by
    intro c hcn
    let φ : ZMod n →+* ZMod c := ZMod.castHom hcn (ZMod c)
    have hphi_b : φ (b : ZMod n) = ((b : ZMod n).val : ZMod c) := by
      rw [ZMod.castHom_apply, ← ZMod.natCast_val]
    have hphi_ud : φ (b : ZMod n) = φ (u : ZMod n) * (d : ZMod c) := by
      rw [hbu', map_mul, map_natCast]
    have hunit : IsUnit (φ (u : ZMod n)) := u.isUnit.map φ
    have hzero_iff : ((b : ZMod n).val : ZMod c) = 0 ↔ (d : ZMod c) = 0 := by
      rw [← hphi_b, hphi_ud, hunit.mul_right_eq_zero]
    rw [← ZMod.natCast_eq_zero_iff d c, ← ZMod.natCast_eq_zero_iff (b : ZMod n).val c]
    exact hzero_iff.symm
  have hd_eq : d = (b : ZMod n).val.gcd n := by
    refine Nat.dvd_antisymm ?_ ?_
    · exact Nat.dvd_gcd ((hd_dvd_iff hdn).mp dvd_rfl) hdn
    · exact (hd_dvd_iff (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)
  have hgcd : (b : ZMod n).val.gcd n = Int.gcd b n := by
    rw [← Int.gcd_natCast_natCast, ZMod.val_intCast, Int.gcd_emod]
  exact ⟨u, by simpa only [hd_eq, hgcd] using hbu'⟩

/-- For any system `F` of homogeneous polynomials and any unit `u : (ZMod n)ˣ`, scaling the
target residue by `u` preserves `restrictedLinearCongCount`. -/
lemma restrictedLinearCongCount_eq_of_unit_mul {k : ℕ}
    {F : Finset (MvPolynomial (Fin k) ℤ)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d)
    (a : Fin k → ℤ) (b c : ℤ) {n : ℕ} [NeZero n] (u : (ZMod n)ˣ)
    (hbc : (b : ZMod n) = (u : ZMod n) * (c : ZMod n)) :
    restrictedLinearCongCount k F a b n = restrictedLinearCongCount k F a c n := by
  rw [restrictedLinearCongCount_eq_card_zmod, restrictedLinearCongCount_eq_card_zmod, hbc]
  exact (card_filter_homogeneous_linear_mul_unit hF (fun i ↦ (a i : ZMod n))
    (c : ZMod n) u).symm

/-- **Target-GCD reduction for restricted linear congruences**: for any finite system `F` of
homogeneous integer polynomials and `n > 0`, replacing `b` by `Int.gcd b n` leaves the number
of solutions unchanged. -/
theorem restrictedLinearCongCount_eq_gcd {k : ℕ}
    {F : Finset (MvPolynomial (Fin k) ℤ)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d)
    (a : Fin k → ℤ) (b : ℤ) {n : ℕ} (hn : 0 < n) :
    restrictedLinearCongCount k F a b n =
      restrictedLinearCongCount k F a (Int.gcd b n : ℤ) n := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu⟩ := zmod_intCast_eq_unit_mul_gcd (n := n) b
  exact restrictedLinearCongCount_eq_of_unit_mul hF a b (Int.gcd b n : ℤ) u
    (by simpa only [Int.cast_natCast] using hu)

/-- **Strong-totient product formula for restricted linear congruences**: when `F` consists of
homogeneous polynomials, `n > 0`, and `Int.gcd b n = 1`,
$g_k(b, n) \cdot \varphi(n) = \phi_{F \cup \{\sum_i a_i X_i\}}(n)$. -/
theorem restrictedLinearCongCount_mul_totient {k : ℕ}
    {F : Finset (MvPolynomial (Fin k) ℤ)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d)
    (a : Fin k → ℤ) {b : ℤ} {n : ℕ} (hn : 0 < n) (hb : Int.gcd b n = 1) :
    restrictedLinearCongCount k F a b n * n.totient =
      MvPolynomial.sysStrongTotient (insert (linearForm a) F) n := by
  have hnz : NeZero n := ⟨hn.ne'⟩
  classical
  let ub : (ZMod n)ˣ := ZMod.unitOfIsCoprime b (Int.isCoprime_iff_gcd_eq_one.mpr hb)
  let fib (u : (ZMod n)ˣ) : Finset (Fin k → ZMod n) :=
    (Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
      (∀ f ∈ F, Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n) ∧
        ∑ i, (a i : ZMod n) * x i = (u : ZMod n)
  have hfib_ub : restrictedLinearCongCount k F a b n = (fib ub).card := by
    rw [restrictedLinearCongCount_eq_card_zmod]
    rfl
  have hfib_const (u : (ZMod n)ˣ) : (fib u).card = (fib ub).card := by
    have hbij := card_filter_homogeneous_linear_mul_unit hF (fun i ↦ (a i : ZMod n))
      (ub : ZMod n) (u * ub⁻¹)
    have hmul : ((u * ub⁻¹ : (ZMod n)ˣ) : ZMod n) * (ub : ZMod n) = (u : ZMod n) := by
      rw [Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [hmul] at hbij
    exact hbij.symm
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ : Finset (ZMod n)ˣ) fib := by
    intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have heq : (u₁ : ZMod n) = (u₂ : ZMod n) :=
      (Finset.mem_filter.mp hx₁).2.2.symm.trans (Finset.mem_filter.mp hx₂).2.2
    exact hne (Units.ext heq)
  have hunion :
      Finset.univ.biUnion fib =
        (Finset.univ : Finset (Fin k → ZMod n)).filter fun x ↦
          ∀ f ∈ insert (linearForm a) F,
            Nat.Coprime (f.eval₂ (Int.castRingHom (ZMod n)) x).val n := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and,
      Finset.mem_insert, forall_eq_or_imp, fib]
    constructor
    · rintro ⟨u, hxF, hxsum⟩
      refine ⟨?_, hxF⟩
      rw [linearForm_eval₂, hxsum, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact u.isUnit
    · rintro ⟨hlin, hxF⟩
      rw [linearForm_eval₂, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val] at hlin
      exact ⟨hlin.unit, hxF, hlin.unit_spec⟩
  calc
    restrictedLinearCongCount k F a b n * n.totient
      = (fib ub).card * (Finset.univ : Finset (ZMod n)ˣ).card := by
          rw [hfib_ub, Finset.card_univ, ZMod.card_units_eq_totient]
    _ = ∑ u : (ZMod n)ˣ, (fib u).card := by
          rw [Finset.sum_congr rfl fun u _ ↦ hfib_const u, Finset.sum_const, smul_eq_mul,
            mul_comm]
    _ = (Finset.univ.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ = MvPolynomial.sysStrongTotient (insert (linearForm a) F) n := by
          rw [hunion, MvPolynomial.sysStrongTotient_eq_card_zmod]

/-- Natural-number quotient form of `restrictedLinearCongCount_mul_totient`. -/
theorem restrictedLinearCongCount_eq_div_totient {k : ℕ}
    {F : Finset (MvPolynomial (Fin k) ℤ)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d)
    (a : Fin k → ℤ) {b : ℤ} {n : ℕ} (hn : 0 < n) (hb : Int.gcd b n = 1) :
    restrictedLinearCongCount k F a b n =
      MvPolynomial.sysStrongTotient (insert (linearForm a) F) n / n.totient :=
  Nat.eq_div_of_mul_eq_left (Nat.totient_pos.mpr hn).ne'
    (restrictedLinearCongCount_mul_totient hF a hn hb)

/-- Characteristic-zero field quotient form of `restrictedLinearCongCount_mul_totient`:
$g_k(b, n) = \phi_{F \cup \{\sum_i a_i X_i\}}(n) / \varphi(n)$. -/
theorem cast_restrictedLinearCongCount_eq_div_totient {R : Type*} [Field R] [CharZero R] {k : ℕ}
    {F : Finset (MvPolynomial (Fin k) ℤ)} (hF : ∀ f ∈ F, ∃ d, f.IsHomogeneous d)
    (a : Fin k → ℤ) {b : ℤ} {n : ℕ} (hn : 0 < n) (hb : Int.gcd b n = 1) :
    (restrictedLinearCongCount k F a b n : R) =
      (MvPolynomial.sysStrongTotient (insert (linearForm a) F) n : R) / (n.totient : R) := by
  have hmul := congrArg (Nat.cast : ℕ → R) (restrictedLinearCongCount_mul_totient hF a hn hb)
  have htot_ne : (n.totient : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hn).ne'
  exact eq_div_of_mul_eq htot_ne (by simpa only [Nat.cast_mul] using hmul)

/-! ### Unit-Coefficient Congruences Restricted by $\gcd(e_2(x), n) = 1$ -/

private lemma symmSystem_singleton_isHomogeneous (k d : ℕ) :
    ∀ f ∈ symmSystem k {d}, ∃ m, f.IsHomogeneous m := by
  intro f hf
  rw [symmSystem_singleton, Finset.mem_singleton] at hf
  subst hf
  exact ⟨d, esymm_isHomogeneous (Fin k) ℤ d⟩

/-- Quotient expression $g_k(m, n) = \phi_{\{1, 2\}}(n) / \varphi(n)$ for the restricted linear
congruence $x_1 + \dots + x_k \equiv m \pmod n$ with $\gcd(e_2(x), n) = 1$ when $n > 0$ and
$\gcd(m, n) = 1$. -/
theorem restrictedLinearCongCount_ones_two_eq_div_totient (k : ℕ) {m : ℤ} {n : ℕ}
    (hn : 0 < n) (hm : Int.gcd m n = 1) :
    (restrictedLinearCongCount k (symmSystem k {2}) (fun _ ↦ 1) m n : ℝ) =
      (strongTotient k {1, 2} n : ℝ) / (n.totient : ℝ) := by
  have h := cast_restrictedLinearCongCount_eq_div_totient (R := ℝ)
    (symmSystem_singleton_isHomogeneous k 2) (fun _ ↦ 1) hn hm
  have hsys : insert (linearForm (fun _ : Fin k ↦ 1)) (symmSystem k {2}) = symmSystem k {1, 2} := by
    rw [linearForm_ones, symmSystem_def, symmSystem_def, Finset.image_insert]
  rwa [hsys, ← strongTotient_def] at h

private lemma totient_cast_real (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at hq
  simpa only [one_div] using hq

/-- **Repaired odd-$n$ product formula for $e_2$-restricted unit-coefficient congruences**:
for $k \ge 2$, odd $n \in \mathbb{N}$, and $\gcd(m, n) = 1$,
$g_k(m, n) = n^{k-1} \prod_{p \mid n} (1 - 1/p + h_k(p)/p^{k-1})$. -/
theorem restrictedLinearCongCount_ones_two_odd {k n : ℕ} (hk : 2 ≤ k) (hn : Odd n)
    {m : ℤ} (hm : Int.gcd m n = 1) :
    (restrictedLinearCongCount k (symmSystem k {2}) (fun _ ↦ 1) m n : ℝ) =
      (n : ℝ) ^ (k - 1) *
        ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) + hFactor k p / (p : ℝ) ^ (k - 1)) := by
  have hn_pos : 0 < n := hn.pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  rw [restrictedLinearCongCount_ones_two_eq_div_totient k hn_pos hm,
    strongTotient_one_two_odd hk hn, totient_cast_real]
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 - 1 / (p : ℝ) - ((p : ℝ) - 1) / (p : ℝ) ^ 2 +
          ((p : ℝ) - 1) * hFactor k p / (p : ℝ) ^ k =
        (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ) + hFactor k p / (p : ℝ) ^ (k - 1)) := by
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hk1 : (p : ℝ) ^ k = (p : ℝ) ^ (k - 1) * (p : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    rw [hk1]
    field_simp
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hprod_ne : (∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    have hdiv : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    linarith
  have hnk : (n : ℝ) ^ k = (n : ℝ) * (n : ℝ) ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
  rw [hnk]
  field_simp

/-- **Powers-of-two closed form for $e_2$-restricted unit-coefficient congruences**:
for $k > 0$, $l > 0$, and $\gcd(m, 2^l) = 1$,
$g_k(m, 2^l) = 2^{lk - l + 1}(\frac{1}{4} - \frac{1}{2(\sqrt{2})^k}\sin(\frac{k\pi}{4}))$. -/
theorem restrictedLinearCongCount_ones_two_two_pow {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    {m : ℤ} (hm : Int.gcd m (2 ^ l) = 1) :
    (restrictedLinearCongCount k (symmSystem k {2}) (fun _ ↦ 1) m (2 ^ l) : ℝ) =
      (2 : ℝ) ^ (l * k - l + 1) * (1 / 4 - 1 / (2 * (√2) ^ k) * Real.sin (k * Real.pi / 4)) := by
  have hpow_pos : 0 < 2 ^ l := by positivity
  rw [restrictedLinearCongCount_ones_two_eq_div_totient k hpow_pos hm,
    strongTotient_one_two_two_pow hk hl, Nat.totient_prime_pow Nat.prime_two hl]
  have htot : (((2 ^ (l - 1) * (2 - 1) : ℕ)) : ℝ) = (2 : ℝ) ^ (l - 1) := by
    push_cast
    norm_num
  rw [htot]
  have hle : l ≤ l * k := Nat.le_mul_of_pos_right l hk
  have hexp : l * k = (l - 1) + (l * k - l + 1) := by omega
  have hpow_ne : (2 : ℝ) ^ (l - 1) ≠ 0 := by positivity
  conv_lhs => rw [hexp, pow_add]
  field_simp

/-! ### Compiling Counterexamples for the Unamended Odd-$n$ Example Formula -/

/-- Counterexample at $(k, m, n) = (2, 1, 3)$: the true restricted congruence count is $1$,
whereas the printed formula $n^{k-1} \prod_{p \mid n} (1/p - 1/p^2 + h_k(p)/p^k)$ yields
$1/3$. -/
theorem erratum_four_counterexample_k2_n3 :
    (restrictedLinearCongCount 2 (symmSystem 2 {2}) (fun _ ↦ 1) 1 3 : ℝ) = 1 ∧
      (3 : ℝ) ^ (2 - 1) * ∏ p ∈ (3 : ℕ).primeFactors,
        (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 + hFactor 2 p / (p : ℝ) ^ 2) = 1 / 3 ∧
      (restrictedLinearCongCount 2 (symmSystem 2 {2}) (fun _ ↦ 1) 1 3 : ℝ) ≠
        (3 : ℝ) ^ (2 - 1) * ∏ p ∈ (3 : ℕ).primeFactors,
          (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 + hFactor 2 p / (p : ℝ) ^ 2) := by
  have hpf3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by decide)
  have hf3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hh23 : hFactor 2 3 = -1 := by
    rw [hFactor_even (by decide : Even 2)]
    have hgcd : Nat.gcd 2 3 = 1 := by decide
    have harg1 : (-1 : ℤ) ^ (2 / 2) * (1 - (1 : ℤ)) = 0 := by decide
    have harg2 : (-1 : ℤ) ^ (2 / 2 + 1) * ((2 : ℤ) - 1) = 1 := by decide
    rw [hgcd]
    norm_num [harg1, harg2, legendreSym.at_zero, legendreSym.at_one]
  have hact : (restrictedLinearCongCount 2 (symmSystem 2 {2}) (fun _ ↦ 1) 1 3 : ℝ) = 1 := by
    rw [restrictedLinearCongCount_ones_two_odd (by decide : 2 ≤ 2) (by decide : Odd 3)
      (by decide : Int.gcd 1 3 = 1), hpf3, Finset.prod_singleton, hh23]
    norm_num
  have hsrc :
      (3 : ℝ) ^ (2 - 1) * ∏ p ∈ (3 : ℕ).primeFactors,
        (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 + hFactor 2 p / (p : ℝ) ^ 2) = 1 / 3 := by
    rw [hpf3, Finset.prod_singleton, hh23]
    norm_num
  refine ⟨hact, hsrc, ?_⟩
  rw [hact, hsrc]
  norm_num

private lemma hFactor_three_three : hFactor 3 3 = 0 := by
  have hz3 : ((-3 : ℤ) : ZMod 3) = 0 := by decide
  have hf3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [hFactor_odd (by decide : Odd 3)]
  have hgcd : Nat.gcd (3 - 1) 3 = 1 := by decide
  have harg1 : (-1 : ℤ) ^ ((3 - 1) / 2) * ((3 : ℕ) : ℤ) = -3 := by decide
  have harg2 : (-1 : ℤ) ^ ((3 - 1) / 2) * (1 - ((1 : ℕ) : ℤ)) = 0 := by decide
  have hleg : legendreSym 3 (-3) = 0 := (legendreSym.eq_zero_iff 3 (-3)).mpr hz3
  rw [hgcd, harg1, harg2, hleg, legendreSym.at_zero]
  norm_num

/-- Counterexample at $(k, m, n) = (3, 1, 3)$: the true restricted congruence count is $6$,
whereas the printed formula $n^{k-1} \prod_{p \mid n} (1/p - 1/p^2 + h_k(p)/p^k)$ yields
$2$. -/
theorem erratum_four_counterexample_k3_n3 :
    (restrictedLinearCongCount 3 (symmSystem 3 {2}) (fun _ ↦ 1) 1 3 : ℝ) = 6 ∧
      (3 : ℝ) ^ (3 - 1) * ∏ p ∈ (3 : ℕ).primeFactors,
        (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 + hFactor 3 p / (p : ℝ) ^ 2) = 2 ∧
      (restrictedLinearCongCount 3 (symmSystem 3 {2}) (fun _ ↦ 1) 1 3 : ℝ) ≠
        (3 : ℝ) ^ (3 - 1) * ∏ p ∈ (3 : ℕ).primeFactors,
          (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 + hFactor 3 p / (p : ℝ) ^ 2) := by
  have hpf3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by decide)
  have hact : (restrictedLinearCongCount 3 (symmSystem 3 {2}) (fun _ ↦ 1) 1 3 : ℝ) = 6 := by
    rw [restrictedLinearCongCount_ones_two_odd (by decide : 2 ≤ 3) (by decide : Odd 3)
      (by decide : Int.gcd 1 3 = 1), hpf3, Finset.prod_singleton, hFactor_three_three]
    norm_num
  have hsrc :
      (3 : ℝ) ^ (3 - 1) * ∏ p ∈ (3 : ℕ).primeFactors,
        (1 / (p : ℝ) - 1 / (p : ℝ) ^ 2 + hFactor 3 p / (p : ℝ) ^ 2) = 2 := by
    rw [hpf3, Finset.prod_singleton, hFactor_three_three]
    norm_num
  refine ⟨hact, hsrc, ?_⟩
  rw [hact, hsrc]
  norm_num

/-! ### Non-Degenerate Composite and Power-of-Two Evaluation Witnesses -/

private lemma legendreSym_five_two : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by
  rw [legendreSym.eq_neg_one_iff]
  rintro ⟨x, hx⟩
  fin_cases x <;> revert hx <;> decide

/-- Composite odd intended-domain evaluation witness: for $k = 3$, $m = 7$, and
$n = 15 = 3 \cdot 5$, $g_3(7, 15) = 114$. -/
theorem restrictedLinearCongCount_ones_two_fifteen_witness :
    restrictedLinearCongCount 3 (symmSystem 3 {2}) (fun _ ↦ 1) 7 15 = 114 := by
  have hpf15 : (15 : ℕ).primeFactors = {3, 5} := by
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    have h3 : (3 : ℕ).primeFactors = {3} := Nat.Prime.primeFactors (by decide)
    have h5 : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by decide)
    rw [h15, Nat.primeFactors_mul (by decide) (by decide), h3, h5]
    rfl
  have hf5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hh35 : hFactor 3 5 = -1 := by
    rw [hFactor_odd (by decide : Odd 3)]
    have hgcd : Nat.gcd (3 - 1) 5 = 1 := by decide
    have harg1 : (-1 : ℤ) ^ ((3 - 1) / 2) * ((3 : ℕ) : ℤ) = -3 := by decide
    have harg2 : (-1 : ℤ) ^ ((3 - 1) / 2) * (1 - ((1 : ℕ) : ℤ)) = 0 := by decide
    have hleg : legendreSym 5 (-3) = -1 := by
      rw [legendreSym.mod 5 (-3)]
      have hmod : ((-3 : ℤ) % (5 : ℕ)) = 2 := by decide
      rw [hmod, legendreSym_five_two]
    rw [hgcd, harg1, harg2, hleg, legendreSym.at_zero]
    norm_num
  have hreal : (restrictedLinearCongCount 3 (symmSystem 3 {2}) (fun _ ↦ 1) 7 15 : ℝ) = 114 := by
    rw [restrictedLinearCongCount_ones_two_odd (by decide : 2 ≤ 3) (by decide : Odd 15)
      (by decide : Int.gcd 7 15 = 1), hpf15, Finset.prod_pair (by decide),
      hFactor_three_three, hh35]
    norm_num
  exact_mod_cast hreal

/-- Power-of-two evaluation witness: for $k = 4$, $m = 5$, and $n = 2^3 = 8$,
$g_4(5, 8) = 256$. -/
theorem restrictedLinearCongCount_ones_two_eight_witness :
    restrictedLinearCongCount 4 (symmSystem 4 {2}) (fun _ ↦ 1) 5 8 = 256 := by
  have hreal : (restrictedLinearCongCount 4 (symmSystem 4 {2}) (fun _ ↦ 1) 5 (2 ^ 3) : ℝ) =
      256 := by
    rw [restrictedLinearCongCount_ones_two_two_pow (by decide : 0 < 4) (by decide : 0 < 3)
      (by decide : Int.gcd 5 (2 ^ 3) = 1)]
    have hsin : Real.sin ((4 : ℕ) * Real.pi / 4) = 0 := by
      rw [show ((4 : ℕ) : ℝ) * Real.pi / 4 = Real.pi by push_cast; ring, Real.sin_pi]
    rw [hsin]
    norm_num
  exact_mod_cast hreal

end Papers.arxiv_2511_19502
