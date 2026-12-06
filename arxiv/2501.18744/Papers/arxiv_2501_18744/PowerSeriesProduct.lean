module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.DonaldsonThomas.Plethystic
public import PaperLib.RingTheory.PowerSeries.UltrametricProduct
public import TauCeti.Algebra.Module.Rat

import TauCeti.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal $q$-Factorizations of Power Series and Infinite Products

This module formalizes the core algebraic objects and formal infinite-product expansions for
$q$-factorizations of formal power series:
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
over commutative $\mathbb{Q}$-algebras $A$.

## Main declarations

- `Papers.arxiv_2501_18744.qFactorSeries`, `Papers.arxiv_2501_18744.qLogSeries`: canonical
  power series $1 + \sum_{n \ge 1} r(n) X^n$ and $\sum_{n \ge 1} b(n) X^n$ indexed solely by
  positive integers.
- `Papers.arxiv_2501_18744.invOneSubXPowSeries`,
  `Papers.arxiv_2501_18744.qProdSeries`: generalized binomial product factors
  $(1 - X^m)^{-a}$ and formal infinite $q$-products $\mathrm{PExp}(\sum_{n \ge 1} a_n X^n)$,
  together with finite-cutoff stability (`coeff_qProdSeries_eq_coeff_prod`), topological
  `HasProd`/`tprod` expansions (`hasProd_qProdSeries`, `qProdSeries_eq_tprod`), equality with
  `infProdOneAdd` (`qProdSeries_eq_infProdOneAdd`), and MacMahon series identification
  (`qProdSeries_natCast_eq_macMahonSeries`).

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`:
- Eq. (1.1) (lines 71–73): `qFactorSeries r = qProdSeries a`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Canonical series and generalized binomial product factors -/

section CanonicalSeries

/-- Canonical formal power series $1 + \sum_{n=1}^{\infty} r(n) X^n$ over a semiring $A$; the
value `r 0` is never inspected. -/
@[expose] def qFactorSeries {A : Type*} [Semiring A] (r : ℕ → A) : A⟦X⟧ :=
  mk fun n ↦ if n = 0 then 1 else r n

/-- Definition lemma for `qFactorSeries`. -/
theorem qFactorSeries_def {A : Type*} [Semiring A] (r : ℕ → A) :
    qFactorSeries r = mk fun n ↦ if n = 0 then 1 else r n := rfl

/-- Coefficient formula for `qFactorSeries`. -/
@[simp, grind =]
theorem coeff_qFactorSeries {A : Type*} [Semiring A] (r : ℕ → A) (n : ℕ) :
    coeff n (qFactorSeries r) = if n = 0 then 1 else r n := by
  rw [qFactorSeries_def, coeff_mk]

/-- Constant coefficient of `qFactorSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_qFactorSeries {A : Type*} [Semiring A] (r : ℕ → A) :
    constantCoeff (qFactorSeries r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qFactorSeries, ite_eq_left rfl]

/-- Every `qFactorSeries r` is a unit in `A⟦X⟧`. -/
theorem isUnit_qFactorSeries {A : Type*} [Ring A] (r : ℕ → A) :
    IsUnit (qFactorSeries r) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qFactorSeries]; exact isUnit_one)

/-- `qFactorSeries` depends only on the values at indices $n \ge 1$. -/
theorem qFactorSeries_congr {A : Type*} [Semiring A] {r₁ r₂ : ℕ → A}
    (h : ∀ n, 1 ≤ n → r₁ n = r₂ n) :
    qFactorSeries r₁ = qFactorSeries r₂ := by
  ext n; rcases n with _ | n <;> simp [h]

/-- Base change commutes with `qFactorSeries`. -/
@[simp]
theorem map_qFactorSeries {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B) (r : ℕ → A) :
    map φ (qFactorSeries r) = qFactorSeries (fun n ↦ φ (r n)) := by
  ext n; simp only [coeff_map, coeff_qFactorSeries]; split_ifs <;> simp

/-- Canonical formal power series $\sum_{n=1}^{\infty} b(n) X^n$ with zero constant term; the
value `b 0` is never inspected. -/
@[expose] def qLogSeries {A : Type*} [Semiring A] (b : ℕ → A) : A⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else b n

/-- Definition lemma for `qLogSeries`. -/
theorem qLogSeries_def {A : Type*} [Semiring A] (b : ℕ → A) :
    qLogSeries b = mk fun n ↦ if n = 0 then 0 else b n := rfl

/-- Coefficient formula for `qLogSeries`. -/
@[simp, grind =]
theorem coeff_qLogSeries {A : Type*} [Semiring A] (b : ℕ → A) (n : ℕ) :
    coeff n (qLogSeries b) = if n = 0 then 0 else b n := by
  rw [qLogSeries_def, coeff_mk]

/-- Constant coefficient of `qLogSeries` is `0`. -/
@[simp, grind =]
theorem constantCoeff_qLogSeries {A : Type*} [Semiring A] (b : ℕ → A) :
    constantCoeff (qLogSeries b) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qLogSeries, ite_eq_left rfl]

/-- `qLogSeries` depends only on the values at indices $n \ge 1$. -/
theorem qLogSeries_congr {A : Type*} [Semiring A] {b₁ b₂ : ℕ → A}
    (h : ∀ n, 1 ≤ n → b₁ n = b₂ n) :
    qLogSeries b₁ = qLogSeries b₂ := by
  ext n; rcases n with _ | n <;> simp [h]

/-- `qLogSeries` of the zero sequence is `0`. -/
@[simp]
theorem qLogSeries_zero {A : Type*} [Semiring A] :
    qLogSeries (0 : ℕ → A) = 0 := by
  ext n; simp

/-- `qLogSeries` is additive in the coefficient sequence. -/
theorem qLogSeries_add {A : Type*} [Semiring A] (b₁ b₂ : ℕ → A) :
    qLogSeries (b₁ + b₂) = qLogSeries b₁ + qLogSeries b₂ := by
  ext n; simp only [coeff_qLogSeries, map_add, Pi.add_apply]; split_ifs <;> simp

/-- Base change commutes with `qLogSeries`. -/
@[simp]
theorem map_qLogSeries {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B) (b : ℕ → A) :
    map φ (qLogSeries b) = qLogSeries (fun n ↦ φ (b n)) := by
  ext n; simp only [coeff_map, coeff_qLogSeries]; split_ifs <;> simp

end CanonicalSeries

section BinomialFactors

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Formal generalized binomial factor $(1 - X^m)^{-a}$ in $A\llbracket X \rrbracket$ for
$m \ge 1$ and $a \in A$, defined via `expand m hm (rescale (-1 : A) (binomialSeries A (-a)))`. -/
noncomputable def invOneSubXPowSeries (a : A) (m : ℕ) (hm : m ≠ 0) : A⟦X⟧ :=
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  expand m hm (rescale (-1 : A) (binomialSeries A (-a)))

private lemma multichoose_congr_inst (inst₁ inst₂ : BinomialRing A) (a : A) (k : ℕ) :
    @Ring.multichoose A _ _ inst₁ a k = @Ring.multichoose A _ _ inst₂ a k := by
  have : HasUniqueDiv A := .of_module_rat A
  apply nsmul_right_injective k.factorial_ne_zero
  dsimp only
  rw [@Ring.factorial_nsmul_multichoose_eq_ascPochhammer A _ _ inst₁ a k,
    @Ring.factorial_nsmul_multichoose_eq_ascPochhammer A _ _ inst₂ a k]

private lemma choose_congr_inst (inst₁ inst₂ : BinomialRing A) (a : A) (k : ℕ) :
    @Ring.choose A _ _ inst₁ a k = @Ring.choose A _ _ inst₂ a k := by
  have : HasUniqueDiv A := .of_module_rat A
  apply nsmul_right_injective k.factorial_ne_zero
  dsimp only
  rw [← @Ring.descPochhammer_eq_factorial_smul_choose A _ _ inst₁ _ a k,
    ← @Ring.descPochhammer_eq_factorial_smul_choose A _ _ inst₂ _ a k]

/-- Definition lemma for `invOneSubXPowSeries`. -/
theorem invOneSubXPowSeries_def [inst : BinomialRing A] (a : A) (m : ℕ) (hm : m ≠ 0) :
    invOneSubXPowSeries a m hm = expand m hm (rescale (-1 : A) (binomialSeries A (-a))) := by
  rw [invOneSubXPowSeries]
  congr 2
  ext k
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  exact choose_congr_inst _ inst (-a) k

omit [Algebra ℚ A] in
private lemma neg_one_pow_mul_choose_neg [BinomialRing A] (a : A) (k : ℕ) :
    (-1 : A) ^ k * (Ring.choose (-a) k • (1 : A)) = Ring.multichoose a k := by
  rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, smul_eq_mul, mul_one,
    Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow]
  norm_num

/-- Coefficient formula for `invOneSubXPowSeries` in terms of `Ring.multichoose`. -/
@[simp, grind =]
theorem coeff_invOneSubXPowSeries [BinomialRing A] (a : A) (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    coeff k (invOneSubXPowSeries a m hm) = if m ∣ k then Ring.multichoose a (k / m) else 0 := by
  rw [invOneSubXPowSeries_def, coeff_expand, coeff_rescale, binomialSeries_coeff,
    neg_one_pow_mul_choose_neg]

/-- Coefficient formula for `invOneSubXPowSeries` over any commutative $\mathbb{Q}$-algebra
without needing an ambient `BinomialRing A` instance. -/
theorem coeff_invOneSubXPowSeries_eq_ascPochhammer (a : A) (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    coeff k (invOneSubXPowSeries a m hm) =
      if m ∣ k then algebraMap ℚ A (1 / ((k / m).factorial : ℚ)) *
        (ascPochhammer ℕ (k / m)).smeval a
      else 0 := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  rw [coeff_invOneSubXPowSeries]
  split_ifs with hdvd
  · have hfac := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (k / m)
    have hfac0 : ((k / m).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (k / m).factorial_ne_zero
    calc Ring.multichoose a (k / m)
        = (algebraMap ℚ A (1 / ((k / m).factorial : ℚ)) * ((k / m).factorial : A)) *
            Ring.multichoose a (k / m) := by
          rw [← map_natCast (algebraMap ℚ A), ← map_mul, one_div_mul_cancel hfac0, map_one,
            one_mul]
      _ = algebraMap ℚ A (1 / ((k / m).factorial : ℚ)) *
            ((k / m).factorial • Ring.multichoose a (k / m)) := by
          rw [mul_assoc, nsmul_eq_mul]
      _ = algebraMap ℚ A (1 / ((k / m).factorial : ℚ)) *
            (ascPochhammer ℕ (k / m)).smeval a := by rw [hfac]
  · rfl

/-- Coefficient formula for `invOneSubXPowSeries` at $m = 1$:
$[X^k](1 - X)^{-a} = \binom{a + k - 1}{k} = \mathrm{multichoose}\; a\; k$. -/
theorem coeff_invOneSubXPowSeries_one [BinomialRing A] (a : A) (k : ℕ) :
    coeff k (invOneSubXPowSeries a 1 one_ne_zero) = Ring.multichoose a k := by
  simp

/-- Constant coefficient of `invOneSubXPowSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_invOneSubXPowSeries (a : A) (m : ℕ) (hm : m ≠ 0) :
    constantCoeff (invOneSubXPowSeries a m hm) = 1 := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubXPowSeries]
  simp

/-- Every `invOneSubXPowSeries a m hm` is a unit in `A⟦X⟧`. -/
theorem isUnit_invOneSubXPowSeries (a : A) (m : ℕ) (hm : m ≠ 0) :
    IsUnit (invOneSubXPowSeries a m hm) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_invOneSubXPowSeries]; exact isUnit_one)

/-- `invOneSubXPowSeries a m hm` agrees with `1` modulo `X ^ m`. -/
theorem X_pow_dvd_invOneSubXPowSeries_sub_one (a : A) (m : ℕ) (hm : m ≠ 0) :
    X ^ m ∣ invOneSubXPowSeries a m hm - 1 := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  have hconst : constantCoeff (rescale (-1 : A) (binomialSeries A (-a))) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, binomialSeries_coeff, pow_zero, one_mul,
      smul_eq_mul, mul_one, Ring.choose_zero_right]
  simpa [invOneSubXPowSeries_def, hconst] using
    X_pow_dvd_expand_sub_C_constantCoeff m hm (rescale (-1 : A) (binomialSeries A (-a)))

/-- Expansion relation `invOneSubXPowSeries a m hm = expand m hm (invOneSubXPowSeries a 1 _)`. -/
theorem invOneSubXPowSeries_expand_one (a : A) (m : ℕ) (hm : m ≠ 0) :
    invOneSubXPowSeries a m hm = expand m hm (invOneSubXPowSeries a 1 one_ne_zero) := by
  rw [invOneSubXPowSeries, invOneSubXPowSeries, expand_one_apply]

/-- At exponent `0`, `invOneSubXPowSeries 0 m hm = 1`. -/
@[simp]
theorem invOneSubXPowSeries_zero (m : ℕ) (hm : m ≠ 0) :
    invOneSubXPowSeries (0 : A) m hm = 1 := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  ext k
  rw [coeff_invOneSubXPowSeries, coeff_one]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ite_eq_right hk]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      have hq : q ≠ 0 := fun h0 ↦ hk (by simp [h0])
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm), Ring.multichoose_zero_succ]
    · rfl

/-- Multiplicativity in the exponent:
$(1 - X^m)^{-(a_1 + a_2)} = (1 - X^m)^{-a_1} (1 - X^m)^{-a_2}$. -/
theorem invOneSubXPowSeries_add (a₁ a₂ : A) (m : ℕ) (hm : m ≠ 0) :
    invOneSubXPowSeries (a₁ + a₂) m hm =
      invOneSubXPowSeries a₁ m hm * invOneSubXPowSeries a₂ m hm := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  rw [invOneSubXPowSeries_def, invOneSubXPowSeries_def, invOneSubXPowSeries_def, neg_add,
    binomialSeries_add, map_mul, map_mul]

/-- Comparison with `oneSubXPowUnit` for integer exponents $c \in \mathbb{Z}$:
`invOneSubXPowSeries (c : A) m hm` equals `((oneSubXPowUnit A m hm)⁻¹ ^ c : A⟦X⟧ˣ)`. -/
theorem invOneSubXPowSeries_intCast (c : ℤ) (m : ℕ) (hm : m ≠ 0) :
    invOneSubXPowSeries (c : A) m hm =
      (((oneSubXPowUnit A m hm)⁻¹ ^ c : A⟦X⟧ˣ) : A⟦X⟧) := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  rw [expand_oneSubXPowUnit_inv_zpow, oneSubXPowUnit_one_inv_zpow_eq_rescale_binomialSeries,
    invOneSubXPowSeries_def]
  congr 2; ext k
  rw [binomialSeries_coeff, binomialSeries_coeff]
  have hmap := Ring.map_choose (Int.castRingHom A) (-c) k
  simp only [eq_intCast, Int.cast_neg, zsmul_eq_mul, mul_one, smul_eq_mul] at hmap ⊢
  exact hmap.symm

omit [Algebra ℚ A] in
/-- Product expansion of `(ascPochhammer ℕ n).smeval x` in any commutative ring $A$. -/
theorem smeval_ascPochhammer_eq_prod {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (ascPochhammer ℕ n).smeval x = ∏ i ∈ Finset.range n, (x + (i : R)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [_root_.ascPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
      Polynomial.smeval_add, Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast,
      pow_zero, nsmul_one]

/-- Base change along a `RingHom` between `ℚ`-algebras preserves `invOneSubXPowSeries`. -/
@[simp]
theorem map_invOneSubXPowSeries {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) (a : A) (m : ℕ) (hm : m ≠ 0) :
    map φ (invOneSubXPowSeries a m hm) = invOneSubXPowSeries (φ a) m hm := by
  ext k
  rw [coeff_map, coeff_invOneSubXPowSeries_eq_ascPochhammer,
    coeff_invOneSubXPowSeries_eq_ascPochhammer]
  split_ifs with hdvd
  · rw [map_mul, RingHom.map_rat_algebraMap, smeval_ascPochhammer_eq_prod,
      smeval_ascPochhammer_eq_prod, map_prod]
    simp
  · simp

private lemma natCast_succ_mul_multichoose [BinomialRing A] (a : A) (k : ℕ) :
    ((k + 1 : ℕ) : A) * Ring.multichoose a (k + 1) =
      (a + (k : A)) * Ring.multichoose a k := by
  have : HasUniqueDiv A := .of_module_rat A
  apply nsmul_right_injective k.factorial_ne_zero
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a (k + 1)
  have h2 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a k
  rw [Nat.factorial_succ, mul_comm (k + 1) k.factorial, mul_smul,
    _root_.ascPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_add,
    Polynomial.smeval_X, pow_one, Polynomial.smeval_natCast, pow_zero, nsmul_one, ← h2] at h1
  calc k.factorial • (((k + 1 : ℕ) : A) * Ring.multichoose a (k + 1))
      = k.factorial • ((k + 1) • Ring.multichoose a (k + 1)) := by
          rw [← smul_eq_mul, Nat.cast_smul_eq_nsmul A (k + 1)]
    _ = (k.factorial • Ring.multichoose a k) * (a + (k : A)) := h1
    _ = k.factorial • ((a + (k : A)) * Ring.multichoose a k) := by
        rw [nsmul_eq_mul, nsmul_eq_mul]; ring

/-- Single-particle plethystic evaluation at degree `1`: $\mathrm{PExp}(a X) = (1 - X)^{-a}$. -/
theorem plethysticExp_C_mul_X (a : A) :
    plethysticExp (C a * X) = invOneSubXPowSeries a 1 one_ne_zero := by
  let _ : Module ℚ≥0 A := TauCeti.moduleNNRat
  let f : A⟦X⟧ := invOneSubXPowSeries a 1 one_ne_zero
  have hconst : constantCoeff f = 1 := constantCoeff_invOneSubXPowSeries a 1 one_ne_zero
  have hderiv : (1 - X : A⟦X⟧) * d⁄dX f = C a * f := by
    ext n
    rw [coeff_C_mul, sub_mul, one_mul, map_sub]
    rcases n with _ | k
    · simp [f, coeff_derivative]
    · simp only [coeff_succ_X_mul, coeff_derivative, coeff_invOneSubXPowSeries_one, f]
      have hrec := natCast_succ_mul_multichoose a (k + 1)
      push_cast at hrec ⊢
      linear_combination hrec
  have hlogderiv : (mk fun _ ↦ a) * f = d⁄dX f := by
    have hmk : (mk fun _ ↦ a : A⟦X⟧) = mk 1 * C a := by ext n; simp
    calc (mk fun _ ↦ a) * f = mk 1 * (C a * f) := by rw [hmk, mul_assoc]
      _ = mk 1 * ((1 - X) * d⁄dX f) := by rw [hderiv]
      _ = d⁄dX f := by rw [← mul_assoc, mk_one_mul_one_sub_eq_one, one_mul]
  have hlog : logOf f = mk fun n ↦ (n : ℚ)⁻¹ • a := (logOf_eq_mk_iff hconst _).mpr hlogderiv
  have hdiv : divisorTransform (C a * X) = mk fun n ↦ (n : ℚ)⁻¹ • a := by
    ext n
    rw [coeff_divisorTransform, coeff_mk]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, Finset.sum_eq_single n]
      · simp [Nat.div_self (Nat.pos_of_ne_zero hn), Algebra.smul_def, one_div]
      · intro d hd hdn
        have hne1 : n / d ≠ 1 := fun h1 ↦ hdn <| by
          have hmul := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
          rwa [h1, one_mul] at hmul
        simp [coeff_X, hne1]
      · exact fun hn_not ↦ absurd (Nat.mem_divisors_self n hn) hn_not
  rw [plethysticExp_def, hdiv, ← hlog, subst_exp_logOf hconst]

/-- Single-monomial plethystic evaluation at degree `m ≥ 1`:
$\mathrm{PExp}(a X^m) = (1 - X^m)^{-a}$. -/
theorem plethysticExp_C_mul_X_pow (a : A) {m : ℕ} (hm : m ≠ 0) :
    plethysticExp (C a * X ^ m) = invOneSubXPowSeries a m hm := by
  have hexp : (C a * X ^ m : A⟦X⟧) = expand m hm (C a * X) := by
    rw [map_mul, expand_C, expand_X]
  rw [hexp, plethysticExp_expand, plethysticExp_C_mul_X, ← invOneSubXPowSeries_expand_one]

end BinomialFactors

section QProdSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Formal $q$-product $\prod_{n=1}^{\infty} (1 - X^n)^{-a_n} := \mathrm{PExp}(\sum_{n=1}^{\infty}
a_n X^n)$ over any commutative $\mathbb{Q}$-algebra $A$; `a 0` is never inspected. -/
@[expose] noncomputable def qProdSeries (a : ℕ → A) : A⟦X⟧ :=
  plethysticExp (qLogSeries a)

/-- Definition lemma for `qProdSeries`. -/
theorem qProdSeries_def (a : ℕ → A) :
    qProdSeries a = plethysticExp (qLogSeries a) := rfl

/-- Constant coefficient of `qProdSeries a` is `1`. -/
@[simp, grind =]
theorem constantCoeff_qProdSeries (a : ℕ → A) :
    constantCoeff (qProdSeries a) = 1 := by rw [qProdSeries_def, constantCoeff_plethysticExp]

/-- Every `qProdSeries a` is a unit in `A⟦X⟧`. -/
theorem isUnit_qProdSeries (a : ℕ → A) : IsUnit (qProdSeries a) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_qProdSeries]; exact isUnit_one)

/-- `qProdSeries` depends only on the values `a n` for $n \ge 1$. -/
theorem qProdSeries_congr {a₁ a₂ : ℕ → A} (h : ∀ n, 1 ≤ n → a₁ n = a₂ n) :
    qProdSeries a₁ = qProdSeries a₂ := by rw [qProdSeries_def, qProdSeries_def, qLogSeries_congr h]

/-- `qProdSeries` of the zero sequence is `1`. -/
@[simp]
theorem qProdSeries_zero : qProdSeries (0 : ℕ → A) = 1 := by
  rw [qProdSeries_def, qLogSeries_zero, plethysticExp_zero]

/-- Multiplicativity in the exponent sequence: `qProdSeries (a₁ + a₂) = qProdSeries a₁ *
qProdSeries a₂`. -/
theorem qProdSeries_add (a₁ a₂ : ℕ → A) :
    qProdSeries (a₁ + a₂) = qProdSeries a₁ * qProdSeries a₂ := by
  rw [qProdSeries_def, qLogSeries_add, plethysticExp_add, ← qProdSeries_def, ← qProdSeries_def]

private lemma map_divisorTransform_eq {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) (f : A⟦X⟧) :
    map φ (divisorTransform f) = divisorTransform (map φ f) := by
  ext n; rw [coeff_map, coeff_divisorTransform, coeff_divisorTransform]
  split_ifs <;> simp [map_sum, RingHom.map_rat_algebraMap]

private lemma map_subst_exp_eq {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) {g : A⟦X⟧} (hg : constantCoeff g = 0) :
    map φ ((exp A).subst g) = (exp B).subst (map φ g) := by
  have hmg : constantCoeff (map φ g) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hg,
      map_zero]
  ext n
  rw [coeff_map, coeff_subst_eq_sum_range _ hg, coeff_subst_eq_sum_range _ hmg, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def]
  simp only [map_mul, coeff_exp, RingHom.map_rat_algebraMap, ← coeff_map, map_pow]

/-- Base change along a `RingHom` between `ℚ`-algebras preserves `qProdSeries`. -/
@[simp]
theorem map_qProdSeries {B : Type*} [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) (a : ℕ → A) :
    map φ (qProdSeries a) = qProdSeries (fun n ↦ φ (a n)) := by
  rw [qProdSeries_def, plethysticExp_def,
    map_subst_exp_eq φ (constantCoeff_divisorTransform _),
    map_divisorTransform_eq, map_qLogSeries, ← plethysticExp_def, ← qProdSeries_def]

private lemma X_pow_dvd_divisorTransform {N : ℕ} {f : A⟦X⟧} (hf : X ^ N ∣ f) :
    X ^ N ∣ divisorTransform f := by
  rw [X_pow_dvd_iff] at hf ⊢
  intro n hn; rw [coeff_divisorTransform]
  split_ifs
  · rfl
  · exact Finset.sum_eq_zero fun d _ ↦ by
      rw [hf (n / d) (lt_of_le_of_lt (Nat.div_le_self n d) hn), mul_zero]

private lemma plethysticExp_sum {ι : Type*} (s : Finset ι) (g : ι → A⟦X⟧) :
    plethysticExp (∑ i ∈ s, g i) = ∏ i ∈ s, plethysticExp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [plethysticExp_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, plethysticExp_add, ih]

/-- Finite-cutoff stability for `qProdSeries`: for every $n \le N$, the coefficient of $X^n$ in
`qProdSeries a` equals the coefficient of $X^n$ in the truncated finite product
$\prod_{m=0}^{N-1} (1 - X^{m+1})^{-a_{m+1}}$. -/
theorem coeff_qProdSeries_eq_coeff_prod (a : ℕ → A) {n N : ℕ} (hn : n ≤ N) :
    coeff n (qProdSeries a) = coeff n (∏ m ∈ Finset.range N,
      invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m)) := by
  let f : A⟦X⟧ := qLogSeries a
  let fN : A⟦X⟧ := ∑ m ∈ Finset.range N, C (a (m + 1)) * X ^ (m + 1)
  have hdvd_diff : X ^ (n + 1) ∣ f - fN := by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, coeff_qLogSeries]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [fN]
    · simp only [hk0, ite_false, fN, map_sum, coeff_C_mul, coeff_X_pow]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Finset.sum_eq_single m]
      · simp
      · intro j _ hjm; rw [ite_eq_right (fun h ↦ hjm (Nat.succ.inj h).symm), mul_zero]
      · exact fun hm_not ↦ absurd (Finset.mem_range.mpr (by omega)) hm_not
  have hdvd_div : X ^ (n + 1) ∣ divisorTransform f - divisorTransform fN := by
    rw [← map_sub]; exact X_pow_dvd_divisorTransform hdvd_diff
  have hdvd_exp : X ^ (n + 1) ∣ plethysticExp f - plethysticExp fN :=
    X_pow_dvd_subst_sub_subst (constantCoeff_divisorTransform f) hdvd_div (exp A)
  have hcoeff_eq : coeff n (plethysticExp f) = coeff n (plethysticExp fN) :=
    sub_eq_zero.mp (by simpa only [map_sub] using X_pow_dvd_iff.mp hdvd_exp n (Nat.lt_succ_self n))
  have hfN_prod : plethysticExp fN = ∏ m ∈ Finset.range N,
      invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m) := by
    rw [show fN = ∑ m ∈ Finset.range N, C (a (m + 1)) * X ^ (m + 1) from rfl,
      plethysticExp_sum]
    exact Finset.prod_congr rfl fun m _ ↦ plethysticExp_C_mul_X_pow (a (m + 1)) (Nat.succ_ne_zero m)
  rw [qProdSeries_def, show qLogSeries a = f from rfl, hcoeff_eq, hfN_prod]

/-- Coefficientwise `HasProd` expansion of `qProdSeries a` in `PowerSeries.WithPiTopology`. -/
theorem hasProd_qProdSeries [TopologicalSpace A] (a : ℕ → A) :
    HasProd (fun m : ℕ ↦ invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m))
      (qProdSeries a) := by
  have hprod := WithPiTopology.hasProd_of_X_pow_dvd_sub_one
    (g := fun m : ℕ ↦ invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m))
    Finset.range fun n m hm ↦ (pow_dvd_pow (X : A⟦X⟧) (by
      rw [Finset.mem_range] at hm; omega)).trans
      (X_pow_dvd_invOneSubXPowSeries_sub_one (a (m + 1)) (m + 1) (Nat.succ_ne_zero m))
  have heq : (mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
      invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m))) = qProdSeries a := by
    ext n; rw [coeff_mk, ← coeff_qProdSeries_eq_coeff_prod a le_rfl]
  rwa [heq] at hprod

/-- Topological infinite-product formula `qProdSeries a = ∏' m, (1 - X^(m+1))^(-a(m+1))`. -/
theorem qProdSeries_eq_tprod [TopologicalSpace A] [T2Space A] (a : ℕ → A) :
    qProdSeries a =
      ∏' m : ℕ, invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m) :=
  (hasProd_qProdSeries a).tprod_eq.symm

private lemma mem_range_of_coeff_invOneSubXPowSeries_sub_one_ne_zero (a : ℕ → A) {n m : ℕ}
    (h : ∃ k ≤ n, coeff k
      (invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m) - 1) ≠ 0) :
    m ∈ Finset.range n := by
  obtain ⟨k, hk, hne⟩ := h
  by_contra hm
  rw [Finset.mem_range, not_lt] at hm
  exact hne (X_pow_dvd_iff.mp
    (X_pow_dvd_invOneSubXPowSeries_sub_one (a (m + 1)) (m + 1) (Nat.succ_ne_zero m)) k (by omega))

/-- Cofinite high-order vanishing for `m ↦ invOneSubXPowSeries (a (m + 1)) (m + 1) _ - 1`. -/
theorem hasCofiniteOrderTendsto_invOneSubXPowSeries_sub_one (a : ℕ → A) :
    HasCofiniteOrderTendsto (fun m : ℕ ↦
      invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m) - 1) := by
  rw [hasCofiniteOrderTendsto_def]
  exact fun n ↦ (Finset.range n).finite_toSet.subset
    fun _ h ↦ mem_range_of_coeff_invOneSubXPowSeries_sub_one_ne_zero a h

/-- Agreement of `qProdSeries` with the formal infinite product `UltrametricProduct.infProdOneAdd`
over any commutative $\mathbb{Q}$-algebra. -/
theorem qProdSeries_eq_infProdOneAdd (a : ℕ → A) :
    qProdSeries a = infProdOneAdd fun m : ℕ ↦
      invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m) - 1 := by
  ext n
  rw [coeff_infProdOneAdd_eq_coeff_prod (hasCofiniteOrderTendsto_invOneSubXPowSeries_sub_one a)
      (fun _ h ↦ mem_range_of_coeff_invOneSubXPowSeries_sub_one_ne_zero a h),
    coeff_qProdSeries_eq_coeff_prod a le_rfl]
  simp only [add_sub_cancel]

end QProdSeries

/-- Over any commutative $\mathbb{Q}$-algebra $A$, `qProdSeries (fun n ↦ (n : A))` recovers the
formal MacMahon generating series `macMahonSeries A`. -/
theorem qProdSeries_natCast_eq_macMahonSeries (A : Type*) [CommRing A] [Algebra ℚ A] :
    qProdSeries (fun n ↦ (n : A)) = macMahonSeries A := by
  rw [qProdSeries_def, ← plethysticExp_mk_natCast_eq_macMahonSeries]
  congr 1; ext n; rcases n with _ | n <;> simp only [coeff_qLogSeries, coeff_mk] <;> simp

end Papers.arxiv_2501_18744
