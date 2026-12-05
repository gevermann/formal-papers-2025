module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   Sheffer-type polynomials and degenerate Sheffer polynomials associated with a random variable",
   arXiv:2507.20167, https://arxiv.org/abs/2507.20167. Original paper copyright (c) 2025 Taekyun Kim
   and Dae San Kim, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or arXiv is implied. See README.md.
-/

public import Papers.arxiv_2507_20167.DegenerateBernoulliEuler
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Higher-Order Degenerate Bernoulli and Euler Polynomials

Formalization of the higher-order degenerate Bernoulli and Euler polynomials and numbers in
Section 2 of Taekyun Kim and Dae San Kim, *Degenerate Sheffer-type polynomials and degenerate
Sheffer polynomials associated with a random variable*
(`TK_Kim_136.tex`, `arXiv:2507.20167`), covering Eqs.
(11)–(17), Proposition 2.1, Corollary 2.2, Theorems 2.3–2.4, real continuity and
$\lambda \to 0$ limits, classical specializations, real analytic generating functions, and
non-vacuity witnesses.

## Main declarations

- **Formal generating series (`PowerSeries`)**: `degenerateBernoulliOrderNumSeries`,
  `degenerateBernoulliOrderSeries`, `degenerateEulerOrderNumSeries`,
  `degenerateEulerOrderSeries`, `degenerateBernoulliOrderSeries_add`,
  `degenerateEulerOrderSeries_add`,
  `degenerateBernoulliOrderSeries_sub_add_one`,
  `degenerateEulerOrderSeries_add_one_add`.
- **Higher-order degenerate Bernoulli polynomials (`Bernoulli`)**:
  `degenerateBernoulliOrder`, `degenerateBernoulliOrderNum`,
  `bernoulliOrderPoly`, `map_degenerateBernoulliOrder`,
  `degenerateBernoulliOrder_add_order`, `degenerateBernoulliOrder_add`,
  `degenerateBernoulliOrder_add_one_sub`,
  `degenerateBernoulli_eq_half_mul_add_sum_choose_degenerateEuler`,
  `bernoulliOrderPoly_one_eq`.
- **Higher-order degenerate Euler polynomials (`Euler`)**:
  `degenerateEulerOrder`, `degenerateEulerOrderNum`, `eulerOrderPoly`,
  `map_degenerateEulerOrder`, `degenerateEulerOrder_add_order`,
  `degenerateEulerOrder_add`, `degenerateEulerOrder_add_one_add`,
  `eulerOrderPoly_one_eq`.
- **Real continuity, $\lambda \to 0$ limits, analytic EGFs, and witnesses (`Real`)**:
  `continuous_degenerateBernoulliOrder`, `tendsto_degenerateBernoulliOrder_zero`,
  `continuous_degenerateEulerOrder`, `tendsto_degenerateEulerOrder_zero`,
  `degenerateBernoulliOrderGenFun`, `degenerateEulerOrderGenFun`,
  `analyticAt_degenerateBernoulliOrderGenFun_zero`,
  `analyticAt_degenerateEulerOrderGenFun_zero`,
  `eventually_hasSum_degenerateBernoulliOrder`,
  `eventually_hasSum_degenerateEulerOrder`, `eventually_hasSum_bernoulliOrderPoly`,
  `eventually_hasSum_eulerOrderPoly`, `exists_higherOrderBernoulliEuler_witness`.

## Source correspondence

- **Section 2, Eqs. (11)–(13) (`lines 202–223`)**:
  `degenerateBernoulliOrder`, `degenerateEulerOrder`,
  `degenerateBernoulliOrder_zero_order`, `degenerateEulerOrder_zero_order`,
  `tendsto_degenerateBernoulliOrder_zero`, `tendsto_degenerateEulerOrder_zero`,
  `eventually_hasSum_degenerateBernoulliOrder`,
  `eventually_hasSum_degenerateEulerOrder`, `eventually_hasSum_bernoulliOrderPoly`,
  `eventually_hasSum_eulerOrderPoly`.
- **Section 2, Proposition 2.1 (`lines 226–235`)**:
  `degenerateBernoulliOrder_add_order`, `degenerateEulerOrder_add_order`.
- **Section 2, Corollary 2.2 (`lines 237–246`)**:
  `degenerateBernoulliOrder_add`, `degenerateEulerOrder_add`.
- **Section 2, Eqs. (14)–(15) & Theorem 2.3 (`lines 247–267`)**:
  `degenerateBernoulliOrder_add_one_sub`, `degenerateEulerOrder_add_one_add`.
- **Section 2, Eqs. (16)–(17) & Theorem 2.4 (`lines 268–285`)**:
  `degenerateBernoulli_eq_half_mul_add_sum_choose_degenerateEuler`.

## Formalization notes

1. Line 214 of `TK_Kim_136.tex` prints $B_{n,\lambda}^{(\alpha)}(x)$ instead of
   $\beta_{n,\lambda}^{(\alpha)}(x)$ inside $\lim_{\lambda \to 0} \beta_{n,\lambda}^{(\alpha)}(x) =
   B_n^{(\alpha)}(x)$; see `tendsto_degenerateBernoulliOrder_zero`.
-/

namespace Papers.arxiv_2507_20167

@[expose] public section

open Finset Polynomial PowerSeries Bernoulli RingHom
open scoped Polynomial PowerSeries Topology

private lemma ratCast_mul_factorial_inv_eq' {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (hkn : k ≤ n) :
    algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R ((k.factorial : ℚ)⁻¹) *
        algebraMap ℚ R (((n - k).factorial : ℚ)⁻¹) = (n.choose k : R) := by
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [← map_mul, ← map_mul, ← map_natCast (algebraMap ℚ R)]
  congr 1; field_simp [hk0, hnk0]; linarith

/-! ### Higher-order degenerate Bernoulli and Euler generating series -/

section HasSubstDegExpShifts

variable {R : Type*} [CommRing R] [Algebra ℚ R]

lemma hasSubst_degExpShift_sub_one (lam : R) :
    HasSubst (degExpShift lam - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp)

lemma hasSubst_degExpHalfShift_sub_one (lam : R) :
    HasSubst (degExpHalfShift lam - 1) :=
  HasSubst.of_constantCoeff_zero' (by simp)

end HasSubstDegExpShifts

section HigherOrderDegenerateSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\beta_{n,\lambda}^{(a)}}{n!} X^n
= (1 + (\mathrm{degExpShift}(\lambda) - 1))^{-a} \in R\llbracket X \rrbracket$
of the higher-order degenerate Bernoulli numbers of order $a \in R$. -/
noncomputable def degenerateBernoulliOrderNumSeries (lam a : R) : R⟦X⟧ :=
  PowerSeries.subst (degExpShift lam - 1) (PowerSeries.binomialSeries R (-a))

/-- Definitional formula for `degenerateBernoulliOrderNumSeries`. -/
theorem degenerateBernoulliOrderNumSeries_def (lam a : R) :
    degenerateBernoulliOrderNumSeries lam a =
      PowerSeries.subst (degExpShift lam - 1) (PowerSeries.binomialSeries R (-a)) := rfl

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\beta_{n,\lambda}^{(a)}(x)}{n!} X^n \in R\llbracket X \rrbracket$
of the higher-order degenerate Bernoulli polynomials of order $a \in R$ (Eq. (11)). -/
noncomputable def degenerateBernoulliOrderSeries (lam a x : R) : R⟦X⟧ :=
  degenerateBernoulliOrderNumSeries lam a * degExp lam x

/-- Definitional formula for `degenerateBernoulliOrderSeries`. -/
theorem degenerateBernoulliOrderSeries_def (lam a x : R) :
    degenerateBernoulliOrderSeries lam a x =
      degenerateBernoulliOrderNumSeries lam a * degExp lam x := rfl

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\mathcal{E}_{n,\lambda}^{(a)}}{n!} X^n
= (1 + (\mathrm{degExpHalfShift}(\lambda) - 1))^{-a} \in R\llbracket X \rrbracket$
of the higher-order degenerate Euler numbers of order $a \in R$. -/
noncomputable def degenerateEulerOrderNumSeries (lam a : R) : R⟦X⟧ :=
  PowerSeries.subst (degExpHalfShift lam - 1) (PowerSeries.binomialSeries R (-a))

/-- Definitional formula for `degenerateEulerOrderNumSeries`. -/
theorem degenerateEulerOrderNumSeries_def (lam a : R) :
    degenerateEulerOrderNumSeries lam a =
      PowerSeries.subst (degExpHalfShift lam - 1) (PowerSeries.binomialSeries R (-a)) := rfl

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\mathcal{E}_{n,\lambda}^{(a)}(x)}{n!} X^n \in R\llbracket X \rrbracket$
of the higher-order degenerate Euler polynomials of order $a \in R$ (Eq. (12)). -/
noncomputable def degenerateEulerOrderSeries (lam a x : R) : R⟦X⟧ :=
  degenerateEulerOrderNumSeries lam a * degExp lam x

/-- Definitional formula for `degenerateEulerOrderSeries`. -/
theorem degenerateEulerOrderSeries_def (lam a x : R) :
    degenerateEulerOrderSeries lam a x =
      degenerateEulerOrderNumSeries lam a * degExp lam x := rfl

@[simp]
theorem constantCoeff_degenerateBernoulliOrderNumSeries (lam a : R) :
    constantCoeff (degenerateBernoulliOrderNumSeries lam a) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (degExpShift lam - 1) = 0 := by
    change PowerSeries.constantCoeff (degExpShift lam - 1) = 0
    simp
  rw [degenerateBernoulliOrderNumSeries_def, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero h0, binomialSeries_constantCoeff, map_one]

@[simp]
theorem constantCoeff_degenerateBernoulliOrderSeries (lam a x : R) :
    constantCoeff (degenerateBernoulliOrderSeries lam a x) = 1 := by
  rw [degenerateBernoulliOrderSeries_def, map_mul,
    constantCoeff_degenerateBernoulliOrderNumSeries, constantCoeff_degExp, mul_one]

@[simp]
theorem constantCoeff_degenerateEulerOrderNumSeries (lam a : R) :
    constantCoeff (degenerateEulerOrderNumSeries lam a) = 1 := by
  have h0 : MvPowerSeries.constantCoeff (degExpHalfShift lam - 1) = 0 := by
    change PowerSeries.constantCoeff (degExpHalfShift lam - 1) = 0
    simp
  rw [degenerateEulerOrderNumSeries_def, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero h0, binomialSeries_constantCoeff, map_one]

@[simp]
theorem constantCoeff_degenerateEulerOrderSeries (lam a x : R) :
    constantCoeff (degenerateEulerOrderSeries lam a x) = 1 := by
  rw [degenerateEulerOrderSeries_def, map_mul,
    constantCoeff_degenerateEulerOrderNumSeries, constantCoeff_degExp, mul_one]

@[simp]
theorem degenerateBernoulliOrderNumSeries_zero (lam : R) :
    degenerateBernoulliOrderNumSeries lam 0 = 1 := by
  rw [degenerateBernoulliOrderNumSeries_def, neg_zero, binomialSeries_zero,
    ← coe_substAlgHom (hasSubst_degExpShift_sub_one lam), map_one]

@[simp]
theorem degenerateBernoulliOrderSeries_zero (lam x : R) :
    degenerateBernoulliOrderSeries lam 0 x = degExp lam x := by
  rw [degenerateBernoulliOrderSeries_def, degenerateBernoulliOrderNumSeries_zero, one_mul]

@[simp]
theorem degenerateEulerOrderNumSeries_zero (lam : R) :
    degenerateEulerOrderNumSeries lam 0 = 1 := by
  rw [degenerateEulerOrderNumSeries_def, neg_zero, binomialSeries_zero,
    ← coe_substAlgHom (hasSubst_degExpHalfShift_sub_one lam), map_one]

@[simp]
theorem degenerateEulerOrderSeries_zero (lam x : R) :
    degenerateEulerOrderSeries lam 0 x = degExp lam x := by
  rw [degenerateEulerOrderSeries_def, degenerateEulerOrderNumSeries_zero, one_mul]

theorem degenerateBernoulliOrderNumSeries_add (lam a b : R) :
    degenerateBernoulliOrderNumSeries lam (a + b) =
      degenerateBernoulliOrderNumSeries lam a * degenerateBernoulliOrderNumSeries lam b := by
  rw [degenerateBernoulliOrderNumSeries_def, degenerateBernoulliOrderNumSeries_def,
    degenerateBernoulliOrderNumSeries_def, neg_add, binomialSeries_add,
    subst_mul (hasSubst_degExpShift_sub_one lam)]

theorem degenerateBernoulliOrderSeries_add (lam a b x y : R) :
    degenerateBernoulliOrderSeries lam (a + b) (x + y) =
      degenerateBernoulliOrderSeries lam a x * degenerateBernoulliOrderSeries lam b y := by
  rw [degenerateBernoulliOrderSeries_def, degenerateBernoulliOrderSeries_def,
    degenerateBernoulliOrderSeries_def, degenerateBernoulliOrderNumSeries_add, degExp_add]
  ring

theorem degenerateEulerOrderNumSeries_add (lam a b : R) :
    degenerateEulerOrderNumSeries lam (a + b) =
      degenerateEulerOrderNumSeries lam a * degenerateEulerOrderNumSeries lam b := by
  rw [degenerateEulerOrderNumSeries_def, degenerateEulerOrderNumSeries_def,
    degenerateEulerOrderNumSeries_def, neg_add, binomialSeries_add,
    subst_mul (hasSubst_degExpHalfShift_sub_one lam)]

theorem degenerateEulerOrderSeries_add (lam a b x y : R) :
    degenerateEulerOrderSeries lam (a + b) (x + y) =
      degenerateEulerOrderSeries lam a x * degenerateEulerOrderSeries lam b y := by
  rw [degenerateEulerOrderSeries_def, degenerateEulerOrderSeries_def,
    degenerateEulerOrderSeries_def, degenerateEulerOrderNumSeries_add, degExp_add]
  ring

theorem degenerateBernoulliOrderSeries_zero_right (lam a : R) :
    degenerateBernoulliOrderSeries lam a 0 = degenerateBernoulliOrderNumSeries lam a := by
  rw [degenerateBernoulliOrderSeries_def, degExp_zero_right, mul_one]

theorem degenerateEulerOrderSeries_zero_right (lam a : R) :
    degenerateEulerOrderSeries lam a 0 = degenerateEulerOrderNumSeries lam a := by
  rw [degenerateEulerOrderSeries_def, degExp_zero_right, mul_one]

@[simp]
theorem degenerateBernoulliOrderNumSeries_neg_one (lam : R) :
    degenerateBernoulliOrderNumSeries lam (-1) = degExpShift lam := by
  rw [degenerateBernoulliOrderNumSeries_def, neg_neg, ← Nat.cast_one (R := R), binomialSeries_nat,
    pow_one, subst_add (hasSubst_degExpShift_sub_one lam),
    ← coe_substAlgHom (hasSubst_degExpShift_sub_one lam), map_one,
    coe_substAlgHom, subst_X (hasSubst_degExpShift_sub_one lam), add_sub_cancel]

@[simp]
theorem degenerateEulerOrderNumSeries_neg_one (lam : R) :
    degenerateEulerOrderNumSeries lam (-1) = degExpHalfShift lam := by
  rw [degenerateEulerOrderNumSeries_def, neg_neg, ← Nat.cast_one (R := R), binomialSeries_nat,
    pow_one, subst_add (hasSubst_degExpHalfShift_sub_one lam),
    ← coe_substAlgHom (hasSubst_degExpHalfShift_sub_one lam), map_one,
    coe_substAlgHom, subst_X (hasSubst_degExpHalfShift_sub_one lam), add_sub_cancel]

@[simp]
theorem degenerateBernoulliOrderNumSeries_one (lam : R) :
    degenerateBernoulliOrderNumSeries lam 1 = degenerateBernoulliNumberSeries lam := by
  apply (show IsUnit (degExpShift lam) from
    isUnit_iff_constantCoeff.mpr (by simp)).mul_right_injective
  dsimp only
  rw [← degenerateBernoulliOrderNumSeries_neg_one]
  have heq : degenerateBernoulliOrderNumSeries lam (-1) *
      degenerateBernoulliNumberSeries lam = 1 := by
    rw [degenerateBernoulliOrderNumSeries_neg_one, mul_comm,
      degenerateBernoulliNumberSeries_mul_degExpShift]
  have hinv : degenerateBernoulliOrderNumSeries lam (-1) *
      degenerateBernoulliOrderNumSeries lam 1 = 1 := by
    rw [← degenerateBernoulliOrderNumSeries_add, neg_add_cancel,
      degenerateBernoulliOrderNumSeries_zero]
  rw [heq, hinv]

@[simp]
theorem degenerateBernoulliOrderSeries_one (lam x : R) :
    degenerateBernoulliOrderSeries lam 1 x = degenerateBernoulliSeries lam x := by
  rw [degenerateBernoulliOrderSeries_def, degenerateBernoulliOrderNumSeries_one,
    degenerateBernoulliSeries_def]

@[simp]
theorem degenerateEulerOrderNumSeries_one (lam : R) :
    degenerateEulerOrderNumSeries lam 1 = degenerateEulerNumberSeries lam := by
  apply (show IsUnit (degExpHalfShift lam) from
    isUnit_iff_constantCoeff.mpr (by simp)).mul_right_injective
  dsimp only
  rw [← degenerateEulerOrderNumSeries_neg_one]
  have heq : degenerateEulerOrderNumSeries lam (-1) * degenerateEulerNumberSeries lam = 1 := by
    rw [degenerateEulerOrderNumSeries_neg_one, mul_comm,
      degenerateEulerNumberSeries_mul_degExpHalfShift]
  have hinv : degenerateEulerOrderNumSeries lam (-1) * degenerateEulerOrderNumSeries lam 1 = 1 := by
    rw [← degenerateEulerOrderNumSeries_add, neg_add_cancel, degenerateEulerOrderNumSeries_zero]
  rw [heq, hinv]

@[simp]
theorem degenerateEulerOrderSeries_one (lam x : R) :
    degenerateEulerOrderSeries lam 1 x = degenerateEulerSeries lam x := by
  rw [degenerateEulerOrderSeries_def, degenerateEulerOrderNumSeries_one,
    degenerateEulerSeries_def]

theorem degenerateBernoulliOrderSeries_sub_add_one (lam a x : R) :
    degenerateBernoulliOrderSeries lam a (x + 1) - degenerateBernoulliOrderSeries lam a x =
      PowerSeries.X * degenerateBernoulliOrderSeries lam (a - 1) x := by
  have h1 : degExpShift lam * degenerateBernoulliOrderNumSeries lam a =
      degenerateBernoulliOrderNumSeries lam (a - 1) := by
    rw [← degenerateBernoulliOrderNumSeries_neg_one, ← degenerateBernoulliOrderNumSeries_add]
    congr 1; ring
  calc
    degenerateBernoulliOrderSeries lam a (x + 1) - degenerateBernoulliOrderSeries lam a x
        = degenerateBernoulliOrderNumSeries lam a * (degExp lam x * (degExp lam 1 - 1)) := by
          rw [degenerateBernoulliOrderSeries_def, degenerateBernoulliOrderSeries_def, degExp_add]
          ring
    _ = degenerateBernoulliOrderNumSeries lam a * degExp lam x *
          (PowerSeries.X * degExpShift lam) := by
          rw [X_mul_degExpShift]; ring
    _ = PowerSeries.X *
          ((degExpShift lam * degenerateBernoulliOrderNumSeries lam a) * degExp lam x) := by ring
    _ = PowerSeries.X * degenerateBernoulliOrderSeries lam (a - 1) x := by
          rw [h1, degenerateBernoulliOrderSeries_def]

theorem degenerateEulerOrderSeries_add_one_add (lam a x : R) :
    degenerateEulerOrderSeries lam a (x + 1) + degenerateEulerOrderSeries lam a x =
      2 * degenerateEulerOrderSeries lam (a - 1) x := by
  have h1 : degExpHalfShift lam * degenerateEulerOrderNumSeries lam a =
      degenerateEulerOrderNumSeries lam (a - 1) := by
    rw [← degenerateEulerOrderNumSeries_neg_one, ← degenerateEulerOrderNumSeries_add]
    congr 1; ring
  calc
    degenerateEulerOrderSeries lam a (x + 1) + degenerateEulerOrderSeries lam a x
        = degenerateEulerOrderNumSeries lam a * degExp lam x * (degExp lam 1 + 1) := by
          rw [degenerateEulerOrderSeries_def, degenerateEulerOrderSeries_def, degExp_add]; ring
    _ = degenerateEulerOrderNumSeries lam a * degExp lam x * (2 * degExpHalfShift lam) := by
          rw [two_mul_degExpHalfShift]
    _ = 2 * ((degExpHalfShift lam * degenerateEulerOrderNumSeries lam a) * degExp lam x) := by ring
    _ = 2 * degenerateEulerOrderSeries lam (a - 1) x := by
          rw [h1, degenerateEulerOrderSeries_def]

end HigherOrderDegenerateSeries


/-! ### Higher-order degenerate Bernoulli polynomials and Theorem 2.4 -/


section HigherOrderDegenerateBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- Higher-order degenerate Bernoulli polynomial $\beta_{n,\lambda}^{(\alpha)}(x)$ for order
$\alpha \in R$ (Eq. (11)). -/
noncomputable def degenerateBernoulliOrder (lam a x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) *
    PowerSeries.coeff n (degenerateBernoulliOrderSeries lam a x)

/-- Definitional formula for `degenerateBernoulliOrder`. -/
theorem degenerateBernoulliOrder_def (lam a x : R) (n : ℕ) :
    degenerateBernoulliOrder lam a x n =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n (degenerateBernoulliOrderSeries lam a x) := rfl

/-- Higher-order degenerate Bernoulli number $\beta_{n,\lambda}^{(\alpha)} =
\beta_{n,\lambda}^{(\alpha)}(0)$. -/
noncomputable def degenerateBernoulliOrderNum (lam a : R) (n : ℕ) : R :=
  degenerateBernoulliOrder lam a 0 n

/-- Definitional formula for `degenerateBernoulliOrderNum`. -/
theorem degenerateBernoulliOrderNum_def (lam a : R) (n : ℕ) :
    degenerateBernoulliOrderNum lam a n = degenerateBernoulliOrder lam a 0 n := rfl

/-- Classical higher-order Bernoulli polynomial $B_n^{(\alpha)}(x) =
\beta_{n,0}^{(\alpha)}(x)$ for general order $\alpha \in R$. -/
noncomputable def bernoulliOrderPoly (a x : R) (n : ℕ) : R :=
  degenerateBernoulliOrder 0 a x n

/-- Definitional formula for `bernoulliOrderPoly`. -/
theorem bernoulliOrderPoly_def (a x : R) (n : ℕ) :
    bernoulliOrderPoly a x n = degenerateBernoulliOrder 0 a x n := rfl

@[simp, grind =]
theorem coeff_degenerateBernoulliOrderSeries (lam a x : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateBernoulliOrderSeries lam a x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateBernoulliOrder lam a x n := by
  rw [degenerateBernoulliOrder_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

@[simp, grind =]
theorem degenerateBernoulliOrder_zero (lam a x : R) :
    degenerateBernoulliOrder lam a x 0 = 1 := by
  rw [degenerateBernoulliOrder_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_degenerateBernoulliOrderSeries]
  simp

@[simp, grind =]
theorem degenerateBernoulliOrder_zero_order (lam x : R) (n : ℕ) :
    degenerateBernoulliOrder lam 0 x n = degenerateDescFactorial lam x n := by
  rw [degenerateBernoulliOrder_def, degenerateBernoulliOrderSeries_zero,
    PowerSeries.coeff_degExp, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

@[simp, grind =]
theorem degenerateBernoulliOrder_one_order (lam x : R) (n : ℕ) :
    degenerateBernoulliOrder lam 1 x n = degenerateBernoulli lam x n := by
  rw [degenerateBernoulliOrder_def, degenerateBernoulliOrderSeries_one,
    ← degenerateBernoulli_def]

@[simp, grind =]
theorem bernoulliOrderPoly_one_eq (x : R) (n : ℕ) :
    bernoulliOrderPoly 1 x n = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [bernoulliOrderPoly_def, degenerateBernoulliOrder_one_order, degenerateBernoulli_zero_left]

/-- **Proposition 2.1 (part 1)**: Order-and-argument binomial convolution for higher-order
degenerate Bernoulli polynomials:
$\beta_{n,\lambda}^{(a + b)}(x + y) = \sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda}^{(a)}(x)
\beta_{n-k,\lambda}^{(b)}(y)$. -/
theorem degenerateBernoulliOrder_add_order (lam a b x y : R) (n : ℕ) :
    degenerateBernoulliOrder lam (a + b) (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateBernoulliOrder lam a x k *
          degenerateBernoulliOrder lam b y (n - k) := by
  rw [degenerateBernoulliOrder_def, degenerateBernoulliOrderSeries_add,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateBernoulliOrderSeries, coeff_degenerateBernoulliOrderSeries]
  have hfac := ratCast_mul_factorial_inv_eq' (R := R) hkn
  linear_combination
    degenerateBernoulliOrder lam a x k * degenerateBernoulliOrder lam b y (n - k) * hfac

/-- **Corollary 2.2 (part 1)**: Appell addition identity for higher-order degenerate Bernoulli
polynomials:
$\beta_{n,\lambda}^{(a)}(x + y) = \sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda}^{(a)}(x)
(y)_{n-k,\lambda}$. -/
theorem degenerateBernoulliOrder_add (lam a x y : R) (n : ℕ) :
    degenerateBernoulliOrder lam a (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateBernoulliOrder lam a x k *
          degenerateDescFactorial lam y (n - k) := by
  simpa using degenerateBernoulliOrder_add_order lam a 0 x y n

/-- **Theorem 2.3 (part 1)**: Forward difference for higher-order degenerate Bernoulli polynomials:
$\beta_{n,\lambda}^{(\alpha)}(x + 1) - \beta_{n,\lambda}^{(\alpha)}(x) =
n\, \beta_{n-1,\lambda}^{(\alpha - 1)}(x)$ (evaluating to $0$ at $n = 0$). -/
theorem degenerateBernoulliOrder_add_one_sub (lam a x : R) (n : ℕ) :
    degenerateBernoulliOrder lam a (x + 1) n - degenerateBernoulliOrder lam a x n =
      (n : R) * degenerateBernoulliOrder lam (a - 1) x (n - 1) := by
  have hps := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F)
    (degenerateBernoulliOrderSeries_sub_add_one lam a x)
  rw [map_sub, mul_sub, ← degenerateBernoulliOrder_def, ← degenerateBernoulliOrder_def] at hps
  cases n with
  | zero => simp at hps ⊢
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_degenerateBernoulliOrderSeries] at hps
    have hrat : (algebraMap ℚ R ((m + 1).factorial : ℚ)) * algebraMap ℚ R (m.factorial : ℚ)⁻¹ =
        ((m + 1 : ℕ) : R) := by
      rw [← map_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv_cancel_right₀
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_natCast]
    calc
      degenerateBernoulliOrder lam a (x + 1) (m + 1) -
          degenerateBernoulliOrder lam a x (m + 1)
          = (algebraMap ℚ R ((m + 1).factorial : ℚ) * algebraMap ℚ R (m.factorial : ℚ)⁻¹) *
              degenerateBernoulliOrder lam (a - 1) x m := by rw [hps]; ring
      _ = ((m + 1 : ℕ) : R) * degenerateBernoulliOrder lam (a - 1) x ((m + 1) - 1) := by
          rw [hrat, Nat.add_sub_cancel]

omit [BinomialRing R] in
/-- **Theorem 2.4**: Relation between degenerate Bernoulli and degenerate Euler polynomials
(Eqs. (16)–(17)):
$\beta_{n,\lambda}(x) = \frac{n}{2} \mathcal{E}_{n-1,\lambda}(x) +
\sum_{k=0}^n \binom{n}{k} \beta_{k,\lambda} \mathcal{E}_{n-k,\lambda}(x)$. -/
theorem degenerateBernoulli_eq_half_mul_add_sum_choose_degenerateEuler (lam x : R) (n : ℕ) :
    degenerateBernoulli lam x n =
      algebraMap ℚ R (n / 2 : ℚ) * degenerateEuler lam x (n - 1) +
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * degenerateBernoulliNum lam k *
            degenerateEuler lam x (n - k) := by
  have hps : PowerSeries.degenerateBernoulliSeries lam x =
      (1 / 2 : ℚ) • (PowerSeries.degenerateBernoulliSeries lam 1 +
        PowerSeries.degenerateBernoulliNumberSeries lam) *
          degenerateEulerSeries lam x := by
    have hmul : degExpHalfShift lam * degenerateEulerNumberSeries lam =
        1 := by
      rw [mul_comm, degenerateEulerNumberSeries_mul_degExpHalfShift]
    calc
      PowerSeries.degenerateBernoulliSeries lam x
          = PowerSeries.degenerateBernoulliNumberSeries lam *
              ((degExpHalfShift lam *
                degenerateEulerNumberSeries lam) * PowerSeries.degExp lam x) := by
            rw [hmul, one_mul, PowerSeries.degenerateBernoulliSeries_def]
      _ = ((PowerSeries.degenerateBernoulliNumberSeries lam *
                degExpHalfShift lam) *
              (degenerateEulerNumberSeries lam * PowerSeries.degExp lam x)) := by ring
      _ = ((1 / 2 : ℚ) • (PowerSeries.degenerateBernoulliNumberSeries lam *
              PowerSeries.degExp lam 1 + PowerSeries.degenerateBernoulliNumberSeries lam)) *
            degenerateEulerSeries lam x := by
          rw [degExpHalfShift_def, mul_smul_comm, mul_add, mul_one,
            degenerateEulerSeries_def]
      _ = (1 / 2 : ℚ) • (PowerSeries.degenerateBernoulliSeries lam 1 +
              PowerSeries.degenerateBernoulliNumberSeries lam) *
            degenerateEulerSeries lam x := by
          rw [PowerSeries.degenerateBernoulliSeries_def]
  have hc := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F) hps
  rw [← degenerateBernoulli_def, PowerSeries.coeff_mul, Finset.mul_sum] at hc
  rw [hc]
  have hsum :
      ∑ p ∈ Finset.antidiagonal n,
          algebraMap ℚ R (n.factorial : ℚ) *
            (PowerSeries.coeff p.1 ((1 / 2 : ℚ) • (PowerSeries.degenerateBernoulliSeries lam 1 +
              PowerSeries.degenerateBernoulliNumberSeries lam)) *
              PowerSeries.coeff p.2 (degenerateEulerSeries lam x)) =
        ∑ k ∈ Finset.range (n + 1),
          algebraMap ℚ R (1 / 2) * (n.choose k : R) *
            (2 * degenerateBernoulliNum lam k + if k = 1 then 1 else 0) *
            degenerateEuler lam x (n - k) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [PowerSeries.coeff_smul, map_add, coeff_degenerateBernoulliSeries,
      ← PowerSeries.degenerateBernoulliSeries_zero_right,
      coeff_degenerateBernoulliSeries, ← degenerateBernoulliNum_def,
      coeff_degenerateEulerSeries, Algebra.smul_def]
    have h1 := degenerateBernoulli_one_sub_self_eq_ite lam k
    have hsum1 : degenerateBernoulli lam 1 k + degenerateBernoulliNum lam k =
        2 * degenerateBernoulliNum lam k + if k = 1 then 1 else 0 := by linear_combination h1
    have hfac := ratCast_mul_factorial_inv_eq' (R := R) hkn
    rw [mul_add, ← hsum1]
    linear_combination
      algebraMap ℚ R (1 / 2) * (degenerateBernoulli lam 1 k + degenerateBernoulliNum lam k) *
        degenerateEuler lam x (n - k) * hfac
  rw [hsum]
  have hsplit : ∀ k ∈ Finset.range (n + 1),
      algebraMap ℚ R (1 / 2) * (n.choose k : R) *
          (2 * degenerateBernoulliNum lam k + if k = 1 then 1 else 0) *
          degenerateEuler lam x (n - k) =
        (n.choose k : R) * degenerateBernoulliNum lam k * degenerateEuler lam x (n - k) +
          (if k = 1 then algebraMap ℚ R (1 / 2) * (n.choose 1 : R) *
            degenerateEuler lam x (n - 1) else 0) := fun k _ ↦ by
    have hhalf : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    split_ifs with hk
    · subst hk
      calc
        algebraMap ℚ R (1 / 2) * (n.choose 1 : R) * (2 * degenerateBernoulliNum lam 1 + 1) *
            degenerateEuler lam x (n - 1)
            = (n.choose 1 : R) * degenerateBernoulliNum lam 1 *
                degenerateEuler lam x (n - 1) * (algebraMap ℚ R (1 / 2) * 2) +
              algebraMap ℚ R (1 / 2) * (n.choose 1 : R) * degenerateEuler lam x (n - 1) := by
              ring
        _ = _ := by rw [hhalf, mul_one]
    · linear_combination (n.choose k : R) * degenerateBernoulliNum lam k *
        degenerateEuler lam x (n - k) * hhalf
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, add_comm]
  congr 1
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega : 1 < m + 1 + 1)),
      Nat.choose_one_right, ← map_natCast (algebraMap ℚ R), mul_assoc (algebraMap ℚ R (1 / 2)),
      ← mul_assoc (algebraMap ℚ R (1 / 2)), ← map_mul]
    congr 2; ring

end HigherOrderDegenerateBernoulli


/-! ### Higher-order degenerate Euler polynomials -/


section HigherOrderDegenerateEuler

variable {R : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]

/-- Higher-order degenerate Euler polynomial $\mathcal{E}_{n,\lambda}^{(\alpha)}(x)$ for order
$\alpha \in R$ (Eq. (12)). -/
noncomputable def degenerateEulerOrder (lam a x : R) (n : ℕ) : R :=
  algebraMap ℚ R (n.factorial : ℚ) *
    PowerSeries.coeff n (degenerateEulerOrderSeries lam a x)

/-- Definitional formula for `degenerateEulerOrder`. -/
theorem degenerateEulerOrder_def (lam a x : R) (n : ℕ) :
    degenerateEulerOrder lam a x n =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n (degenerateEulerOrderSeries lam a x) := rfl

/-- Higher-order degenerate Euler number $\mathcal{E}_{n,\lambda}^{(\alpha)} =
\mathcal{E}_{n,\lambda}^{(\alpha)}(0)$. -/
noncomputable def degenerateEulerOrderNum (lam a : R) (n : ℕ) : R :=
  degenerateEulerOrder lam a 0 n

/-- Definitional formula for `degenerateEulerOrderNum`. -/
theorem degenerateEulerOrderNum_def (lam a : R) (n : ℕ) :
    degenerateEulerOrderNum lam a n = degenerateEulerOrder lam a 0 n := rfl

/-- Classical higher-order Euler polynomial $E_n^{(\alpha)}(x) =
\mathcal{E}_{n,0}^{(\alpha)}(x)$ for general order $\alpha \in R$. -/
noncomputable def eulerOrderPoly (a x : R) (n : ℕ) : R :=
  degenerateEulerOrder 0 a x n

/-- Definitional formula for `eulerOrderPoly`. -/
theorem eulerOrderPoly_def (a x : R) (n : ℕ) :
    eulerOrderPoly a x n = degenerateEulerOrder 0 a x n := rfl

@[simp, grind =]
theorem coeff_degenerateEulerOrderSeries (lam a x : R) (n : ℕ) :
    PowerSeries.coeff n (degenerateEulerOrderSeries lam a x) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateEulerOrder lam a x n := by
  rw [degenerateEulerOrder_def, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

@[simp, grind =]
theorem degenerateEulerOrder_zero (lam a x : R) : degenerateEulerOrder lam a x 0 = 1 := by
  rw [degenerateEulerOrder_def, PowerSeries.coeff_zero_eq_constantCoeff,
    constantCoeff_degenerateEulerOrderSeries]
  simp

@[simp, grind =]
theorem degenerateEulerOrder_zero_order (lam x : R) (n : ℕ) :
    degenerateEulerOrder lam 0 x n = degenerateDescFactorial lam x n := by
  rw [degenerateEulerOrder_def, degenerateEulerOrderSeries_zero,
    PowerSeries.coeff_degExp, Algebra.smul_def, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

@[simp, grind =]
theorem degenerateEulerOrder_one_order (lam x : R) (n : ℕ) :
    degenerateEulerOrder lam 1 x n = degenerateEuler lam x n := by
  rw [degenerateEulerOrder_def, degenerateEulerOrderSeries_one, ← degenerateEuler_def]

@[simp, grind =]
theorem eulerOrderPoly_one_eq (x : R) (n : ℕ) :
    eulerOrderPoly 1 x n = Polynomial.aeval x (Polynomial.euler n) := by
  rw [eulerOrderPoly_def, degenerateEulerOrder_one_order, degenerateEuler_zero_left]

/-- **Proposition 2.1 (part 2)**: Order-and-argument binomial convolution for higher-order
degenerate Euler polynomials:
$\mathcal{E}_{n,\lambda}^{(a + b)}(x + y) = \sum_{k=0}^n \binom{n}{k}
\mathcal{E}_{k,\lambda}^{(a)}(x) \mathcal{E}_{n-k,\lambda}^{(b)}(y)$. -/
theorem degenerateEulerOrder_add_order (lam a b x y : R) (n : ℕ) :
    degenerateEulerOrder lam (a + b) (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateEulerOrder lam a x k *
          degenerateEulerOrder lam b y (n - k) := by
  rw [degenerateEulerOrder_def, degenerateEulerOrderSeries_add,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_degenerateEulerOrderSeries, coeff_degenerateEulerOrderSeries]
  have hfac := ratCast_mul_factorial_inv_eq' (R := R) hkn
  linear_combination degenerateEulerOrder lam a x k * degenerateEulerOrder lam b y (n - k) * hfac

/-- **Corollary 2.2 (part 2)**: Appell addition identity for higher-order degenerate Euler
polynomials:
$\mathcal{E}_{n,\lambda}^{(a)}(x + y) = \sum_{k=0}^n \binom{n}{k} \mathcal{E}_{k,\lambda}^{(a)}(x)
(y)_{n-k,\lambda}$. -/
theorem degenerateEulerOrder_add (lam a x y : R) (n : ℕ) :
    degenerateEulerOrder lam a (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateEulerOrder lam a x k *
          degenerateDescFactorial lam y (n - k) := by
  simpa using degenerateEulerOrder_add_order lam a 0 x y n

/-- **Theorem 2.3 (part 2)**: Forward sum identity for higher-order degenerate Euler polynomials:
$\mathcal{E}_{n,\lambda}^{(\alpha)}(x + 1) + \mathcal{E}_{n,\lambda}^{(\alpha)}(x) =
2\, \mathcal{E}_{n,\lambda}^{(\alpha - 1)}(x)$. -/
theorem degenerateEulerOrder_add_one_add (lam a x : R) (n : ℕ) :
    degenerateEulerOrder lam a (x + 1) n + degenerateEulerOrder lam a x n =
      2 * degenerateEulerOrder lam (a - 1) x n := by
  have hps := congr_arg (fun F ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n F)
    (degenerateEulerOrderSeries_add_one_add lam a x)
  rw [map_add, mul_add, ← degenerateEulerOrder_def, ← degenerateEulerOrder_def,
    PowerSeries.coeff_ofNat_mul, coeff_degenerateEulerOrderSeries] at hps
  have hinv : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  linear_combination hps + 2 * degenerateEulerOrder lam (a - 1) x n * hinv

end HigherOrderDegenerateEuler


/-! ### RingHom preservation, real continuity, limits, and real-analytic generating functions -/

section HigherOrderRingHomMaps

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [BinomialRing R]
  [CommRing S] [Algebra ℚ S] [BinomialRing S]

omit [Algebra ℚ R] [Algebra ℚ S] in
private lemma map_binomialSeries_ringHom (f : R →+* S) (a : R) :
    PowerSeries.map f (PowerSeries.binomialSeries R a) = PowerSeries.binomialSeries S (f a) := by
  ext n
  simp [PowerSeries.binomialSeries_coeff, Ring.map_choose]

/-- Ring homomorphisms preserve `degenerateBernoulliOrderNumSeries`. -/
@[simp]
theorem map_degenerateBernoulliOrderNumSeries (f : R →+* S) (lam a : R) :
    PowerSeries.map f (degenerateBernoulliOrderNumSeries lam a) =
      degenerateBernoulliOrderNumSeries (f lam) (f a) := by
  rw [degenerateBernoulliOrderNumSeries_def,
    degenerateBernoulliOrderNumSeries_def]
  change (MvPowerSeries.map f)
      (PowerSeries.subst (PowerSeries.degExpShift lam - 1) (PowerSeries.binomialSeries R (-a))) =
    _
  rw [PowerSeries.map_subst (hasSubst_degExpShift_sub_one lam)]
  congr 1
  · change PowerSeries.map f (PowerSeries.degExpShift lam - 1) =
      PowerSeries.degExpShift (f lam) - 1
    rw [map_sub, PowerSeries.map_degExpShift, map_one]
  · rw [map_binomialSeries_ringHom, map_neg]

/-- Ring homomorphisms preserve `degenerateBernoulliOrderSeries`. -/
@[simp]
theorem map_degenerateBernoulliOrderSeries (f : R →+* S) (lam a x : R) :
    PowerSeries.map f (degenerateBernoulliOrderSeries lam a x) =
      degenerateBernoulliOrderSeries (f lam) (f a) (f x) := by
  rw [degenerateBernoulliOrderSeries_def,
    degenerateBernoulliOrderSeries_def, map_mul,
    map_degenerateBernoulliOrderNumSeries, PowerSeries.map_degExp]

/-- Ring homomorphisms preserve `degenerateEulerOrderNumSeries`. -/
@[simp]
theorem map_degenerateEulerOrderNumSeries (f : R →+* S) (lam a : R) :
    PowerSeries.map f (degenerateEulerOrderNumSeries lam a) =
      degenerateEulerOrderNumSeries (f lam) (f a) := by
  rw [degenerateEulerOrderNumSeries_def,
    degenerateEulerOrderNumSeries_def]
  change (MvPowerSeries.map f)
      (PowerSeries.subst (degExpHalfShift lam - 1)
        (PowerSeries.binomialSeries R (-a))) =
    _
  rw [PowerSeries.map_subst (hasSubst_degExpHalfShift_sub_one lam)]
  congr 1
  · change PowerSeries.map f (degExpHalfShift lam - 1) =
      degExpHalfShift (f lam) - 1
    rw [map_sub, map_degExpHalfShift, map_one]
  · rw [map_binomialSeries_ringHom, map_neg]

/-- Ring homomorphisms preserve `degenerateEulerOrderSeries`. -/
@[simp]
theorem map_degenerateEulerOrderSeries (f : R →+* S) (lam a x : R) :
    PowerSeries.map f (degenerateEulerOrderSeries lam a x) =
      degenerateEulerOrderSeries (f lam) (f a) (f x) := by
  rw [degenerateEulerOrderSeries_def, degenerateEulerOrderSeries_def,
    map_mul, map_degenerateEulerOrderNumSeries, PowerSeries.map_degExp]

/-- Ring homomorphisms preserve `degenerateBernoulliOrder`. -/
theorem map_degenerateBernoulliOrder (f : R →+* S) (lam a x : R) (n : ℕ) :
    f (degenerateBernoulliOrder lam a x n) =
      degenerateBernoulliOrder (f lam) (f a) (f x) n := by
  rw [degenerateBernoulliOrder_def, degenerateBernoulliOrder_def, map_mul,
    RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map,
    map_degenerateBernoulliOrderSeries]

/-- Ring homomorphisms preserve `degenerateEulerOrder`. -/
theorem map_degenerateEulerOrder (f : R →+* S) (lam a x : R) (n : ℕ) :
    f (degenerateEulerOrder lam a x n) =
      degenerateEulerOrder (f lam) (f a) (f x) n := by
  rw [degenerateEulerOrder_def, degenerateEulerOrder_def, map_mul,
    RingHom.map_rat_algebraMap, ← PowerSeries.coeff_map,
    map_degenerateEulerOrderSeries]

end HigherOrderRingHomMaps


open scoped NNReal ENNReal

private lemma continuous_sum_range_real {n : ℕ} (f : ℕ → ℝ → ℝ)
    (hf : ∀ k < n, Continuous (f k)) :
    Continuous (fun t : ℝ ↦ ∑ k ∈ Finset.range n, f k t) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf n (Nat.lt_succ_self n))

private lemma coeff_pow_eq_zero_of_lt {g : ℝ⟦X⟧} (hg0 : g.constantCoeff = 0) :
    ∀ d k : ℕ, k < d → PowerSeries.coeff k (g ^ d) = 0 := by
  intro d
  induction d with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ d ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hp
    rcases Nat.eq_zero_or_pos p.2 with hp2 | hp2
    · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_zero]
    · rw [ih p.1 (by omega), zero_mul]

private lemma continuous_coeff_subst_real {u : ℝ → ℝ⟦X⟧}
    (hu0 : ∀ lam : ℝ, (u lam).constantCoeff = 0)
    (huc : ∀ k : ℕ, Continuous (fun lam : ℝ ↦ PowerSeries.coeff k (u lam)))
    (g : ℝ⟦X⟧) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ PowerSeries.coeff n (PowerSeries.subst (u lam) g)) := by
  have hsub : ∀ lam : ℝ, PowerSeries.HasSubst (u lam) := fun lam ↦
    PowerSeries.HasSubst.of_constantCoeff_zero (hu0 lam)
  have hcoeff : ∀ lam : ℝ,
      PowerSeries.coeff n (PowerSeries.subst (u lam) g) =
        ∑ d ∈ Finset.range (n + 1),
          PowerSeries.coeff d g * PowerSeries.coeff n ((u lam) ^ d) := fun lam ↦ by
    rw [PowerSeries.coeff_subst' (hsub lam) g n]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    by_contra hnot
    have hlt : n < d := Nat.lt_of_succ_le (by simpa only [Finset.mem_coe, Finset.mem_range,
      not_lt] using hnot)
    exact hd (by simp [smul_eq_mul, coeff_pow_eq_zero_of_lt (hu0 lam) d n hlt])
  have hpow : ∀ (d k : ℕ), Continuous (fun lam : ℝ ↦ PowerSeries.coeff k ((u lam) ^ d)) := by
    intro d
    induction d with
    | zero =>
      intro k; simp only [pow_zero, PowerSeries.coeff_one]; exact continuous_const
    | succ d ih =>
      intro k
      simp_rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      exact continuous_sum_range_real _ fun j _ ↦ (ih j).mul (huc (k - j))
  simp_rw [hcoeff]
  exact continuous_sum_range_real _ fun d _ ↦ continuous_const.mul (hpow d n)

private lemma continuous_degenerateDescFactorial' (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x n) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [degenerateDescFactorial_succ]
    exact ih.mul (continuous_const.sub (continuous_const.mul continuous_id))

/-- For fixed order $a \in \mathbb{R}$, $x \in \mathbb{R}$, and $n \in \mathbb{N}$, the map
$\lambda \mapsto \beta_{n,\lambda}^{(a)}(x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateBernoulliOrder (a x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateBernoulliOrder lam a x n) := by
  have hseries : ∀ k : ℕ, Continuous (fun lam : ℝ ↦
      PowerSeries.coeff k (degenerateBernoulliOrderSeries lam a x)) := fun k ↦ by
    simp_rw [degenerateBernoulliOrderSeries_def, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine continuous_sum_range_real _ fun j _ ↦ ?_
    refine (continuous_coeff_subst_real
      (u := fun lam : ℝ ↦ PowerSeries.degExpShift lam - 1)
      (fun lam ↦ by simp) (fun m ↦ ?_) (PowerSeries.binomialSeries ℝ (-a)) j).mul ?_
    · simp only [map_sub, PowerSeries.coeff_degExpShift, PowerSeries.coeff_one, eq_ratCast]
      exact (continuous_const.mul (continuous_degenerateDescFactorial' 1 (m + 1))).sub
        continuous_const
    · simp only [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
      exact continuous_const.mul (continuous_degenerateDescFactorial' x (k - j))
  simp_rw [degenerateBernoulliOrder_def]
  exact continuous_const.mul (hseries n)

/-- Classical limit $\lim_{\lambda \to 0} \beta_{n,\lambda}^{(a)}(x) = B_n^{(a)}(x)$ for all
$a, x \in \mathbb{R}$ and $n \in \mathbb{N}$ (Section 2). -/
theorem tendsto_degenerateBernoulliOrder_zero (a x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateBernoulliOrder lam a x n) (𝓝 0)
      (𝓝 (bernoulliOrderPoly a x n)) := by
  simpa [bernoulliOrderPoly_def] using
    (continuous_degenerateBernoulliOrder a x n).tendsto 0

/-- For fixed order $a \in \mathbb{R}$, $x \in \mathbb{R}$, and $n \in \mathbb{N}$, the map
$\lambda \mapsto \mathcal{E}_{n,\lambda}^{(a)}(x)$ is continuous on $\mathbb{R}$. -/
theorem continuous_degenerateEulerOrder (a x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateEulerOrder lam a x n) := by
  have hseries : ∀ k : ℕ, Continuous (fun lam : ℝ ↦
      PowerSeries.coeff k (degenerateEulerOrderSeries lam a x)) := fun k ↦ by
    simp_rw [degenerateEulerOrderSeries_def, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine continuous_sum_range_real _ fun j _ ↦ ?_
    refine (continuous_coeff_subst_real
      (u := fun lam : ℝ ↦ degExpHalfShift lam - 1)
      (fun lam ↦ by simp) (fun m ↦ ?_) (PowerSeries.binomialSeries ℝ (-a)) j).mul ?_
    · simp only [map_sub, PowerSeries.coeff_one]
      cases m with
      | zero => simp [continuous_const]
      | succ m =>
        simp only [coeff_degExpHalfShift_succ, eq_ratCast]
        exact (continuous_const.mul
          (continuous_const.mul (continuous_degenerateDescFactorial' 1 (m + 1)))).sub
            continuous_const
    · simp only [PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
      exact continuous_const.mul (continuous_degenerateDescFactorial' x (k - j))
  simp_rw [degenerateEulerOrder_def]
  exact continuous_const.mul (hseries n)

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n,\lambda}^{(a)}(x) = E_n^{(a)}(x)$ for all
$a, x \in \mathbb{R}$ and $n \in \mathbb{N}$ (Section 2). -/
theorem tendsto_degenerateEulerOrder_zero (a x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateEulerOrder lam a x n) (𝓝 0)
      (𝓝 (eulerOrderPoly a x n)) := by
  simpa [eulerOrderPoly_def] using (continuous_degenerateEulerOrder a x n).tendsto 0

/-- The real generating function for higher-order degenerate Bernoulli polynomials
(Eq. (11)): equal to $1$ at $t = 0$ and
$\left(\frac{t}{e_\lambda^1(t) - 1}\right)^a e_\lambda^x(t)$ for $t \neq 0$. -/
noncomputable def degenerateBernoulliOrderGenFun (lam a x t : ℝ) : ℝ :=
  (dslope (Real.degenerateExp lam 1) 0 t) ^ (-a) * Real.degenerateExp lam x t

/-- Definitional formula for `degenerateBernoulliOrderGenFun`. -/
theorem degenerateBernoulliOrderGenFun_def (lam a x t : ℝ) :
    degenerateBernoulliOrderGenFun lam a x t =
      (dslope (Real.degenerateExp lam 1) 0 t) ^ (-a) * Real.degenerateExp lam x t := rfl

/-- Away from $t = 0$, on $0 < (e_\lambda^1(t) - 1) / t$ (e.g. near $t = 0$),
`degenerateBernoulliOrderGenFun` equals
$\left(\frac{t}{e_\lambda^1(t) - 1}\right)^a e_\lambda^x(t)$. -/
theorem degenerateBernoulliOrderGenFun_of_ne_zero (lam a x : ℝ) {t : ℝ} (ht : t ≠ 0)
    (hpos : 0 < (Real.degenerateExp lam 1 t - 1) / t) :
    degenerateBernoulliOrderGenFun lam a x t =
      (t / (Real.degenerateExp lam 1 t - 1)) ^ a * Real.degenerateExp lam x t := by
  have hd : dslope (Real.degenerateExp lam 1) 0 t = (Real.degenerateExp lam 1 t - 1) / t := by
    rw [dslope_of_ne _ ht, slope_def_field, sub_zero, Real.degenerateExp_zero_arg]
  rw [degenerateBernoulliOrderGenFun_def, hd, Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le,
    inv_div]

/-- The real generating function for higher-order degenerate Euler polynomials
(Eq. (12)): $\left(\frac{2}{e_\lambda^1(t) + 1}\right)^a e_\lambda^x(t)$. -/
noncomputable def degenerateEulerOrderGenFun (lam a x t : ℝ) : ℝ :=
  ((Real.degenerateExp lam 1 t + 1) / 2) ^ (-a) * Real.degenerateExp lam x t

/-- Definitional formula for `degenerateEulerOrderGenFun`. -/
theorem degenerateEulerOrderGenFun_def (lam a x t : ℝ) :
    degenerateEulerOrderGenFun lam a x t =
      ((Real.degenerateExp lam 1 t + 1) / 2) ^ (-a) * Real.degenerateExp lam x t := rfl

theorem degenerateEulerOrderGenFun_eq_div_pow (lam a x t : ℝ)
    (hpos : 0 < Real.degenerateExp lam 1 t + 1) :
    degenerateEulerOrderGenFun lam a x t =
      (2 / (Real.degenerateExp lam 1 t + 1)) ^ a * Real.degenerateExp lam x t := by
  have h2 : 0 ≤ (Real.degenerateExp lam 1 t + 1) / 2 := by positivity
  rw [degenerateEulerOrderGenFun_def, Real.rpow_neg h2, ← Real.inv_rpow h2, inv_div]

private lemma abs_mul_lt_one_of_lt_inv_norm_add_one' {lam t : ℝ} (ht : |t| < (|lam| + 1)⁻¹) :
    |lam * t| < 1 := by
  have hpos : 0 < |lam| + 1 := by positivity
  have hmul : (|lam| + 1) * |t| < 1 := calc
    (|lam| + 1) * |t| < (|lam| + 1) * (|lam| + 1)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hpos.ne'
  rw [abs_mul]; nlinarith [abs_nonneg t]

private lemma hasFPowerSeriesOnBall_degenerateExp' (lam x : ℝ) :
    HasFPowerSeriesOnBall (Real.degenerateExp lam x)
      (.ofScalars ℝ fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ))
      0 (((‖lam‖₊ + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let r0 : ℝ≥0 := (‖lam‖₊ + 1)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ degenerateDescFactorial lam x k / (k.factorial : ℝ)
  have hr0_pos : (0 : ℝ≥0) < r0 := by dsimp only [r0]; positivity
  have hrad : (r0 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_real : (r : ℝ) < (|lam| + 1)⁻¹ := by
      simpa [r0, Real.norm_eq_abs] using (mod_cast hr : (r : ℝ) < r0)
    have hlt : |lam * (r : ℝ)| < 1 := abs_mul_lt_one_of_lt_inv_norm_add_one'
      (by simpa [abs_of_nonneg r.coe_nonneg] using hr_real)
    have hnorm := (Real.hasSum_degenerateExp (x := x) hlt).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hnorm
    refine p.le_radius_of_tendsto (l := 0) (hnorm.congr fun n ↦ ?_)
    dsimp only [p]
    simp only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_div, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg r.coe_nonneg n), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    ring
  refine ⟨hrad, ENNReal.coe_pos.mpr hr0_pos, fun {y} hy ↦ ?_⟩
  rw [zero_add]
  have hy_lt : |y| < (|lam| + 1)⁻¹ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr0_pos)] at hy
    simpa [r0, coe_nnNorm, Real.norm_eq_abs] using hy
  have hlt := abs_mul_lt_one_of_lt_inv_norm_add_one' hy_lt
  exact (Real.hasSum_degenerateExp hlt).congr_fun fun k ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

private lemma taylorSeries_degenerateExp' (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  have hp := (hasFPowerSeriesOnBall_degenerateExp' lam x).hasFPowerSeriesAt
  ext k
  rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExp,
    Algebra.smul_def, eq_ratCast]
  push_cast; ring

private lemma taylorSeries_rpow_of_eq_one {f : ℝ → ℝ} (ha : AnalyticAt ℝ f 0) (hf0 : f 0 = 1)
    (r : ℝ) :
    AnalyticAt ℝ (fun t ↦ f t ^ r) 0 ∧
      TauCeti.taylorSeries (fun t ↦ f t ^ r) 0 =
        PowerSeries.subst (TauCeti.taylorSeries f 0 - 1) (PowerSeries.binomialSeries ℝ r) := by
  have hsub1 : (fun t ↦ f t - 1) 0 = 0 := by simp [hf0]
  have hf_sub1 : AnalyticAt ℝ (fun t ↦ f t - 1) 0 := ha.sub analyticAt_const
  have hcomp : AnalyticAt ℝ ((fun y : ℝ ↦ (1 + y) ^ r) ∘ (fun t ↦ f t - 1)) 0 :=
    Real.one_add_rpow_hasFPowerSeriesAt_zero.analyticAt.comp_of_eq hf_sub1 hsub1
  have hcomp_eq : ((fun y : ℝ ↦ (1 + y) ^ r) ∘ (fun t ↦ f t - 1)) = (fun t ↦ f t ^ r) := by
    ext t; simp [Function.comp_apply]
  have hg_ana : AnalyticAt ℝ (fun t ↦ f t ^ r) 0 := by rwa [← hcomp_eq]
  refine ⟨hg_ana, ?_⟩
  have hcoeff : ∀ (k : ℝ → ℝ), AnalyticAt ℝ k 0 → ∀ n : ℕ,
      PowerSeries.coeff n (TauCeti.taylorSeries k 0) = iteratedDeriv n k 0 / (n.factorial : ℝ) := by
    intro k hk n
    rw [hk.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars]
  have hderiv_ts : ∀ (h : ℝ → ℝ), AnalyticAt ℝ h 0 →
      TauCeti.taylorSeries (deriv h) 0 = d⁄dX (TauCeti.taylorSeries h 0) := by
    intro h hh
    ext n
    rw [PowerSeries.coeff_derivative, hcoeff h hh (n + 1),
      hcoeff (deriv h) hh.deriv n, iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn0]
  have hts_zero : ∀ (h : ℝ → ℝ), AnalyticAt ℝ h 0 →
      PowerSeries.constantCoeff (TauCeti.taylorSeries h 0) = h 0 := by
    intro h hh
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hh.hasFPowerSeriesAt.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars]
    simp
  let g := fun t ↦ f t ^ r
  let F := TauCeti.taylorSeries f 0
  let G := TauCeti.taylorSeries g 0
  let U := F - 1
  let B : ℝ⟦X⟧ := PowerSeries.subst U (PowerSeries.binomialSeries ℝ r)
  let Bneg : ℝ⟦X⟧ := PowerSeries.subst U (PowerSeries.binomialSeries ℝ (-r))
  have hF0 : PowerSeries.constantCoeff F = 1 := by rw [hts_zero f ha, hf0]
  have hU0 : PowerSeries.constantCoeff U = 0 := by simp [U, hF0]
  have hsub : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU0
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    rw [hts_zero g hg_ana]; dsimp only [g]; rw [hf0, Real.one_rpow]
  have hBneg0 : PowerSeries.constantCoeff Bneg = 1 := by
    dsimp only [Bneg]
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by simpa [PowerSeries.constantCoeff_eq] using hU0)]
    simp
  have hG_ode : F * d⁄dX G = PowerSeries.C r * d⁄dX F * G := by
    have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < f t :=
      (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt ha.continuousAt
        (by rw [hf0]; exact zero_lt_one)
    have hderiv_g : ∀ᶠ t in nhds (0 : ℝ),
        f t * deriv g t = r * deriv f t * g t := by
      filter_upwards [hev_pos, ha.eventually_analyticAt] with t hpos ht
      have hdf := ht.differentiableAt.hasDerivAt
      have hdg : HasDerivAt g (deriv f t * r * f t ^ (r - 1)) t := by
        simpa [g] using hdf.rpow_const (Or.inl hpos.ne')
      rw [hdg.deriv]
      dsimp only [g]
      calc
        f t * (deriv f t * r * f t ^ (r - 1))
            = r * deriv f t * (f t * f t ^ (r - 1)) := by ring
        _ = r * deriv f t * (f t ^ (1 : ℝ) * f t ^ (r - 1)) := by rw [Real.rpow_one]
        _ = r * deriv f t * f t ^ r := by
            rw [← Real.rpow_add hpos, add_sub_cancel]
    have hts := TauCeti.taylorSeries_congr hderiv_g
    change TauCeti.taylorSeries (f * deriv g) 0 =
      TauCeti.taylorSeries ((fun _ : ℝ ↦ r) * deriv f * g) 0 at hts
    rw [TauCeti.taylorSeries_mul ha hg_ana.deriv,
      TauCeti.taylorSeries_mul (analyticAt_const.mul ha.deriv) hg_ana,
      TauCeti.taylorSeries_mul analyticAt_const ha.deriv, TauCeti.taylorSeries_const,
      hderiv_ts f ha, hderiv_ts g hg_ana] at hts
    exact hts
  have hsubst_ode : ∀ s : ℝ,
      F * d⁄dX (PowerSeries.subst U (PowerSeries.binomialSeries ℝ s)) =
        PowerSeries.C s * d⁄dX F * PowerSeries.subst U (PowerSeries.binomialSeries ℝ s) := by
    intro s
    have hbin := congr_arg (PowerSeries.subst U) (PowerSeries.derivative_binomialSeries (R := ℝ) s)
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_mul hsub,
      PowerSeries.subst_add hsub, ← PowerSeries.coe_substAlgHom hsub, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsub, PowerSeries.subst_C] at hbin
    change (1 + U) * PowerSeries.subst U (d⁄dX (PowerSeries.binomialSeries ℝ s)) =
      PowerSeries.C s * PowerSeries.subst U (PowerSeries.binomialSeries ℝ s) at hbin
    rw [show (1 + U : ℝ⟦X⟧) = F by simp [U]] at hbin
    have hchain : d⁄dX (PowerSeries.subst U (PowerSeries.binomialSeries ℝ s)) =
        PowerSeries.subst U (d⁄dX (PowerSeries.binomialSeries ℝ s)) * d⁄dX U :=
      PowerSeries.derivative_subst hsub
    have hdU : d⁄dX U = d⁄dX F := by simp [U]
    rw [hchain, hdU]
    calc
      F * (PowerSeries.subst U (d⁄dX (PowerSeries.binomialSeries ℝ s)) * d⁄dX F)
          = (F * PowerSeries.subst U (d⁄dX (PowerSeries.binomialSeries ℝ s))) * d⁄dX F := by ring
      _ = (PowerSeries.C s * PowerSeries.subst U (PowerSeries.binomialSeries ℝ s)) * d⁄dX F := by
          rw [hbin]
      _ = PowerSeries.C s * d⁄dX F * PowerSeries.subst U (PowerSeries.binomialSeries ℝ s) := by
          ring
  have hF_unit : IsUnit F :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hF0]; exact isUnit_one)
  have hd_prod : d⁄dX (G * Bneg) = 0 := by
    apply hF_unit.mul_right_injective
    dsimp only
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    calc
      F * (G * d⁄dX Bneg + Bneg * d⁄dX G)
          = G * (F * d⁄dX Bneg) + (F * d⁄dX G) * Bneg := by ring
      _ = G * (PowerSeries.C (-r) * d⁄dX F * Bneg) + (PowerSeries.C r * d⁄dX F * G) * Bneg := by
          rw [hsubst_ode (-r), hG_ode]
      _ = F * 0 := by rw [map_neg]; ring
  have hGBneg : G * Bneg = 1 := by
    ext n
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hG0, hBneg0, mul_one,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_one]
    | succ m =>
      have hc := congr_arg (PowerSeries.coeff m) hd_prod
      rw [PowerSeries.coeff_derivative, map_zero] at hc
      rw [PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m)]
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      exact mul_right_cancel₀ hm0 (by simpa [nsmul_eq_mul, mul_comm] using hc)
  have hBBneg : B * Bneg = 1 := by
    dsimp only [B, Bneg]
    rw [← PowerSeries.subst_mul hsub, ← PowerSeries.binomialSeries_add, add_neg_cancel,
      PowerSeries.binomialSeries_zero, ← PowerSeries.coe_substAlgHom hsub, map_one]
  calc
    G = G * (Bneg * B) := by rw [mul_comm Bneg B, hBBneg, mul_one]
    _ = (G * Bneg) * B := by ring
    _ = B := by rw [hGBneg, one_mul]

private lemma analyticAt_dslope_degenerateExp_one' (lam : ℝ) :
    AnalyticAt ℝ (dslope (Real.degenerateExp lam 1) 0) 0 ∧
      dslope (Real.degenerateExp lam 1) 0 0 = 1 ∧
      TauCeti.taylorSeries (dslope (Real.degenerateExp lam 1) 0) 0 =
        PowerSeries.degExpShift lam := by
  have hd := (hasFPowerSeriesOnBall_degenerateExp' lam 1).hasFPowerSeriesAt.dslope_fslope
  have h0 : dslope (Real.degenerateExp lam 1) 0 0 = 1 := by
    rw [← hd.coeff_zero 1, ← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_fslope,
      FormalMultilinearSeries.coeff_ofScalars, degenerateDescFactorial_one, Nat.factorial_one,
      Nat.cast_one, div_one]
  refine ⟨hd.analyticAt, h0, ?_⟩
  ext k
  rw [hd.coeff_taylorSeries, FormalMultilinearSeries.coeff_fslope,
    FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_degExpShift, eq_ratCast]
  push_cast; ring

private lemma analyticAt_degenerateExpHalf' (lam : ℝ) :
    AnalyticAt ℝ (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 ∧
      (Real.degenerateExp lam 1 0 + 1) / 2 = 1 ∧
      TauCeti.taylorSeries (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 =
        degExpHalfShift lam := by
  have ha1 := (hasFPowerSeriesOnBall_degenerateExp' lam 1).analyticAt
  have hfun : (fun t : ℝ ↦ (Real.degenerateExp lam 1 t + 1) / 2) =
      (fun _ : ℝ ↦ (1 / 2 : ℝ)) * (Real.degenerateExp lam 1 + fun _ ↦ 1) := by
    ext t; simp [div_eq_mul_inv, mul_comm]
  have ha_half : AnalyticAt ℝ (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 := by
    rw [hfun]; exact analyticAt_const.mul (ha1.add analyticAt_const)
  have h0 : (Real.degenerateExp lam 1 0 + 1) / 2 = 1 := by norm_num
  refine ⟨ha_half, h0, ?_⟩
  have hadd :
      TauCeti.taylorSeries (fun t ↦ (Real.degenerateExp lam 1 t + 1) / 2) 0 =
        PowerSeries.C (1 / 2 : ℝ) * (PowerSeries.degExp lam 1 + 1) := by
    rw [hfun, TauCeti.taylorSeries_mul analyticAt_const (ha1.add analyticAt_const),
      TauCeti.taylorSeries_add ha1 analyticAt_const, TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_const, map_one, taylorSeries_degenerateExp']
  rw [hadd, degExpHalfShift_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ ℝ ℝ⟦X⟧, PowerSeries.algebraMap_eq]
  norm_num

/-- Real analyticity of `degenerateBernoulliOrderGenFun` at $t = 0$. -/
theorem analyticAt_degenerateBernoulliOrderGenFun_zero (lam a x : ℝ) :
    AnalyticAt ℝ (degenerateBernoulliOrderGenFun lam a x) 0 := by
  obtain ⟨ha_d, hd0, _⟩ := analyticAt_dslope_degenerateExp_one' lam
  have hpow := (taylorSeries_rpow_of_eq_one ha_d hd0 (-a)).1
  exact hpow.mul (hasFPowerSeriesOnBall_degenerateExp' lam x).analyticAt

/-- Real analyticity of `degenerateEulerOrderGenFun` at $t = 0$. -/
theorem analyticAt_degenerateEulerOrderGenFun_zero (lam a x : ℝ) :
    AnalyticAt ℝ (degenerateEulerOrderGenFun lam a x) 0 := by
  obtain ⟨ha_h, hh0, _⟩ := analyticAt_degenerateExpHalf' lam
  have hpow := (taylorSeries_rpow_of_eq_one ha_h hh0 (-a)).1
  exact hpow.mul (hasFPowerSeriesOnBall_degenerateExp' lam x).analyticAt

/-- Analyticity, value at `0`, and Taylor series of `dslope (Real.degenerateExp lam 1) 0`. -/
theorem analyticAt_dslope_degenerateExp_one (lam : ℝ) :
    AnalyticAt ℝ (dslope (Real.degenerateExp lam 1) 0) 0 ∧
      dslope (Real.degenerateExp lam 1) 0 0 = 1 ∧
      TauCeti.taylorSeries (dslope (Real.degenerateExp lam 1) 0) 0 =
        PowerSeries.degExpShift lam :=
  analyticAt_dslope_degenerateExp_one' lam

/-- Real analyticity of `Real.degenerateExp lam x` at `t = 0`. -/
theorem analyticAt_degenerateExp_zero (lam x : ℝ) :
    AnalyticAt ℝ (Real.degenerateExp lam x) 0 :=
  (hasFPowerSeriesOnBall_degenerateExp' lam x).analyticAt

/-- Taylor series of `Real.degenerateExp lam x` at `t = 0` equals `PowerSeries.degExp lam x`. -/
theorem taylorSeries_degenerateExp (lam x : ℝ) :
    TauCeti.taylorSeries (Real.degenerateExp lam x) 0 = PowerSeries.degExp lam x :=
  taylorSeries_degenerateExp' lam x

/-- Taylor series of `degenerateBernoulliOrderGenFun` at `t = 0`. -/
theorem taylorSeries_degenerateBernoulliOrderGenFun (lam a x : ℝ) :
    TauCeti.taylorSeries (degenerateBernoulliOrderGenFun lam a x) 0 =
      degenerateBernoulliOrderSeries lam a x := by
  obtain ⟨ha_d, hd0, htd⟩ := analyticAt_dslope_degenerateExp_one' lam
  obtain ⟨ha_pow, hts_pow⟩ := taylorSeries_rpow_of_eq_one ha_d hd0 (-a)
  change TauCeti.taylorSeries
      ((fun t ↦ (dslope (Real.degenerateExp lam 1) 0 t) ^ (-a)) *
        Real.degenerateExp lam x) 0 =
    degenerateBernoulliOrderSeries lam a x
  rw [TauCeti.taylorSeries_mul ha_pow (hasFPowerSeriesOnBall_degenerateExp' lam x).analyticAt,
    hts_pow, htd, taylorSeries_degenerateExp', degenerateBernoulliOrderSeries_def,
    degenerateBernoulliOrderNumSeries_def]

/-- Taylor series of `degenerateEulerOrderGenFun` at `t = 0`. -/
theorem taylorSeries_degenerateEulerOrderGenFun (lam a x : ℝ) :
    TauCeti.taylorSeries (degenerateEulerOrderGenFun lam a x) 0 =
      degenerateEulerOrderSeries lam a x := by
  obtain ⟨ha_h, hh0, hth⟩ := analyticAt_degenerateExpHalf' lam
  obtain ⟨ha_pow, hts_pow⟩ := taylorSeries_rpow_of_eq_one ha_h hh0 (-a)
  change TauCeti.taylorSeries
      ((fun t ↦ ((Real.degenerateExp lam 1 t + 1) / 2) ^ (-a)) *
        Real.degenerateExp lam x) 0 =
    degenerateEulerOrderSeries lam a x
  rw [TauCeti.taylorSeries_mul ha_pow (hasFPowerSeriesOnBall_degenerateExp' lam x).analyticAt,
    hts_pow, hth, taylorSeries_degenerateExp', degenerateEulerOrderSeries_def,
    degenerateEulerOrderNumSeries_def]

/-- Convergent Taylor expansion of `degenerateBernoulliOrderGenFun` around $t = 0$
(Eq. (11)): there exists $r > 0$ such that for all $t \neq 0$ with $|t| < r$,
$\sum_{n=0}^\infty \beta_{n,\lambda}^{(a)}(x) \frac{t^n}{n!} =
\left(\frac{t}{e_\lambda^1(t) - 1}\right)^a e_\lambda^x(t)$ (and at $t = 0$ it sums to $1$). -/
theorem eventually_hasSum_degenerateBernoulliOrder (lam a x : ℝ) :
    ∃ r > 0, (∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ degenerateBernoulliOrder lam a x n * t ^ n / (n.factorial : ℝ))
        (degenerateBernoulliOrderGenFun lam a x t)) ∧
      (∀ t : ℝ, t ≠ 0 → |t| < r →
        HasSum (fun n : ℕ ↦
            degenerateBernoulliOrder lam a x n * t ^ n / (n.factorial : ℝ))
          ((t / (Real.degenerateExp lam 1 t - 1)) ^ a * Real.degenerateExp lam x t)) := by
  obtain ⟨ha_d, hd0, _⟩ := analyticAt_dslope_degenerateExp_one' lam
  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < dslope (Real.degenerateExp lam 1) 0 t :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt ha_d.continuousAt
      (by rw [hd0]; exact zero_lt_one)
  obtain ⟨p, r0, hp⟩ := analyticAt_degenerateBernoulliOrderGenFun_zero lam a x
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos) hev_pos)
  have hts_eq := taylorSeries_degenerateBernoulliOrderGenFun lam a x
  refine ⟨ε, hε, fun t ht ↦ ?_, fun t ht0 ht ↦ ?_⟩
  · have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
      t ∈ Metric.ball (0 : ℝ) ε)
    have hs := hp.hasSum ht_ball.1
    rw [zero_add] at hs
    refine hs.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
      hts_eq, coeff_degenerateBernoulliOrderSeries, eq_ratCast]
    push_cast; ring
  · have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
      t ∈ Metric.ball (0 : ℝ) ε)
    have hs := hp.hasSum ht_ball.1
    rw [zero_add] at hs
    have hpos_div : 0 < (Real.degenerateExp lam 1 t - 1) / t := by
      have hds : 0 < dslope (Real.degenerateExp lam 1) 0 t := ht_ball.2
      rwa [dslope_of_ne _ ht0, slope_def_field, sub_zero, Real.degenerateExp_zero_arg] at hds
    rw [← degenerateBernoulliOrderGenFun_of_ne_zero lam a x ht0 hpos_div]
    refine hs.congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
      hts_eq, coeff_degenerateBernoulliOrderSeries, eq_ratCast]
    push_cast; ring

/-- Convergent Taylor expansion of `degenerateEulerOrderGenFun` around $t = 0$
(Eq. (12)): there exists $r > 0$ such that for all $|t| < r$,
$\sum_{n=0}^\infty \mathcal{E}_{n,\lambda}^{(a)}(x) \frac{t^n}{n!} =
\left(\frac{2}{e_\lambda^1(t) + 1}\right)^a e_\lambda^x(t)$. -/
theorem eventually_hasSum_degenerateEulerOrder (lam a x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ degenerateEulerOrder lam a x n * t ^ n / (n.factorial : ℝ))
        ((2 / (Real.degenerateExp lam 1 t + 1)) ^ a * Real.degenerateExp lam x t) := by
  obtain ⟨ha_h, hh0, _⟩ := analyticAt_degenerateExpHalf' lam
  have hev_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < (Real.degenerateExp lam 1 t + 1) / 2 :=
    (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt ha_h.continuousAt
      (by change (0 : ℝ) < (Real.degenerateExp lam 1 0 + 1) / 2; rw [hh0]; exact zero_lt_one)
  obtain ⟨p, r0, hp⟩ := analyticAt_degenerateEulerOrderGenFun_zero lam a x
  obtain ⟨ε, hε, hmem⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos) hev_pos)
  have hts_eq := taylorSeries_degenerateEulerOrderGenFun lam a x
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ht_ball := hmem (by simpa [Metric.mem_ball, dist_zero_right] using ht :
    t ∈ Metric.ball (0 : ℝ) ε)
  have hs := hp.hasSum ht_ball.1
  rw [zero_add] at hs
  have hpos_half : 0 < (Real.degenerateExp lam 1 t + 1) / 2 := ht_ball.2
  have hpos1 : 0 < Real.degenerateExp lam 1 t + 1 := by linarith
  rw [← degenerateEulerOrderGenFun_eq_div_pow lam a x t hpos1]
  refine hs.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff, ← hp.hasFPowerSeriesAt.coeff_taylorSeries,
    hts_eq, coeff_degenerateEulerOrderSeries, eq_ratCast]
  push_cast; ring

/-- Classical higher-order Bernoulli exponential generating function (`line 218`): there exists
$r > 0$ such that for all $t \neq 0$ with $|t| < r$,
$\sum_{n=0}^\infty B_n^{(a)}(x) \frac{t^n}{n!} = \left(\frac{t}{e^t - 1}\right)^a e^{xt}$. -/
theorem eventually_hasSum_bernoulliOrderPoly (a x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, t ≠ 0 → |t| < r →
      HasSum (fun n : ℕ ↦ bernoulliOrderPoly a x n * t ^ n / (n.factorial : ℝ))
        ((t / (Real.exp t - 1)) ^ a * Real.exp (x * t)) := by
  obtain ⟨r, hr, _, hsum⟩ := eventually_hasSum_degenerateBernoulliOrder 0 a x
  refine ⟨r, hr, fun t ht0 ht ↦ ?_⟩
  simpa only [bernoulliOrderPoly_def, Real.degenerateExp_zero_left, one_mul] using
    hsum t ht0 ht

/-- Classical higher-order Euler exponential generating function (`line 218`): there exists
$r > 0$ such that for all $|t| < r$,
$\sum_{n=0}^\infty E_n^{(a)}(x) \frac{t^n}{n!} = \left(\frac{2}{e^t + 1}\right)^a e^{xt}$. -/
theorem eventually_hasSum_eulerOrderPoly (a x : ℝ) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ eulerOrderPoly a x n * t ^ n / (n.factorial : ℝ))
        ((2 / (Real.exp t + 1)) ^ a * Real.exp (x * t)) := by
  obtain ⟨r, hr, hsum⟩ := eventually_hasSum_degenerateEulerOrder 0 a x
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  simpa only [eulerOrderPoly_def, Real.degenerateExp_zero_left, one_mul] using
    hsum t ht

/-- Non-vacuity and separation witness on $\mathbb{Q}$, $\mathbb{Q}\llbracket X \rrbracket$, and
$\mathbb{R}$ for higher-order degenerate Bernoulli and Euler polynomials and Theorem 2.4. -/
theorem exists_higherOrderBernoulliEuler_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      degenerateBernoulliOrder (2 : ℚ) 0 3 2 = 3 ∧
      degenerateEulerOrder (2 : ℚ) 0 3 2 = 3 ∧
      degenerateBernoulli (2 : ℚ) 3 1 = 7 / 2 ∧
      degenerateEuler (2 : ℚ) 3 1 = 5 / 2 ∧
      degenerateBernoulli (2 : ℚ) 3 1 ≠
        degenerateBernoulli (0 : ℚ) 3 1 := by
  have hb0 : degenerateBernoulliOrder (2 : ℚ) 0 3 2 = 3 := by
    rw [degenerateBernoulliOrder_zero_order, degenerateDescFactorial_two]; norm_num
  have he0 : degenerateEulerOrder (2 : ℚ) 0 3 2 = 3 := by
    rw [degenerateEulerOrder_zero_order, degenerateDescFactorial_two]; norm_num
  have hb2 : degenerateBernoulli (2 : ℚ) 3 1 = 7 / 2 := by
    rw [degenerateBernoulli_one]; norm_num
  have hb00 : degenerateBernoulli (0 : ℚ) 3 1 = 5 / 2 := by
    rw [degenerateBernoulli_one]; norm_num
  have he1 : degenerateEuler (2 : ℚ) 3 1 = 5 / 2 := by
    rw [degenerateEuler_eq_sum_choose, Finset.sum_range_succ, Finset.sum_range_one,
      degenerateEulerNum_zero, degenerateEulerNum_one,
      degenerateDescFactorial_one, degenerateDescFactorial_zero]
    norm_num
  refine ⟨inferInstance, inferInstance, hb0, he0, hb2, he1, by rw [hb2, hb00]; norm_num⟩

end

end Papers.arxiv_2507_20167
