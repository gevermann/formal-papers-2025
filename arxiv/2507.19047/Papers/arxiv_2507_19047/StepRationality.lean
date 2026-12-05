module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, Armin Straub, "Partitions
   with Durfee triangles of fixed size", arXiv:2507.19047v1, https://arxiv.org/abs/2507.19047v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2507_19047.MultivariateRational

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Multivariate and Univariate Rationality of the Step Generating Series

This module proves Lemma 3.5 (`lem:Ax:denom`) and Theorem 3.3 (`thm:Aq:denom`) from Guru Sharan
and Straub (`arXiv:2507.19047`), establishing the exact polynomial denominator
$\prod_{r=1}^d (1 - x_1 \cdots x_r)$ for $A_d(x_1, \dots, x_d)$ and $(q; q)_d$ for $A_d(q)$,
along with the degree, constant-term, and leading-coefficient properties of $\alpha_d$ and the
explicit Section 3 and Section 6 formulas for $d = 0, 1, 2, 3, 4$.

## Main declarations

- `mvPrefixProd`, `mvPrefixProd_zero`, `mvPrefixProd_succ`, `mvDiagEval_mvPrefixProd`
- `mvAlphaPoly`, `mvAlphaPoly_zero`, `mvAlphaPoly_one`, `one_sub_X_last_mul_mvAlphaPoly`,
  `map_mvAlphaPoly`
- `mvPrefixProd_mul_mvStepSeries`, `constantCoeff_mvAlphaPoly`, `degreeOf_mvAlphaPoly_le`,
  `coeff_top_mvAlphaPoly`, `degreeOf_mvAlphaPoly` (Lemma 3.5, `\label{lem:Ax:denom}`)
- `alphaPoly`, `map_alphaPoly`, `polyQPochhammer_mul_stepSeries`, `constantCoeff_alphaPoly`,
  `coeff_alphaPoly_eq_zero_of_lt`, `natDegree_alphaPoly`, `coeff_top_alphaPoly`,
  `leadingCoeff_alphaPoly_eq` (Theorem 3.3, `\label{thm:Aq:denom}`)
- `alphaPoly_zero`, `alphaPoly_one`, `alphaPoly_two`, `alphaPoly_three`, `alphaPoly_four`,
  `alphaPoly_four_factor`, `stepSeries_one`, `stepSeries_two`, `stepSeries_three`,
  `stepSeries_four`

## Source correspondence

Compiled source `partitions-rook-decomposition.tex`
(`arXiv:2507.19047`): Section 3 (`sec:Ad`), lines 427–454, Lemma 3.5 (`\label{lem:Ax:denom}`),
Theorem 3.3 (`\label{thm:Aq:denom}`), and Section 6, line 1162.
-/

public section

namespace Papers.arxiv_2507_19047

open Finset
open scoped Polynomial

/-! ### Prefix product denominator and shear algebra homomorphism -/

/-- The multivariate prefix-product denominator
$\prod_{r=1}^d (1 - x_1 \cdots x_r)$ in `MvPolynomial (Fin d) R`. -/
noncomputable def mvPrefixProd (R : Type*) [CommRing R] (d : ℕ) : MvPolynomial (Fin d) R :=
  ∏ r : Fin d, (1 - ∏ i : Fin (r.1 + 1), MvPolynomial.X ⟨i.1, by omega⟩)

/-- Unfolding of `mvPrefixProd`. -/
theorem mvPrefixProd_def (R : Type*) [CommRing R] (d : ℕ) :
    mvPrefixProd R d =
      ∏ r : Fin d, (1 - ∏ i : Fin (r.1 + 1), MvPolynomial.X ⟨i.1, by omega⟩) := by
  unfold mvPrefixProd; rfl

/-- Empty prefix product equals `1`. -/
@[simp, grind =]
theorem mvPrefixProd_zero (R : Type*) [CommRing R] : mvPrefixProd R 0 = 1 := by
  simp [mvPrefixProd_def]

/-- Inductive recurrence for `mvPrefixProd`. -/
theorem mvPrefixProd_succ (R : Type*) [CommRing R] (m : ℕ) :
    mvPrefixProd R (m + 1) =
      MvPolynomial.rename Fin.castSucc (mvPrefixProd R m) *
        (1 - ∏ i : Fin (m + 1), MvPolynomial.X i) := by
  rw [mvPrefixProd_def, mvPrefixProd_def, Fin.prod_univ_castSucc, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [map_sub, map_one, map_prod, MvPolynomial.rename_X]
  rfl

/-- Constant coefficient of `mvPrefixProd` is `1`. -/
@[simp, grind =]
theorem constantCoeff_mvPrefixProd (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial.constantCoeff (mvPrefixProd R d) = 1 := by
  rw [mvPrefixProd_def, map_prod]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  rw [map_sub, map_one, map_prod,
    Finset.prod_eq_zero (mem_univ (⟨0, Nat.succ_pos _⟩ : Fin (r.1 + 1))) (by simp), sub_zero]

/-- Diagonal specialization $x_i \mapsto q$ carries `mvPrefixProd R d` to $(q; q)_d$. -/
theorem mvDiagEval_mvPrefixProd (R : Type*) [CommRing R] (d : ℕ) :
    mvDiagEval d (mvPrefixProd R d : MvPowerSeries (Fin d) R) =
      (QAnalogue.polyQPochhammer R d : PowerSeries R) := by
  rw [mvDiagEval_toMvPowerSeries]
  congr 1
  rw [mvPrefixProd_def, map_prod]
  trans ∏ r : Fin d, (1 - (Polynomial.X : R[X]) ^ (r.1 + 1))
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    simp only [map_sub, map_one, map_prod, MvPolynomial.aeval_X, Finset.prod_const,
      Finset.card_fin]
  · rw [Fin.prod_univ_eq_prod_range (fun r ↦ 1 - (Polynomial.X : R[X]) ^ (r + 1)) d,
      QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range]

private noncomputable def mvShearPoly (R : Type*) [CommRing R] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) R →ₐ[R] MvPolynomial (Fin (m + 2)) R :=
  MvPolynomial.aeval fun i : Fin (m + 1) ↦
    if i = Fin.last m then
      MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
    else MvPolynomial.X i.castSucc

@[simp]
private lemma mvShearPoly_X {R : Type*} [CommRing R] (m : ℕ) (i : Fin (m + 1)) :
    mvShearPoly R m (MvPolynomial.X i) =
      if i = Fin.last m then
        MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
      else MvPolynomial.X i.castSucc := by
  unfold mvShearPoly; simp

private lemma mvShearPoly_rename_castSucc {R : Type*} [CommRing R] (m : ℕ)
    (p : MvPolynomial (Fin m) R) :
    mvShearPoly R m (MvPolynomial.rename Fin.castSucc p) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.rename Fin.castSucc p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.rename_X, mvShearPoly_X,
      ite_eq_right (Fin.castSucc_ne_last i), hf]

private lemma mvShearPoly_mvPrefixProd (R : Type*) [CommRing R] (m : ℕ) :
    mvShearPoly R m (mvPrefixProd R (m + 1)) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.rename Fin.castSucc (mvPrefixProd R m)) *
        (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) := by
  rw [mvPrefixProd_succ, map_mul, mvShearPoly_rename_castSucc]
  congr 1
  rw [map_sub, map_one, map_prod, Fin.prod_univ_castSucc (n := m + 1),
    Fin.prod_univ_castSucc (n := m), Fin.prod_univ_castSucc (n := m)]
  have hpref : (∏ j : Fin m, mvShearPoly R m (MvPolynomial.X j.castSucc)) =
      ∏ j : Fin m, MvPolynomial.X j.castSucc.castSucc :=
    Finset.prod_congr rfl fun j _ ↦ by
      rw [mvShearPoly_X, ite_eq_right (Fin.castSucc_ne_last j)]
  have hlast : mvShearPoly R m (MvPolynomial.X (Fin.last m)) =
      MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1)) := by
    rw [mvShearPoly_X, ite_eq_left rfl]
  rw [hpref, hlast, mul_assoc]

private lemma mvPrefixProd_add_two_eq_shear (R : Type*) [CommRing R] (m : ℕ) :
    mvPrefixProd R (m + 2) =
      mvShearPoly R m (mvPrefixProd R (m + 1)) *
        (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) := by
  nth_rw 1 [mvPrefixProd_succ R (m + 1)]
  rw [mvShearPoly_mvPrefixProd, mvPrefixProd_succ R m, map_mul]
  simp only [map_sub, map_one, map_prod, MvPolynomial.rename_X]
  ring

/-! ### Recursive numerator `mvAlphaPoly` and Lemma 3.5 (`lem:Ax:denom`) -/

private noncomputable def mvBetaStep {R : Type*} [CommRing R] (m : ℕ)
    (q : MvPolynomial (Fin (m + 1)) R) : MvPolynomial (Fin (m + 2)) R :=
  (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) * MvPolynomial.rename Fin.castSucc q -
    MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
      (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) * mvShearPoly R m q

/-- The multivariate numerator polynomial $\alpha_d(x_1, \dots, x_d) \in R[x_1, \dots, x_d]$
such that $(1 - x_1 \cdots x_d) \cdots (1 - x_1) A_d = \alpha_d$. -/
noncomputable def mvAlphaPoly (R : Type*) [CommRing R] : (d : ℕ) → MvPolynomial (Fin d) R
  | 0 => 1
  | 1 => 1
  | m + 2 =>
    let q := mvAlphaPoly R (m + 1)
    let β :=
      (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) * MvPolynomial.rename Fin.castSucc q -
        MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
          (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) * mvShearPoly R m q
    (MvPolynomial.finSuccEquiv' R (Fin.last (m + 1))).symm
      (-((MvPolynomial.finSuccEquiv' R (Fin.last (m + 1)) β).divByMonic (Polynomial.X - 1)))

/-- Base case $\alpha_0 = 1$. -/
@[simp, grind =]
theorem mvAlphaPoly_zero (R : Type*) [CommRing R] : mvAlphaPoly R 0 = 1 := by
  unfold mvAlphaPoly; rfl

/-- Base case $\alpha_1(x_1) = 1$. -/
@[simp, grind =]
theorem mvAlphaPoly_one (R : Type*) [CommRing R] : mvAlphaPoly R 1 = 1 := by
  unfold mvAlphaPoly; rfl

private lemma mvBetaStep_isRoot_one {R : Type*} [CommRing R] (m : ℕ)
    (q : MvPolynomial (Fin (m + 1)) R) :
    (MvPolynomial.finSuccEquiv' R (Fin.last (m + 1)) (mvBetaStep m q)).IsRoot 1 := by
  let g : Fin (m + 2) → MvPolynomial (Fin (m + 1)) R :=
    Fin.insertNth (Fin.last (m + 1)) 1 MvPolynomial.X
  have hg_cast (i : Fin (m + 1)) : g i.castSucc = MvPolynomial.X i := by
    dsimp only [g]; rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
  have hg_last : g (Fin.last (m + 1)) = 1 := Fin.insertNth_apply_same _ _ _
  have hren : MvPolynomial.aeval g (MvPolynomial.rename Fin.castSucc q) = q := by
    have hcomp : (MvPolynomial.aeval (R := R) g).comp (MvPolynomial.rename Fin.castSucc) =
        AlgHom.id R (MvPolynomial (Fin (m + 1)) R) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [hg_cast]
    exact DFunLike.congr_fun hcomp q
  have hsh : MvPolynomial.aeval g (mvShearPoly R m q) = q := by
    have hcomp : (MvPolynomial.aeval (R := R) g).comp (mvShearPoly R m) =
        AlgHom.id R (MvPolynomial (Fin (m + 1)) R) :=
      MvPolynomial.algHom_ext fun i ↦ by
        dsimp; rw [mvShearPoly_X]; split_ifs with h <;> simp [h, hg_cast, hg_last]
    exact DFunLike.congr_fun hcomp q
  rw [Polynomial.IsRoot, MvPolynomial.polynomial_eval_finSuccEquiv', mvBetaStep]
  change MvPolynomial.aeval g _ = 0
  simp only [map_sub, map_mul, map_one, map_pow, map_prod, MvPolynomial.aeval_X, hren, hsh]
  rw [Fin.prod_univ_castSucc (n := m + 1)]
  simp only [hg_cast, hg_last, mul_one, one_pow, one_mul, sub_self]

/-- Multiplicative recurrence for `mvAlphaPoly`:
$(1 - x_{m+2}) \alpha_{m+2} = (1 - x_1 \cdots x_{m+2}) \alpha_{m+1}(x_1,\dots,x_{m+1}) -
x_{m+2}^2 (1 - x_1 \cdots x_{m+1}) \alpha_{m+1}(x_1,\dots,x_m, x_{m+1} x_{m+2})$. -/
theorem one_sub_X_last_mul_mvAlphaPoly (R : Type*) [CommRing R] (m : ℕ) :
    (1 - MvPolynomial.X (Fin.last (m + 1))) * mvAlphaPoly R (m + 2) =
      (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) *
          MvPolynomial.rename Fin.castSucc (mvAlphaPoly R (m + 1)) -
        MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
          (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) *
          MvPolynomial.aeval (fun i : Fin (m + 1) ↦
            if i = Fin.last m then
              MvPolynomial.X (Fin.last m).castSucc * MvPolynomial.X (Fin.last (m + 1))
            else MvPolynomial.X i.castSucc) (mvAlphaPoly R (m + 1)) := by
  let e := MvPolynomial.finSuccEquiv' R (Fin.last (m + 1))
  let q := mvAlphaPoly R (m + 1)
  have hdef : mvAlphaPoly R (m + 2) =
      e.symm (-((e (mvBetaStep m q)).divByMonic (Polynomial.X - 1))) := by
    conv_lhs => unfold mvAlphaPoly
    rfl
  change (1 - MvPolynomial.X (Fin.last (m + 1))) * mvAlphaPoly R (m + 2) = mvBetaStep m q
  rw [hdef]
  apply e.injective
  rw [map_mul, map_sub, map_one, MvPolynomial.finSuccEquiv'_X_self, AlgEquiv.apply_symm_apply]
  have hdvd : Polynomial.X - (1 : (MvPolynomial (Fin (m + 1)) R)[X]) ∣ e (mvBetaStep m q) := by
    rw [← Polynomial.C_1, Polynomial.dvd_iff_isRoot]; exact mvBetaStep_isRoot_one m q
  have hmod : (e (mvBetaStep m q)) %ₘ (Polynomial.X - 1) = 0 := by
    rw [← Polynomial.C_1, Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_sub_C _)]
    exact hdvd
  have hdiv := Polynomial.modByMonic_add_div (e (mvBetaStep m q)) (Polynomial.X - 1)
  rw [hmod, zero_add] at hdiv
  calc (1 - Polynomial.X) * -((e (mvBetaStep m q)).divByMonic (Polynomial.X - 1))
      = (Polynomial.X - 1) * ((e (mvBetaStep m q)).divByMonic (Polynomial.X - 1)) := by ring
    _ = e (mvBetaStep m q) := hdiv

private lemma mvAlphaPoly_eq_of_one_sub_X_last_mul {R : Type*} [CommRing R] {m : ℕ}
    {a : MvPolynomial (Fin (m + 2)) R}
    (ha : (1 - MvPolynomial.X (Fin.last (m + 1))) * a = mvBetaStep m (mvAlphaPoly R (m + 1))) :
    mvAlphaPoly R (m + 2) = a := by
  let e := MvPolynomial.finSuccEquiv' R (Fin.last (m + 1))
  have hdef : mvAlphaPoly R (m + 2) =
      e.symm (-((e (mvBetaStep m (mvAlphaPoly R (m + 1)))).divByMonic (Polynomial.X - 1))) := by
    conv_lhs => unfold mvAlphaPoly
    rfl
  rw [hdef]
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  have he := congr_arg e ha
  rw [map_mul, map_sub, map_one, MvPolynomial.finSuccEquiv'_X_self] at he
  have hmon : (Polynomial.X - (1 : (MvPolynomial (Fin (m + 1)) R)[X])).Monic := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C _
  rw [show e (mvBetaStep m (mvAlphaPoly R (m + 1))) = (Polynomial.X - 1) * (-e a) by
      rw [← he]; ring,
    Polynomial.mul_divByMonic_cancel_left (-e a) hmon, neg_neg]

/-- Mapping coefficients along a ring homomorphism `f : R →+* S` preserves `mvAlphaPoly`. -/
theorem map_mvAlphaPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    MvPolynomial.map f (mvAlphaPoly R d) = mvAlphaPoly S d := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero => simp
    | succ m =>
      symm
      refine mvAlphaPoly_eq_of_one_sub_X_last_mul ?_
      have hsh (p : MvPolynomial (Fin (m + 1)) R) :
          MvPolynomial.map f (mvShearPoly R m p) = mvShearPoly S m (MvPolynomial.map f p) := by
        induction p using MvPolynomial.induction_on with
        | C r => simp
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
          simp only [map_mul, MvPolynomial.map_X, mvShearPoly_X, hp]; split_ifs <;> simp
      have h1 := congr_arg (MvPolynomial.map f) (one_sub_X_last_mul_mvAlphaPoly R m)
      change MvPolynomial.map f ((1 - MvPolynomial.X (Fin.last (m + 1))) *
          mvAlphaPoly R (m + 2)) = MvPolynomial.map f (mvBetaStep m (mvAlphaPoly R (m + 1))) at h1
      simp only [map_mul, map_sub, map_one, MvPolynomial.map_X, map_pow, map_prod,
        MvPolynomial.map_rename, mvBetaStep, hsh, ih] at h1
      rw [mvBetaStep]
      exact h1

/-- **Lemma 3.5** (`lem:Ax:denom`, first part):
$(\prod_{r=1}^d (1 - x_1 \cdots x_r)) A_d(x_1, \dots, x_d) = \alpha_d(x_1, \dots, x_d)$
in `MvPowerSeries (Fin d) R`. -/
theorem mvPrefixProd_mul_mvStepSeries (R : Type*) [CommRing R] (d : ℕ) :
    (mvPrefixProd R d : MvPowerSeries (Fin d) R) * mvStepSeries R d =
      (mvAlphaPoly R d : MvPowerSeries (Fin d) R) := by
  induction d with
  | zero => simp
  | succ d ih =>
    cases d with
    | zero =>
      have hp1 : mvPrefixProd R 1 = 1 - MvPolynomial.X 0 := by
        rw [mvPrefixProd_succ, mvPrefixProd_zero, map_one, one_mul, Fin.prod_univ_one]
      rw [hp1, mvAlphaPoly_one, MvPolynomial.coe_one,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
      ext e
      rw [sub_mul, one_mul, map_sub, MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul,
        one_mul, coeff_mvStepSeries, coeff_mvStepSeries, MvPowerSeries.coeff_one]
      have h0 : e = 0 ↔ e 0 = 0 :=
        ⟨fun h ↦ by subst h; rfl, fun h ↦ by ext i; fin_cases i; exact h⟩
      by_cases he : e 0 = 0
      · have hnot : ¬ Finsupp.single (0 : Fin 1) 1 ≤ e := fun h ↦ by
          have := h 0; simp only [Finsupp.single_eq_same] at this; omega
        rw [ite_eq_right hnot, ite_eq_left (h0.mpr he), sub_zero, ite_eq_left (isStepTuple_one _)]
      · have hle : Finsupp.single (0 : Fin 1) 1 ≤ e :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr he)
        rw [ite_eq_left hle, ite_eq_right (fun h ↦ he (h0.mp h)),
          ite_eq_left (isStepTuple_one _), ite_eq_left (isStepTuple_one _), sub_self]
    | succ m =>
      have hunit : IsUnit (1 - MvPowerSeries.X (Fin.last (m + 1)) :
          MvPowerSeries (Fin (m + 2)) R) :=
        MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
      refine hunit.mul_left_cancel ?_
      let coeH := (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin (m + 2)) (R := R))
      have hcoeX : coeH (MvPolynomial.X (Fin.last (m + 1))) =
          MvPowerSeries.X (Fin.last (m + 1)) := by
        dsimp only [coeH]
        rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
      have hinit :
          coeH (MvPolynomial.rename Fin.castSucc (mvPrefixProd R (m + 1))) *
            mvInitSeries R (m + 1) (mvStepSeries R (m + 1)) =
            coeH (MvPolynomial.rename Fin.castSucc (mvAlphaPoly R (m + 1))) := by
        dsimp only [coeH]
        simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
        rw [← mvInitSeries_toMvPowerSeries, ← map_mul, ih, mvInitSeries_toMvPowerSeries]
      have hshear :
          coeH (mvShearPoly R m (mvPrefixProd R (m + 1))) *
            mvShearSeries R m (mvStepSeries R (m + 1)) =
            coeH (mvShearPoly R m (mvAlphaPoly R (m + 1))) := by
        dsimp only [coeH, mvShearPoly]
        simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
        rw [← mvShearSeries_toMvPowerSeries, ← map_mul, ih, mvShearSeries_toMvPowerSeries]
      have hrec := congr_arg (fun F ↦ coeH (mvPrefixProd R (m + 2)) * F) (mvStepSeries_rec R m)
      have h1 :
          coeH (mvPrefixProd R (m + 2)) * mvInitSeries R (m + 1) (mvStepSeries R (m + 1)) =
            coeH (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) *
              coeH (MvPolynomial.rename Fin.castSucc (mvAlphaPoly R (m + 1))) := by
        rw [mvPrefixProd_succ R (m + 1), map_mul, mul_comm (coeH (MvPolynomial.rename _ _)),
          mul_assoc]
        exact congrArg (coeH (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) * ·) hinit
      have h2 :
          coeH (mvPrefixProd R (m + 2)) *
              (MvPowerSeries.X (Fin.last (m + 1)) ^ 2 *
                mvShearSeries R m (mvStepSeries R (m + 1))) =
            coeH (MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
                (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc)) *
              coeH (mvShearPoly R m (mvAlphaPoly R (m + 1))) := by
        rw [mvPrefixProd_add_two_eq_shear, map_mul, map_mul, map_pow, hcoeX]
        calc coeH (mvShearPoly R m (mvPrefixProd R (m + 1))) *
              coeH (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) *
              (MvPowerSeries.X (Fin.last (m + 1)) ^ 2 *
                mvShearSeries R m (mvStepSeries R (m + 1)))
            = (MvPowerSeries.X (Fin.last (m + 1)) ^ 2 *
                coeH (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc)) *
              (coeH (mvShearPoly R m (mvPrefixProd R (m + 1))) *
                mvShearSeries R m (mvStepSeries R (m + 1))) := by ring
          _ = _ := by rw [hshear]
      have hrhs := congr_arg coeH (one_sub_X_last_mul_mvAlphaPoly R m)
      conv_lhs at hrhs => rw [map_mul, map_sub, map_one, hcoeX]
      calc (1 - MvPowerSeries.X (Fin.last (m + 1))) *
              (coeH (mvPrefixProd R (m + 2)) * mvStepSeries R (m + 2))
          = coeH (mvPrefixProd R (m + 2)) *
              ((1 - MvPowerSeries.X (Fin.last (m + 1))) * mvStepSeries R (m + 2)) := by ring
        _ = coeH (mvPrefixProd R (m + 2)) * mvInitSeries R (m + 1) (mvStepSeries R (m + 1)) -
              coeH (mvPrefixProd R (m + 2)) * (MvPowerSeries.X (Fin.last (m + 1)) ^ 2 *
                mvShearSeries R m (mvStepSeries R (m + 1))) := by rw [hrec, mul_sub]
        _ = coeH (1 - ∏ i : Fin (m + 2), MvPolynomial.X i) *
              coeH (MvPolynomial.rename Fin.castSucc (mvAlphaPoly R (m + 1))) -
              coeH (MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
                (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc)) *
              coeH (mvShearPoly R m (mvAlphaPoly R (m + 1))) := by rw [h1, h2]
        _ = (1 - MvPowerSeries.X (Fin.last (m + 1))) * coeH (mvAlphaPoly R (m + 2)) := by
              rw [← map_mul, ← map_mul, ← map_sub]
              exact hrhs.symm

/-- Constant term $\alpha_d(0, \dots, 0) = 1$ (Lemma 3.5). -/
@[simp, grind =]
theorem constantCoeff_mvAlphaPoly (R : Type*) [CommRing R] (d : ℕ) :
    MvPolynomial.constantCoeff (mvAlphaPoly R d) = 1 := by
  have h := congr_arg MvPowerSeries.constantCoeff (mvPrefixProd_mul_mvStepSeries R d)
  have hcc (p : MvPolynomial (Fin d) R) :
      MvPowerSeries.constantCoeff (p : MvPowerSeries (Fin d) R) =
        MvPolynomial.constantCoeff p := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, MvPolynomial.coeff_coe,
      MvPolynomial.constantCoeff_eq]
  rw [map_mul, hcc, hcc, constantCoeff_mvPrefixProd, constantCoeff_mvStepSeries, mul_one] at h
  exact h.symm

/-! ### Degree bounds and leading monomial coefficient for Lemma 3.5 -/

private lemma finSucc_decomp {n : ℕ} (p : Fin (n + 1)) (e : Fin (n + 1) →₀ ℕ) :
    e = (Finsupp.equivFunOnFinite.symm fun j ↦ e (p.succAbove j)).mapDomain p.succAbove +
      Finsupp.single p (e p) := by
  ext j
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · have hj0 : ((Finsupp.equivFunOnFinite.symm fun r ↦ e (j.succAbove r)).mapDomain
        j.succAbove) j = 0 :=
      Finsupp.mapDomain_of_notMem_range _ j (by simp [Fin.range_succAbove])
    simp [hj0]
  · simp [Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := p)),
      Finsupp.single_eq_of_ne (Fin.succAbove_ne p k)]

private lemma coeff_symm_finSuccEquiv' {R : Type*} [CommRing R] {n : ℕ}
    (p : Fin (n + 1)) (g : (MvPolynomial (Fin n) R)[X]) (u : Fin n →₀ ℕ) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv' R p).symm g).coeff
        (u.mapDomain p.succAbove + Finsupp.single p k) =
      (g.coeff k).coeff u := by
  induction g using Polynomial.induction_on' with
  | add g₁ g₂ h₁ h₂ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, h₁, h₂]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      MvPolynomial.finSuccEquiv'_symm_C, MvPolynomial.finSuccEquiv'_symm_X]
    induction a using MvPolynomial.induction_on' with
    | add a₁ a₂ ha₁ ha₂ =>
      simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial] at ha₁ ha₂ ⊢
      by_cases hmk : m = k
      · subst hmk; simp at ha₁ ha₂; simp [ha₁, ha₂]
      · simp [hmk, ha₁, ha₂]
    | monomial v r =>
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
        Polynomial.coeff_C_mul_X_pow]
      have heq :
          v.mapDomain p.succAbove + Finsupp.single p m =
            u.mapDomain p.succAbove + Finsupp.single p k ↔
          m = k ∧ v = u := by
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
        have hp := congr_arg (fun f : Fin (n + 1) →₀ ℕ ↦ f p) h
        have hvp : (v.mapDomain p.succAbove) p = 0 :=
          Finsupp.mapDomain_of_notMem_range v p (by simp [Fin.range_succAbove])
        have hup : (u.mapDomain p.succAbove) p = 0 :=
          Finsupp.mapDomain_of_notMem_range u p (by simp [Fin.range_succAbove])
        simp only [Finsupp.add_apply, hvp, hup, Finsupp.single_eq_same, zero_add] at hp
        refine ⟨hp, Finsupp.ext fun j ↦ ?_⟩
        have hj := congr_arg (fun f : Fin (n + 1) →₀ ℕ ↦ f (p.succAbove j)) h
        simpa [Finsupp.add_apply,
          Finsupp.mapDomain_apply_of_injective (Fin.succAbove_right_injective (p := p)),
          Finsupp.single_eq_of_ne (Fin.succAbove_ne p j)] using hj
      simp only [heq]
      by_cases hmk : m = k
      · subst hmk; by_cases hvu : v = u <;> simp [hvu, MvPolynomial.coeff_monomial]
      · simp [hmk, Ne.symm hmk]

private lemma coeff_coeff_finSuccEquiv' {R : Type*} [CommRing R] {n : ℕ}
    (p : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) (u : Fin n →₀ ℕ) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv' R p f).coeff k).coeff u =
      f.coeff (u.mapDomain p.succAbove + Finsupp.single p k) := by
  simpa using (coeff_symm_finSuccEquiv' p (MvPolynomial.finSuccEquiv' R p f) u k).symm

private lemma natDegree_finSuccEquiv' {R : Type*} [CommRing R] {n : ℕ}
    (p : Fin (n + 1)) (f : MvPolynomial (Fin (n + 1)) R) :
    (MvPolynomial.finSuccEquiv' R p f).natDegree = f.degreeOf p := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    ext u
    rw [coeff_coeff_finSuccEquiv', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra hne
    have hle := MvPolynomial.le_degreeOf_of_mem_support p (MvPolynomial.mem_support_iff.mpr hne)
    have hup : (u.mapDomain p.succAbove) p = 0 :=
      Finsupp.mapDomain_of_notMem_range u p (by simp [Fin.range_succAbove])
    simp only [Finsupp.add_apply, hup, Finsupp.single_eq_same, zero_add] at hle
    omega
  · rw [MvPolynomial.degreeOf_le_iff]
    intro e he
    let u : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ e (p.succAbove j)
    have hcoeff : ((MvPolynomial.finSuccEquiv' R p f).coeff (e p)).coeff u ≠ 0 := by
      rw [coeff_coeff_finSuccEquiv', ← finSucc_decomp p e]
      exact MvPolynomial.mem_support_iff.mp he
    exact Polynomial.le_natDegree_of_ne_zero fun h ↦ hcoeff (by rw [h]; simp)

private lemma coeff_mvShearPoly {R : Type*} [CommRing R] (m : ℕ)
    (q : MvPolynomial (Fin (m + 1)) R) (e : Fin (m + 2) →₀ ℕ) :
    (mvShearPoly R m q).coeff e =
      if e (Fin.last m).castSucc = e (Fin.last (m + 1)) then
        q.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) ↦ e i.castSucc)
      else 0 := by
  have h := congr_arg (MvPowerSeries.coeff e) (mvShearSeries_toMvPowerSeries m q)
  rw [MvPolynomial.coeff_coe, coeff_mvShearSeries, MvPolynomial.coeff_coe] at h
  exact h.symm

private lemma degreeOf_mvShearPoly_castSucc_le {R : Type*} [CommRing R] (m : ℕ)
    (q : MvPolynomial (Fin (m + 1)) R) (i : Fin (m + 1)) :
    (mvShearPoly R m q).degreeOf i.castSucc ≤ q.degreeOf i := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_mvShearPoly] at he
  split_ifs at he with h
  · simpa using MvPolynomial.le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr he)
  · exact absurd rfl he

private lemma degreeOf_mvShearPoly_last_le {R : Type*} [CommRing R] (m : ℕ)
    (q : MvPolynomial (Fin (m + 1)) R) :
    (mvShearPoly R m q).degreeOf (Fin.last (m + 1)) ≤ q.degreeOf (Fin.last m) := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  rw [MvPolynomial.mem_support_iff, coeff_mvShearPoly] at he
  split_ifs at he with h
  · rw [← h]
    simpa using MvPolynomial.le_degreeOf_of_mem_support (Fin.last m)
      (MvPolynomial.mem_support_iff.mpr he)
  · exact absurd rfl he

private lemma degreeOf_rename_castSucc_last {R : Type*} [CommRing R] (m : ℕ)
    (q : MvPolynomial (Fin (m + 1)) R) :
    (MvPolynomial.rename Fin.castSucc q).degreeOf (Fin.last (m + 1)) = 0 := by
  rw [← Nat.le_zero, MvPolynomial.degreeOf_le_iff]
  intro e he
  obtain ⟨u, rfl, _⟩ := MvPolynomial.coeff_rename_ne_zero Fin.castSucc q e
    (MvPolynomial.mem_support_iff.mp he)
  exact Nat.le_of_eq (Finsupp.mapDomain_of_notMem_range u (Fin.last (m + 1))
    (by rintro ⟨j, hj⟩; exact Fin.castSucc_ne_last j hj))

private lemma degreeOf_X_le {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ] (i j : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).degreeOf j ≤ if i = j then 1 else 0 := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro e he
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at he
  split_ifs at he with h
  · subst h; simp [Finsupp.single_apply]
  · exact absurd rfl he

private lemma degreeOf_one_sub_prod_X_le {R : Type*} [CommRing R] (n : ℕ) (j : Fin n) :
    (1 - ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R)).degreeOf j ≤ 1 := by
  refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.degreeOf_prod_le j Finset.univ _).trans ?_
  calc ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R).degreeOf j
      ≤ ∑ i : Fin n, (if i = j then 1 else 0) :=
        Finset.sum_le_sum fun i _ ↦ degreeOf_X_le i j
    _ = 1 := by simp

private lemma degreeOf_one_sub_prod_X_castSucc_le {R : Type*} [CommRing R] (m : ℕ)
    (j : Fin (m + 2)) :
    (1 - ∏ i : Fin (m + 1), (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 2)) R)).degreeOf j ≤
      if j = Fin.last (m + 1) then 0 else 1 := by
  refine (MvPolynomial.degreeOf_sub_le j _ _).trans (max_le (by simp) ?_)
  refine (MvPolynomial.degreeOf_prod_le j Finset.univ _).trans ?_
  calc ∑ i : Fin (m + 1), (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 2)) R).degreeOf j
      ≤ ∑ i : Fin (m + 1), (if i.castSucc = j then 1 else 0) :=
        Finset.sum_le_sum fun i _ ↦ degreeOf_X_le i.castSucc j
    _ = if j = Fin.last (m + 1) then 0 else 1 := by
        split_ifs with hj
        · subst hj; simp [Fin.castSucc_ne_last]
        · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          simp [(Fin.castSucc_injective _).eq_iff]

private lemma degreeOf_mvBetaStep_castSucc_le {R : Type*} [CommRing R] (m : ℕ)
    {q : MvPolynomial (Fin (m + 1)) R} (hq : ∀ i : Fin (m + 1), q.degreeOf i ≤ m)
    (i : Fin (m + 1)) :
    (mvBetaStep m q).degreeOf i.castSucc ≤ m + 1 := by
  rw [mvBetaStep]
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := degreeOf_one_sub_prod_X_le (R := R) (m + 2) i.castSucc
    have h2 : (MvPolynomial.rename Fin.castSucc q).degreeOf i.castSucc = q.degreeOf i :=
      MvPolynomial.degreeOf_rename_of_injective (Fin.castSucc_injective _) i
    have h3 := hq i
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have hX : (MvPolynomial.X (Fin.last (m + 1)) ^ 2 :
        MvPolynomial (Fin (m + 2)) R).degreeOf i.castSucc = 0 :=
      MvPolynomial.degreeOf_X_pow_of_ne 2 (Fin.castSucc_ne_last i)
    have hprod := degreeOf_one_sub_prod_X_castSucc_le (R := R) m i.castSucc
    rw [ite_eq_right (Fin.castSucc_ne_last i)] at hprod
    have hmul1 : (MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
        (1 - ∏ j : Fin (m + 1), (MvPolynomial.X j.castSucc :
          MvPolynomial (Fin (m + 2)) R))).degreeOf i.castSucc ≤ 1 := by
      have := MvPolynomial.degreeOf_mul_le i.castSucc
        (MvPolynomial.X (Fin.last (m + 1)) ^ 2 : MvPolynomial (Fin (m + 2)) R)
        (1 - ∏ j : Fin (m + 1), MvPolynomial.X j.castSucc)
      omega
    have hsh : (mvShearPoly R m q).degreeOf i.castSucc ≤ m :=
      (degreeOf_mvShearPoly_castSucc_le m q i).trans (hq i)
    omega

private lemma degreeOf_mvBetaStep_last_le {R : Type*} [CommRing R] (m : ℕ)
    {q : MvPolynomial (Fin (m + 1)) R} (hq : ∀ i : Fin (m + 1), q.degreeOf i ≤ m) :
    (mvBetaStep m q).degreeOf (Fin.last (m + 1)) ≤ m + 2 := by
  rw [mvBetaStep]
  refine (MvPolynomial.degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 := degreeOf_one_sub_prod_X_le (R := R) (m + 2) (Fin.last (m + 1))
    have h2 := degreeOf_rename_castSucc_last m q
    omega
  · refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have hX : (MvPolynomial.X (Fin.last (m + 1)) ^ 2 :
        MvPolynomial (Fin (m + 2)) R).degreeOf (Fin.last (m + 1)) ≤ 2 := by
      have hX1 : (MvPolynomial.X (Fin.last (m + 1)) :
          MvPolynomial (Fin (m + 2)) R).degreeOf (Fin.last (m + 1)) ≤ 1 :=
        (degreeOf_X_le _ _).trans (by simp)
      rw [sq]
      exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (add_le_add hX1 hX1)
    have hprod := degreeOf_one_sub_prod_X_castSucc_le (R := R) m (Fin.last (m + 1))
    rw [ite_eq_left rfl] at hprod
    have hmul1 : (MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
        (1 - ∏ j : Fin (m + 1), (MvPolynomial.X j.castSucc :
          MvPolynomial (Fin (m + 2)) R))).degreeOf (Fin.last (m + 1)) ≤ 2 := by
      have := MvPolynomial.degreeOf_mul_le (Fin.last (m + 1))
        (MvPolynomial.X (Fin.last (m + 1)) ^ 2 : MvPolynomial (Fin (m + 2)) R)
        (1 - ∏ j : Fin (m + 1), MvPolynomial.X j.castSucc)
      omega
    have hsh : (mvShearPoly R m q).degreeOf (Fin.last (m + 1)) ≤ m :=
      (degreeOf_mvShearPoly_last_le m q).trans (hq (Fin.last m))
    omega

/-- Degree bound $\deg_{x_i} \alpha_d \le d - 1$ for every variable $i$ (Lemma 3.5). -/
theorem degreeOf_mvAlphaPoly_le (R : Type*) [CommRing R] (d : ℕ) (i : Fin d) :
    (mvAlphaPoly R d).degreeOf i ≤ d - 1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · simp [Subsingleton.elim (mvAlphaPoly R d) 0]
  · induction d with
    | zero => exact Fin.elim0 i
    | succ d ih =>
      cases d with
      | zero => simp
      | succ m =>
        let e := MvPolynomial.finSuccEquiv' R (Fin.last (m + 1))
        let A := e (mvAlphaPoly R (m + 2))
        let B := e (mvBetaStep m (mvAlphaPoly R (m + 1)))
        have hAB : (1 - Polynomial.X) * A = B := by
          have h := congr_arg e (one_sub_X_last_mul_mvAlphaPoly R m)
          simpa [e, A, B, mvBetaStep, mvShearPoly] using h
        obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove (Fin.last (m + 1)) i
        · rw [← natDegree_finSuccEquiv' (Fin.last (m + 1)) (mvAlphaPoly R (m + 2))]
          have hmon : (Polynomial.X - (1 : (MvPolynomial (Fin (m + 1)) R)[X])).Monic := by
            rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C _
          have hA_div : A = -(B.divByMonic (Polynomial.X - 1)) := by
            rw [show B = (Polynomial.X - 1) * (-A) by rw [← hAB]; ring,
              Polynomial.mul_divByMonic_cancel_left (-A) hmon, neg_neg]
          rw [show e (mvAlphaPoly R (m + 2)) = A from rfl, hA_div, Polynomial.natDegree_neg,
            Polynomial.natDegree_divByMonic _ hmon]
          have hntM : Nontrivial (MvPolynomial (Fin (m + 1)) R) :=
            Function.Injective.nontrivial (MvPolynomial.C_injective (Fin (m + 1)) R)
          have hX1 : (Polynomial.X - (1 : (MvPolynomial (Fin (m + 1)) R)[X])).natDegree = 1 := by
            rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C]
          have hB_deg : B.natDegree ≤ m + 2 :=
            (natDegree_finSuccEquiv' _ _).le.trans (degreeOf_mvBetaStep_last_le m ih)
          omega
        · rw [Fin.succAbove_last]
          have hB_coeff (k : ℕ) : (B.coeff k).degreeOf j ≤ m + 1 := by
            rw [MvPolynomial.degreeOf_le_iff]
            intro u hu
            rw [MvPolynomial.mem_support_iff, coeff_coeff_finSuccEquiv', Fin.succAbove_last] at hu
            have hle := MvPolynomial.le_degreeOf_of_mem_support j.castSucc
              (MvPolynomial.mem_support_iff.mpr hu)
            simp only [Finsupp.add_apply,
              Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _),
              Finsupp.single_eq_of_ne (Fin.castSucc_ne_last j), add_zero] at hle
            exact hle.trans (degreeOf_mvBetaStep_castSucc_le m ih j)
          have hA_coeff (k : ℕ) : (A.coeff k).degreeOf j ≤ m + 1 := by
            induction k with
            | zero =>
              have h0 := congr_arg (fun p : (MvPolynomial (Fin (m + 1)) R)[X] ↦ p.coeff 0) hAB
              rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, sub_zero]
                at h0
              rw [h0]
              exact hB_coeff 0
            | succ k ihk =>
              have hstep := congr_arg (fun p : (MvPolynomial (Fin (m + 1)) R)[X] ↦
                p.coeff (k + 1)) hAB
              rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul] at hstep
              rw [eq_add_of_sub_eq hstep]
              exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hB_coeff _) ihk)
          rw [MvPolynomial.degreeOf_le_iff]
          intro u hu
          let u0 : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun r ↦ u r.castSucc
          have hdecomp : u = u0.mapDomain Fin.castSucc +
              Finsupp.single (Fin.last (m + 1)) (u (Fin.last (m + 1))) := by
            simpa [Fin.succAbove_last] using finSucc_decomp (Fin.last (m + 1)) u
          have hu' : ((A.coeff (u (Fin.last (m + 1)))).coeff u0) ≠ 0 := by
            rw [coeff_coeff_finSuccEquiv', Fin.succAbove_last, ← hdecomp]
            exact MvPolynomial.mem_support_iff.mp hu
          simpa [u0] using (MvPolynomial.le_degreeOf_of_mem_support j
            (MvPolynomial.mem_support_iff.mpr hu')).trans (hA_coeff _)

/-- Coefficient of $(x_1 \cdots x_d)^{d - 1}$ in $\alpha_d$ equals $(-1)^{d - 1}$ (Lemma 3.5). -/
theorem coeff_top_mvAlphaPoly (R : Type*) [CommRing R] (d : ℕ) :
    (mvAlphaPoly R d).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin d ↦ d - 1) =
      (-1 : R) ^ (d - 1) := by
  induction d with
  | zero =>
    have hz : (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 ↦ (0 : ℕ)) = 0 := Subsingleton.elim _ _
    simp [hz]
  | succ d ih =>
    cases d with
    | zero =>
      have hz : (Finsupp.equivFunOnFinite.symm fun _ : Fin 1 ↦ (0 : ℕ)) = 0 := by ext; simp
      simp [hz]
    | succ m =>
      let e := MvPolynomial.finSuccEquiv' R (Fin.last (m + 1))
      let A := e (mvAlphaPoly R (m + 2))
      let B := e (mvBetaStep m (mvAlphaPoly R (m + 1)))
      have hAB : (1 - Polynomial.X) * A = B := by
        have h := congr_arg e (one_sub_X_last_mul_mvAlphaPoly R m)
        simpa [e, A, B, mvBetaStep, mvShearPoly] using h
      have hA_deg : A.natDegree ≤ m + 1 :=
        (natDegree_finSuccEquiv' _ _).le.trans
          (degreeOf_mvAlphaPoly_le R (m + 2) (Fin.last (m + 1)))
      have hA_coeff : A.coeff (m + 1) = -B.coeff (m + 2) := by
        have h := congr_arg (fun p : (MvPolynomial (Fin (m + 1)) R)[X] ↦ p.coeff (m + 2)) hAB
        rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_sub] at h
        rw [← h, neg_neg]
      let u1 : Fin (m + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ m + 1
      let e1 : Fin (m + 2) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ m + 1
      let e2 : Fin (m + 2) →₀ ℕ :=
        u1.mapDomain Fin.castSucc + Finsupp.single (Fin.last (m + 1)) (m + 2)
      have he1 : e1 = u1.mapDomain (Fin.last (m + 1)).succAbove +
          Finsupp.single (Fin.last (m + 1)) (m + 1) := by
        simpa [e1, u1, Fin.succAbove_last] using finSucc_decomp (Fin.last (m + 1)) e1
      have htop_eq : (mvAlphaPoly R (m + 2)).coeff e1 =
          -(mvBetaStep m (mvAlphaPoly R (m + 1))).coeff e2 := by
        rw [he1, ← coeff_coeff_finSuccEquiv' (Fin.last (m + 1)) (mvAlphaPoly R (m + 2)) u1 (m + 1)]
        have h1 := congr_arg (fun p : MvPolynomial (Fin (m + 1)) R ↦ p.coeff u1) hA_coeff
        change (A.coeff (m + 1)).coeff u1 = (-B.coeff (m + 2)).coeff u1 at h1
        rw [MvPolynomial.coeff_neg] at h1
        conv_rhs at h1 => rw [coeff_coeff_finSuccEquiv', Fin.succAbove_last]
        exact h1
      have hterm1 : ((1 - ∏ i : Fin (m + 2), MvPolynomial.X i) *
          MvPolynomial.rename Fin.castSucc (mvAlphaPoly R (m + 1))).coeff e2 = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_degreeOf_of_mem_support (Fin.last (m + 1))
          (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg : ((1 - ∏ i : Fin (m + 2), (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) R)) *
            MvPolynomial.rename Fin.castSucc (mvAlphaPoly R (m + 1))).degreeOf
            (Fin.last (m + 1)) ≤ 1 := by
          refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
          rw [degreeOf_rename_castSucc_last, add_zero]
          exact degreeOf_one_sub_prod_X_le (m + 2) (Fin.last (m + 1))
        have he2_last : e2 (Fin.last (m + 1)) = m + 2 := by
          simp [e2, Finsupp.mapDomain_of_notMem_range u1 (Fin.last (m + 1)) (by
            rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha)]
        omega
      have hterm2a : ((MvPolynomial.X (Fin.last (m + 1)) ^ 2 : MvPolynomial (Fin (m + 2)) R) *
          mvShearPoly R m (mvAlphaPoly R (m + 1))).coeff e2 = 0 := by
        by_contra hne
        have hle := MvPolynomial.le_degreeOf_of_mem_support ((0 : Fin (m + 1)).castSucc)
          (MvPolynomial.mem_support_iff.mpr hne)
        have hdeg : ((MvPolynomial.X (Fin.last (m + 1)) ^ 2 : MvPolynomial (Fin (m + 2)) R) *
            mvShearPoly R m (mvAlphaPoly R (m + 1))).degreeOf ((0 : Fin (m + 1)).castSucc) ≤ m := by
          refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
          rw [MvPolynomial.degreeOf_X_pow_of_ne 2 (Fin.castSucc_ne_last 0), zero_add]
          exact (degreeOf_mvShearPoly_castSucc_le m _ 0).trans (degreeOf_mvAlphaPoly_le R (m + 1) 0)
        have he2_0 : e2 ((0 : Fin (m + 1)).castSucc) = m + 1 := by
          rw [show e2 = u1.mapDomain Fin.castSucc + Finsupp.single (Fin.last (m + 1)) (m + 2)
              from rfl,
            Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective _),
            Finsupp.single_eq_of_ne (Fin.castSucc_ne_last 0), add_zero]
          rfl
        omega
      let s0 : Fin (m + 2) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin (m + 1) ↦ 1) 2)
      let m0 : Fin (m + 2) →₀ ℕ :=
        Finsupp.equivFunOnFinite.symm (Fin.snoc (fun _ : Fin (m + 1) ↦ m) m)
      have hs0_eq :
          (MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
              ∏ i : Fin (m + 1), (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 2)) R)) =
            MvPolynomial.monomial s0 1 := by
        have hX (j : Fin (m + 2)) : (MvPolynomial.X j : MvPolynomial (Fin (m + 2)) R) =
            MvPolynomial.monomial (Finsupp.single j 1) 1 := rfl
        have hp : (∏ i : Fin (m + 1), (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 2)) R)) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm
              (Fin.snoc (fun _ : Fin (m + 1) ↦ 1) 0)) 1 := by
          have hprod (s : Finset (Fin (m + 1))) :
              (∏ i ∈ s, (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 2)) R)) =
                MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i.castSucc 1) 1 := by
            classical
            induction s using Finset.induction with
            | empty => simp [MvPolynomial.monomial_zero']
            | @insert a s ha ihs =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ihs, hX,
                MvPolynomial.monomial_mul_monomial, one_mul]
          rw [hprod]
          refine congrArg (fun u ↦ MvPolynomial.monomial u (1 : R)) ?_
          have hsum (s : Finset (Fin (m + 1))) (r : Fin (m + 2)) :
              (∑ i ∈ s, (Finsupp.single i.castSucc 1 : Fin (m + 2) →₀ ℕ)) r =
                ∑ i ∈ s, (if i.castSucc = r then 1 else 0) := by
            classical
            induction s using Finset.induction with
            | empty => simp
            | @insert a s ha ihs =>
              rw [Finset.sum_insert ha, Finsupp.add_apply, ihs, Finsupp.single_apply,
                Finset.sum_insert ha]
          ext r
          refine Fin.lastCases ?_ (fun s ↦ ?_) r
          · simp [hsum, Fin.castSucc_ne_last]
          · simp [hsum, (Fin.castSucc_injective _).eq_iff]
        rw [hp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun u ↦ MvPolynomial.monomial u (1 : R)) ?_
        ext r
        refine Fin.lastCases (by simp [s0]) (fun s ↦ by simp [s0]) r
      have he2_eq : e2 = s0 + m0 := by
        have hlast : (u1.mapDomain Fin.castSucc) (Fin.last (m + 1)) = 0 :=
          Finsupp.mapDomain_of_notMem_range u1 (Fin.last (m + 1)) (by
            rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha)
        ext r
        refine Fin.lastCases ?_ (fun s ↦ ?_) r
        · simp [e2, s0, m0, hlast]; omega
        · have hs : (u1.mapDomain Fin.castSucc) s.castSucc = u1 s :=
            Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective (m + 1)) u1 s
          simp [e2, u1, s0, m0, hs]; omega
      have hterm2b :
          ((MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
              ∏ i : Fin (m + 1), (MvPolynomial.X i.castSucc : MvPolynomial (Fin (m + 2)) R)) *
              mvShearPoly R m (mvAlphaPoly R (m + 1))).coeff e2 = (-1 : R) ^ m := by
        rw [hs0_eq, he2_eq, MvPolynomial.coeff_monomial_mul, one_mul, coeff_mvShearPoly]
        rw [ite_eq_left (by simp [m0])]
        have hm0' : (Finsupp.equivFunOnFinite.symm fun i : Fin (m + 1) ↦ m0 i.castSucc) =
            Finsupp.equivFunOnFinite.symm (fun _ : Fin (m + 1) ↦ m + 1 - 1) := by
          ext i; simp [m0]
        rw [hm0', ih]
        simp
      have hbeta : (mvBetaStep m (mvAlphaPoly R (m + 1))).coeff e2 = (-1 : R) ^ m := by
        rw [mvBetaStep, MvPolynomial.coeff_sub, hterm1, zero_sub]
        have hrew :
            MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
                (1 - ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) *
                mvShearPoly R m (mvAlphaPoly R (m + 1)) =
              MvPolynomial.X (Fin.last (m + 1)) ^ 2 * mvShearPoly R m (mvAlphaPoly R (m + 1)) -
                (MvPolynomial.X (Fin.last (m + 1)) ^ 2 *
                  ∏ i : Fin (m + 1), MvPolynomial.X i.castSucc) *
                  mvShearPoly R m (mvAlphaPoly R (m + 1)) := by ring
        rw [hrew, MvPolynomial.coeff_sub, hterm2a, hterm2b, zero_sub, neg_neg]
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      change (mvAlphaPoly R (m + 2)).coeff e1 = (-1 : R) ^ (m + 1)
      rw [htop_eq, hbeta, pow_succ']
      ring

/-- Exact degree $\deg_{x_i} \alpha_d = d - 1$ over a nontrivial commutative ring (Lemma 3.5). -/
theorem degreeOf_mvAlphaPoly (R : Type*) [CommRing R] [Nontrivial R] (d : ℕ) (i : Fin d) :
    (mvAlphaPoly R d).degreeOf i = d - 1 := by
  refine le_antisymm (degreeOf_mvAlphaPoly_le R d i) ?_
  let e_top : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ d - 1
  have hne : (mvAlphaPoly R d).coeff e_top ≠ 0 := by
    rw [coeff_top_mvAlphaPoly]
    exact (isUnit_one.neg.pow (d - 1)).ne_zero
  simpa [e_top] using
    MvPolynomial.le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hne)

/-! ### Univariate specialization `alphaPoly` and Theorem 3.3 (`thm:Aq:denom`) -/

/-- The univariate numerator polynomial $\alpha_d(q) = \alpha_d(q, \dots, q) \in R[X]$. -/
noncomputable def alphaPoly (R : Type*) [CommRing R] (d : ℕ) : R[X] :=
  MvPolynomial.aeval (fun _ : Fin d ↦ Polynomial.X) (mvAlphaPoly R d)

/-- Unfolding of `alphaPoly`. -/
theorem alphaPoly_def (R : Type*) [CommRing R] (d : ℕ) :
    alphaPoly R d = MvPolynomial.aeval (fun _ : Fin d ↦ Polynomial.X) (mvAlphaPoly R d) := by
  unfold alphaPoly; rfl

/-- Mapping coefficients along a ring homomorphism `f : R →+* S` preserves `alphaPoly`. -/
@[simp, grind =]
theorem map_alphaPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ) :
    (alphaPoly R d).map f = alphaPoly S d := by
  rw [alphaPoly_def, alphaPoly_def, ← map_mvAlphaPoly f d]
  induction mvAlphaPoly R d using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.map_X, Polynomial.map_mul,
      MvPolynomial.aeval_X, Polynomial.map_X, hp]

/-- **Theorem 3.3** (`thm:Aq:denom`, rational identity):
$(q; q)_d A_d(q) = \alpha_d(q)$ in `PowerSeries R`. -/
theorem polyQPochhammer_mul_stepSeries (R : Type*) [CommRing R] (d : ℕ) :
    (QAnalogue.polyQPochhammer R d : PowerSeries R) * stepSeries R d =
      (alphaPoly R d : PowerSeries R) := by
  have h := congr_arg (mvDiagEval d) (mvPrefixProd_mul_mvStepSeries R d)
  rw [map_mul, mvDiagEval_mvPrefixProd, mvDiagEval_mvStepSeries, mvDiagEval_toMvPowerSeries] at h
  exact h

private lemma coeff_aeval_X {R : Type*} [CommRing R] (d : ℕ)
    (p : MvPolynomial (Fin d) R) (n : ℕ) :
    (MvPolynomial.aeval (fun _ : Fin d ↦ (Polynomial.X : R[X])) p).coeff n =
      ∑ e ∈ p.support, if ∑ i : Fin d, e i = n then p.coeff e else 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Polynomial.lcoeff_apply, MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finset.prod_pow_eq_pow_sum, Polynomial.coeff_C_mul_X_pow, eq_comm]

/-- Constant term $\alpha_d(0) = 1$ (Theorem 3.3). -/
@[simp, grind =]
theorem constantCoeff_alphaPoly (R : Type*) [CommRing R] (d : ℕ) :
    (alphaPoly R d).coeff 0 = 1 := by
  rw [alphaPoly_def, coeff_aeval_X]
  have hiff (e : Fin d →₀ ℕ) : (∑ i : Fin d, e i = 0) ↔ e = 0 := by
    simp [Finset.sum_eq_zero_iff, Finsupp.ext_iff]
  have h0 :
      (∑ e ∈ (mvAlphaPoly R d).support,
          if ∑ i : Fin d, e i = 0 then (mvAlphaPoly R d).coeff e else 0) =
        (mvAlphaPoly R d).coeff 0 := by
    simp_rw [Finset.sum_congr rfl fun e _ ↦ if_congr (hiff e) rfl rfl]
    by_cases hm : (0 : Fin d →₀ ℕ) ∈ (mvAlphaPoly R d).support
    · rw [Finset.sum_eq_single 0 (fun e _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hm h),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero (fun e he ↦ ite_eq_right (by intro h; subst h; exact hm he)),
        MvPolynomial.notMem_support_iff.mp hm]
  rw [h0, ← MvPolynomial.constantCoeff_eq, constantCoeff_mvAlphaPoly]

/-- Vanishing of coefficients of $\alpha_d(q)$ above degree $(d - 1) d$ (Theorem 3.3). -/
theorem coeff_alphaPoly_eq_zero_of_lt (R : Type*) [CommRing R] (d : ℕ) {n : ℕ}
    (hn : (d - 1) * d < n) : (alphaPoly R d).coeff n = 0 := by
  rw [alphaPoly_def, coeff_aeval_X, Finset.sum_eq_zero]
  intro e he
  have hsum : ∑ i : Fin d, e i ≤ (d - 1) * d := by
    calc ∑ i : Fin d, e i
        ≤ ∑ _ : Fin d, (d - 1) := Finset.sum_le_sum fun i _ ↦
          (MvPolynomial.le_degreeOf_of_mem_support i he).trans (degreeOf_mvAlphaPoly_le R d i)
      _ = (d - 1) * d := by simp [mul_comm]
  exact ite_eq_right (by omega)

/-- Coefficient of $q^{(d - 1) d}$ in $\alpha_d(q)$ equals $(-1)^{d - 1}$ (Theorem 3.3). -/
theorem coeff_top_alphaPoly (R : Type*) [CommRing R] (d : ℕ) :
    (alphaPoly R d).coeff ((d - 1) * d) = (-1 : R) ^ (d - 1) := by
  rw [alphaPoly_def, coeff_aeval_X]
  let e_top : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ d - 1
  have heq (e : Fin d →₀ ℕ) (he : e ∈ (mvAlphaPoly R d).support) :
      (∑ i : Fin d, e i = (d - 1) * d) ↔ e = e_top := by
    have hle : ∀ i : Fin d, e i ≤ d - 1 := fun i ↦
      (MvPolynomial.le_degreeOf_of_mem_support i he).trans (degreeOf_mvAlphaPoly_le R d i)
    rw [show (d - 1) * d = ∑ _ : Fin d, (d - 1) by simp [mul_comm],
      Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)]
    simp [e_top, Finsupp.ext_iff]
  have hcongr :
      (∑ e ∈ (mvAlphaPoly R d).support,
          if ∑ i : Fin d, e i = (d - 1) * d then (mvAlphaPoly R d).coeff e else 0) =
        ∑ e ∈ (mvAlphaPoly R d).support,
          if e = e_top then (mvAlphaPoly R d).coeff e else 0 :=
    Finset.sum_congr rfl fun e he ↦ if_congr (heq e he) rfl rfl
  rw [hcongr]
  by_cases hm : e_top ∈ (mvAlphaPoly R d).support
  · rw [Finset.sum_eq_single e_top (fun e _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hm h),
      ite_eq_left rfl, coeff_top_mvAlphaPoly]
  · rw [Finset.sum_eq_zero (fun e he ↦ ite_eq_right (by intro h; subst h; exact hm he)),
      (MvPolynomial.notMem_support_iff.mp hm).symm, coeff_top_mvAlphaPoly]

/-- Exact degree $\deg \alpha_d = (d - 1) d$ over any nontrivial commutative ring (Theorem 3.3). -/
@[simp, grind =]
theorem natDegree_alphaPoly (R : Type*) [CommRing R] [Nontrivial R] (d : ℕ) :
    (alphaPoly R d).natDegree = (d - 1) * d := by
  refine le_antisymm
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ coeff_alphaPoly_eq_zero_of_lt R d hn)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_top_alphaPoly]
  exact (isUnit_one.neg.pow (d - 1)).ne_zero

/-- Leading coefficient of $\alpha_d(q)$ equals $(-1)^{d - 1}$ (Theorem 3.3). -/
theorem leadingCoeff_alphaPoly_eq (R : Type*) [CommRing R] (d : ℕ) :
    (alphaPoly R d).leadingCoeff = (-1 : R) ^ (d - 1) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [Polynomial.leadingCoeff, natDegree_alphaPoly, coeff_top_alphaPoly]

/-! ### Explicit Section 3 and Section 6 formulas for $d = 0, 1, 2, 3, 4$ -/

private lemma mvAlphaPoly_two_eq (R : Type*) [CommRing R] :
    mvAlphaPoly R 2 = 1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1 := by
  refine mvAlphaPoly_eq_of_one_sub_X_last_mul ?_
  rw [mvBetaStep, mvAlphaPoly_one, map_one, map_one, mul_one, mul_one,
    Fin.prod_univ_two, Fin.prod_univ_one]
  change (1 - MvPolynomial.X 1) * (1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) =
    (1 - MvPolynomial.X 0 * MvPolynomial.X 1) - MvPolynomial.X 1 ^ 2 * (1 - MvPolynomial.X 0)
  ring

private lemma mvAlphaPoly_three_eq (R : Type*) [CommRing R] :
    mvAlphaPoly R 3 =
      (1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 2 * (1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
          (1 - MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 * (1 - MvPolynomial.X 0) *
          (1 - MvPolynomial.X 0 * MvPolynomial.X 1) := by
  refine mvAlphaPoly_eq_of_one_sub_X_last_mul ?_
  rw [mvBetaStep, mvAlphaPoly_two_eq]
  rw [Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [map_sub, map_add, map_one, map_mul, MvPolynomial.rename_X, mvShearPoly_X]
  change (1 - (MvPolynomial.X 2 : MvPolynomial (Fin 3) R)) *
      ((1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 2 * (1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
          (1 - MvPolynomial.X 0 * MvPolynomial.X 1) +
        MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 * (1 - MvPolynomial.X 0) *
          (1 - MvPolynomial.X 0 * MvPolynomial.X 1)) =
    (1 - MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) *
        (1 + MvPolynomial.X 1 - MvPolynomial.X 0 * MvPolynomial.X 1) -
      MvPolynomial.X 2 ^ 2 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) *
        (1 + MvPolynomial.X 1 * MvPolynomial.X 2 -
          MvPolynomial.X 0 * (MvPolynomial.X 1 * MvPolynomial.X 2))
  ring

/-- $\alpha_0(q) = 1$. -/
@[simp, grind =]
theorem alphaPoly_zero (R : Type*) [CommRing R] : alphaPoly R 0 = 1 := by
  rw [alphaPoly_def, mvAlphaPoly_zero, map_one]

/-- $\alpha_1(q) = 1$. -/
@[simp, grind =]
theorem alphaPoly_one (R : Type*) [CommRing R] : alphaPoly R 1 = 1 := by
  rw [alphaPoly_def, mvAlphaPoly_one, map_one]

/-- $\alpha_2(q) = 1 + q - q^2$. -/
theorem alphaPoly_two (R : Type*) [CommRing R] :
    alphaPoly R 2 = 1 + Polynomial.X - Polynomial.X ^ 2 := by
  rw [alphaPoly_def, mvAlphaPoly_two_eq]
  simp only [map_sub, map_add, map_one, map_mul, MvPolynomial.aeval_X]
  ring

/-- $\alpha_3(q) = 1 + 2 q - q^3 - 2 q^4 + q^6$. -/
theorem alphaPoly_three (R : Type*) [CommRing R] :
    alphaPoly R 3 =
      1 + 2 * Polynomial.X - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 + Polynomial.X ^ 6 := by
  rw [alphaPoly_def, mvAlphaPoly_three_eq]
  simp only [map_add, map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X]
  ring

/-- Factored form of $\alpha_4(q)$ (Section 3, line 434; Section 6, line 1162). -/
theorem alphaPoly_four_factor (R : Type*) [CommRing R] :
    alphaPoly R 4 =
      (1 + Polynomial.X - Polynomial.X ^ 4) *
        (1 + 2 * Polynomial.X - 2 * Polynomial.X ^ 4 - Polynomial.X ^ 5 + Polynomial.X ^ 8) := by
  have hmon : (Polynomial.X - (1 : R[X])).Monic := by
    rw [← Polynomial.C_1]; exact Polynomial.monic_X_sub_C _
  let ev : MvPolynomial (Fin 4) R →ₐ[R] R[X] := MvPolynomial.aeval (fun _ ↦ Polynomial.X)
  have h1 := congr_arg ev (one_sub_X_last_mul_mvAlphaPoly R 2)
  have hlin : ev (MvPolynomial.rename Fin.castSucc (mvAlphaPoly R 3)) = alphaPoly R 3 := by
    rw [alphaPoly_def]
    have hcomp : ev.comp (MvPolynomial.rename (R := R) Fin.castSucc) =
        MvPolynomial.aeval (fun _ : Fin 3 ↦ (Polynomial.X : R[X])) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [ev]
    exact DFunLike.congr_fun hcomp (mvAlphaPoly R 3)
  have hsh :
      ev (mvShearPoly R 2 (mvAlphaPoly R 3)) =
        1 + Polynomial.X + Polynomial.X ^ 3 - 2 * Polynomial.X ^ 4 -
          Polynomial.X ^ 7 + Polynomial.X ^ 8 := by
    have hcomp : ev.comp (mvShearPoly R 2) =
        MvPolynomial.aeval (fun i : Fin 3 ↦
          if i = Fin.last 2 then (Polynomial.X : R[X]) ^ 2 else Polynomial.X) := by
      apply MvPolynomial.algHom_ext; intro i
      dsimp; rw [mvShearPoly_X]
      fin_cases i <;> simp [ev, sq]
    have hcomp' := DFunLike.congr_fun hcomp (mvAlphaPoly R 3)
    dsimp only [AlgHom.coe_comp, Function.comp_apply] at hcomp'
    rw [hcomp', mvAlphaPoly_three_eq]
    simp only [map_add, map_sub, map_one, map_mul, map_pow, MvPolynomial.aeval_X]
    have h0 : (0 : Fin 3) ≠ Fin.last 2 := by decide
    have h1' : (1 : Fin 3) ≠ Fin.last 2 := by decide
    have h2' : (2 : Fin 3) = Fin.last 2 := rfl
    simp only [h0, h1', h2', ↓reduceIte]
    ring
  simp only [map_mul, map_sub, map_one, map_pow, map_prod, ev, MvPolynomial.aeval_X,
    Finset.prod_const, Finset.card_fin] at h1
  change (1 - Polynomial.X) * alphaPoly R 4 =
    (1 - Polynomial.X ^ 4) * ev (MvPolynomial.rename Fin.castSucc (mvAlphaPoly R 3)) -
      Polynomial.X ^ 2 * (1 - Polynomial.X ^ 3) * ev (mvShearPoly R 2 (mvAlphaPoly R 3)) at h1
  have hmul : (Polynomial.X - (1 : R[X])) * alphaPoly R 4 =
      (Polynomial.X - 1) * ((1 + Polynomial.X - Polynomial.X ^ 4) *
        (1 + 2 * Polynomial.X - 2 * Polynomial.X ^ 4 -
          Polynomial.X ^ 5 + Polynomial.X ^ 8)) := by
    have h1' : (1 - Polynomial.X) * alphaPoly R 4 = (1 - Polynomial.X) *
        ((1 + Polynomial.X - Polynomial.X ^ 4) *
          (1 + 2 * Polynomial.X - 2 * Polynomial.X ^ 4 -
            Polynomial.X ^ 5 + Polynomial.X ^ 8)) := by
      rw [h1, hlin, hsh, alphaPoly_three]
      ring
    calc (Polynomial.X - (1 : R[X])) * alphaPoly R 4
        = -((1 - Polynomial.X) * alphaPoly R 4) := by ring
      _ = -((1 - Polynomial.X) * ((1 + Polynomial.X - Polynomial.X ^ 4) *
            (1 + 2 * Polynomial.X - 2 * Polynomial.X ^ 4 -
              Polynomial.X ^ 5 + Polynomial.X ^ 8))) := by rw [h1']
      _ = _ := by ring
  exact hmon.isRegular.left hmul

/-- Expanded form of $\alpha_4(q)$. -/
theorem alphaPoly_four (R : Type*) [CommRing R] :
    alphaPoly R 4 =
      1 + 3 * Polynomial.X + 2 * Polynomial.X ^ 2 - 3 * Polynomial.X ^ 4 - 5 * Polynomial.X ^ 5 -
        Polynomial.X ^ 6 + 3 * Polynomial.X ^ 8 + 2 * Polynomial.X ^ 9 - Polynomial.X ^ 12 := by
  rw [alphaPoly_four_factor]; ring

/-- Explicit rational generating function $A_1(q) = 1 / (1 - q)$ (Section 3, line 428). -/
theorem stepSeries_one (R : Type*) [CommRing R] :
    (1 - PowerSeries.X : PowerSeries R) * stepSeries R 1 = 1 := by
  have h := polyQPochhammer_mul_stepSeries R 1
  rwa [QAnalogue.polyQPochhammer_one, alphaPoly_one, Polynomial.coe_one, Polynomial.coe_sub,
    Polynomial.coe_one, Polynomial.coe_X] at h

/-- Explicit rational generating function $(q; q)_2 A_2(q) = 1 + q - q^2$ (line 431). -/
theorem stepSeries_two (R : Type*) [CommRing R] :
    (QAnalogue.polyQPochhammer R 2 : PowerSeries R) * stepSeries R 2 =
      1 + PowerSeries.X - PowerSeries.X ^ 2 := by
  rw [polyQPochhammer_mul_stepSeries R 2, alphaPoly_two]
  simp

/-- Factored denominator form $((1 - q)^2 (1 + q)) A_2(q) = 1 + q - q^2$ (line 431). -/
theorem stepSeries_two_factored (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) : PowerSeries R) * stepSeries R 2 =
      1 + PowerSeries.X - PowerSeries.X ^ 2 := by
  have hp : (QAnalogue.polyQPochhammer R 2 : PowerSeries R) =
      (1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) := by
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range,
      Finset.prod_range_succ, Finset.prod_range_one]
    simp; ring
  rw [← hp, stepSeries_two]

/-- Explicit rational generating function
$(q; q)_3 A_3(q) = 1 + 2 q - q^3 - 2 q^4 + q^6$ (line 432). -/
theorem stepSeries_three (R : Type*) [CommRing R] :
    (QAnalogue.polyQPochhammer R 3 : PowerSeries R) * stepSeries R 3 =
      1 + 2 * PowerSeries.X - PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 6 := by
  rw [polyQPochhammer_mul_stepSeries R 3, alphaPoly_three,
    ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Factored denominator form
$((1 - q)^3 (1 + q) (1 + q + q^2)) A_3(q) = 1 + 2 q - q^3 - 2 q^4 + q^6$ (line 432). -/
theorem stepSeries_three_factored (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries R) * stepSeries R 3 =
      1 + 2 * PowerSeries.X - PowerSeries.X ^ 3 - 2 * PowerSeries.X ^ 4 + PowerSeries.X ^ 6 := by
  have hp : (QAnalogue.polyQPochhammer R 3 : PowerSeries R) =
      (1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) := by
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
    simp; ring
  rw [← hp, stepSeries_three]

/-- Explicit rational generating function
$(q; q)_4 A_4(q) = (1 + q - q^4) (1 + 2 q - 2 q^4 - q^5 + q^8)$ (line 434). -/
theorem stepSeries_four (R : Type*) [CommRing R] :
    (QAnalogue.polyQPochhammer R 4 : PowerSeries R) * stepSeries R 4 =
      (1 + PowerSeries.X - PowerSeries.X ^ 4) *
        (1 + 2 * PowerSeries.X - 2 * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 5 + PowerSeries.X ^ 8) := by
  rw [polyQPochhammer_mul_stepSeries R 4, alphaPoly_four_factor,
    ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

/-- Factored denominator form of $A_4(q)$ (Section 3, line 434). -/
theorem stepSeries_four_factored (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2) : PowerSeries R) *
        stepSeries R 4 =
      (1 + PowerSeries.X - PowerSeries.X ^ 4) *
        (1 + 2 * PowerSeries.X - 2 * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 5 + PowerSeries.X ^ 8) := by
  have hp : (QAnalogue.polyQPochhammer R 4 : PowerSeries R) =
      (1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
        (1 + PowerSeries.X + PowerSeries.X ^ 2) * (1 + PowerSeries.X ^ 2) := by
    rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_range,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
    simp; ring
  rw [← hp, stepSeries_four]

end Papers.arxiv_2507_19047
