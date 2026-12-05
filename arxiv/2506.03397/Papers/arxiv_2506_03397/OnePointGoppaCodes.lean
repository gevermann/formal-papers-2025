module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Nourozi, "Reinforcement Learning
   Enhanced Greedy Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$", arXiv:2506.03397
   (v1), https://arxiv.org/abs/2506.03397. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2506_03397.GoppaCodes
public import TauCeti.InformationTheory.Coding.GaloisDual.Basic

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Different.Tame
import TauCeti.FieldTheory.FunctionField.Differential.Residue
import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.CoefficientField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# One-Point Goppa Codes, Canonical Duality, and Self-Orthogonality on $\mathcal{X}$

This module continues Section 3 of Vahid Nourozi, *"Reinforcement Learning Enhanced Greedy
Decoding for Quantum Stabilizer Codes over $\mathbb{F}_q$"* (`arXiv:2506.03397v1`), establishing:

1. **Lemma 3.2 (`\label{2.12}`)**: For $t = x^{q^2} - x$ on $\mathcal{X} : y^q + y = x^{q - 1}$
   with $(q : K) = 0$ and $|\iota| = q^3$ pairwise distinct rational evaluation places $P_i \neq
   P_\infty$ satisfying $1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$ (equivalently $x(P_i)^{q^2} =
   x(P_i)$), the pole divisor is $(t)_\infty = q^3 P_\infty$, the principal divisor is
   $\mathrm{div}(t) = D - q^3 P_\infty$, every local residue of $t^{-1} dx$ at $P_i$ equals $-1$,
   and the Euclidean dual of the one-point code $C_r = C_{\mathcal{L}}(D, r P_\infty)$ is
   $C_r^\perp = C_{q^3 + q^2 - 3q - r}$ (together with the cardinality-1 discrepancy witness
   `IsSubHermitianCoordinates.euclideanDual_subHermitianOnePointCode_ne_of_card_eq_one`).
2. **Proposition 3.3 (`\label{prop:kr}`)**: The five-regime dimension formula for $k_r = \dim_K
   C_r$ across $r < 0$, $0 \le r \le q^2 - 3q$, $q^2 - 3q < r < q^3$, $q^3 \le r \le q^3 + q^2 -
   3q$, and $r > q^3 + q^2 - 3q$.
3. **Theorem 3.5 (`\label{thm:selfOrthogonal}`)**: Euclidean self-orthogonality $C_r \le C_r^\perp$
   whenever $2r \le q^3 + q^2 - 3q$ (and in particular for all $r \le q^2 + q - 3$), together with
   $q$-power Frobenius Hermitian self-orthogonality
   $C_r \le \mathrm{RingEquiv.galoisDual}\,\sigma\,C_r$ whenever $(q + 1)r \le q^3 + q^2 - 3q$.
4. **Unconditional existence of $q^3$ evaluation places over algebraically closed fields**: Over
   any algebraically closed field $K$ with $(q : K) = 0$ (e.g. `AlgebraicClosure (ZMod 3)` for
   $q = 3$), $\mathcal{X} : y^q + y = x^{q - 1}$ possesses $q^3$ pairwise distinct rational places
   $P : \mathrm{Fin}(q^3) \to \mathrm{Place}\,K\,F$ outside $P_\infty$ at which $x^{q^2} - x$
   vanishes to order $1$.

Affine point counts over $\mathbb{F}_{q^2}$, place-level finite-field obstructions, and
genuine-carrier Section 3/4 refutations live in `Papers.«arxiv-2506.03397».SubHermitianRefutations`.
-/

public section

open Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField WithZero

namespace Papers.arxiv_2506_03397

/-! ### Part 1: One-point Goppa codes and canonical-differential duality -/

namespace IsSubHermitianCoordinates
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
include h

/-- The one-point functional Goppa code $C_r = C_{\mathcal{L}}(D, r P_\infty)$ on the curve
$\mathcal{X} : y^q + y = x^{q - 1}$ evaluated at rational places
$P : \iota \to \mathrm{Place}\,K\,F$ avoiding $P_\infty$. -/
noncomputable def subHermitianOnePointCode (hq : 2 ≤ q) {ι : Type*} {P : ι → Place K F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) (r : ℤ) :
    LinearCode K ι :=
  Divisor.goppaEvalCode hP (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r)

/-- Definitional formula for `subHermitianOnePointCode`. -/
theorem subHermitianOnePointCode_def (hq : 2 ≤ q) {ι : Type*} {P : ι → Place K F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) (r : ℤ) :
    h.subHermitianOnePointCode hq hP hPne r =
      Divisor.goppaEvalCode hP (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r) := (rfl)

/-- The one-point differential Goppa code $C_\Omega(D, r P_\infty)$ on $\mathcal{X}$. -/
noncomputable def subHermitianOnePointDiffCode (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    (P : ι → Place K F) (r : ℤ) : LinearCode K ι :=
  Divisor.goppaDiffCode P (r • WeilDivisor.ofPoint (h.inftyPlace hq))

/-- Monotonicity of the one-point Goppa codes: $r_1 \le r_2 \implies C_{r_1} \le C_{r_2}$. -/
theorem subHermitianOnePointCode_mono (hq : 2 ≤ q) {ι : Type*} {P : ι → Place K F}
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) {r₁ r₂ : ℤ}
    (hr : r₁ ≤ r₂) :
    h.subHermitianOnePointCode hq hP hPne r₁ ≤ h.subHermitianOnePointCode hq hP hPne r₂ := by
  rintro c hc; rw [subHermitianOnePointCode_def, Divisor.mem_goppaEvalCode_iff] at hc ⊢
  obtain ⟨f, rfl⟩ := hc
  have hle : r₁ • WeilDivisor.ofPoint (h.inftyPlace hq) ≤
      r₂ • WeilDivisor.ofPoint (h.inftyPlace hq) :=
    zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) hr
  exact ⟨⟨f.1, riemannRochSpace_mono hle f.2⟩,
    funext fun _ ↦ by simp only [Divisor.goppaEvalLinearMap_apply]⟩

/-- Euclidean duality for the one-point Goppa codes on $\mathcal{X}$:
$C_\Omega(D, r P_\infty) = C_r^\perp$. -/
theorem subHermitianOnePointDiffCode_eq_euclideanDual (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace hq) (r : ℤ) :
    h.subHermitianOnePointDiffCode hq P r =
      Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) :=
  Divisor.goppaDiffCode_eq_euclideanDual_goppaEvalCode (h.isFunctionField hq)
    (h.isIntegrallyClosedIn hq) hPinj hP (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r)

/-- Designed minimum Hamming distance bound for $C_r = C_{\mathcal{L}}(D, r P_\infty)$:
$|\iota| - r \le d(C_r)$ whenever $C_r \neq \perp$. -/
theorem sub_le_hammingMinDist_subHermitianOnePointCode [DecidableEq K] (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) (r : ℤ)
    (hne : h.subHermitianOnePointCode hq hP hPne r ≠ ⊥) :
    (Fintype.card ι : ℤ) - r ≤
      (Set.hammingMinDist (h.subHermitianOnePointCode hq hP hPne r : Set (ι → K)) : ℤ) := by
  have hbound := Divisor.sub_degree_le_hammingMinDist_goppaEvalCode (h.isFunctionField hq) hPinj hP
    (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r) hne
  rwa [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
    Nat.cast_one, mul_one] at hbound

/-- Because $x$ is transcendental over $K$ and $q \ge 2$, the element $t = x^{q^2} - x$ is
nonzero in $F$. -/
theorem x_pow_sq_sub_x_ne_zero (hq : 2 ≤ q) : x ^ (q ^ 2) - x ≠ 0 := by
  intro h0
  have hdeg : (X ^ (q ^ 2) - X : K[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (by nlinarith : 1 < q ^ 2)
  exact h.transcendental_x ⟨X ^ (q ^ 2) - X, hdeg, by simpa using h0⟩

/-- The unit $t = x^{q^2} - x \in F^\times$ on $\mathcal{X} : y^q + y = x^{q - 1}$. -/
noncomputable def xPowSqSubXUnit (hq : 2 ≤ q) : Fˣ :=
  Units.mk0 (x ^ (q ^ 2) - x) (h.x_pow_sq_sub_x_ne_zero hq)

/-- Coercion of `xPowSqSubXUnit` to $F$. -/
@[simp, grind =]
theorem coe_xPowSqSubXUnit (hq : 2 ≤ q) :
    (h.xPowSqSubXUnit hq : F) = x ^ (q ^ 2) - x := (rfl)

/-- Order of $x^{q^2} - x$ at $P_\infty$: $\mathrm{ord}_{P_\infty}(x^{q^2} - x) = -q^3$. -/
@[simp, grind =]
theorem ord_inftyPlace_x_pow_sq_sub_x (hq : 2 ≤ q) :
    (h.inftyPlace hq).ord (x ^ (q ^ 2) - x) = -((q ^ 3 : ℕ) : ℤ) := by
  have hx0 : x ≠ 0 := h.transcendental_x.ne_zero
  have hpow0 : x ^ (q ^ 2) ≠ 0 := pow_ne_zero _ hx0
  have hneg0 : -x ≠ 0 := neg_ne_zero.mpr hx0
  have hlt : (h.inftyPlace hq).ord (x ^ (q ^ 2)) < (h.inftyPlace hq).ord (-x) := by
    rw [(h.inftyPlace hq).ord_pow, (h.inftyPlace hq).ord_neg, h.ord_inftyPlace_x hq]
    have hq2 : (1 : ℤ) < (q ^ 2 : ℕ) := by exact_mod_cast (by nlinarith : 1 < q ^ 2)
    have hq0 : (0 : ℤ) < q := by omega
    nlinarith
  rw [sub_eq_add_neg, (h.inftyPlace hq).ord_add_eq_min_of_ord_ne hpow0 hneg0 hlt.ne,
    min_eq_left hlt.le, (h.inftyPlace hq).ord_pow, h.ord_inftyPlace_x hq]
  push_cast; ring

/-- Outside $P_\infty$, $x^{q^2} - x$ is regular ($\mathrm{ord}_Q(x^{q^2} - x) \ge 0$). -/
theorem ord_x_pow_sq_sub_x_nonneg_of_ne_inftyPlace (hq : 2 ≤ q) {Q : Place K F}
    (hQ : Q ≠ h.inftyPlace hq) :
    0 ≤ Q.ord (x ^ (q ^ 2) - x) := by
  have hxQ : x ∈ Q.integers :=
    Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQ)
  exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem (pow_mem hxQ (q ^ 2)) hxQ)

/-- **Pole divisor of $t = x^{q^2} - x$**: $(x^{q^2} - x)_\infty = q^3 P_\infty$. -/
theorem poles_xPowSqSubXUnit (hq : 2 ≤ q) :
    Divisor.poles (h.isFunctionField hq) (h.xPowSqSubXUnit hq) =
      ((q ^ 3 : ℕ) : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq) :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (h.isFunctionField hq)
    (by simp)
    (fun _ hQ ↦ by simp [h.ord_x_pow_sq_sub_x_nonneg_of_ne_inftyPlace hq hQ])

/-- At a rational place $Q \neq P_\infty$, $1 \le \mathrm{ord}_Q(x^{q^2} - x)$ if and only if the
evaluated $x$-coordinate $a = x(Q) \in K$ satisfies $a^{q^2} = a$. -/
theorem one_le_ord_x_pow_sq_sub_x_iff_evalAtRational_pow_eq (hq : 2 ≤ q) {Q : Place K F}
    (hQ : Q.degree = 1) (hQne : Q ≠ h.inftyPlace hq) :
    1 ≤ Q.ord (x ^ (q ^ 2) - x) ↔
      (Q.evalAtRational hQ ⟨x, Q.mem_integers_iff_ord_nonneg.mpr
        (h.ord_x_nonneg_of_ne_inftyPlace hq hQne)⟩) ^ (q ^ 2) =
      Q.evalAtRational hQ ⟨x, Q.mem_integers_iff_ord_nonneg.mpr
        (h.ord_x_nonneg_of_ne_inftyPlace hq hQne)⟩ := by
  set xInt : Q.integers :=
    ⟨x, Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQne)⟩
  have heval := Q.evalAtRational_eq_zero_iff_valuation_lt_one hQ (xInt ^ (q ^ 2) - xInt)
  rw [map_sub, map_pow, sub_eq_zero] at heval
  have hcoe : ((xInt ^ (q ^ 2) - xInt : Q.integers) : F) = x ^ (q ^ 2) - x := rfl
  rw [heval, hcoe, Q.valuation_lt_one_iff_ord_pos (h.x_pow_sq_sub_x_ne_zero hq)]
  omega

/-- When $|\iota| = q^3$ pairwise distinct rational places $P_i$ satisfy
$1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$, the zero divisor of $t = x^{q^2} - x$ is precisely the
evaluation divisor $D = \sum_i P_i$, and $\mathrm{div}(x^{q^2} - x) = D - |\iota| P_\infty$. -/
theorem zeros_and_principal_xPowSqSubXUnit (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hcard : Fintype.card ι = q ^ 3)
    (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) :
    Divisor.zeros (h.isFunctionField hq) (h.xPowSqSubXUnit hq) = Divisor.goppaEvalDivisor P ∧
      Divisor.principal (h.isFunctionField hq) (h.xPowSqSubXUnit hq) =
        Divisor.goppaEvalDivisor P -
          (Fintype.card ι : ℤ) • WeilDivisor.ofPoint (h.inftyPlace hq) := by
  have hF := h.isFunctionField hq
  set t := h.xPowSqSubXUnit hq
  have hle : Divisor.goppaEvalDivisor P ≤ Divisor.zeros hF t := by
    rw [WeilDivisor.le_iff]
    intro Q
    by_cases hQ : Q ∈ Set.range P
    · obtain ⟨i, rfl⟩ := hQ
      rw [Divisor.coeff_goppaEvalDivisor_apply hPinj i, Divisor.coeff_zeros, coe_xPowSqSubXUnit]
      have hi := hroot i
      omega
    · have hforall : ∀ i, Q ≠ P i := fun i hEq ↦ hQ ⟨i, hEq.symm⟩
      rw [Divisor.coeff_goppaEvalDivisor_of_forall_ne hforall]
      exact WeilDivisor.coeff_nonneg (Divisor.zeros_nonneg hF t) Q
  have hdeg_zeros : Divisor.degree (Divisor.zeros hF t) = Fintype.card ι := by
    rw [Divisor.degree_zeros_eq_degree_poles hF t, h.poles_xPowSqSubXUnit hq,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
      Nat.cast_one, mul_one, hcard]
  have hzeros_eq : Divisor.zeros hF t = Divisor.goppaEvalDivisor P :=
    (Divisor.eq_of_le_of_degree_eq hF hle
      ((Divisor.degree_goppaEvalDivisor hP).trans hdeg_zeros.symm)).symm
  refine ⟨hzeros_eq, ?_⟩
  rw [← Divisor.zeros_sub_poles hF t, hzeros_eq, h.poles_xPowSqSubXUnit hq, hcard]

/-- When $|\iota| = q^3$ pairwise distinct rational places $P_i$ satisfy
$1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$, the function $x^{q^2} - x$ has a simple zero at each
evaluation place $P_i$: $\mathrm{ord}_{P_i}(x^{q^2} - x) = 1$. -/
theorem ord_x_pow_sq_sub_x_eq_one_of_root (hq : 2 ≤ q) {ι : Type*} [Fintype ι]
    {P : ι → Place K F} (hPinj : Function.Injective P) (hP : ∀ i, (P i).degree = 1)
    (hcard : Fintype.card ι = q ^ 3)
    (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) (i : ι) :
    (P i).ord (x ^ (q ^ 2) - x) = 1 := by
  have hzeros := (h.zeros_and_principal_xPowSqSubXUnit hq hPinj hP hcard hroot).1
  have hcoeff := congrArg (fun D : Divisor K F ↦ D.coeff (P i)) hzeros
  rw [Divisor.coeff_zeros, coe_xPowSqSubXUnit,
    Divisor.coeff_goppaEvalDivisor_apply hPinj i] at hcoeff
  have hi := hroot i
  omega

omit [Field F] [Algebra K F] h in
/-- Polynomial factorization helper in characteristic dividing $q$: when $(q : K) = 0$ and
$a^{q^2} = a$ in $K$, $X^{q^2} - X = (X - C a) \cdot g$ for a polynomial $g \in K[X]$ satisfying
$g(a) = -1$. -/
private theorem exists_mul_X_sub_C_eval_eq_neg_one {q : ℕ} (_hq : 2 ≤ q) (hchar : (q : K) = 0)
    {a : K} (ha : a ^ (q ^ 2) = a) :
    ∃ g : K[X], (X ^ (q ^ 2) - X : K[X]) = (X - C a) * g ∧ g.eval a = -1 := by
  have hroot_poly : (X ^ (q ^ 2) - X : K[X]).IsRoot a := by
    simp [Polynomial.IsRoot, ha]
  obtain ⟨g, hg⟩ := dvd_iff_isRoot.mpr hroot_poly
  refine ⟨g, hg, ?_⟩
  have hderiv := congrArg (fun p : K[X] ↦ (derivative p).eval a) hg
  have hq2K : ((q ^ 2 : ℕ) : K) = 0 := by
    rw [Nat.cast_pow, hchar, zero_pow (by omega)]
  have hderiv_lhs : (derivative (X ^ (q ^ 2) - X : K[X])).eval a = -1 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, hq2K, C_0, zero_mul, zero_sub, eval_neg,
      eval_one]
  have hderiv_rhs : (derivative ((X - C a) * g)).eval a = g.eval a := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    simp
  exact hderiv_rhs.symm.trans (hderiv.symm.trans hderiv_lhs)

/-- **Local residue of $t^{-1} dx$ at an evaluation place**: when $(q : K) = 0$, $Q \neq P_\infty$
is a rational place, and $\mathrm{ord}_Q(x^{q^2} - x) = 1$, the local component of the Weil
differential $(x^{q^2} - x)^{-1} dx$ at $Q$ satisfies $((x^{q^2} - x)^{-1} dx)_Q(1) = -1$. -/
theorem repartitionDualComponent_xPowSqSubXUnit_inv_dx (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {Q : Place K F} (hQ : Q.degree = 1) (hQne : Q ≠ h.inftyPlace hq)
    (hord : Q.ord (x ^ (q ^ 2) - x) = 1) :
    let _ := h.isSeparable_adjoin_x hq hchar
    repartitionDualComponent
      (repartitionDualMul (h.isFunctionField hq) ((h.xPowSqSubXUnit hq)⁻¹ : Fˣ)
        (weilDifferentialOfSeparating (h.isFunctionField hq) h.transcendental_x :
          Module.Dual K ↥(repartitionSpace K F))) Q 1 = -1 := by
  intro _
  have hF := h.isFunctionField hq
  set xInt : Q.integers :=
    ⟨x, Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQne)⟩
  set a : K := Q.evalAtRational hQ xInt
  have ha : a ^ (q ^ 2) = a :=
    (h.one_le_ord_x_pow_sq_sub_x_iff_evalAtRational_pow_eq hq hQ hQne).mp (by omega)
  obtain ⟨g, hg, hga⟩ := exists_mul_X_sub_C_eval_eq_neg_one (K := K) hq hchar ha
  have hfacF : x ^ (q ^ 2) - x = (x - algebraMap K F a) * aeval x g := by
    have haeval := congrArg (aeval x) hg
    simpa [map_sub, map_pow, map_mul] using haeval
  have haeval_mem : ∀ p : K[X], aeval x p ∈ Q.integers := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p r hp hr => rw [map_add]; exact add_mem hp hr
    | monomial n c =>
      rw [aeval_monomial]
      exact mul_mem (Q.algebraMap_mem_integers c) (pow_mem xInt.2 n)
  have hgInt_mem : aeval x g ∈ Q.integers := haeval_mem g
  set gInt : Q.integers := ⟨aeval x g, hgInt_mem⟩
  have hgeval : Q.evalAtRational hQ gInt = -1 := by
    have haeval_coe : ∀ p : K[X], aeval x p = ((aeval xInt p : Q.integers) : F) := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p r hp hr =>
        rw [map_add, map_add, AddMemClass.coe_add, hp, hr]
      | monomial n c =>
        simp only [aeval_monomial, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
        rfl
    have hEqInt : gInt = aeval xInt g := Subtype.ext (haeval_coe g)
    rw [hEqInt, ← Polynomial.aeval_algHom_apply (Q.evalAtRational hQ) xInt g]
    change (aeval a g : K) = -1
    rwa [coe_aeval_eq_eval]
  have hg0 : aeval x g ≠ 0 := by
    intro h0
    have hge0 : Q.evalAtRational hQ gInt = 0 := by
      have : gInt = 0 := Subtype.ext h0
      rw [this, map_zero]
    rw [hgeval] at hge0
    exact one_ne_zero (neg_eq_zero.mp hge0)
  have hg_ord : Q.ord (aeval x g) = 0 := by
    have hge0 : Q.evalAtRational hQ gInt ≠ 0 := by
      rw [hgeval]
      exact neg_ne_zero.mpr one_ne_zero
    have hvnot : ¬Q.valuation (gInt : F) < 1 :=
      mt (Q.evalAtRational_eq_zero_iff_valuation_lt_one hQ gInt).mpr hge0
    have hnpos : ¬0 < Q.ord (aeval x g) :=
      mt (Q.valuation_lt_one_iff_ord_pos hg0).mpr hvnot
    have hnonneg : 0 ≤ Q.ord (aeval x g) := Q.mem_integers_iff_ord_nonneg.mp hgInt_mem
    omega
  have hxa0 : x - algebraMap K F a ≠ 0 := by
    intro h0
    rw [hfacF, h0, zero_mul, Q.ord_zero] at hord
    omega
  have ht_ord : Q.ord (x - algebraMap K F a) = 1 := by
    have hmul_ord := Q.ord_mul hxa0 hg0
    rw [← hfacF, hord, hg_ord, add_zero] at hmul_ord
    exact hmul_ord.symm
  set gInvInt : Q.integers :=
    ⟨(aeval x g)⁻¹, Q.mem_integers_iff_ord_nonneg.mpr (by rw [Q.ord_inv, hg_ord, neg_zero])⟩
  have hgInv_eval : Q.evalAtRational hQ gInvInt = -1 := by
    have hprod : gInt * gInvInt = 1 := by
      apply Subtype.ext
      exact mul_inv_cancel₀ hg0
    have hmap := congrArg (Q.evalAtRational hQ) hprod
    rw [map_mul, map_one, hgeval] at hmap
    linear_combination -hmap
  let _ := Q.isSeparable_residueField_of_degree_eq_one hQ
  rw [repartitionDualComponent_repartitionDualMul, mul_one,
    repartitionDualComponent_weilDifferentialOfSeparating hF h.transcendental_x hQ ht_ord]
  have hinv_eq :
      (((h.xPowSqSubXUnit hq)⁻¹ : Fˣ) : F) = (gInvInt : F) * (x - algebraMap K F a)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, coe_xPowSqSubXUnit, hfacF, mul_inv_rev, mul_comm]
  have hres_rel := Q.residueResidueField_eq_algebraMap_residue ht_ord hQ
    (((h.xPowSqSubXUnit hq)⁻¹ : Fˣ) : F)
  rw [hinv_eq, Q.residueResidueField_mul_inv_uniformizer ht_ord gInvInt,
    ← Q.algebraMap_evalAtRational hQ gInvInt] at hres_rel
  have hinj := (algebraMap K Q.ResidueField).injective
  rw [← hinv_eq] at hres_rel
  exact (hinj hres_rel).symm.trans hgInv_eval

/-- **Euclidean dual of the one-point Goppa code $C_r$ on $\mathcal{X} : y^q + y = x^{q - 1}$**:
when $(q : K) = 0$ and $P : \iota \to \mathrm{Place}\,K\,F$ indexes $|\iota| = q^3$ pairwise
distinct rational places avoiding $P_\infty$ at which $x^{q^2} - x$ vanishes, the Euclidean dual
of $C_r = C_{\mathcal{L}}(D, r P_\infty)$ is
$C_r^\perp = C_{|\iota| + q^2 - 3q - r} = C_{q^3 + q^2 - 3q - r}$. -/
theorem euclideanDual_subHermitianOnePointCode_eq (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) (r : ℤ) :
    Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) =
      h.subHermitianOnePointCode hq hP hPne ((Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q - r) := by
  let _ := h.isSeparable_adjoin_x hq hchar
  have hF := h.isFunctionField hq
  have hex := h.isIntegrallyClosedIn hq
  set dx : Module.Dual K ↥(repartitionSpace K F) :=
    (weilDifferentialOfSeparating hF h.transcendental_x).1
  have hdx_mem : dx ∈ weilDifferentialSpace K F :=
    (weilDifferentialOfSeparating hF h.transcendental_x).2
  have hdx_ne : dx ≠ 0 := by
    simpa [dx] using weilDifferentialOfSeparating_ne_zero hF h.transcendental_x
  set t := h.xPowSqSubXUnit hq
  set η : Module.Dual K ↥(repartitionSpace K F) := repartitionDualMul hF ((t⁻¹ : Fˣ) : F) dx
  have hη_mem : η ∈ weilDifferentialSpace K F :=
    repartitionDualMul_mem_weilDifferentialSpace hF ((t⁻¹ : Fˣ) : F) hdx_mem
  have hη_ne : η ≠ 0 :=
    repartitionDualMul_ne_zero hF (Units.ne_zero t⁻¹) hdx_ne
  set W : Divisor K F :=
    ((Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q) • WeilDivisor.ofPoint (h.inftyPlace hq) -
      Divisor.goppaEvalDivisor P
  have hdiv_η : weilDifferentialDivisor hF hex hη_mem hη_ne = W := by
    rw [weilDifferentialDivisor_repartitionDualMul hF hex hdx_mem hdx_ne t⁻¹,
      Divisor.principal_inv,
      (h.zeros_and_principal_xPowSqSubXUnit hq hPinj hP hcard hroot).2,
      h.weilDifferentialDivisor_dx hq hchar]
    dsimp [W]
    ext Q
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_neg,
      WeilDivisor.coeff_zsmul]
    ring
  have hDGW :
      Divisor.goppaEvalDivisor P - r • WeilDivisor.ofPoint (h.inftyPlace hq) + W =
        ((Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q - r) •
          WeilDivisor.ofPoint (h.inftyPlace hq) := by
    dsimp [W]
    ext Q
    simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_sub, WeilDivisor.coeff_zsmul]
    ring
  have hDK : ∀ i,
      (Divisor.goppaEvalDivisor P - r • WeilDivisor.ofPoint (h.inftyPlace hq) + W).coeff (P i) =
        0 := fun i ↦ by
    rw [hDGW]
    exact h.coeff_zsmul_inftyPlace_eq_zero hq hPne _ i
  have hc : ∀ i, repartitionDualComponent η (P i) 1 = (-1 : K) := fun i ↦
    h.repartitionDualComponent_xPowSqSubXUnit_inv_dx hq hchar (hP i) (hPne i)
      (h.ord_x_pow_sq_sub_x_eq_one_of_root hq hPinj hP hcard hroot i)
  have heq := euclideanDual_goppaEvalCode_eq_of_weilDifferentialDivisor hF hex hPinj hP
    (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r) hDK hη_mem hη_ne hdiv_η
    (neg_ne_zero.mpr one_ne_zero) hc
  rw [h.subHermitianOnePointCode_def hq hP hPne r, heq, h.subHermitianOnePointCode_def]
  ext v
  simp only [Divisor.mem_goppaEvalCode_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨⟨f.1, riemannRochSpace_mono hDGW.le f.2⟩, ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨⟨f.1, riemannRochSpace_mono hDGW.symm.le f.2⟩, ?_⟩⟩
  · rw [← hf]
    ext i
    simp [Divisor.goppaEvalLinearMap_apply]
  · rw [← hf]
    ext i
    simp [Divisor.goppaEvalLinearMap_apply]

/-! ### Part 2: Five-regime dimension formulas and self-orthogonality criteria -/

/-- For $r < 0$, the one-point code $C_r$ is the zero code and $k_r = \dim_K C_r = 0$. -/
theorem finrank_subHermitianOnePointCode_of_neg (hq : 2 ≤ q) {ι : Type*}
    {P : ι → Place K F} (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace hq) {r : ℤ} (hr : r < 0) :
    Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) = 0 := by
  have hbot : h.subHermitianOnePointCode hq hP hPne r = ⊥ := by
    rw [eq_bot_iff]; rintro c hc
    rw [subHermitianOnePointCode_def, Divisor.mem_goppaEvalCode_iff] at hc; obtain ⟨f, rfl⟩ := hc
    have hdeg : Divisor.degree (r • WeilDivisor.ofPoint (h.inftyPlace hq)) < 0 := by
      rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
        Nat.cast_one, mul_one]
      exact hr
    have hbot' := riemannRochSpace_eq_bot_of_degree_neg (h.isFunctionField hq) hdeg
    have hf0 : (f : F) ∈ (⊥ : Submodule K F) := hbot' ▸ f.2
    rw [Submodule.mem_bot] at hf0
    have hf : f = 0 := Subtype.ext hf0
    rw [hf, map_zero, Submodule.mem_bot]
  rw [hbot, finrank_bot]

/-- For all $r < |\iota|$ (in particular for $0 \le r \le q^2 - 3q < |\iota|$),
$k_r = \dim_K C_r = T(r)$. -/
theorem finrank_subHermitianOnePointCode_of_lt_card (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) {r : ℤ}
    (hr : r < Fintype.card ι) :
    Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) = semigroupCount q r := by
  have hdeg : Divisor.degree (r • WeilDivisor.ofPoint (h.inftyPlace hq)) < Fintype.card ι := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
      Nat.cast_one, mul_one]
    exact hr
  rw [subHermitianOnePointCode_def,
    Divisor.finrank_goppaEvalCode_of_degree_lt (h.isFunctionField hq) hPinj hP _ hdeg,
    h.dim_zsmul_inftyPlace hq hchar r]

/-- For $q^2 - 3q < r < |\iota|$, the dimension $k_r = \dim_K C_r$ satisfies
$(k_r : \mathbb{Z}) = r - \frac{(q - 1)(q - 2)}{2} + 1$. -/
theorem finrank_subHermitianOnePointCode_of_nonspecial (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) {r : ℤ}
    (hlow : (q : ℤ) ^ 2 - 3 * q < r) (hhigh : r < Fintype.card ι) :
    (Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) : ℤ) =
      r - ((q - 1) * (q - 2) / 2 : ℕ) + 1 := by
  rw [h.finrank_subHermitianOnePointCode_of_lt_card hq hchar hPinj hP hPne hhigh,
    semigroupCount_eq_of_gt hq hlow]

/-- When $|\iota| = q^3$ pairwise distinct rational evaluation places $P_i \neq P_\infty$ satisfy
$1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$, for every $r \ge |\iota|$ (in particular for
$q^3 \le r \le q^3 + q^2 - 3q$), $k_r = |\iota| - T(|\iota| + q^2 - 3q - r) =
q^3 - T(q^3 + q^2 - 3q - r)$. -/
theorem finrank_subHermitianOnePointCode_of_card_le (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) {r : ℤ}
    (hlow : (Fintype.card ι : ℤ) ≤ r) :
    Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) =
      Fintype.card ι - semigroupCount q ((Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q - r) := by
  have hdual := h.euclideanDual_subHermitianOnePointCode_eq hq hchar hPinj hP hPne hcard hroot r
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (h.subHermitianOnePointCode hq hP hPne r)
  have hlt : (Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q - r < Fintype.card ι := by
    have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have hcube : (q : ℤ) ^ 2 * 2 ≤ (q : ℤ) ^ 3 := by
      have hid : (q : ℤ) ^ 3 = (q : ℤ) ^ 2 * q := by ring
      rw [hid]
      exact mul_le_mul_of_nonneg_left hqZ (sq_nonneg _)
    have hcardZ : (Fintype.card ι : ℤ) = (q : ℤ) ^ 3 := by rw [hcard, Nat.cast_pow]
    nlinarith
  rw [hdual, h.finrank_subHermitianOnePointCode_of_lt_card hq hchar hPinj hP hPne hlt] at hsum
  omega

/-- For $r > |\iota| + q^2 - 3q$, the evaluation map is surjective and
$k_r = \dim_K C_r = |\iota|$ (in particular $k_r = q^3$ when $|\iota| = q^3$). -/
theorem finrank_subHermitianOnePointCode_of_gt (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq) {r : ℤ}
    (hr : (Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q < r) :
    Module.finrank K (h.subHermitianOnePointCode hq hP hPne r) = Fintype.card ι := by
  have hF := h.isFunctionField hq; have hex := h.isIntegrallyClosedIn hq
  have h2g := h.two_mul_genus_sub_two_eq hq hchar
  have hdegG : Divisor.degree (r • WeilDivisor.ofPoint (h.inftyPlace hq)) = r := by
    rw [Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq,
      Nat.cast_one, mul_one]
  have hdegSub : Divisor.degree
      (r • WeilDivisor.ofPoint (h.inftyPlace hq) - Divisor.goppaEvalDivisor P) =
      r - Fintype.card ι := by rw [Divisor.degree_sub, hdegG, Divisor.degree_goppaEvalDivisor hP]
  have hdimG := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := r • WeilDivisor.ofPoint (h.inftyPlace hq)) (by omega)
  have hdimSub := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hF hex
    (D := r • WeilDivisor.ofPoint (h.inftyPlace hq) - Divisor.goppaEvalDivisor P) (by omega)
  have hfinZ := Divisor.intCast_finrank_goppaEvalCode hF hPinj hP
    (h.coeff_zsmul_inftyPlace_eq_zero hq hPne r)
  rw [← h.subHermitianOnePointCode_def hq hP hPne r, hdimG, hdimSub, hdegG, hdegSub] at hfinZ
  omega

/-- **Euclidean self-orthogonality criterion for $C_r$**: when $|\iota| = q^3$ pairwise distinct
rational evaluation places $P_i \neq P_\infty$ satisfy $1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$ and
$2r \le |\iota| + q^2 - 3q = q^3 + q^2 - 3q$, the one-point code $C_r$ is Euclidean
self-orthogonal ($C_r \le C_r^\perp$). -/
theorem selfOrthogonal_subHermitianOnePointCode_of_two_mul_le (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) {r : ℤ}
    (hr : 2 * r ≤ (Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q) :
    h.subHermitianOnePointCode hq hP hPne r ≤
      Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) := by
  rw [h.euclideanDual_subHermitianOnePointCode_eq hq hchar hPinj hP hPne hcard hroot r]
  exact h.subHermitianOnePointCode_mono hq hP hPne (by omega)

end IsSubHermitianCoordinates

/-- For $q \ge 2$ and $r \le q^2 + q - 3$, $2r \le 2q^2 + 2q - 6 \le q^3 + q^2 - 3q$. -/
theorem two_mul_le_cube_add_sq_sub_three_mul {q : ℕ} (hq : 2 ≤ q) {r : ℤ}
    (hr : r ≤ (q : ℤ) ^ 2 + q - 3) :
    2 * r ≤ 2 * (q : ℤ) ^ 2 + 2 * q - 6 ∧
      2 * (q : ℤ) ^ 2 + 2 * q - 6 ≤ (q : ℤ) ^ 3 + (q : ℤ) ^ 2 - 3 * q := by
  refine ⟨by linarith, ?_⟩
  have hqZ : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have h1 : (0 : ℤ) ≤ (q : ℤ) - 2 := by linarith
  have h2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 + q - 3 := by nlinarith
  have hprod : (0 : ℤ) ≤ ((q : ℤ) - 2) * ((q : ℤ) ^ 2 + q - 3) := mul_nonneg h1 h2
  linarith

namespace IsSubHermitianCoordinates
variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {q : ℕ} {x y : F} (h : IsSubHermitianCoordinates K q x y)
include h

/-- **Euclidean self-orthogonality of $C_r$ for $r \le q^2 + q - 3$**: when $|\iota| = q^3$
pairwise distinct rational evaluation places $P_i \neq P_\infty$ satisfy
$1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$, if $q \ge 2$ and $r \le q^2 + q - 3$, then
$C_r \le C_r^\perp$. -/
theorem selfOrthogonal_subHermitianOnePointCode_of_le_sq_add_sub_three
    (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x))
    {r : ℤ} (hr : r ≤ (q : ℤ) ^ 2 + q - 3) :
    h.subHermitianOnePointCode hq hP hPne r ≤
      Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) := by
  apply h.selfOrthogonal_subHermitianOnePointCode_of_two_mul_le hq hchar hPinj hP hPne hcard hroot
  rw [hcard, Nat.cast_pow]
  have hbound := two_mul_le_cube_add_sq_sub_three_mul hq hr; linarith

/-- If $f \in \mathcal{L}(r P_\infty)$, then $f^q \in \mathcal{L}((q r) P_\infty)$. -/
theorem pow_mem_riemannRochSpace_mul_inftyPlace (hq : 2 ≤ q) (r : ℤ) {f : F}
    (hf : f ∈ riemannRochSpace (r • WeilDivisor.ofPoint (h.inftyPlace hq))) :
    f ^ q ∈ riemannRochSpace (((q : ℤ) * r) • WeilDivisor.ofPoint (h.inftyPlace hq)) := by
  have hmem := pow_mem_riemannRochSpace_zsmul hf q; rwa [smul_smul] at hmem

/-- Under a ring automorphism $\sigma : K \simeq+* K$ acting as the $q$-power Frobenius map
$\sigma(a) = a^q$, applying $\sigma$ coordinatewise to a codeword $c \in C_r$ produces a codeword
$\sigma \circ c \in C_{q r}$. -/
theorem comp_frobenius_mem_subHermitianOnePointCode (hq : 2 ≤ q) {ι : Type*}
    {P : ι → Place K F} (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    {σ : K ≃+* K} (hσ : ∀ a : K, σ a = a ^ q) (r : ℤ) {c : ι → K}
    (hc : c ∈ h.subHermitianOnePointCode hq hP hPne r) :
    (fun i ↦ σ (c i)) ∈ h.subHermitianOnePointCode hq hP hPne ((q : ℤ) * r) := by
  rw [subHermitianOnePointCode_def, Divisor.mem_goppaEvalCode_iff] at hc ⊢
  obtain ⟨f, rfl⟩ := hc
  refine ⟨⟨f.1 ^ q, h.pow_mem_riemannRochSpace_mul_inftyPlace hq r f.2⟩, funext fun i ↦ ?_⟩
  rw [Divisor.goppaEvalLinearMap_apply, hσ, Divisor.goppaEvalLinearMap_apply, ← map_pow]; rfl

/-- **Hermitian self-orthogonality with respect to the $q$-power Frobenius inner product**: when
$|\iota| = q^3$ pairwise distinct rational evaluation places $P_i \neq P_\infty$ satisfy
$1 \le \mathrm{ord}_{P_i}(x^{q^2} - x)$, $\sigma : K \simeq+* K$ satisfies $\sigma(a) = a^q$, and
$(q + 1) r \le |\iota| + q^2 - 3q$, the code $C_r$ is Hermitian self-orthogonal
($C_r \le \mathrm{RingEquiv.galoisDual}\,\sigma\,C_r$). -/
theorem hermitianSelfOrthogonal_subHermitianOnePointCode (hq : 2 ≤ q) (hchar : (q : K) = 0)
    {ι : Type*} [Fintype ι] {P : ι → Place K F} (hPinj : Function.Injective P)
    (hP : ∀ i, (P i).degree = 1) (hPne : ∀ i, P i ≠ h.inftyPlace hq)
    (hcard : Fintype.card ι = q ^ 3) (hroot : ∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x))
    {σ : K ≃+* K} (hσ : ∀ a : K, σ a = a ^ q) {r : ℤ}
    (hr : ((q : ℤ) + 1) * r ≤ (Fintype.card ι : ℤ) + (q : ℤ) ^ 2 - 3 * q) :
    h.subHermitianOnePointCode hq hP hPne r ≤
      RingEquiv.galoisDual σ (h.subHermitianOnePointCode hq hP hPne r) := by
  intro y hy; rw [RingEquiv.mem_galoisDual]; intro z hz
  have hdual := h.euclideanDual_subHermitianOnePointCode_eq hq hchar hPinj hP hPne hcard hroot r
  have hσy : (fun i ↦ σ (y i)) ∈
      Submodule.euclideanDual (h.subHermitianOnePointCode hq hP hPne r) := by
    rw [hdual]
    exact h.subHermitianOnePointCode_mono hq hP hPne (by linarith)
      (h.comp_frobenius_mem_subHermitianOnePointCode hq hP hPne hσ r hy)
  have hdot := Submodule.mem_euclideanDual.mp hσy z hz
  rwa [dotProduct] at hdot

/-! ### Part 3: Unconditional existence of $q^3$ evaluation places over `IsAlgClosed K` -/

/-- Over an algebraically closed field $K$ with $(q : K) = 0$, the curve
$\mathcal{X} : y^q + y = x^{q - 1}$ possesses $q^3$ pairwise distinct rational places avoiding
$P_\infty$ at which $x^{q^2} - x$ vanishes to order at least $1$. -/
theorem exists_evaluationPlaces_of_isAlgClosed [IsAlgClosed K]
    (hq : 2 ≤ q) (hchar : (q : K) = 0) :
    ∃ P : Fin (q ^ 3) → Place K F,
      Function.Injective P ∧
      (∀ i, (P i).degree = 1) ∧
      (∀ i, P i ≠ h.inftyPlace hq) ∧
      (∀ i, 1 ≤ (P i).ord (x ^ (q ^ 2) - x)) := by
  classical
  have hF := h.isFunctionField hq
  let _ := ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := isScalarTower_ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := isFunctionField_iff_functionField.mp hF
  let _ := h.isSeparable_adjoin_x hq hchar
  let _ := h.finiteDimensional_adjoin_x hq
  let _ := isSeparable_ratFuncAlgebraOfTranscendental h.transcendental_x
  let _ := finiteDimensional_ratFuncAlgebraOfTranscendental h.transcendental_x
  have hX_alg : algebraMap (RatFunc K) F (RatFunc.X ^ (q ^ 2) - RatFunc.X) = x ^ (q ^ 2) - x := by
    simp [algebraMap_ratFuncAlgebraOfTranscendental_X]
  -- Every place Q in the support of zeros(x^{q^2} - x) is unramified over K(X) and lies over a
  -- simple root a of X^{q^2} - X, hence ord_Q(t) = e(Q | P_a) * ord_{P_a}(X^{q^2} - X) = 1.
  have hord_le_one : ∀ Q ∈ (Divisor.zeros hF (h.xPowSqSubXUnit hq)).support,
      (Divisor.zeros hF (h.xPowSqSubXUnit hq)) Q = 1 := by
    intro Q hQmem
    have hQpos : 0 < Q.ord (x ^ (q ^ 2) - x) := by
      have hpos := (Divisor.mem_support_zeros_iff hF).mp hQmem
      rwa [coe_xPowSqSubXUnit] at hpos
    have hQne : Q ≠ h.inftyPlace hq := by
      rintro rfl
      rw [h.ord_inftyPlace_x_pow_sq_sub_x hq] at hQpos
      omega
    have hdiff0 : Place.differentExponent K (RatFunc K) Q = 0 :=
      h.differentExponent_ratFunc_eq_zero_of_ne_inftyPlace hq hchar hQne
    have hram_le := Q.ramificationIdx_le_differentExponent_add_one K (RatFunc K)
    have hram_pos := Q.ramificationIdx_pos (RatFunc K)
    have hram1 : Place.ramificationIdx (RatFunc K) Q = 1 := by omega
    have hord_rel := Q.ord_algebraMap_restrict (k := K) (F := RatFunc K)
      (RatFunc.X ^ (q ^ 2) - RatFunc.X)
    rw [hX_alg, hram1, Nat.cast_one, one_mul] at hord_rel
    have hP₀_pos : 0 < (Q.restrict K (RatFunc K)).ord (RatFunc.X ^ (q ^ 2) - RatFunc.X) := by
      omega
    have hX_P₀ : RatFunc.X ∈ (Q.restrict K (RatFunc K)).integers := by
      rw [Place.mem_integers_restrict_iff K (RatFunc K) Q RatFunc.X,
        algebraMap_ratFuncAlgebraOfTranscendental_X]
      exact Q.mem_integers_iff_ord_nonneg.mpr (h.ord_x_nonneg_of_ne_inftyPlace hq hQne)
    have hP₀_deg : (Q.restrict K (RatFunc K)).degree = 1 :=
      (Q.restrict K (RatFunc K)).degree_eq_one_of_isAlgClosed_of_isFunctionField
        (IsFunctionField.ratFunc K)
    set a : K := (Q.restrict K (RatFunc K)).evalAtRational hP₀_deg ⟨RatFunc.X, hX_P₀⟩
    have ha_pow : a ^ (q ^ 2) = a := by
      have hsub_mem : RatFunc.X ^ (q ^ 2) - RatFunc.X ∈ (Q.restrict K (RatFunc K)).integers :=
        sub_mem (pow_mem hX_P₀ (q ^ 2)) hX_P₀
      have hneR : (RatFunc.X ^ (q ^ 2) - RatFunc.X : RatFunc K) ≠ 0 := by
        intro h0
        have := congrArg (algebraMap (RatFunc K) F) h0
        rw [map_zero, hX_alg] at this
        exact h.x_pow_sq_sub_x_ne_zero hq this
      have hvlt : (Q.restrict K (RatFunc K)).valuation (RatFunc.X ^ (q ^ 2) - RatFunc.X) < 1 :=
        ((Q.restrict K (RatFunc K)).valuation_lt_one_iff_ord_pos hneR).mpr hP₀_pos
      have heval0 := ((Q.restrict K (RatFunc K)).evalAtRational_eq_zero_iff_valuation_lt_one
        hP₀_deg ⟨RatFunc.X ^ (q ^ 2) - RatFunc.X, hsub_mem⟩).mpr hvlt
      have hEqInt : (⟨RatFunc.X ^ (q ^ 2) - RatFunc.X, hsub_mem⟩ :
          (Q.restrict K (RatFunc K)).integers) =
          (⟨RatFunc.X, hX_P₀⟩ : (Q.restrict K (RatFunc K)).integers) ^ (q ^ 2) -
            ⟨RatFunc.X, hX_P₀⟩ := rfl
      rw [hEqInt, map_sub, map_pow, sub_eq_zero] at heval0
      exact heval0
    obtain ⟨g, hg, hga⟩ := exists_mul_X_sub_C_eval_eq_neg_one (K := K) hq hchar ha_pow
    have hfacR : (RatFunc.X ^ (q ^ 2) - RatFunc.X : RatFunc K) =
        (RatFunc.X - RatFunc.C a) * algebraMap K[X] (RatFunc K) g := by
      have hmap := congrArg (algebraMap K[X] (RatFunc K)) hg
      simpa [map_sub, map_pow, map_mul, RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hmap
    have hxa0 : (RatFunc.X - RatFunc.C a : RatFunc K) ≠ 0 := by
      rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_sub]
      intro h0
      exact X_sub_C_ne_zero a (RatFunc.algebraMap_injective K (by rwa [map_zero]))
    have hP₀_eq : Q.restrict K (RatFunc K) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
      apply Place.ord_X_sub_C_pos_iff.mp
      have hvlt := (Q.restrict K (RatFunc K)).valuation_sub_evalAtRational_lt_one hP₀_deg
        ⟨RatFunc.X, hX_P₀⟩
      rw [RatFunc.algebraMap_eq_C] at hvlt
      exact ((Q.restrict K (RatFunc K)).valuation_lt_one_iff_ord_pos hxa0).mp hvlt
    have hg_nondvd : ¬(X - C a) ∣ g := by
      rw [dvd_iff_isRoot, IsRoot.def, hga]
      exact neg_ne_zero.mpr one_ne_zero
    have hg_ne0 : (algebraMap K[X] (RatFunc K) g : RatFunc K) ≠ 0 := by
      intro h0
      have hg0 : g = 0 := RatFunc.algebraMap_injective K (by rwa [map_zero])
      rw [hg0, eval_zero] at hga
      exact one_ne_zero (neg_eq_zero.mp hga.symm)
    have hg_ord0 : (Place.adicOfIrreducible (irreducible_X_sub_C a)).ord
        (algebraMap K[X] (RatFunc K) g) = 0 := by
      rw [(Place.ord_adicOfIrreducible_eq_zero_iff (irreducible_X_sub_C a) hg_ne0)]
      rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap]
      exact ⟨hg_nondvd, fun hdvd ↦ not_isUnit_X_sub_C a (isUnit_of_dvd_one hdvd)⟩
    have hP₀_ord1 : (Q.restrict K (RatFunc K)).ord (RatFunc.X ^ (q ^ 2) - RatFunc.X) = 1 := by
      rw [hP₀_eq, hfacR,
        (Place.adicOfIrreducible (irreducible_X_sub_C a)).ord_mul hxa0 hg_ne0,
        Place.ord_adicOfIrreducible_X_sub_C_self a, hg_ord0, add_zero]
    change (Divisor.zeros hF (h.xPowSqSubXUnit hq)).coeff Q = 1
    rw [Divisor.coeff_zeros, coe_xPowSqSubXUnit, hord_rel, hP₀_ord1]
    decide
  -- Since every place in support(zeros t) has degree 1 and multiplicity 1, card(support) = q^3.
  have hdeg_zeros : Divisor.degree (Divisor.zeros hF (h.xPowSqSubXUnit hq)) = (q ^ 3 : ℕ) := by
    rw [Divisor.degree_zeros_eq_degree_poles hF (h.xPowSqSubXUnit hq), h.poles_xPowSqSubXUnit hq,
      Divisor.degree_zsmul, Divisor.degree_ofPoint, h.degree_inftyPlace hq, Nat.cast_one, mul_one]
  have hcard_supp : (Divisor.zeros hF (h.xPowSqSubXUnit hq)).support.card = q ^ 3 := by
    rw [Divisor.degree_eq_sum_support] at hdeg_zeros
    have hsum1 : ∑ Q ∈ (Divisor.zeros hF (h.xPowSqSubXUnit hq)).support,
        (Divisor.zeros hF (h.xPowSqSubXUnit hq)) Q * (Q.degree : ℤ) =
        ((Divisor.zeros hF (h.xPowSqSubXUnit hq)).support.card : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun Q hQ ↦ ?_
      rw [hord_le_one Q hQ, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
        Nat.cast_one, mul_one]
    rw [hsum1] at hdeg_zeros
    exact_mod_cast hdeg_zeros
  let e : Fin (q ^ 3) ≃ (Divisor.zeros hF (h.xPowSqSubXUnit hq)).support :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_supp])).symm
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij),
    fun i ↦ (e i).1.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, fun i hEq ↦ ?_,
    fun i ↦ ?_⟩
  · have hpos := (Divisor.mem_support_zeros_iff hF).mp (e i).2
    rw [coe_xPowSqSubXUnit] at hpos
    have hEq' : (e i).1 = h.inftyPlace hq := hEq
    rw [hEq', h.ord_inftyPlace_x_pow_sq_sub_x hq] at hpos
    omega
  · have hpos := (Divisor.mem_support_zeros_iff hF).mp (e i).2
    rw [coe_xPowSqSubXUnit] at hpos
    change 1 ≤ (e i).1.ord (x ^ (q ^ 2) - x)
    omega

/-- **Counterexample when $D$ is a single rational place ($|\iota| = 1 \neq q^3$)**: on
$\mathcal{X} : y^q + y = x^{q - 1}$, for a single evaluation place $P : \mathrm{Unit} \to
\mathrm{Place}\,K\,F$ avoiding $P_\infty$, $\dim_K C_0^\perp = 0$ whereas
$\dim_K C_{1 + q^2 - 3q} \ge 1$ whenever $q \ge 3$, so $C_0^\perp \neq C_{1 + q^2 - 3q}$. -/
theorem euclideanDual_subHermitianOnePointCode_ne_of_card_eq_one
    (hq : 3 ≤ q) (hchar : (q : K) = 0)
    {P : Unit → Place K F} (hP : ∀ i, (P i).degree = 1)
    (hPne : ∀ i, P i ≠ h.inftyPlace (by omega)) :
    Submodule.euclideanDual (h.subHermitianOnePointCode (by omega) hP hPne 0) ≠
      h.subHermitianOnePointCode (by omega) hP hPne
        ((Fintype.card Unit : ℤ) + (q : ℤ) ^ 2 - 3 * q - 0) := by
  have hq2 : 2 ≤ q := by omega
  have hPinj : Function.Injective P := Function.injective_of_subsingleton P
  intro heq
  have hdim0 : Module.finrank K (h.subHermitianOnePointCode hq2 hP hPne 0) = 1 := by
    rw [h.finrank_subHermitianOnePointCode_of_lt_card hq2 hchar hPinj hP hPne (by simp),
      semigroupCount_zero (by omega)]
  have hdual_dim : Module.finrank K
      (Submodule.euclideanDual (h.subHermitianOnePointCode hq2 hP hPne 0)) = 0 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual
      (h.subHermitianOnePointCode hq2 hP hPne 0)
    rw [Fintype.card_unit, hdim0] at hsum
    omega
  have hnonneg : (0 : ℤ) ≤ (Fintype.card Unit : ℤ) + (q : ℤ) ^ 2 - 3 * q - 0 := by
    rw [Fintype.card_unit]
    have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq
    nlinarith
  have hmono := Submodule.finrank_mono
    (h.subHermitianOnePointCode_mono hq2 hP hPne hnonneg)
  rw [hdim0, ← heq, hdual_dim] at hmono
  omega

end IsSubHermitianCoordinates

/-! ### Part 4: Concrete intended-domain witness for $q = 3$ over `AlgebraicClosure (ZMod 3)` -/

section ConcreteEvaluationWitness

/-- Primality of `3` for the concrete `AlgebraicClosure (ZMod 3)` witness. -/
local instance instFactPrimeThreeEval : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Joint non-vacuity witness for one-point Goppa codes on $y^3 + y = x^2$ ($q = 3$)**: over
$K = \overline{\mathbb{F}_3}$, there exist a function field $F / K$, coordinates $(x, y)$ on
$y^3 + y = x^2$, and $27$ pairwise distinct rational places $P : \mathrm{Fin}\,27 \to
\mathrm{Place}\,K\,F$ outside $P_\infty$ at which $x^9 - x$ vanishes, satisfying
$C_7^\perp = C_{20}$, $\dim_K C_7 = 7$, and $C_7 \le C_7^\perp$. -/
theorem exists_subHermitianOnePointCode_witness_q3 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (AlgebraicClosure (ZMod 3)) F) (x y : F)
      (h : IsSubHermitianCoordinates (AlgebraicClosure (ZMod 3)) 3 x y)
      (P : Fin 27 → Place (AlgebraicClosure (ZMod 3)) F)
      (hP : ∀ i, (P i).degree = 1)
      (hPne : ∀ i, P i ≠ h.inftyPlace (by decide)),
      Function.Injective P ∧
      (∀ i, 1 ≤ (P i).ord (x ^ 9 - x)) ∧
      Submodule.euclideanDual (h.subHermitianOnePointCode (by decide) hP hPne 7) =
        h.subHermitianOnePointCode (by decide) hP hPne 20 ∧
      Module.finrank (AlgebraicClosure (ZMod 3))
        (h.subHermitianOnePointCode (by decide) hP hPne 7) = 7 ∧
      h.subHermitianOnePointCode (by decide) hP hPne 7 ≤
        Submodule.euclideanDual (h.subHermitianOnePointCode (by decide) hP hPne 7) := by
  set K := AlgebraicClosure (ZMod 3)
  have hchar : ((3 : ℕ) : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 3) K), CharP.cast_eq_zero (ZMod 3) 3, map_zero]
  obtain ⟨F, hField, hAlg, x, y, h⟩ :=
    exists_isSubHermitianCoordinates K (q := 3) (by decide)
  obtain ⟨P₀, hPinj, hP, hPne, hroot⟩ :=
    h.exists_evaluationPlaces_of_isAlgClosed (by decide) hchar
  let P : Fin 27 → Place K F := P₀
  have hPinj27 : Function.Injective P := hPinj
  have hP27 : ∀ i : Fin 27, (P i).degree = 1 := hP
  have hPne27 : ∀ i : Fin 27, P i ≠ h.inftyPlace (by decide) := hPne
  have hroot27 : ∀ i : Fin 27, 1 ≤ (P i).ord (x ^ (3 ^ 2) - x) := hroot
  have hcard : Fintype.card (Fin 27) = 3 ^ 3 := by decide
  have hdual := h.euclideanDual_subHermitianOnePointCode_eq (by decide) hchar hPinj27 hP27 hPne27
    hcard hroot27 7
  have hnum : (Fintype.card (Fin 27) : ℤ) + ((3 : ℕ) : ℤ) ^ 2 - 3 * ((3 : ℕ) : ℤ) - 7 = 20 := by
    decide
  rw [hnum] at hdual
  have hdim : Module.finrank K (h.subHermitianOnePointCode (by decide) hP27 hPne27 7) = 7 := by
    rw [h.finrank_subHermitianOnePointCode_of_lt_card (by decide) hchar hPinj27 hP27 hPne27
        (by decide),
      show (7 : ℤ) = (7 : ℕ) from rfl,
      semigroupCount_natCast_eq_of_le (by decide) (by decide)]
  have hself := h.selfOrthogonal_subHermitianOnePointCode_of_le_sq_add_sub_three (by decide) hchar
    hPinj27 hP27 hPne27 hcard hroot27 (r := 7) (by decide)
  exact ⟨F, hField, hAlg, x, y, h, P, hP27, hPne27, hPinj27, hroot27, hdual, hdim, hself⟩

/-- **Joint non-vacuity witness for unconditional monomial equivalence on $y^3 + y = x^2$**: over
$K = \overline{\mathbb{F}_3}$, there exist $20$ pairwise distinct rational places avoiding both
$P_\infty$ and the zeros of $t = x y^2 - 1$ such that $C_{\mathcal{L}}(P', (x y^2 - 1)_0)$ has
dimension $7$ and is monomially equivalent to $C_{\mathcal{L}}(P', 7 P_\infty)$. -/
theorem exists_monomialEquivalent_xyPowSubOneUnit_witness_q3 :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (AlgebraicClosure (ZMod 3)) F) (x y : F)
      (h : IsSubHermitianCoordinates (AlgebraicClosure (ZMod 3)) 3 x y)
      (P' : Fin 20 → Place (AlgebraicClosure (ZMod 3)) F)
      (hP' : ∀ i, (P' i).degree = 1)
      (hP'ne : ∀ i, P' i ≠ h.inftyPlace (by decide))
      (hP'zero : ∀ i, (P' i).ord (x * y ^ (3 - 1) - 1) = 0),
      Function.Injective P' ∧
      Module.finrank (AlgebraicClosure (ZMod 3))
        (Divisor.goppaEvalCode hP'
          (fun i ↦ h.coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero (by decide) (hP'zero i) 1)) = 7 ∧
      TauCeti.IsMonomialEquivalent
        (Divisor.goppaEvalCode hP'
          (fun i ↦ h.coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero (by decide) (hP'zero i) 1))
        (Divisor.goppaEvalCode hP'
          (h.coeff_zsmul_inftyPlace_eq_zero (by decide) hP'ne (1 * ((3 : ℤ) ^ 2 - 3 + 1)))) := by
  classical
  set K := AlgebraicClosure (ZMod 3)
  have hchar : ((3 : ℕ) : K) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 3) K), CharP.cast_eq_zero (ZMod 3) 3, map_zero]
  obtain ⟨F, hField, hAlg, x, y, h, P, hP, hPne, hPinj, -, -, -, -⟩ :=
    exists_subHermitianOnePointCode_witness_q3
  have hq : 2 ≤ 3 := by decide
  have hF := h.isFunctionField hq
  set Z := Divisor.zeros hF (h.xyPowSubOneUnit hq)
  have hdegZ : Divisor.degree Z = 7 := by
    rw [Divisor.degree_zeros_eq_degree_poles hF (h.xyPowSubOneUnit hq),
      h.poles_xyPowSubOneUnit hq, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      h.degree_inftyPlace hq, Nat.cast_one, mul_one]
    decide
  have hcardZ : Z.support.card ≤ 7 := by
    rw [Divisor.degree_eq_sum_support] at hdegZ
    have hle : (Z.support.card : ℤ) ≤ ∑ Q ∈ Z.support, Z Q * (Q.degree : ℤ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_le_sum fun Q hQ ↦ ?_
      have hpos := (Divisor.mem_support_zeros_iff hF).mp hQ
      have hZ1 : 1 ≤ Z Q := by
        change 1 ≤ Z.coeff Q
        rw [Divisor.coeff_zeros]
        omega
      rw [Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF, Nat.cast_one, mul_one]
      exact hZ1
    omega
  set B : Finset (Fin 27) :=
    Finset.univ.filter (fun i ↦ ¬ (P i).ord (x * y ^ (3 - 1) - 1) = 0)
  set S : Finset (Fin 27) := Finset.univ \ B
  have hB_sub : B.image P ⊆ Z.support := by
    intro Q hQ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hQ
    have hne0 : (P i).ord (x * y ^ (3 - 1) - 1) ≠ 0 := (Finset.mem_filter.mp hi).2
    have hnonneg := h.ord_xyPow_sub_one_nonneg_of_ne_inftyPlace hq (hPne i)
    exact (Divisor.mem_support_zeros_iff hF).mpr (by rw [h.coe_xyPowSubOneUnit hq]; omega)
  have hB_le : B.card ≤ 7 := by
    rw [← Finset.card_image_of_injective B hPinj]
    exact (Finset.card_le_card hB_sub).trans hcardZ
  have hS_ge : 20 ≤ S.card := by
    have hcs : S.card = 27 - B.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS_ge
  let e : Fin 20 ≃ T :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
  let P' : Fin 20 → Place K F := fun j ↦ P (e j).1
  have hP'inj : Function.Injective P' := fun j₁ j₂ hj ↦ e.injective (Subtype.ext (hPinj hj))
  have hP'deg : ∀ j, (P' j).degree = 1 := fun j ↦ hP (e j).1
  have hP'ne : ∀ j, P' j ≠ h.inftyPlace hq := fun j ↦ hPne (e j).1
  have hP'zero : ∀ j, (P' j).ord (x * y ^ (3 - 1) - 1) = 0 := by
    intro j
    have hjS : (e j).1 ∈ S := hTS (e j).2
    have hjB : (e j).1 ∉ B := (Finset.mem_sdiff.mp hjS).2
    simpa [B] using hjB
  have hmon := h.isMonomialEquivalent_goppaEvalCode_zeros_xyPowSubOneUnit hq hP'deg hP'ne hP'zero 1
  have hdeg1Z : Divisor.degree ((1 : ℤ) • Z) = 7 := by rw [one_smul]; exact hdegZ
  have h2g : 2 * (genus K F : ℤ) - 2 = 0 := by
    have hg := h.two_mul_genus_sub_two_eq hq hchar
    norm_num at hg
    exact hg
  have hdim_Z : (Module.finrank K
      (Divisor.goppaEvalCode hP'deg
        (fun j ↦ h.coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero hq (hP'zero j) 1)) : ℤ) = 7 := by
    have hrr := finrank_goppaEvalCode_eq_degree_sub_genus_add_one hF (h.isIntegrallyClosedIn hq)
      hP'inj hP'deg (fun j ↦ h.coeff_zsmul_zeros_xyPowSubOneUnit_eq_zero hq (hP'zero j) 1)
      (by rw [h2g, hdeg1Z]; decide) (by rw [hdeg1Z, Fintype.card_fin]; decide)
    have hgenus : (genus K F : ℤ) = 1 := by omega
    rw [hdeg1Z, hgenus] at hrr; linarith
  exact ⟨F, hField, hAlg, x, y, h, P', hP'deg, hP'ne, hP'zero, hP'inj,
    by exact_mod_cast hdim_Z, hmon⟩

end ConcreteEvaluationWitness

end Papers.arxiv_2506_03397
