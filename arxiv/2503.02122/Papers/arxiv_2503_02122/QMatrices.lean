module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Perrine Jouteur, "Symmetries of the q-deformed real projective line", arXiv:2503.02122 (v2),
https://arxiv.org/abs/2503.02122. Original paper copyright (c) 2026 Perrine Jouteur, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2503_02122/README.md. -/

public import Papers.arxiv_2503_02122.Lambda
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.NumberTheory.Modular.PGLPresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Tactic.FinCases

/-!
# Quantized Matrix Generators and Group Isomorphism for $\mathrm{PGL}_{2,q}(\mathbb{Z})$

Develops the signed right and left $q$-integers over arbitrary rings with invertible $q$, the
quantized matrix generators $R_q, S_q, N_q, J_q, L_q \in \mathrm{GL}_2(\Lambda)$ and their
projective classes in $\mathrm{PGL}_2(\Lambda)$, the quantized Coxeter-modular relations, the
reduced Burau homomorphism from $B_3$, and the group isomorphisms
$\mathrm{PSL}_2(\mathbb{Z}) \simeq \mathrm{PSL}_{2,q}(\mathbb{Z})$ and
$\mathrm{PGL}_2(\mathbb{Z}) \simeq \mathrm{PGL}_{2,q}(\mathbb{Z})$ under standard Lean axioms:

1. **Signed right and left $q$-integers**: `qIntZ`, `qFlatInt`, `qLaurentUnit`, `qIntLaurent`,
   `qFlatLaurent`, recurrence laws, $q \mapsto q^{-1}$ and negation symmetries, ring-homomorphism
   preservation, and $q = 1$ specialization.
2. **Quantized matrix generators**: `matRq`, `matSq`, `matNq`, `matJq`, `matLq` in
   `GL (Fin 2) LambdaRing`, exact integer power formulas `matRq_zpow` and `matLq_zpow`, and
   projective classes `pglRq`, `pglSq`, `pglNq`, `pglJq`, `pglLq` in `PGL(2, LambdaRing)`.
3. **Quantized relations, presentations, uniqueness, Burau map, and group isomorphisms**:
   `psl2qHom`, `pgl2qHom`, `pgl2zPresentedEquiv`, `pgl2qPresentedEquiv`,
   `pgl2qHom_pglN_eq_of_pglT_pglS`, `pgl2qHom_eq_of_pglT_pglS`, `burau3Hom`, `burau3Proj`,
   `psl2qEquiv`, `pgl2qEquiv`, `pglLambdaToRatFunc`, and explicit fractional-linear action formulas
   on `OnePoint (RatFunc ℚ)`.

## Main declarations

* `qIntZ`, `qFlatInt`, `qIntLaurent`, `qFlatLaurent`, `sub_one_mul_qFlatInt_add_one`.
* `matRq`, `matSq`, `matNq`, `matJq`, `matLq`, `pglRq`, `pglSq`, `pglNq`, `pglJq`, `pglLq`.
* `psl2qHom`, `pgl2qHom`, `pgl2zPresentedEquiv`, `pgl2qPresentedEquiv`,
  `pgl2qHom_pglN_eq_of_pglT_pglS`, `pgl2qHom_eq_of_pglT_pglS`, `burau3Hom`, `burau3Proj`,
  `psl2qEquiv`, `pgl2qEquiv`, `pglLambdaToRatFunc`.

## Source correspondence

* Section 1.1 (`\label{qgenerators}`, lines 205–246, 279–287), Section 1.2
  (`\label{qdeformed_GL2}`, lines 316–348), and Section 2.1 (lines 460–575) of
  `arXiv:2503.02122v2` (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open LaurentPolynomial
open scoped MatrixGroups OnePoint Polynomial

/-- Scoped classical decidable equality on `RatFunc ℚ` enabling `OnePoint.instMulActionPGL` on
`OnePoint (RatFunc ℚ)`. -/
noncomputable scoped instance instDecidableEqRatFuncRat : DecidableEq (RatFunc ℚ) :=
  Classical.decEq (RatFunc ℚ)

/-! ### 1. Signed Right and Left $q$-Integers -/

/-- Signed right $q$-integer $[n]_q^\sharp = [n]_q \in A$ for $n \in \mathbb{Z}$ and a unit
$q \in A^\times$ over a ring `A`, defined via `QAnalogue.signedQInt`. -/
def qIntZ {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) : A := QAnalogue.signedQInt q n

theorem qIntZ_def {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q n = QAnalogue.signedQInt q n := by rfl

@[simp, grind =]
theorem qIntZ_natCast {A : Type*} [Ring A] (q : Aˣ) (k : ℕ) :
    qIntZ q (k : ℤ) = QAnalogue.qInt (q : A) k := by rfl

@[simp, grind =]
theorem qIntZ_zero {A : Type*} [Ring A] (q : Aˣ) : qIntZ q 0 = 0 := QAnalogue.signedQInt_zero q

@[simp, grind =]
theorem qIntZ_one {A : Type*} [Ring A] (q : Aˣ) : qIntZ q 1 = 1 := QAnalogue.signedQInt_one q

/-- Right-step recurrence $[n + 1]_q = [n]_q + q^n$ for all $n \in \mathbb{Z}$. -/
theorem qIntZ_succ {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q (n + 1) = qIntZ q n + ((q ^ n : Aˣ) : A) :=
  QAnalogue.signedQInt_succ q n

/-- Predecessor recurrence $[n - 1]_q = [n]_q - q^{n - 1}$ for all $n \in \mathbb{Z}$. -/
theorem qIntZ_sub_one {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q (n - 1) = qIntZ q n - ((q ^ (n - 1) : Aˣ) : A) :=
  QAnalogue.signedQInt_sub_one q n

/-- Addition formula $[m + n]_q = [m]_q + q^m [n]_q$ for all $m, n \in \mathbb{Z}$. -/
theorem qIntZ_add {A : Type*} [Ring A] (q : Aˣ) (m n : ℤ) :
    qIntZ q (m + n) = qIntZ q m + ((q ^ m : Aˣ) : A) * qIntZ q n :=
  QAnalogue.signedQInt_add q m n

/-- Left-step recurrence $[n + 1]_q = 1 + q [n]_q$ for all $n \in \mathbb{Z}$. -/
theorem qIntZ_succ' {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q (n + 1) = 1 + (q : A) * qIntZ q n := by
  rw [add_comm n 1, qIntZ_add, qIntZ_one, zpow_one]

/-- Negation identity $[-n]_q = -q^{-n} [n]_q$ for all $n \in \mathbb{Z}$. -/
theorem qIntZ_neg {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q (-n) = -(((q ^ (-n) : Aˣ) : A) * qIntZ q n) :=
  QAnalogue.signedQInt_neg q n

private lemma unit_zpow_congr {A : Type*} [Ring A] (q : Aˣ) {a b : ℤ} (h : a = b) :
    ((q ^ a : Aˣ) : A) = ((q ^ b : Aˣ) : A) :=
  congrArg (fun m : ℤ ↦ ((q ^ m : Aˣ) : A)) h

/-- Inversion identity $[n]_{q^{-1}} = q^{1 - n} [n]_q$ for all $n \in \mathbb{Z}$. -/
theorem qIntZ_inv {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q⁻¹ n = ((q ^ (1 - n) : Aˣ) : A) * qIntZ q n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hpow : ((q⁻¹ ^ (k : ℤ) : Aˣ) : A) = ((q ^ (1 - ((k : ℤ) + 1)) : Aˣ) : A) := by
      rw [inv_zpow, ← zpow_neg]; exact unit_zpow_congr q (by omega)
    have hmul : ((q ^ (1 - ((k : ℤ) + 1)) : Aˣ) : A) * (q : A) =
        ((q ^ (1 - (k : ℤ)) : Aˣ) : A) := by
      rw [show (q : A) = ((q ^ (1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← zpow_add]
      exact unit_zpow_congr q (by omega)
    rw [qIntZ_succ, ih, hpow, qIntZ_succ' q k, mul_add, mul_one, ← mul_assoc, hmul, add_comm]
  | pred k ih =>
    have hstep := qIntZ_succ q⁻¹ (-(k : ℤ) - 1)
    rw [sub_add_cancel] at hstep
    have hpow : ((q⁻¹ ^ (-(k : ℤ) - 1) : Aˣ) : A) = ((q ^ ((k : ℤ) + 1) : Aˣ) : A) := by
      rw [inv_zpow, ← zpow_neg]; exact unit_zpow_congr q (by omega)
    have hmul : ((q ^ (1 - (-(k : ℤ) - 1)) : Aˣ) : A) * ((q⁻¹ : Aˣ) : A) =
        ((q ^ (1 - -(k : ℤ)) : Aˣ) : A) := by
      rw [show ((q⁻¹ : Aˣ) : A) = ((q ^ (-1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← zpow_add]
      exact unit_zpow_congr q (by omega)
    have hrhs : ((q ^ (1 - (-(k : ℤ) - 1)) : Aˣ) : A) * qIntZ q (-(k : ℤ) - 1) =
        ((q ^ (1 - -(k : ℤ)) : Aˣ) : A) * qIntZ q (-(k : ℤ)) - ((q ^ ((k : ℤ) + 1) : Aˣ) : A) := by
      have hsub := qIntZ_succ' q (-(k : ℤ) - 1)
      rw [sub_add_cancel] at hsub
      have h1 : (q : A) * qIntZ q (-(k : ℤ) - 1) = qIntZ q (-(k : ℤ)) - 1 := by rw [hsub]; abel
      calc
        ((q ^ (1 - (-(k : ℤ) - 1)) : Aˣ) : A) * qIntZ q (-(k : ℤ) - 1)
            = (((q ^ (1 - (-(k : ℤ) - 1)) : Aˣ) : A) * ((q⁻¹ : Aˣ) : A)) *
                ((q : A) * qIntZ q (-(k : ℤ) - 1)) := by
              simp only [mul_assoc, Units.inv_mul_cancel_left]
        _ = ((q ^ (1 - -(k : ℤ)) : Aˣ) : A) * (qIntZ q (-(k : ℤ)) - 1) := by rw [hmul, h1]
        _ = ((q ^ (1 - -(k : ℤ)) : Aˣ) : A) * qIntZ q (-(k : ℤ)) -
              ((q ^ ((k : ℤ) + 1) : Aˣ) : A) := by
              rw [mul_sub, mul_one, unit_zpow_congr q (by omega : 1 - -(k : ℤ) = (k : ℤ) + 1)]
    rw [hrhs, ← ih, ← hpow, hstep, add_sub_cancel_right]

/-- Telescoping identity $(q - 1) [n]_q = q^n - 1$ for all $n \in \mathbb{Z}$. -/
theorem sub_one_mul_qIntZ {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    ((q : A) - 1) * qIntZ q n = ((q ^ n : Aˣ) : A) - 1 := by
  rw [qIntZ_def, show (q : A) - 1 = -(1 - (q : A)) by abel, neg_mul,
    QAnalogue.one_sub_mul_signedQInt, neg_sub]

/-- Telescoping identity $(q - 1) [n]_q + 1 = q^n$ for all $n \in \mathbb{Z}$. -/
theorem sub_one_mul_qIntZ_add_one {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    ((q : A) - 1) * qIntZ q n + 1 = ((q ^ n : Aˣ) : A) := by
  rw [sub_one_mul_qIntZ, sub_add_cancel]

/-- Right telescoping identity $[n]_q (q - 1) = q^n - 1$ for all $n \in \mathbb{Z}$. -/
theorem qIntZ_mul_sub_one {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qIntZ q n * ((q : A) - 1) = ((q ^ n : Aˣ) : A) - 1 :=
  QAnalogue.signedQInt_mul_sub_one q n

/-- Ring homomorphisms preserve signed right $q$-integers. -/
theorem map_qIntZ {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (q : Aˣ) (n : ℤ) :
    f (qIntZ q n) = qIntZ (Units.map f.toMonoidHom q) n :=
  QAnalogue.map_signedQInt f q n

@[simp, grind =]
theorem qIntZ_one_left {A : Type*} [Ring A] (n : ℤ) : qIntZ (1 : Aˣ) n = (n : A) :=
  QAnalogue.signedQInt_one_left n

/-- Signed left $q$-integer $[n]_q^\flat = [n - 1]_q + q^n \in A$ for $n \in \mathbb{Z}$ and a
unit $q \in A^\times$ over a ring `A`. -/
def qFlatInt {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) : A :=
  qIntZ q (n - 1) + ((q ^ n : Aˣ) : A)

theorem qFlatInt_def {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qFlatInt q n = qIntZ q (n - 1) + ((q ^ n : Aˣ) : A) := by rfl

@[simp, grind =]
theorem qFlatInt_zero {A : Type*} [Ring A] (q : Aˣ) :
    qFlatInt q 0 = 1 - ((q⁻¹ : Aˣ) : A) := by
  have h := qIntZ_succ q (-1)
  rw [neg_add_cancel, qIntZ_zero, zpow_neg_one] at h
  rw [qFlatInt_def, zero_sub, eq_neg_of_add_eq_zero_left h.symm, zpow_zero, Units.val_one,
    neg_add_eq_sub]

@[simp, grind =]
theorem qFlatInt_one {A : Type*} [Ring A] (q : Aˣ) : qFlatInt q 1 = (q : A) := by
  rw [qFlatInt_def, sub_self, qIntZ_zero, zero_add, zpow_one]

/-- Left-step recurrence $[n + 1]_q^\flat = q [n]_q^\flat + 1$ for all $n \in \mathbb{Z}$. -/
theorem qFlatInt_succ {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qFlatInt q (n + 1) = (q : A) * qFlatInt q n + 1 := by
  rw [qFlatInt_def, add_sub_cancel_right, qFlatInt_def, mul_add]
  have hpow : (q : A) * ((q ^ n : Aˣ) : A) = ((q ^ (n + 1) : Aˣ) : A) := by
    rw [show (q : A) = ((q ^ (1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← zpow_add, add_comm 1 n]
  have hrec := qIntZ_succ' q (n - 1)
  rw [sub_add_cancel] at hrec
  rw [hpow, hrec]; abel

/-- Inversion expansion $[n]_{q^{-1}}^\flat = q^{2 - n} [n - 1]_q + q^{-n}$ for $n \in \mathbb{Z}$.
-/
theorem qFlatInt_inv {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qFlatInt q⁻¹ n = ((q ^ (2 - n) : Aˣ) : A) * qIntZ q (n - 1) + ((q ^ (-n) : Aˣ) : A) := by
  rw [qFlatInt_def, qIntZ_inv, unit_zpow_congr q (by omega : 1 - (n - 1) = 2 - n),
    inv_zpow, ← zpow_neg]

/-- Negation symmetry $[-n]_q^\flat = -q^{-1} [n]_{q^{-1}}^\flat$ for all $n \in \mathbb{Z}$. -/
theorem qFlatInt_neg {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    qFlatInt q (-n) = -(((q⁻¹ : Aˣ) : A) * qFlatInt q⁻¹ n) := by
  rw [qFlatInt_def, qFlatInt_inv, mul_add]
  have h1 : ((q⁻¹ : Aˣ) : A) * (((q ^ (2 - n) : Aˣ) : A) * qIntZ q (n - 1)) =
      ((q ^ (1 - n) : Aˣ) : A) * qIntZ q (n - 1) := by
    rw [← mul_assoc, show ((q⁻¹ : Aˣ) : A) = ((q ^ (-1 : ℤ) : Aˣ) : A) by simp,
      ← Units.val_mul, ← zpow_add, unit_zpow_congr q (by omega : -1 + (2 - n) = 1 - n)]
  have h2 : ((q⁻¹ : Aˣ) : A) * ((q ^ (-n) : Aˣ) : A) = ((q ^ (-n - 1) : Aˣ) : A) := by
    rw [show ((q⁻¹ : Aˣ) : A) = ((q ^ (-1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← zpow_add,
      unit_zpow_congr q (by omega : -1 + -n = -n - 1)]
  have hrec : qIntZ q n = 1 + (q : A) * qIntZ q (n - 1) := by
    simpa [sub_add_cancel] using qIntZ_succ' q (n - 1)
  have hmul : ((q ^ (-n) : Aˣ) : A) * ((q : A) * qIntZ q (n - 1)) =
      ((q ^ (1 - n) : Aˣ) : A) * qIntZ q (n - 1) := by
    rw [← mul_assoc, show (q : A) = ((q ^ (1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← zpow_add,
      unit_zpow_congr q (by omega : -n + 1 = 1 - n)]
  rw [h1, h2, qIntZ_sub_one q (-n), qIntZ_neg, hrec, mul_add, mul_one, hmul]; abel

/-- Fundamental cyclotomic identity $(q - 1) [n]_q^\flat + 1 = q^{n - 1} (q^2 - q + 1)$ for all
$n \in \mathbb{Z}$. -/
theorem sub_one_mul_qFlatInt_add_one {A : Type*} [Ring A] (q : Aˣ) (n : ℤ) :
    ((q : A) - 1) * qFlatInt q n + 1 =
      ((q ^ (n - 1) : Aˣ) : A) * ((q : A) ^ 2 - (q : A) + 1) := by
  rw [qFlatInt_def, mul_add, sub_one_mul_qIntZ]
  have hqn : ((q ^ n : Aˣ) : A) = ((q ^ (n - 1) : Aˣ) : A) * (q : A) := by
    rw [show (q : A) = ((q ^ (1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← zpow_add,
      unit_zpow_congr q (by omega : n - 1 + 1 = n)]
  have hcomm : ((q : A) - 1) * (((q ^ (n - 1) : Aˣ) : A) * (q : A)) =
      ((q ^ (n - 1) : Aˣ) : A) * ((q : A) ^ 2 - (q : A)) := by
    have hq_comm : (q : A) * ((q ^ (n - 1) : Aˣ) : A) = ((q ^ (n - 1) : Aˣ) : A) * (q : A) := by
      rw [show (q : A) = ((q ^ (1 : ℤ) : Aˣ) : A) by simp, ← Units.val_mul, ← Units.val_mul,
        ← zpow_add, ← zpow_add, add_comm]
    rw [sub_mul, one_mul, ← mul_assoc, hq_comm, mul_assoc, ← sq, ← mul_sub]
  rw [hqn, hcomm, mul_add, mul_sub, mul_one]; abel

/-- Ring homomorphisms preserve signed left $q$-integers. -/
theorem map_qFlatInt {A B : Type*} [Ring A] [Ring B] (f : A →+* B) (q : Aˣ) (n : ℤ) :
    f (qFlatInt q n) = qFlatInt (Units.map f.toMonoidHom q) n := by
  rw [qFlatInt_def, map_add, map_qIntZ, qFlatInt_def]
  congr 1
  change f ((q ^ n : Aˣ) : A) = (((Units.map f.toMonoidHom q) ^ n : Bˣ) : B)
  rw [← map_zpow]; rfl

@[simp, grind =]
theorem qFlatInt_one_left {A : Type*} [Ring A] (n : ℤ) : qFlatInt (1 : Aˣ) n = (n : A) := by
  rw [qFlatInt_def, qIntZ_one_left, one_zpow, Units.val_one, Int.cast_sub, Int.cast_one,
    sub_add_cancel]

/-- The indeterminate `T 1` as an explicit unit in `ℤ[q, q⁻¹]ˣ`. -/
noncomputable def qLaurentUnit : ℤ[T;T⁻¹]ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add, add_neg_cancel, T_zero]
  inv_val := by rw [← T_add, neg_add_cancel, T_zero]

@[simp, grind =]
theorem val_qLaurentUnit : (qLaurentUnit : ℤ[T;T⁻¹]) = T 1 := by rfl

@[simp, grind =]
theorem val_qLaurentUnit_inv : ((qLaurentUnit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by rfl

@[simp]
theorem val_qLaurentUnit_zpow (n : ℤ) :
    ((qLaurentUnit ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, val_qLaurentUnit, ← T_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, val_qLaurentUnit_inv, ← T_add, ← sub_eq_add_neg]

/-- Signed right $q$-integer $[n]_q^\sharp \in \mathbb{Z}[q, q^{-1}]$. -/
noncomputable def qIntLaurent (n : ℤ) : ℤ[T;T⁻¹] := qIntZ qLaurentUnit n

theorem qIntLaurent_def (n : ℤ) : qIntLaurent n = qIntZ qLaurentUnit n := by rfl

/-- Signed left $q$-integer $[n]_q^\flat \in \mathbb{Z}[q, q^{-1}]$. -/
noncomputable def qFlatLaurent (n : ℤ) : ℤ[T;T⁻¹] := qFlatInt qLaurentUnit n

theorem qFlatLaurent_def (n : ℤ) : qFlatLaurent n = qFlatInt qLaurentUnit n := by rfl

@[simp, grind =]
theorem laurentToLambda_qIntLaurent (n : ℤ) :
    laurentToLambda (qIntLaurent n) = qIntZ qUnit n := by
  have hu : Units.map laurentToLambda.toMonoidHom qLaurentUnit = qUnit :=
    Units.ext (by rw [Units.coe_map, val_qLaurentUnit, val_qUnit, qElem_def]; rfl)
  rw [qIntLaurent_def, map_qIntZ, hu]

@[simp, grind =]
theorem laurentToLambda_qFlatLaurent (n : ℤ) :
    laurentToLambda (qFlatLaurent n) = qFlatInt qUnit n := by
  have hu : Units.map laurentToLambda.toMonoidHom qLaurentUnit = qUnit :=
    Units.ext (by rw [Units.coe_map, val_qLaurentUnit, val_qUnit, qElem_def]; rfl)
  rw [qFlatLaurent_def, map_qFlatInt, hu]

@[simp, grind =]
theorem evalOneLaurent_qIntLaurent (n : ℤ) : evalOneLaurent (qIntLaurent n) = n := by
  have hu : Units.map evalOneLaurent.toMonoidHom qLaurentUnit = 1 :=
    Units.ext (evalOneLaurent_T 1)
  rw [qIntLaurent_def, map_qIntZ, hu, qIntZ_one_left, Int.cast_id]

@[simp, grind =]
theorem evalOneLaurent_qFlatLaurent (n : ℤ) : evalOneLaurent (qFlatLaurent n) = n := by
  have hu : Units.map evalOneLaurent.toMonoidHom qLaurentUnit = 1 :=
    Units.ext (evalOneLaurent_T 1)
  rw [qFlatLaurent_def, map_qFlatInt, hu, qFlatInt_one_left, Int.cast_id]

/-! ### 2. Quantized Matrix Generators in $\mathrm{GL}_2(\Lambda)$ and $\mathrm{PGL}_2(\Lambda)$ -/

private def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

private lemma mat2_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mat2_one {R : Type*} [Semiring R] :
    mat2 (1 : R) 0 0 1 = (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma scalar_val_eq_mat2 {R : Type*} [CommRing R] (u : Rˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) R) =
      mat2 (u : R) 0 0 (u : R) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2, Matrix.GeneralLinearGroup.coe_scalar]

private lemma mat2_eq_entries {R : Type*} (M : Matrix (Fin 2) (Fin 2) R) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private lemma smul_mat2 {R : Type*} [Semiring R] (k a b c d : R) :
    k • mat2 a b c d = mat2 (k * a) (k * b) (k * c) (k * d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat2]

private def gl2OfDet {R : Type*} [CommRing R] (a b c d : R) (u : Rˣ)
    (hd : a * d - b * c = (u : R)) : GL (Fin 2) R where
  val := mat2 a b c d
  inv :=
    let s : R := ((u⁻¹ : Rˣ) : R)
    mat2 (s * d) (-(s * b)) (-(s * c)) (s * a)
  val_inv := by
    have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
    dsimp only; rw [mat2_mul, ← mat2_one]; congr 1
    · linear_combination ((u⁻¹ : Rˣ) : R) * hd + hu
    · ring
    · ring
    · linear_combination ((u⁻¹ : Rˣ) : R) * hd + hu
  inv_val := by
    have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := Units.mul_inv u
    dsimp only; rw [mat2_mul, ← mat2_one]; congr 1
    · linear_combination ((u⁻¹ : Rˣ) : R) * hd + hu
    · ring
    · ring
    · linear_combination ((u⁻¹ : Rˣ) : R) * hd + hu

private lemma det_gl2OfDet {R : Type*} [CommRing R] (a b c d : R) (u : Rˣ)
    (hd : a * d - b * c = (u : R)) : (gl2OfDet a b c d u hd).det = u := by
  ext; rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]; exact hd

private lemma toRatFunc_qUnit_inv :
    toRatFunc ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) = (RatFunc.X : RatFunc ℚ)⁻¹ := by
  rw [val_qUnit_inv, toRatFunc_laurentToLambda, laurentToRatFunc_T, zpow_neg_one]

private lemma eq_of_toRatFunc {x y : LambdaRing} (h : toRatFunc x = toRatFunc y) : x = y :=
  toRatFunc_injective h

/-- Quantized translation matrix $R_q = \begin{pmatrix} q & 1 \\ 0 & 1 \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
noncomputable def matRq : GL (Fin 2) LambdaRing :=
  gl2OfDet qElem 1 0 1 qUnit (by simp)

@[simp, grind =]
theorem matRq_apply (i j : Fin 2) :
    (matRq : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with | 0, 0 => qElem | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => 1 := by rfl

@[simp, grind =]
theorem det_matRq : matRq.det = qUnit := det_gl2OfDet _ _ _ _ _ _

private lemma matRq_val : (matRq : Matrix (Fin 2) (Fin 2) LambdaRing) = mat2 qElem 1 0 1 := rfl

private lemma matRq_inv_val :
    ((matRq⁻¹ : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      mat2 ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)
        (-((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) 0 1 := by
  change mat2 _ _ _ _ = _
  congr 1 <;> simp [← val_qUnit]

private lemma matRq_zpow_val (n : ℤ) :
    ((matRq ^ n : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      mat2 ((qUnit ^ n : LambdaRingˣ) : LambdaRing) (qIntZ qUnit n) 0 1 := by
  induction n using Int.induction_on with
  | zero => simp [mat2_one]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, matRq_val, mat2_mul]
    congr 1
    · simp [zpow_add_one, Units.val_mul]
    · simp [qIntZ_succ, add_comm]
    · ring
    · ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, matRq_inv_val, mat2_mul]
    congr 1
    · simp [zpow_sub_one, Units.val_mul]
    · simp only [mul_neg, mul_one, qIntZ_sub_one, zpow_sub_one, Units.val_mul]; abel
    · ring
    · ring

/-- Closed-form integer powers $R_q^n = \begin{pmatrix} q^n & [n]_q \\ 0 & 1 \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
theorem matRq_zpow (n : ℤ) (i j : Fin 2) :
    ((matRq ^ n : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with
      | 0, 0 => ((qUnit ^ n : LambdaRingˣ) : LambdaRing)
      | 0, 1 => qIntZ qUnit n
      | 1, 0 => 0
      | 1, 1 => 1 := by
  rw [matRq_zpow_val]; rfl

/-- Quantized modular inversion $S_q = \begin{pmatrix} 0 & -q^{-1} \\ 1 & 0 \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
noncomputable def matSq : GL (Fin 2) LambdaRing :=
  gl2OfDet 0 (-((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) 1 0 qUnit⁻¹ (by simp)

@[simp, grind =]
theorem matSq_apply (i j : Fin 2) :
    (matSq : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with
      | 0, 0 => 0 | 0, 1 => -((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) | 1, 0 => 1 | 1, 1 => 0 := by
  rfl

@[simp, grind =]
theorem det_matSq : matSq.det = qUnit⁻¹ := det_gl2OfDet _ _ _ _ _ _

private lemma matSq_val :
    (matSq : Matrix (Fin 2) (Fin 2) LambdaRing) =
      mat2 0 (-((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) 1 0 := rfl

/-- Quantized reflection $N_q = \begin{pmatrix} -1 & 1 - q^{-1} \\ q - 1 & 1 \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
noncomputable def matNq : GL (Fin 2) LambdaRing :=
  gl2OfDet (-1) (1 - ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) (qElem - 1) 1 (-qUnit⁻¹ * tUnit) <| by
    apply eq_of_toRatFunc
    simp only [map_sub, map_mul, map_neg, map_one, Units.val_mul, Units.val_neg, val_tUnit,
      toRatFunc_qElem, toRatFunc_tElem, toRatFunc_qUnit_inv]
    have hX := RatFunc.X_ne_zero (K := ℚ); field_simp; ring

@[simp, grind =]
theorem matNq_apply (i j : Fin 2) :
    (matNq : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with
      | 0, 0 => -1
      | 0, 1 => 1 - ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)
      | 1, 0 => qElem - 1
      | 1, 1 => 1 := by rfl

@[simp, grind =]
theorem det_matNq : matNq.det = -qUnit⁻¹ * tUnit := det_gl2OfDet _ _ _ _ _ _

private lemma matNq_val :
    (matNq : Matrix (Fin 2) (Fin 2) LambdaRing) =
      mat2 (-1) (1 - ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) (qElem - 1) 1 := rfl

/-- Quantized reciprocal involution $J_q = \begin{pmatrix} q - 1 & 1 \\ q & 1 - q \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
noncomputable def matJq : GL (Fin 2) LambdaRing :=
  gl2OfDet (qElem - 1) 1 qElem (1 - qElem) (-tUnit) (by simp [tElem_eq]; ring)

@[simp, grind =]
theorem matJq_apply (i j : Fin 2) :
    (matJq : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with
      | 0, 0 => qElem - 1 | 0, 1 => 1 | 1, 0 => qElem | 1, 1 => 1 - qElem := by rfl

@[simp, grind =]
theorem det_matJq : matJq.det = -tUnit := det_gl2OfDet _ _ _ _ _ _

private lemma matJq_val :
    (matJq : Matrix (Fin 2) (Fin 2) LambdaRing) = mat2 (qElem - 1) 1 qElem (1 - qElem) := rfl

/-- Matrix-level relation $J_q = q N_q S_q$ in `GL (Fin 2) LambdaRing`. -/
theorem matJq_eq_scalar_mul_matNq_mul_matSq :
    matJq = Matrix.GeneralLinearGroup.scalar (Fin 2) qUnit * (matNq * matSq) := by
  apply Units.ext
  simp only [Units.val_mul, scalar_val_eq_mat2, matJq_val, matNq_val, matSq_val, mat2_mul]
  congr 1 <;> apply eq_of_toRatFunc <;>
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, val_qUnit, toRatFunc_qElem,
      toRatFunc_qUnit_inv] <;>
    have hX := RatFunc.X_ne_zero (K := ℚ) <;> field_simp <;> ring

/-- Quantized lower-triangular matrix $L_q = \begin{pmatrix} q & 0 \\ q & 1 \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
noncomputable def matLq : GL (Fin 2) LambdaRing :=
  gl2OfDet qElem 0 qElem 1 qUnit (by simp)

@[simp, grind =]
theorem matLq_apply (i j : Fin 2) :
    (matLq : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with | 0, 0 => qElem | 0, 1 => 0 | 1, 0 => qElem | 1, 1 => 1 := by rfl

@[simp, grind =]
theorem det_matLq : matLq.det = qUnit := det_gl2OfDet _ _ _ _ _ _

private lemma matLq_val : (matLq : Matrix (Fin 2) (Fin 2) LambdaRing) = mat2 qElem 0 qElem 1 := rfl

private lemma matLq_inv_val :
    ((matLq⁻¹ : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      mat2 ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) 0 (-1) 1 := by
  change mat2 _ _ _ _ = _
  congr 1 <;> simp [← val_qUnit]

/-- Exact matrix factorization $L_q = R_q S_q R_q$ in `GL (Fin 2) LambdaRing`. -/
theorem matLq_eq_matRq_mul_matSq_mul_matRq : matLq = matRq * matSq * matRq := by
  apply Units.ext
  simp only [Units.val_mul, matLq_val, matRq_val, matSq_val, mat2_mul]
  congr 1 <;> apply eq_of_toRatFunc <;>
    simp only [map_add, map_mul, map_neg, map_one, map_zero, toRatFunc_qElem,
      toRatFunc_qUnit_inv] <;>
    have hX := RatFunc.X_ne_zero (K := ℚ) <;> field_simp <;> ring

private lemma matLq_zpow_val (n : ℤ) :
    ((matLq ^ n : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) =
      mat2 ((qUnit ^ n : LambdaRingˣ) : LambdaRing) 0 (qElem * qIntZ qUnit n) 1 := by
  induction n using Int.induction_on with
  | zero => simp [mat2_one]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, matLq_val, mat2_mul]
    congr 1
    · simp [zpow_add_one, Units.val_mul]
    · ring
    · rw [qIntZ_succ', val_qUnit]; ring
    · ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, matLq_inv_val, mat2_mul]
    congr 1
    · simp [zpow_sub_one, Units.val_mul]
    · ring
    · have hrec : qIntZ qUnit (-(k : ℤ)) = 1 + qElem * qIntZ qUnit (-(k : ℤ) - 1) := by
        simpa [sub_add_cancel, val_qUnit] using qIntZ_succ' qUnit (-(k : ℤ) - 1)
      have hq : qElem * ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) = 1 := by
        rw [← val_qUnit, Units.mul_inv]
      rw [hrec]
      linear_combination (1 + qElem * qIntZ qUnit (-(k : ℤ) - 1)) * hq
    · ring

/-- Closed-form integer powers $L_q^n = \begin{pmatrix} q^n & 0 \\ q [n]_q & 1 \end{pmatrix}$ in
`GL (Fin 2) LambdaRing`. -/
theorem matLq_zpow (n : ℤ) (i j : Fin 2) :
    ((matLq ^ n : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with
      | 0, 0 => ((qUnit ^ n : LambdaRingˣ) : LambdaRing)
      | 0, 1 => 0
      | 1, 0 => qElem * qIntZ qUnit n
      | 1, 1 => 1 := by
  rw [matLq_zpow_val]; rfl

/-- Projective class of $R_q$ in `PGL(2, LambdaRing)`. -/
noncomputable def pglRq : PGL(2, LambdaRing) := Matrix.ProjGenLinGroup.mk matRq

/-- Projective class of $S_q$ in `PGL(2, LambdaRing)`. -/
noncomputable def pglSq : PGL(2, LambdaRing) := Matrix.ProjGenLinGroup.mk matSq

/-- Projective class of $N_q$ in `PGL(2, LambdaRing)`. -/
noncomputable def pglNq : PGL(2, LambdaRing) := Matrix.ProjGenLinGroup.mk matNq

/-- Projective class of $J_q$ in `PGL(2, LambdaRing)`. -/
noncomputable def pglJq : PGL(2, LambdaRing) := Matrix.ProjGenLinGroup.mk matJq

/-- Projective class of $L_q$ in `PGL(2, LambdaRing)`. -/
noncomputable def pglLq : PGL(2, LambdaRing) := Matrix.ProjGenLinGroup.mk matLq

theorem pglRq_def : pglRq = Matrix.ProjGenLinGroup.mk matRq := by rfl
theorem pglSq_def : pglSq = Matrix.ProjGenLinGroup.mk matSq := by rfl
theorem pglNq_def : pglNq = Matrix.ProjGenLinGroup.mk matNq := by rfl
theorem pglJq_def : pglJq = Matrix.ProjGenLinGroup.mk matJq := by rfl
theorem pglLq_def : pglLq = Matrix.ProjGenLinGroup.mk matLq := by rfl

@[simp]
theorem pglJq_eq_pglNq_mul_pglSq : pglJq = pglNq * pglSq := by
  rw [pglJq_def, matJq_eq_scalar_mul_matNq_mul_matSq, map_mul,
    Matrix.ProjGenLinGroup.mk_scalar, one_mul, map_mul, ← pglNq_def, ← pglSq_def]

@[simp]
theorem pglLq_eq_pglRq_mul_pglSq_mul_pglRq : pglLq = pglRq * pglSq * pglRq := by
  rw [pglLq_def, matLq_eq_matRq_mul_matSq_mul_matRq, map_mul, map_mul, ← pglRq_def, ← pglSq_def]

/-! ### 3. Quantized Relations and Group Isomorphisms -/

private lemma matSq_sq :
    matSq ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-qUnit⁻¹) := by
  apply Units.ext
  simp only [sq, Units.val_mul, Units.val_neg, scalar_val_eq_mat2, matSq_val, mat2_mul]
  congr 1 <;> ring

private lemma eq_of_ratFunc_X {x y : LambdaRing}
    (h : (RatFunc.X : RatFunc ℚ) ≠ 0 → toRatFunc x = toRatFunc y) : x = y :=
  toRatFunc_injective (h RatFunc.X_ne_zero)

private lemma matRq_mul_matSq_pow_three :
    (matRq * matSq) ^ 3 = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1) := by
  apply Units.ext
  simp only [pow_three, Units.val_mul, Units.val_neg, Units.val_one, scalar_val_eq_mat2,
    matRq_val, matSq_val, mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_mul, map_neg, map_one, map_zero, toRatFunc_qElem, toRatFunc_qUnit_inv]
    field_simp; ring

/-- Matrix relation $N_q^2 = q^{-1} t I$ in `GL (Fin 2) LambdaRing`. -/
theorem matNq_sq :
    matNq ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit⁻¹ * tUnit) := by
  apply Units.ext; simp only [sq, Units.val_mul, scalar_val_eq_mat2, matNq_val, mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, val_tUnit, toRatFunc_qElem,
      toRatFunc_tElem, toRatFunc_qUnit_inv]; field_simp; ring

/-- Matrix relation $(N_q R_q)^2 = t I$ in `GL (Fin 2) LambdaRing`. -/
theorem matNq_mul_matRq_sq :
    (matNq * matRq) ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) tUnit := by
  apply Units.ext; simp only [sq, Units.val_mul, scalar_val_eq_mat2, matNq_val, matRq_val, mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, val_tUnit, toRatFunc_qElem,
      toRatFunc_tElem, toRatFunc_qUnit_inv]; field_simp; ring

/-- Matrix relation $(N_q S_q)^2 = q^{-2} t I$ in `GL (Fin 2) LambdaRing`. -/
theorem matNq_mul_matSq_sq :
    (matNq * matSq) ^ 2 = Matrix.GeneralLinearGroup.scalar (Fin 2) (qUnit⁻¹ ^ 2 * tUnit) := by
  apply Units.ext; simp only [sq, Units.val_mul, scalar_val_eq_mat2, matNq_val, matSq_val, mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, val_tUnit, toRatFunc_qElem,
      toRatFunc_tElem, toRatFunc_qUnit_inv]; field_simp; ring

/-- Projective relation $S_q^2 = 1$ in `PGL(2, LambdaRing)`. -/
@[simp] theorem pglSq_sq : pglSq ^ 2 = 1 := by
  rw [pglSq_def, ← map_pow, matSq_sq, Matrix.ProjGenLinGroup.mk_scalar]

/-- Projective relation $(R_q S_q)^3 = 1$ in `PGL(2, LambdaRing)`. -/
@[simp] theorem pglRq_mul_pglSq_pow_three : (pglRq * pglSq) ^ 3 = 1 := by
  rw [pglRq_def, pglSq_def, ← map_mul, ← map_pow, matRq_mul_matSq_pow_three,
    Matrix.ProjGenLinGroup.mk_scalar]

/-- Projective relation $N_q^2 = 1$ in `PGL(2, LambdaRing)`. -/
@[simp] theorem pglNq_sq : pglNq ^ 2 = 1 := by
  rw [pglNq_def, ← map_pow, matNq_sq, Matrix.ProjGenLinGroup.mk_scalar]

/-- Projective relation $(N_q R_q)^2 = 1$ in `PGL(2, LambdaRing)`. -/
@[simp] theorem pglNq_mul_pglRq_sq : (pglNq * pglRq) ^ 2 = 1 := by
  rw [pglNq_def, pglRq_def, ← map_mul, ← map_pow, matNq_mul_matRq_sq,
    Matrix.ProjGenLinGroup.mk_scalar]

/-- Projective relation $(N_q S_q)^2 = 1$ in `PGL(2, LambdaRing)`. -/
@[simp] theorem pglNq_mul_pglSq_sq : (pglNq * pglSq) ^ 2 = 1 := by
  rw [pglNq_def, pglSq_def, ← map_mul, ← map_pow, matNq_mul_matSq_sq,
    Matrix.ProjGenLinGroup.mk_scalar]

/-- Matrix identity $R_q^{-1} J_q R_q J_q R_q^{-1} = t S_q$ in `GL (Fin 2) LambdaRing`. -/
theorem matRq_inv_mul_matJq_mul_matRq_mul_matJq_mul_matRq_inv :
    matRq⁻¹ * matJq * matRq * matJq * matRq⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin 2) tUnit * matSq := by
  apply Units.ext
  simp only [Units.val_mul, scalar_val_eq_mat2, matRq_inv_val, matJq_val, matRq_val, matSq_val,
    mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, val_tUnit, toRatFunc_qElem,
      toRatFunc_tElem, toRatFunc_qUnit_inv]; field_simp; ring

/-- Matrix identity $J_q R_q J_q R_q^{-1} J_q R_q = t q N_q$ in `GL (Fin 2) LambdaRing`. -/
theorem matJq_mul_matRq_mul_matJq_mul_matRq_inv_mul_matJq_mul_matRq :
    matJq * matRq * matJq * matRq⁻¹ * matJq * matRq =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (tUnit * qUnit) * matNq := by
  apply Units.ext
  simp only [Units.val_mul, scalar_val_eq_mat2, matJq_val, matRq_val, matRq_inv_val, matNq_val,
    mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_zero, val_tUnit, val_qUnit,
      toRatFunc_qElem, toRatFunc_tElem, toRatFunc_qUnit_inv]; field_simp; ring

/-- Projective identity $R_q^{-1} J_q R_q J_q R_q^{-1} = S_q$ in `PGL(2, LambdaRing)`. -/
theorem pglRq_inv_mul_pglJq_mul_pglRq_mul_pglJq_mul_pglRq_inv :
    pglRq⁻¹ * pglJq * pglRq * pglJq * pglRq⁻¹ = pglSq := by
  rw [pglRq_def, pglJq_def, pglSq_def, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    matRq_inv_mul_matJq_mul_matRq_mul_matJq_mul_matRq_inv, map_mul,
    Matrix.ProjGenLinGroup.mk_scalar, one_mul]

/-- Projective identity $J_q R_q J_q R_q^{-1} J_q R_q = N_q$ in `PGL(2, LambdaRing)`. -/
theorem pglJq_mul_pglRq_mul_pglJq_mul_pglRq_inv_mul_pglJq_mul_pglRq :
    pglJq * pglRq * pglJq * pglRq⁻¹ * pglJq * pglRq = pglNq := by
  rw [pglRq_def, pglJq_def, pglNq_def, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, matJq_mul_matRq_mul_matJq_mul_matRq_inv_mul_matJq_mul_matRq, map_mul,
    Matrix.ProjGenLinGroup.mk_scalar, one_mul]

/-- Quantized modular group homomorphism $\mathrm{PSL}_2(\mathbb{Z}) \to \mathrm{PGL}_2(\Lambda)$
sending $S \mapsto S_q$ and $R S \mapsto R_q S_q$. -/
noncomputable def psl2qHom : PSL(2, ℤ) →* PGL(2, LambdaRing) :=
  ModularGroup.psl2zLift pglSq (pglRq * pglSq) pglSq_sq pglRq_mul_pglSq_pow_three

@[simp, grind =]
theorem psl2qHom_coe_S : psl2qHom (ModularGroup.S : PSL(2, ℤ)) = pglSq :=
  ModularGroup.psl2zLift_coe_S pglSq (pglRq * pglSq) pglSq_sq pglRq_mul_pglSq_pow_three

@[simp, grind =]
theorem psl2qHom_coe_T : psl2qHom (ModularGroup.T : PSL(2, ℤ)) = pglRq := by
  have hT : (ModularGroup.T : PSL(2, ℤ)) =
      ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * ModularGroup.S := by
    rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
  rw [hT, map_mul, psl2qHom, ModularGroup.psl2zLift_coe_T_mul_coe_S,
    ModularGroup.psl2zLift_coe_S, mul_assoc, ← sq, pglSq_sq, mul_one]

/-- Quantized projective linear group homomorphism
$\mathrm{PGL}_2(\mathbb{Z}) \to \mathrm{PGL}_2(\Lambda)$ sending
$R \mapsto R_q$, $S \mapsto S_q$, and $N \mapsto N_q$. -/
noncomputable def pgl2qHom : PGL(2, ℤ) →* PGL(2, LambdaRing) :=
  ModularGroup.pgl2zLift pglRq pglSq pglNq pglSq_sq pglRq_mul_pglSq_pow_three
    pglNq_sq pglNq_mul_pglRq_sq pglNq_mul_pglSq_sq

@[simp, grind =] theorem pgl2qHom_pglT : pgl2qHom ModularGroup.pglT = pglRq :=
  ModularGroup.pgl2zLift_pglT _ _ _ _ _ _ _ _

@[simp, grind =] theorem pgl2qHom_pglS : pgl2qHom ModularGroup.pglS = pglSq :=
  ModularGroup.pgl2zLift_pglS _ _ _ _ _ _ _ _

@[simp, grind =] theorem pgl2qHom_pglN : pgl2qHom ModularGroup.pglN = pglNq :=
  ModularGroup.pgl2zLift_pglN _ _ _ _ _ _ _ _

@[simp, grind =] theorem pgl2qHom_pglJ : pgl2qHom ModularGroup.pglJ = pglJq := by
  rw [ModularGroup.pglJ_def, map_mul, pgl2qHom_pglN, pgl2qHom_pglS, pglJq_eq_pglNq_mul_pglSq]

/-- Compatibility of `pgl2qHom` with `psl2qHom` along `PSL(2, ℤ) →* PGL(2, ℤ)`. -/
@[simp] theorem pgl2qHom_toPGL (γ : PSL(2, ℤ)) :
    pgl2qHom (Matrix.ProjectiveSpecialLinearGroup.toPGL γ) = psl2qHom γ := by
  let φ : PSL(2, ℤ) →* PGL(2, LambdaRing) :=
    pgl2qHom.comp Matrix.ProjectiveSpecialLinearGroup.toPGL
  have hS : φ (ModularGroup.S : PSL(2, ℤ)) = pglSq := by
    change pgl2qHom (Matrix.ProjectiveSpecialLinearGroup.toPGL ModularGroup.S) = pglSq
    rw [← ModularGroup.pglS_def, pgl2qHom_pglS]
  have hTS : φ ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) = pglRq * pglSq := by
    change pgl2qHom (Matrix.ProjectiveSpecialLinearGroup.toPGL
      ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S)) = pglRq * pglSq
    rw [map_mul, ← ModularGroup.pglT_def, ← ModularGroup.pglS_def, map_mul, pgl2qHom_pglT,
      pgl2qHom_pglS]
  have hφ : φ = psl2qHom :=
    (ModularGroup.existsUnique_monoidHom_psl2z_of_S_TS
      pglSq (pglRq * pglSq) pglSq_sq pglRq_mul_pglSq_pow_three).unique
      ⟨hS, hTS⟩ ⟨psl2qHom_coe_S, ModularGroup.psl2zLift_coe_T_mul_coe_S _ _ _ _⟩
  exact DFunLike.congr_fun hφ γ

/-- Specializing `PGL(2, LambdaRing)` at $q = 1$ via `evalOneLambda` is a left inverse to
`pgl2qHom`. -/
theorem map_evalOneLambda_pgl2qHom (M : PGL(2, ℤ)) :
    Matrix.ProjGenLinGroup.map evalOneLambda (pgl2qHom M) = M := by
  let ψ : PGL(2, ℤ) →* PGL(2, ℤ) :=
    (Matrix.ProjGenLinGroup.map evalOneLambda).comp pgl2qHom
  have hqinv : evalOneLambda ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) = 1 := by
    rw [val_qUnit_inv, evalOneLambda_laurentToLambda, evalOneLaurent_T]
  have hT : ψ ModularGroup.pglT = ModularGroup.pglT := by
    change Matrix.ProjGenLinGroup.map evalOneLambda (pgl2qHom ModularGroup.pglT) = ModularGroup.pglT
    rw [pgl2qHom_pglT, pglRq_def, Matrix.ProjGenLinGroup.map_mk, ModularGroup.pglT_def,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T]
  have hS : ψ ModularGroup.pglS = ModularGroup.pglS := by
    change Matrix.ProjGenLinGroup.map evalOneLambda (pgl2qHom ModularGroup.pglS) = ModularGroup.pglS
    rw [pgl2qHom_pglS, pglSq_def, Matrix.ProjGenLinGroup.map_mk, ModularGroup.pglS_def,
      Matrix.ProjectiveSpecialLinearGroup.toPGL_mk]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S, hqinv]
  have hN : ψ ModularGroup.pglN = ModularGroup.pglN := by
    change Matrix.ProjGenLinGroup.map evalOneLambda (pgl2qHom ModularGroup.pglN) = ModularGroup.pglN
    rw [pgl2qHom_pglN, pglNq_def, Matrix.ProjGenLinGroup.map_mk, ← ModularGroup.mk_reflNegGL]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [hqinv]
  have hid : ψ = MonoidHom.id (PGL(2, ℤ)) :=
    (ModularGroup.existsUnique_monoidHom_pgl2z ModularGroup.pglT ModularGroup.pglS
      ModularGroup.pglN ModularGroup.pglS_sq ModularGroup.pglT_mul_pglS_pow_three
      ModularGroup.pglN_sq ModularGroup.pglN_mul_pglT_sq ModularGroup.pglN_mul_pglS_sq).unique
      ⟨hT, hS, hN⟩ ⟨rfl, rfl, rfl⟩
  exact DFunLike.congr_fun hid M

/-- `pgl2qHom : PGL(2, ℤ) →* PGL(2, LambdaRing)` is injective. -/
theorem pgl2qHom_injective : Function.Injective pgl2qHom :=
  Function.LeftInverse.injective map_evalOneLambda_pgl2qHom

/-- `psl2qHom : PSL(2, ℤ) →* PGL(2, LambdaRing)` is injective. -/
theorem psl2qHom_injective : Function.Injective psl2qHom := by
  intro x y hxy
  apply Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  apply pgl2qHom_injective
  rw [pgl2qHom_toPGL, pgl2qHom_toPGL, hxy]

/-- Group isomorphism $\mathrm{PSL}_2(\mathbb{Z}) \simeq \mathrm{PSL}_{2,q}(\mathbb{Z})$ onto the
image `psl2qHom.range` in `PGL(2, LambdaRing)`. -/
noncomputable def psl2qEquiv : PSL(2, ℤ) ≃* psl2qHom.range :=
  MonoidHom.ofInjective psl2qHom_injective

/-- Group isomorphism $\mathrm{PGL}_2(\mathbb{Z}) \simeq \mathrm{PGL}_{2,q}(\mathbb{Z})$ onto the
image `pgl2qHom.range` in `PGL(2, LambdaRing)`. -/
noncomputable def pgl2qEquiv : PGL(2, ℤ) ≃* pgl2qHom.range :=
  MonoidHom.ofInjective pgl2qHom_injective

@[simp] theorem coe_psl2qEquiv (γ : PSL(2, ℤ)) :
    (psl2qEquiv γ : PGL(2, LambdaRing)) = psl2qHom γ := by rfl

@[simp] theorem coe_pgl2qEquiv (M : PGL(2, ℤ)) :
    (pgl2qEquiv M : PGL(2, LambdaRing)) = pgl2qHom M := by rfl

/-- Finite presentation of $\mathrm{PGL}_2(\mathbb{Z})$ on generators $R, S, N$ subject to
$S^2 = (R S)^3 = N^2 = (N R)^2 = (N S)^2 = 1$ (Section 2.1, Lemma lines 461–479). -/
noncomputable def pgl2zPresentedEquiv :
    PresentedGroup ModularGroup.pglRelators ≃* PGL(2, ℤ) :=
  ModularGroup.pgl2zPresentedGroupEquiv

/-- Finite presentation of $\mathrm{PGL}_{2,q}(\mathbb{Z}) \le \mathrm{PGL}_2(\Lambda)$: the
quantized generators $R_q, S_q, N_q$ satisfy $S_q^2 = (R_q S_q)^3 = N_q^2 = (N_q R_q)^2 =
(N_q S_q)^2 = 1$ and no other relations in $\mathrm{PGL}_2(\Lambda)$ (Proposition lines 495–499). -/
noncomputable def pgl2qPresentedEquiv :
    PresentedGroup ModularGroup.pglRelators ≃* pgl2qHom.range :=
  ModularGroup.pgl2zPresentedGroupEquiv.trans pgl2qEquiv

@[simp] theorem pgl2qPresentedEquiv_of_R :
    (pgl2qPresentedEquiv (PresentedGroup.of ModularGroup.PGLGen.R) : PGL(2, LambdaRing)) =
      pglRq := by
  simp [pgl2qPresentedEquiv]

@[simp] theorem pgl2qPresentedEquiv_of_S :
    (pgl2qPresentedEquiv (PresentedGroup.of ModularGroup.PGLGen.S) : PGL(2, LambdaRing)) =
      pglSq := by
  simp [pgl2qPresentedEquiv]

@[simp] theorem pgl2qPresentedEquiv_of_N :
    (pgl2qPresentedEquiv (PresentedGroup.of ModularGroup.PGLGen.N) : PGL(2, LambdaRing)) =
      pglNq := by
  simp [pgl2qPresentedEquiv]

private lemma pgl_sq_eq_one_trace_zero {G : GL (Fin 2) LambdaRing}
    (hsq : (Matrix.ProjGenLinGroup.mk G) ^ 2 = 1)
    (hne : Matrix.ProjGenLinGroup.mk G ≠ 1) : G 0 0 + G 1 1 = 0 := by
  rw [← map_pow, ← Matrix.ProjGenLinGroup.mk_one, eq_comm,
    Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hsq
  obtain ⟨u, hu⟩ := hsq
  rw [one_mul] at hu
  have hu_mat : (Matrix.GeneralLinearGroup.scalar (Fin 2) u :
      Matrix (Fin 2) (Fin 2) LambdaRing) = G.1 * G.1 := by
    rw [← Units.val_mul, ← sq]
    exact congrArg Units.val hu
  have h01 : G.1 0 1 * (G.1 0 0 + G.1 1 1) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaRing ↦ M 0 1) hu_mat
    rw [scalar_val_eq_mat2, mat2_eq_entries G.1, mat2_mul] at h
    have h' : (0 : LambdaRing) = G.1 0 0 * G.1 0 1 + G.1 0 1 * G.1 1 1 := h
    linear_combination -h'
  have h10 : G.1 1 0 * (G.1 0 0 + G.1 1 1) = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaRing ↦ M 1 0) hu_mat
    rw [scalar_val_eq_mat2, mat2_eq_entries G.1, mat2_mul] at h
    have h' : (0 : LambdaRing) = G.1 1 0 * G.1 0 0 + G.1 1 1 * G.1 1 0 := h
    linear_combination -h'
  have hdiag : (G.1 0 0 - G.1 1 1) * (G.1 0 0 + G.1 1 1) = 0 := by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaRing ↦ M 0 0) hu_mat
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) LambdaRing ↦ M 1 1) hu_mat
    rw [scalar_val_eq_mat2, mat2_eq_entries G.1, mat2_mul] at h0 h1
    have h0' : (u : LambdaRing) = G.1 0 0 * G.1 0 0 + G.1 0 1 * G.1 1 0 := h0
    have h1' : (u : LambdaRing) = G.1 1 0 * G.1 0 1 + G.1 1 1 * G.1 1 1 := h1
    linear_combination h1' - h0'
  by_contra htr
  change G.1 0 0 + G.1 1 1 ≠ 0 at htr
  have h01z : G.1 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right htr
  have h10z : G.1 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right htr
  have hsubz : G.1 0 0 - G.1 1 1 = 0 := (mul_eq_zero.mp hdiag).resolve_right htr
  have heq : G.1 0 0 = G.1 1 1 := sub_eq_zero.mp hsubz
  have hdet_u : IsUnit (G.1 0 0 * G.1 0 0) := by
    have hd : G.1.det = G.1 0 0 * G.1 0 0 := by
      rw [Matrix.det_fin_two, h01z, h10z, ← heq]
      ring
    rw [← hd]
    exact G.det.isUnit
  obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left hdet_u
  have hscalar : G = Matrix.GeneralLinearGroup.scalar (Fin 2) v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h01z, h10z, ← heq, hv]
  exact hne (by rw [hscalar, Matrix.ProjGenLinGroup.mk_scalar])

private lemma pglRq_sq_ne_one : pglRq ^ 2 ≠ 1 := by
  intro h
  rw [pglRq_def, ← map_pow, ← Matrix.ProjGenLinGroup.mk_one, eq_comm,
    Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  rw [one_mul] at hu
  have hmat := congrArg
    (fun m : GL (Fin 2) LambdaRing ↦ (m : Matrix (Fin 2) (Fin 2) LambdaRing) 0 1) hu
  rw [scalar_val_eq_mat2, sq, Units.val_mul, matRq_val, mat2_mul] at hmat
  have h01 : (0 : LambdaRing) = qElem * 1 + 1 * 1 := hmat
  have hev := congrArg evalOneLambda h01
  simp only [map_zero, map_add, map_mul, evalOneLambda_q, map_one] at hev
  norm_num at hev

/-- Uniqueness of the quantized reflection $N_q$: any group homomorphism
$\rho : \mathrm{PGL}_2(\mathbb{Z}) \to \mathrm{PGL}_2(\Lambda)$ sending $T \mapsto R_q$ and
$S \mapsto S_q$ satisfies $\rho(N) = N_q$. -/
theorem pgl2qHom_pglN_eq_of_pglT_pglS (ρ : PGL(2, ℤ) →* PGL(2, LambdaRing))
    (hT : ρ ModularGroup.pglT = pglRq) (hS : ρ ModularGroup.pglS = pglSq) :
    ρ ModularGroup.pglN = pglNq := by
  obtain ⟨G, hG⟩ := Matrix.ProjGenLinGroup.mk_surjective (ρ ModularGroup.pglN)
  have hG_sq : (Matrix.ProjGenLinGroup.mk G) ^ 2 = 1 := by
    rw [hG, ← map_pow, ModularGroup.pglN_sq, map_one]
  have hG_ne : Matrix.ProjGenLinGroup.mk G ≠ 1 := by
    intro h1
    apply pglRq_sq_ne_one
    calc
      pglRq ^ 2 = (Matrix.ProjGenLinGroup.mk G * ρ ModularGroup.pglT) ^ 2 := by
        rw [h1, hT, one_mul]
      _ = ρ ((ModularGroup.pglN * ModularGroup.pglT) ^ 2) := by
        rw [hG, ← map_mul, ← map_pow]
      _ = 1 := by rw [ModularGroup.pglN_mul_pglT_sq, map_one]
  have htrG : G 0 0 + G 1 1 = 0 := pgl_sq_eq_one_trace_zero hG_sq hG_ne
  have hG11 : G.1 1 1 = -G.1 0 0 := by
    change G.1 0 0 + G.1 1 1 = 0 at htrG
    linear_combination htrG
  have hGR_sq : (Matrix.ProjGenLinGroup.mk (G * matRq)) ^ 2 = 1 := by
    rw [map_mul, ← pglRq_def, hG, ← hT, ← map_mul, ← map_pow,
      ModularGroup.pglN_mul_pglT_sq, map_one]
  have hGR_ne : Matrix.ProjGenLinGroup.mk (G * matRq) ≠ 1 := by
    intro h1
    apply pglRq_sq_ne_one
    rw [map_mul, ← pglRq_def] at h1
    have hEq : pglRq = Matrix.ProjGenLinGroup.mk G := by
      calc
        pglRq = (Matrix.ProjGenLinGroup.mk G * Matrix.ProjGenLinGroup.mk G) * pglRq := by
          rw [← sq, hG_sq, one_mul]
        _ = Matrix.ProjGenLinGroup.mk G * (Matrix.ProjGenLinGroup.mk G * pglRq) := by
          rw [mul_assoc]
        _ = Matrix.ProjGenLinGroup.mk G := by rw [h1, mul_one]
    rw [hEq, hG_sq]
  have htrGR : (G * matRq) 0 0 + (G * matRq) 1 1 = 0 :=
    pgl_sq_eq_one_trace_zero hGR_sq hGR_ne
  have hG10 : G.1 1 0 = (1 - qElem) * G.1 0 0 := by
    have htr := htrGR
    change (G.1 * (matRq : Matrix (Fin 2) (Fin 2) LambdaRing)) 0 0 +
      (G.1 * (matRq : Matrix (Fin 2) (Fin 2) LambdaRing)) 1 1 = 0 at htr
    rw [mat2_eq_entries G.1, matRq_val, mat2_mul] at htr
    have htr' : (G.1 0 0 * qElem + G.1 0 1 * 0) + (G.1 1 0 * 1 + G.1 1 1 * 1) = 0 := htr
    linear_combination htr' - hG11
  have hGS_sq : (Matrix.ProjGenLinGroup.mk (G * matSq)) ^ 2 = 1 := by
    rw [map_mul, ← pglSq_def, hG, ← hS, ← map_mul, ← map_pow,
      ModularGroup.pglN_mul_pglS_sq, map_one]
  have hGS_ne : Matrix.ProjGenLinGroup.mk (G * matSq) ≠ 1 := by
    intro h1
    rw [← Matrix.ProjGenLinGroup.mk_one, eq_comm,
      Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h1
    obtain ⟨u, hu⟩ := h1
    rw [one_mul] at hu
    have h11z : G.1 1 1 = 0 := by
      have h10 := congrArg
        (fun m : GL (Fin 2) LambdaRing ↦ (m : Matrix (Fin 2) (Fin 2) LambdaRing) 1 0) hu
      rw [scalar_val_eq_mat2, Units.val_mul, mat2_eq_entries G.1, matSq_val, mat2_mul] at h10
      have h10' : (0 : LambdaRing) = G.1 1 0 * 0 + G.1 1 1 * 1 := h10
      linear_combination -h10'
    have hG00 : G.1 0 0 = 0 := by linear_combination hG11 - h11z
    have hG10z : G.1 1 0 = 0 := by rw [hG10, hG00, mul_zero]
    have hdet0 : G.1.det = 0 := by
      rw [Matrix.det_fin_two, hG00, hG10z, zero_mul, mul_zero, sub_zero]
    exact Matrix.GeneralLinearGroup.det_ne_zero G hdet0
  have htrGS : (G * matSq) 0 0 + (G * matSq) 1 1 = 0 :=
    pgl_sq_eq_one_trace_zero hGS_sq hGS_ne
  have hG01 : G.1 0 1 = ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) * G.1 1 0 := by
    have htr := htrGS
    change (G.1 * (matSq : Matrix (Fin 2) (Fin 2) LambdaRing)) 0 0 +
      (G.1 * (matSq : Matrix (Fin 2) (Fin 2) LambdaRing)) 1 1 = 0 at htr
    rw [mat2_eq_entries G.1, matSq_val, mat2_mul] at htr
    have htr' : (G.1 0 0 * 0 + G.1 0 1 * 1) +
        (G.1 1 0 * -((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) + G.1 1 1 * 0) = 0 := htr
    linear_combination htr'
  have hG01' : G.1 0 1 = (1 - ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing)) * (-G.1 0 0) := by
    have hq : ((qUnit⁻¹ : LambdaRingˣ) : LambdaRing) * qElem = 1 := by
      rw [← val_qUnit, Units.inv_mul]
    rw [hG01, hG10]
    linear_combination -G.1 0 0 * hq
  have hG_smul : G.1 = (-G.1 0 0) • matNq.1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matNq_val, mat2, hG01', hG10, hG11] <;> ring
  have hdet_eq : G.1.det = (-G.1 0 0) * ((-G.1 0 0) * matNq.1.det) := by
    have hd := congrArg Matrix.det hG_smul
    rw [Matrix.det_smul, Fintype.card_fin, sq] at hd
    rw [hd, mul_assoc]
  have hu_prod : IsUnit ((-G.1 0 0) * ((-G.1 0 0) * matNq.1.det)) := by
    rw [← hdet_eq]
    exact G.det.isUnit
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hu_prod
  have hG_eq : G = Matrix.GeneralLinearGroup.scalar (Fin 2) u * matNq := by
    apply Units.ext
    rw [Units.val_mul, hG_smul, ← hu, Matrix.GeneralLinearGroup.coe_scalar,
      Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  rw [← hG, hG_eq, map_mul, Matrix.ProjGenLinGroup.mk_scalar, one_mul, pglNq_def]

/-- Uniqueness of the quantized homomorphism $\mathrm{PGL}_2(\mathbb{Z}) \to
\mathrm{PGL}_2(\Lambda)$ extending $T \mapsto R_q$ and $S \mapsto S_q$. -/
theorem pgl2qHom_eq_of_pglT_pglS (ρ : PGL(2, ℤ) →* PGL(2, LambdaRing))
    (hT : ρ ModularGroup.pglT = pglRq) (hS : ρ ModularGroup.pglS = pglSq) :
    ρ = pgl2qHom :=
  (ModularGroup.existsUnique_monoidHom_pgl2z pglRq pglSq pglNq
    pglSq_sq pglRq_mul_pglSq_pow_three pglNq_sq pglNq_mul_pglRq_sq pglNq_mul_pglSq_sq).unique
    ⟨hT, hS, pgl2qHom_pglN_eq_of_pglT_pglS ρ hT hS⟩
    ⟨pgl2qHom_pglT, pgl2qHom_pglS, pgl2qHom_pglN⟩

/-- Second reduced Burau generator $\rho_3(\sigma_2) =
\begin{pmatrix} 1 & 0 \\ -q & q \end{pmatrix}$ in `GL (Fin 2) LambdaRing` (lines 227–235). -/
noncomputable def matBurauSigma2 : GL (Fin 2) LambdaRing :=
  gl2OfDet 1 0 (-qElem) qElem qUnit (by simp [val_qUnit])

private lemma matBurauSigma2_val :
    (matBurauSigma2 : Matrix (Fin 2) (Fin 2) LambdaRing) = mat2 1 0 (-qElem) qElem := rfl

/-- Reduced Burau representation $\rho_3 : B_3 \to \mathrm{GL}_2(\Lambda)$ sending
$\sigma_1 \mapsto R_q$ and $\sigma_2 \mapsto \begin{pmatrix} 1 & 0 \\ -q & q \end{pmatrix}$
(Section 1.1, lines 222–235). -/
noncomputable def burau3Hom : TauCeti.BraidGroup 3 →* GL (Fin 2) LambdaRing :=
  TauCeti.BraidGroup.lift (n := 3) ![matRq, matBurauSigma2]
    (fun {i j} h ↦ by omega)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · omega
      · apply Units.ext
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_mul, matRq_val, matBurauSigma2_val, mat2_mul]
        congr 1 <;> ring
      · apply Units.ext
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_mul, matRq_val, matBurauSigma2_val, mat2_mul]
        congr 1 <;> ring
      · omega)

/-- Projectivized reduced Burau homomorphism $B_3 \to \mathrm{PGL}_2(\Lambda)$ (lines 236–243). -/
noncomputable def burau3Proj : TauCeti.BraidGroup 3 →* PGL(2, LambdaRing) :=
  (Matrix.ProjGenLinGroup.mk).comp burau3Hom

@[simp] theorem burau3Proj_sigma_zero :
    burau3Proj (TauCeti.BraidGroup.sigma 0) = pglRq := by
  simp [burau3Proj, burau3Hom, TauCeti.BraidGroup.lift_sigma, pglRq_def]

@[simp] theorem burau3Proj_braid_element :
    burau3Proj (TauCeti.BraidGroup.sigma 0 * TauCeti.BraidGroup.sigma 1 *
      TauCeti.BraidGroup.sigma 0) = pglSq := by
  simp only [burau3Proj, MonoidHom.comp_apply, map_mul, burau3Hom,
    TauCeti.BraidGroup.lift_sigma, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← map_mul, ← map_mul, pglSq_def, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨-(qUnit⁻¹ ^ 2), ?_⟩
  apply Units.ext
  simp only [Units.val_mul, Units.val_neg, Units.val_pow_eq_pow_val, scalar_val_eq_mat2,
    matRq_val, matBurauSigma2_val, matSq_val, mat2_mul]
  congr 1 <;> refine eq_of_ratFunc_X fun _ ↦ by
    simp only [map_add, map_mul, map_neg, map_pow, map_one, map_zero,
      toRatFunc_qElem, toRatFunc_qUnit_inv]
    field_simp; ring

/-- The image of $B_3$ under the projectivized reduced Burau representation is precisely the
quantized modular group $\mathrm{PSL}_{2,q}(\mathbb{Z})$ (Section 1.1, lines 236–243). -/
theorem burau3Proj_range : burau3Proj.range = psl2qHom.range := by
  have hsub_gen : psl2qHom.range = Subgroup.closure {pglRq, pglSq} := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨γ, rfl⟩
      have htop : γ ∈ Subgroup.closure {(ModularGroup.S : PSL(2, ℤ)),
          (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S} := by
        rw [TauCeti.ModularGroup.closure_coe_S_coe_T_mul_coe_S]; trivial
      induction htop using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · rw [psl2qHom_coe_S]; exact Subgroup.subset_closure (by simp)
        · rw [map_mul, psl2qHom_coe_T, psl2qHom_coe_S]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))
      | one => simp
      | mul _ _ _ _ ih1 ih2 => rw [map_mul]; exact Subgroup.mul_mem _ ih1 ih2
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨ModularGroup.T, psl2qHom_coe_T⟩
      · exact ⟨ModularGroup.S, psl2qHom_coe_S⟩
  rw [hsub_gen]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨b, rfl⟩
    refine TauCeti.BraidGroup.sigma_induction_on
      (p := fun x ↦ burau3Proj x ∈ Subgroup.closure {pglRq, pglSq}) b
      (fun i ↦ ?_)
      (by rw [map_one]; exact Subgroup.one_mem _)
      (fun _ _ h1 h2 ↦ by rw [map_mul]; exact Subgroup.mul_mem _ h1 h2)
      (fun _ h1 ↦ by rw [map_inv]; exact Subgroup.inv_mem _ h1)
    fin_cases i
    · change burau3Proj (TauCeti.BraidGroup.sigma 0) ∈ _
      rw [burau3Proj_sigma_zero]; exact Subgroup.subset_closure (by simp)
    · change burau3Proj (TauCeti.BraidGroup.sigma 1) ∈ _
      have hs1 : burau3Proj (TauCeti.BraidGroup.sigma 1) = pglRq⁻¹ * pglSq * pglRq⁻¹ := by
        have hb := burau3Proj_braid_element
        rw [map_mul, map_mul, burau3Proj_sigma_zero] at hb
        calc burau3Proj (TauCeti.BraidGroup.sigma 1)
            = pglRq⁻¹ * (pglRq * burau3Proj (TauCeti.BraidGroup.sigma 1) * pglRq) * pglRq⁻¹ := by
                group
          _ = pglRq⁻¹ * pglSq * pglRq⁻¹ := by rw [hb]
      rw [hs1]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        (Subgroup.subset_closure (by simp)))
        (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨TauCeti.BraidGroup.sigma 0, burau3Proj_sigma_zero⟩
    · exact ⟨TauCeti.BraidGroup.sigma 0 * TauCeti.BraidGroup.sigma 1 *
        TauCeti.BraidGroup.sigma 0, burau3Proj_braid_element⟩

/-- Base-change homomorphism `PGL(2, LambdaRing) →* PGL(2, RatFunc ℚ)` along
`toRatFunc : Λ →+* ℚ(q)`, giving the fractional-linear action on `OnePoint (RatFunc ℚ)`. -/
noncomputable def pglLambdaToRatFunc : PGL(2, LambdaRing) →* PGL(2, RatFunc ℚ) :=
  Matrix.ProjGenLinGroup.map toRatFunc

@[simp, grind =] theorem pglLambdaToRatFunc_mk (g : GL (Fin 2) LambdaRing) :
    pglLambdaToRatFunc (Matrix.ProjGenLinGroup.mk g) =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map toRatFunc g) := by rfl

/-- `pglLambdaToRatFunc` is injective because `toRatFunc : Λ →+* ℚ(q)` is injective. -/
theorem pglLambdaToRatFunc_injective : Function.Injective pglLambdaToRatFunc := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x hx
  induction x using Matrix.ProjGenLinGroup.induction_on with | mk g =>
  rw [MonoidHom.mem_ker, pglLambdaToRatFunc_mk, ← Matrix.ProjGenLinGroup.mk_one,
    eq_comm, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at hx
  obtain ⟨u, hu⟩ := hx
  rw [one_mul] at hu
  have h01 : g.1 0 1 = 0 := toRatFunc_injective <| by
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using
      (congrArg (fun m : GL (Fin 2) (RatFunc ℚ) ↦ m.1 0 1) hu).symm
  have h10 : g.1 1 0 = 0 := toRatFunc_injective <| by
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using
      (congrArg (fun m : GL (Fin 2) (RatFunc ℚ) ↦ m.1 1 0) hu).symm
  have hdiag : g.1 0 0 = g.1 1 1 := toRatFunc_injective <| by
    have h00 := congrArg (fun m : GL (Fin 2) (RatFunc ℚ) ↦ m.1 0 0) hu
    have h11 := congrArg (fun m : GL (Fin 2) (RatFunc ℚ) ↦ m.1 1 1) hu
    simpa [Matrix.GeneralLinearGroup.coe_scalar] using h00.symm.trans h11
  have hdet_u : IsUnit (g.1 0 0 * g.1 0 0) := by
    have hd : g.1.det = g.1 0 0 * g.1 0 0 := by rw [Matrix.det_fin_two, h01, h10, hdiag]; ring
    rw [← hd]; exact g.det.isUnit
  obtain ⟨v, hv⟩ := isUnit_of_mul_isUnit_left hdet_u
  have hscalar : g = Matrix.GeneralLinearGroup.scalar (Fin 2) v := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.coe_scalar, h01, h10, ← hdiag, hv]
  rw [hscalar, Matrix.ProjGenLinGroup.mk_scalar]

@[simp] theorem pglRq_smul_infty :
    pglLambdaToRatFunc pglRq • (∞ : OnePoint (RatFunc ℚ)) = ∞ := by
  rw [pglRq_def, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_self_iff]; simp

@[simp] theorem pglRq_smul_coe (f : RatFunc ℚ) :
    pglLambdaToRatFunc pglRq • (f : OnePoint (RatFunc ℚ)) =
      ((RatFunc.X * f + 1 : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  rw [pglRq_def, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]; simp

@[simp] theorem pglRq_zpow_smul_infty (n : ℤ) :
    pglLambdaToRatFunc pglRq ^ n • (∞ : OnePoint (RatFunc ℚ)) = ∞ := by
  rw [← map_zpow, pglRq_def, ← map_zpow, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul,
    OnePoint.smul_infty_eq_self_iff, Matrix.GeneralLinearGroup.map_apply, matRq_zpow, map_zero]

theorem pglRq_zpow_smul_coe (n : ℤ) (f : RatFunc ℚ) :
    pglLambdaToRatFunc (pglRq ^ n) • (f : OnePoint (RatFunc ℚ)) =
      (((RatFunc.X : RatFunc ℚ) ^ n * f + toRatFunc (qIntZ qUnit n) : RatFunc ℚ) :
        OnePoint (RatFunc ℚ)) := by
  have hqn : toRatFunc ((qUnit ^ n : LambdaRingˣ) : LambdaRing) = (RatFunc.X : RatFunc ℚ) ^ n := by
    rw [← laurentToLambda_T, toRatFunc_laurentToLambda, laurentToRatFunc_T]
  rw [pglRq_def, ← map_zpow, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply, matRq_zpow, map_zero, map_one, hqn, zero_mul,
    zero_add, one_ne_zero, ↓reduceIte, div_one]

@[simp] theorem pglSq_smul_infty :
    pglLambdaToRatFunc pglSq • (∞ : OnePoint (RatFunc ℚ)) =
      ((0 : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  rw [pglSq_def, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]; simp

@[simp] theorem pglSq_smul_zero :
    pglLambdaToRatFunc pglSq • ((0 : RatFunc ℚ) : OnePoint (RatFunc ℚ)) = ∞ := by
  rw [pglSq_def, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]; simp

theorem pglSq_smul_coe {f : RatFunc ℚ} (hf : f ≠ 0) :
    pglLambdaToRatFunc pglSq • (f : OnePoint (RatFunc ℚ)) =
      ((-((RatFunc.X : RatFunc ℚ)⁻¹ * f⁻¹) : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  rw [pglSq_def, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
  simp [hf, div_eq_mul_inv]

@[simp] theorem pglNq_smul_infty :
    pglLambdaToRatFunc pglNq • (∞ : OnePoint (RatFunc ℚ)) =
      (((1 - RatFunc.X)⁻¹ : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
  have hX1 : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
    refine RatFunc.algebraMap_ne_zero fun h ↦ ?_
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h
    norm_num at hev
  have h1X : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 := fun h ↦ hX1 (by linear_combination -h)
  rw [pglNq_def, pglLambdaToRatFunc_mk, OnePoint.pglMk_smul, OnePoint.smul_infty_eq_ite]
  simp only [Matrix.GeneralLinearGroup.map_apply, matNq_apply, map_sub, toRatFunc_qElem, map_one,
    map_neg, hX1, ↓reduceIte, OnePoint.coe_eq_coe]
  field_simp; ring

end Papers.arxiv_2503_02122
