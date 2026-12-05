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

public import PaperLib.Algebra.LinearRecurrence.Basic
public import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
public import PaperLib.Combinatorics.Enumerative.QuasiPolynomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2507_19047.Asymptotics
public import Papers.arxiv_2507_19047.NormDurfeeRationality

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Recurrences, Asymptotics, and Quasi-Polynomials for Fixed Durfee Triangles

Formalizes Section 5 and Theorem 1.2 of Guru Sharan and Straub (`arXiv:2507.19047`): shifted
C-finite generating functions, C-finiteness of $R_k(n)$ and $a_d(n)$, the explicit recurrence
for $R_3(n)$, first-order asymptotics for $f_k(n)$ and $R_k(n)$ (Theorem 1.2 / Theorem 5.4 and
Remark 5.5), explicit mod-3 quadratic, cosine, and Andrews floor formulas for $R_3(n)$
(Example 5.6), and the exact root-of-unity sum and quasi-polynomial representation for general
$R_k(n)$ (Corollary 5.7). All proofs use standard Lean axioms.

## Source correspondence

Compiled source `partitions-rook-decomposition.tex`:
- `\label{eq:cfinite:rec}`, `\label{eq:charpoly}`, `\label{eq:cfinite:rat}`:
  `isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk`,
  `isSolution_shift_iff_exists_degree_lt_reflect_charPoly_mul_mk`.
- `\label{lem:Rk:cfinite}`: `durfeeTriangleRecurrence*`, `durfeeTriangleCount_recurrence_of_gt`,
  `durfeeTriangleCount_isCFinite`.
- `\label{eg:F3:rat}` & Example 5.3: `durfeeTriangleSeries_three_reduced`,
  `durfeeTriangleCount_three_recurrence`, `stepCount_cfinite_threshold_iff`,
  `stepCountRecurrence*`, `stepCount_isCFinite`.
- `\label{thm:Rk:asy}`, `\label{thm:Rk:asy:intro}`, Remark 5.5:
  `normDurfeeTriangleCount_isBigO`, `durfeeTriangleCount_isBigO`.
- `\label{eg:R3:qp}` & Andrews floor formula: `durfeeTriangleCount_three_mod_{zero,one,two}`,
  `durfeeTriangleCount_three_{cos,floor,isBigO}`, `durfeeTriangleCount_four_isBigO`.
- `\label{eq:Rk:exact}`, `\label{cor:Rk:qp}`: `durfeeTriangleCount_eq_sum_rootsOfUnity`,
  `durfeeTriangleCount_quasiPolynomial`,
  `durfeeTriangleCount_eventuallyIsQuasiPolynomialOfPeriod`,
  `durfeeTriangleCount_three_quasiPolynomial_period_three`.
-/

public section

namespace Papers.arxiv_2507_19047

open Filter Finset
open scoped Polynomial

/-! ### Shifted C-finite sequences and rational generating functions -/

private lemma mk_durfeeTriangleSeries (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.mk (fun n ↦ (durfeeTriangleCount k n : R)) = durfeeTriangleSeries R k := by
  ext n; rw [PowerSeries.coeff_mk, coeff_durfeeTriangleSeries]

private lemma mk_stepSeries (R : Type*) [CommRing R] (d : ℕ) :
    PowerSeries.mk (fun n ↦ (stepCount d n : R)) = stepSeries R d := by
  ext n; rw [PowerSeries.coeff_mk, coeff_stepSeries]

private lemma powerSeries_mk_eq_trunc_add_X_pow_mul {R : Type*} [CommRing R]
    (a : ℕ → R) (n₀ : ℕ) :
    PowerSeries.mk a = (PowerSeries.trunc n₀ (PowerSeries.mk a) : PowerSeries R) +
      PowerSeries.X ^ n₀ * PowerSeries.mk (fun n ↦ a (n + n₀)) := by
  ext m
  rw [map_add, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases hm : m < n₀
  · simp [hm]
  · simp [hm, not_lt.mp hm, Nat.sub_add_cancel (not_lt.mp hm)]

/-- Shifted C-finite generating-function equivalence (`\label{eq:cfinite:rat}`): `a` solves `E`
from `n₀` onward iff `(E.denomPoly : PowerSeries R) * mk a` has degree `< E.order + n₀`. -/
theorem isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk {R : Type*} [CommRing R]
    (E : LinearRecurrence R) (a : ℕ → R) (n₀ : ℕ) :
    E.IsSolution (fun n ↦ a (n + n₀)) ↔
      ∃ N : R[X], N.degree < (E.order + n₀ : ℕ) ∧
        (E.denomPoly : PowerSeries R) * PowerSeries.mk a = (N : PowerSeries R) := by
  let b : ℕ → R := fun n ↦ a (n + n₀)
  let Q : R[X] := PowerSeries.trunc n₀ (PowerSeries.mk a)
  let T : R[X] := E.denomPoly * Q
  have hTdeg : T.degree < ((E.order + n₀ : ℕ) : WithBot ℕ) := by
    by_cases hQ0 : Q = 0
    · simp [T, hQ0]
    · have := (Polynomial.natDegree_lt_iff_degree_lt hQ0).mpr
        (PowerSeries.degree_trunc_lt (PowerSeries.mk a) n₀)
      have := E.denomPoly_natDegree_le
      have := Polynomial.natDegree_mul_le (p := E.denomPoly) (q := Q)
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by dsimp only [T]; omega))
  have hdecomp : (E.denomPoly : PowerSeries R) * PowerSeries.mk a = (T : PowerSeries R) +
      PowerSeries.X ^ n₀ * ((E.denomPoly : PowerSeries R) * PowerSeries.mk b) := by
    conv_lhs => rw [powerSeries_mk_eq_trunc_add_X_pow_mul a n₀]
    rw [mul_add, Polynomial.coe_mul, mul_left_comm]
  rw [E.isSolution_iff_exists_degree_lt_coe_denomPoly_mul_mk_eq b]
  constructor
  · rintro ⟨P, hPdeg, hP⟩
    refine ⟨T + Polynomial.X ^ n₀ * P, (Polynomial.degree_add_le _ _).trans_lt
      (max_lt hTdeg ?_), by rw [hdecomp, hP]; push_cast; ring⟩
    by_cases hP0 : P = 0
    · simp [hP0]
    · have := (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr hPdeg
      have := Polynomial.natDegree_mul_le (p := Polynomial.X ^ n₀) (q := P)
      have := Polynomial.natDegree_X_pow_le (R := R) n₀
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  · rintro ⟨N, hNdeg, hN⟩
    have hmul : PowerSeries.X ^ n₀ * ((E.denomPoly : PowerSeries R) * PowerSeries.mk b) =
        ((N - T : R[X]) : PowerSeries R) := by rw [Polynomial.coe_sub, ← hN, hdecomp]; ring
    obtain ⟨P, hP⟩ : Polynomial.X ^ n₀ ∣ N - T := by
      rw [Polynomial.X_pow_dvd_iff]; intro d hd
      have hc := congrArg (PowerSeries.coeff d) hmul
      rwa [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hd),
        Polynomial.coeff_coe, eq_comm] at hc
    refine ⟨P, ?_, PowerSeries.X_pow_mul_cancel (k := n₀) (by rw [hmul, hP]; push_cast; ring)⟩
    have hNTdeg := (Polynomial.degree_sub_le N T).trans_lt (max_lt hNdeg hTdeg)
    by_contra hge
    have hne : P ≠ 0 := fun h0 ↦ hge (by simp [h0])
    have hle : E.order ≤ P.natDegree :=
      not_lt.mp fun hlt ↦ hge (Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt))
    have htop := Polynomial.coeff_eq_zero_of_degree_lt
      (hNTdeg.trans_le (Nat.cast_le.mpr (by omega : E.order + n₀ ≤ P.natDegree + n₀)))
    rw [hP, Polynomial.coeff_X_pow_mul] at htop
    exact Polynomial.leadingCoeff_ne_zero.mpr hne htop

/-- Reflected characteristic-polynomial form of
`isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk`. -/
theorem isSolution_shift_iff_exists_degree_lt_reflect_charPoly_mul_mk {R : Type*} [CommRing R]
    (E : LinearRecurrence R) (a : ℕ → R) (n₀ : ℕ) :
    E.IsSolution (fun n ↦ a (n + n₀)) ↔
      ∃ N : R[X], N.degree < (E.order + n₀ : ℕ) ∧
        (Polynomial.reflect E.order E.charPoly : PowerSeries R) * PowerSeries.mk a =
          (N : PowerSeries R) := by
  rw [← E.denomPoly_eq_reflect]
  exact isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk E a n₀

/-! ### Auxiliary $q$-Pochhammer polynomial identities -/

private lemma choose_two_eq_triangularNumber (k : ℕ) : (k + 1).choose 2 = triangularNumber k := by
  rw [Nat.choose_two_right, triangularNumber_def, Nat.add_sub_cancel, mul_comm]

private lemma coeff_zero_polyQPochhammer (R : Type*) [CommRing R] (k : ℕ) :
    (QAnalogue.polyQPochhammer R k).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, QAnalogue.eval_polyQPochhammer,
    QAnalogue.qPochhammer_self_eq_prod_Icc]
  exact Finset.prod_eq_one fun i hi ↦ by
    have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simp [hi0]

private lemma monic_X_add_one : (Polynomial.X + 1 : ℤ[X]).Monic := by
  simpa only [← Polynomial.C_1] using Polynomial.monic_X_add_C (1 : ℤ)

private lemma X_add_one_dvd_polyQPochhammer (R : Type*) [CommRing R] {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.X + 1 ∣ QAnalogue.polyQPochhammer R k := by
  rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_self_eq_prod_Icc]
  exact dvd_trans ⟨1 - Polynomial.X, by ring⟩
    (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, hk⟩))

private lemma mul_divByMonic_of_dvd {R : Type*} [CommRing R] {p q : R[X]}
    (hq : q.Monic) (hdvd : q ∣ p) : q * (p.divByMonic q) = p := by
  have hdiv := Polynomial.modByMonic_add_div p q
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hq).mpr hdvd, zero_add] at hdiv

private lemma reflect_polyQPochhammer (R : Type*) [CommRing R] (k : ℕ) :
    Polynomial.reflect (triangularNumber k) (QAnalogue.polyQPochhammer R k) =
      ∏ m ∈ Finset.Icc 1 k, (Polynomial.cyclotomic m R) ^ (k / m) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdeg_k : (QAnalogue.polyQPochhammer R k).natDegree ≤ triangularNumber k := by
      rcases subsingleton_or_nontrivial R with _ | _
      · simp [Subsingleton.elim (QAnalogue.polyQPochhammer R k) 0]
      · rw [QAnalogue.natDegree_polyQPochhammer, choose_two_eq_triangularNumber]
    have hdeg_s : (1 - (Polynomial.X : R[X]) ^ (k + 1)).natDegree ≤ k + 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (Polynomial.natDegree_X_pow_le _))
    have hp_succ : QAnalogue.polyQPochhammer R (k + 1) =
        QAnalogue.polyQPochhammer R k * (1 - Polynomial.X ^ (k + 1)) := by
      rw [QAnalogue.polyQPochhammer_def, QAnalogue.qPochhammer_succ_right,
        ← QAnalogue.polyQPochhammer_def, ← pow_succ']
    have href_s : Polynomial.reflect (k + 1) (1 - (Polynomial.X : R[X]) ^ (k + 1)) =
        Polynomial.X ^ (k + 1) - 1 := by
      rw [Polynomial.reflect_sub, Polynomial.reflect_one,
        ← one_mul ((Polynomial.X : R[X]) ^ (k + 1)), ← Polynomial.C_1,
        Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl, Nat.sub_self, pow_zero,
        Polynomial.C_1, mul_one]
    rw [hp_succ, triangularNumber_succ, Polynomial.reflect_mul _ _ hdeg_k hdeg_s, ih, href_s,
      ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos k) R]
    have hdiv : (k + 1).divisors = (Finset.Icc 1 (k + 1)).filter (· ∣ k + 1) := by
      ext m; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq]
      exact ⟨fun ⟨h, _⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.succ_pos k),
          Nat.le_of_dvd (Nat.succ_pos k) h⟩, h⟩, fun ⟨_, h⟩ ↦ ⟨h, Nat.succ_ne_zero k⟩⟩
    have hlift : ∏ m ∈ Finset.Icc 1 k, (Polynomial.cyclotomic m R) ^ (k / m) =
        ∏ m ∈ Finset.Icc 1 (k + 1), (Polynomial.cyclotomic m R) ^ (k / m) := by
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1),
        Nat.div_eq_of_lt (Nat.lt_succ_self k), pow_zero, mul_one]
    have hite : ∏ m ∈ Finset.Icc 1 (k + 1), (if m ∣ k + 1 then Polynomial.cyclotomic m R else 1) =
        ∏ m ∈ Finset.Icc 1 (k + 1), (Polynomial.cyclotomic m R) ^ (if m ∣ k + 1 then 1 else 0) :=
      Finset.prod_congr rfl fun m _ ↦ by split_ifs <;> simp
    rw [hdiv, Finset.prod_filter, hlift, hite, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun m _ ↦ by rw [← pow_add, Nat.succ_div]

/-! ### Lemma 5.1: C-finiteness of $R_k(n)$ -/

/-- Canonical linear recurrence over `ℤ` satisfied by `R_k(n)` for `n > k^2`, of order `T_k - 1`
when `k ≥ 3` is odd and `T_k` otherwise (`\label{lem:Rk:cfinite}`). -/
noncomputable def durfeeTriangleRecurrence (k : ℕ) : LinearRecurrence ℤ :=
  let r := if Odd k ∧ 3 ≤ k then triangularNumber k - 1 else triangularNumber k
  let D : ℤ[X] := if Odd k ∧ 3 ≤ k then
    (QAnalogue.polyQPochhammer ℤ k).divByMonic (Polynomial.X + 1)
    else QAnalogue.polyQPochhammer ℤ k
  ⟨r, fun i : Fin r ↦ -D.coeff (r - i)⟩

/-- Order of `durfeeTriangleRecurrence k`. -/
theorem durfeeTriangleRecurrence_order (k : ℕ) :
    (durfeeTriangleRecurrence k).order =
      if Odd k ∧ 3 ≤ k then triangularNumber k - 1 else triangularNumber k := by
  unfold durfeeTriangleRecurrence; rfl

/-- Denominator polynomial of `durfeeTriangleRecurrence k`. -/
theorem durfeeTriangleRecurrence_denomPoly (k : ℕ) :
    (durfeeTriangleRecurrence k).denomPoly =
      if Odd k ∧ 3 ≤ k then (QAnalogue.polyQPochhammer ℤ k).divByMonic (Polynomial.X + 1)
      else QAnalogue.polyQPochhammer ℤ k := by
  unfold durfeeTriangleRecurrence
  refine LinearRecurrence.denomPoly_of_coeff_zero_eq_one ?_ ?_
  · split_ifs with hk
    · have hc0 := congrArg (fun p : ℤ[X] ↦ p.coeff 0) (mul_divByMonic_of_dvd monic_X_add_one
        (X_add_one_dvd_polyQPochhammer ℤ (k := k) (by omega)))
      rw [Polynomial.mul_coeff_zero, coeff_zero_polyQPochhammer] at hc0; simpa using hc0
    · exact coeff_zero_polyQPochhammer ℤ k
  · split_ifs with hk
    · rw [Polynomial.natDegree_divByMonic _ monic_X_add_one, QAnalogue.natDegree_polyQPochhammer,
        choose_two_eq_triangularNumber, ← Polynomial.C_1, Polynomial.natDegree_X_add_C]
    · rw [QAnalogue.natDegree_polyQPochhammer, choose_two_eq_triangularNumber]

/-- **Lemma 5.1** (`\label{lem:Rk:cfinite}`): for `k ≥ 1`, `n ↦ (R_k(n + k^2 + 1) : ℤ)` solves
`durfeeTriangleRecurrence k`. -/
theorem durfeeTriangleRecurrence_isSolution {k : ℕ} (hk : 1 ≤ k) :
    (durfeeTriangleRecurrence k).IsSolution
      (fun n ↦ (durfeeTriangleCount k (n + (k ^ 2 + 1)) : ℤ)) := by
  rw [isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk _
      (fun n ↦ (durfeeTriangleCount k n : ℤ)) (k ^ 2 + 1),
    durfeeTriangleRecurrence_denomPoly, durfeeTriangleRecurrence_order, mk_durfeeTriangleSeries]
  have hgf := polyQPochhammer_mul_durfeeTriangleSeries ℤ k
  by_cases hodd : Odd k ∧ 3 ≤ k
  · let phiRed : ℤ[X] := (phiPoly ℤ k).divByMonic (Polynomial.X + 1)
    have hDmul := mul_divByMonic_of_dvd monic_X_add_one
      (X_add_one_dvd_polyQPochhammer ℤ (k := k) (by omega))
    have hphi_mul := mul_divByMonic_of_dvd (p := phiPoly ℤ k) monic_X_add_one
      (by rw [add_comm]; exact one_add_X_dvd_phiPoly_of_odd ℤ hodd.1)
    have hps_eq :
        (((QAnalogue.polyQPochhammer ℤ k).divByMonic (Polynomial.X + 1) : ℤ[X]) : PowerSeries ℤ) *
            durfeeTriangleSeries ℤ k =
          ((Polynomial.X ^ triangularNumber k * phiRed : ℤ[X]) : PowerSeries ℤ) := by
      refine (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
        IsUnit (1 + PowerSeries.X : PowerSeries ℤ)).mul_left_cancel ?_
      have h1X : (1 + PowerSeries.X : PowerSeries ℤ) =
          ((Polynomial.X + 1 : ℤ[X]) : PowerSeries ℤ) := by simp [add_comm]
      rw [h1X, ← mul_assoc, ← Polynomial.coe_mul, hDmul, hgf, ← hphi_mul]; push_cast; ring
    have hdeg_num : (Polynomial.X ^ triangularNumber k * phiRed).natDegree <
        triangularNumber k - 1 + (k ^ 2 + 1) := by
      have := hk.trans (le_triangularNumber k); have : 1 ≤ k ^ 2 := by nlinarith [hodd.2]
      have := (Polynomial.natDegree_mul_le (p := Polynomial.X ^ triangularNumber k)
        (q := phiRed)).trans (by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_divByMonic _
          monic_X_add_one, natDegree_phiPoly, ← Polynomial.C_1, Polynomial.natDegree_X_add_C])
      omega
    refine ⟨Polynomial.X ^ triangularNumber k * phiRed, ?_, ?_⟩
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hdeg_num)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]; exact hps_eq
  · have hdeg_num : (Polynomial.X ^ triangularNumber k * phiPoly ℤ k).natDegree <
        triangularNumber k + (k ^ 2 + 1) := by
      have := (Polynomial.natDegree_mul_le (p := Polynomial.X ^ triangularNumber k)
        (q := phiPoly ℤ k)).trans (by rw [Polynomial.natDegree_X_pow, natDegree_phiPoly]); omega
    refine ⟨Polynomial.X ^ triangularNumber k * phiPoly ℤ k, ?_, ?_⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
      exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hdeg_num)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
      simpa only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] using hgf

/-- Explicit recurrence for `R_k(n)` valid for `n > k^2` (`\label{lem:Rk:cfinite}`). -/
theorem durfeeTriangleCount_recurrence_of_gt {k n : ℕ} (hk : 1 ≤ k) (hn : k ^ 2 < n) :
    (durfeeTriangleCount k (n + (durfeeTriangleRecurrence k).order) : ℤ) =
      ∑ i : Fin (durfeeTriangleRecurrence k).order,
        (durfeeTriangleRecurrence k).coeffs i * (durfeeTriangleCount k (n + i) : ℤ) := by
  have hsol := durfeeTriangleRecurrence_isSolution hk (n - (k ^ 2 + 1))
  simpa only [add_right_comm _ _ (k ^ 2 + 1), Nat.sub_add_cancel hn] using hsol

/-- **Lemma 5.1** (`\label{lem:Rk:cfinite}`): for every `k : ℕ`, `n ↦ (R_k(n) : ℤ)` is C-finite. -/
theorem durfeeTriangleCount_isCFinite (k : ℕ) :
    LinearRecurrence.IsCFinite (fun n ↦ (durfeeTriangleCount k n : ℤ)) := by
  have hps : (QAnalogue.polyQPochhammer ℤ k : PowerSeries ℤ) *
        PowerSeries.mk (fun n ↦ (durfeeTriangleCount k n : ℤ)) =
      ((Polynomial.X ^ triangularNumber k * phiPoly ℤ k : ℤ[X]) : PowerSeries ℤ) := by
    rw [mk_durfeeTriangleSeries]; push_cast; exact polyQPochhammer_mul_durfeeTriangleSeries ℤ k
  rw [LinearRecurrence.isCFinite_iff]
  exact LinearRecurrence.exists_isSolution_of_coe_mul_mk_eq_coe
    (by rw [coeff_zero_polyQPochhammer ℤ k]; exact isUnit_one) hps

/-! ### Example 5.2: Reduced rational generating function and recurrence for $R_3(n)$ -/

/-- **Example 5.2** (`\label{eg:F3:rat}`): reduced rational generating function identity for
$\mathcal{F}_3(q)$. -/
theorem durfeeTriangleSeries_three_reduced (R : Type*) [CommRing R] :
    ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X + PowerSeries.X ^ 2) : PowerSeries R) *
        durfeeTriangleSeries R 3 =
      PowerSeries.X ^ 6 * (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
        PowerSeries.X ^ 4 - PowerSeries.X ^ 6 - PowerSeries.X ^ 7 + PowerSeries.X ^ 8) := by
  rw [durfeeTriangleSeries_eq_X_pow_mul_norm R 3, show triangularNumber 3 = 6 by
    rw [triangularNumber_def], mul_left_comm, normDurfeeTriangleSeries_three_reduced]

/-- **Example 5.2** (`\label{eg:F3:rat}`): order-$5$ recurrence for `R_3(n)` when `n > 9`. -/
theorem durfeeTriangleCount_three_recurrence {n : ℕ} (hn : 9 < n) :
    (durfeeTriangleCount 3 (n + 5) : ℤ) =
      2 * durfeeTriangleCount 3 (n + 4) - durfeeTriangleCount 3 (n + 3) +
        durfeeTriangleCount 3 (n + 2) - 2 * durfeeTriangleCount 3 (n + 1) +
        durfeeTriangleCount 3 n := by
  let E : LinearRecurrence ℤ := ⟨5, ![1, -2, 1, -1, 2]⟩
  have hE_poly :
      E.denomPoly = (1 - Polynomial.X) ^ 3 * (1 + Polynomial.X + Polynomial.X ^ 2) := by
    rw [LinearRecurrence.denomPoly_def, Fin.sum_univ_five]
    simp only [E, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.val_zero, Fin.val_one, Fin.val_two, ← Polynomial.C_mul_X_pow_eq_monomial]
    norm_num; ring
  let N : ℤ[X] := Polynomial.X ^ 6 * (1 + 2 * Polynomial.X + Polynomial.X ^ 2 +
    2 * Polynomial.X ^ 3 - Polynomial.X ^ 4 - Polynomial.X ^ 6 - Polynomial.X ^ 7 +
    Polynomial.X ^ 8)
  have hN_deg : N.degree < ((E.order + 10 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by
      have h14 : N.natDegree ≤ 14 := by dsimp only [N]; compute_degree!
      change N.natDegree < 5 + 10; omega))
  have hsol : E.IsSolution (fun m ↦ (durfeeTriangleCount 3 (m + 10) : ℤ)) := by
    rw [isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk _
      (fun m ↦ (durfeeTriangleCount 3 m : ℤ)) 10]
    refine ⟨N, hN_deg, ?_⟩
    rw [hE_poly, mk_durfeeTriangleSeries, ← Polynomial.coeToPowerSeries.ringHom_apply,
      ← Polynomial.coeToPowerSeries.ringHom_apply]
    simp only [N, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    exact durfeeTriangleSeries_three_reduced ℤ
  have hm := hsol (n - 10)
  change (durfeeTriangleCount 3 (n - 10 + 5 + 10) : ℤ) =
    ∑ i : Fin 5, E.coeffs i * (durfeeTriangleCount 3 (n - 10 + i + 10) : ℤ) at hm
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl,
    show n - 10 + 5 + 10 = n + 5 by omega, show n - 10 + 0 + 10 = n by omega,
    show n - 10 + 1 + 10 = n + 1 by omega, show n - 10 + 2 + 10 = n + 2 by omega,
    show n - 10 + 3 + 10 = n + 3 by omega, show n - 10 + 4 + 10 = n + 4 by omega] at hm
  change (durfeeTriangleCount 3 (n + 5) : ℤ) = 1 * durfeeTriangleCount 3 n +
    (-2) * durfeeTriangleCount 3 (n + 1) + 1 * durfeeTriangleCount 3 (n + 2) +
    (-1) * durfeeTriangleCount 3 (n + 3) + 2 * durfeeTriangleCount 3 (n + 4) at hm
  linarith

/-! ### Example 5.3: C-finiteness of $a_d(n)$ -/

private lemma stepCount_threshold_eq {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℤ) - 1) * d - triangularNumber d = (triangularNumber (d - 2) : ℤ) - 1 := by
  have h1 := congrArg (Nat.cast (R := ℤ)) (two_mul_triangularNumber d)
  have h2 := congrArg (Nat.cast (R := ℤ)) (two_mul_triangularNumber (d - 2))
  rcases eq_or_lt_of_le hd with rfl | _
  · simp [triangularNumber_def]
  · have hz1 : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    have hz2 : ((d - 2 + 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hz1, hz2] at h1 h2
    linarith

/-- Threshold equivalence `(d - 1) * d - T_d < n ↔ T_{d - 2} ≤ n` for `d ≥ 1` (Example 5.3). -/
theorem stepCount_cfinite_threshold_iff {d n : ℕ} (hd : 1 ≤ d) :
    ((d : ℤ) - 1) * d - triangularNumber d < n ↔ triangularNumber (d - 2) ≤ n := by
  rw [stepCount_threshold_eq hd]; omega

/-- Canonical order-`T_d` linear recurrence over `ℤ` satisfied by `a_d(n)` from `T_{d-2}`
onward (Example 5.3). -/
noncomputable def stepCountRecurrence (d : ℕ) : LinearRecurrence ℤ :=
  ⟨triangularNumber d, fun i : Fin (triangularNumber d) ↦
    -(QAnalogue.polyQPochhammer ℤ d).coeff (triangularNumber d - i)⟩

/-- Order of `stepCountRecurrence d`. -/
theorem stepCountRecurrence_order (d : ℕ) :
    (stepCountRecurrence d).order = triangularNumber d := by
  unfold stepCountRecurrence; rfl

/-- Denominator polynomial of `stepCountRecurrence d`. -/
theorem stepCountRecurrence_denomPoly (d : ℕ) :
    (stepCountRecurrence d).denomPoly = QAnalogue.polyQPochhammer ℤ d := by
  unfold stepCountRecurrence
  refine LinearRecurrence.denomPoly_of_coeff_zero_eq_one (coeff_zero_polyQPochhammer ℤ d) ?_
  rw [QAnalogue.natDegree_polyQPochhammer, choose_two_eq_triangularNumber]

/-- **Example 5.3**: for `d ≥ 1`, `n ↦ (a_d(n + T_{d-2}) : ℤ)` solves `stepCountRecurrence d`. -/
theorem stepCountRecurrence_isSolution {d : ℕ} (hd : 1 ≤ d) :
    (stepCountRecurrence d).IsSolution
      (fun n ↦ (stepCount d (n + triangularNumber (d - 2)) : ℤ)) := by
  rw [isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk _
      (fun n ↦ (stepCount d n : ℤ)) (triangularNumber (d - 2)),
    stepCountRecurrence_denomPoly, stepCountRecurrence_order, mk_stepSeries]
  refine ⟨alphaPoly ℤ d, ?_, polyQPochhammer_mul_stepSeries ℤ d⟩
  have hnat : (alphaPoly ℤ d).natDegree < triangularNumber d + triangularNumber (d - 2) := by
    rw [natDegree_alphaPoly]; have hth := stepCount_threshold_eq hd; zify [hd] at hth ⊢; omega
  exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hnat)

/-- **Example 5.3**: for every `d : ℕ`, `n ↦ (a_d(n) : ℤ)` is C-finite. -/
theorem stepCount_isCFinite (d : ℕ) :
    LinearRecurrence.IsCFinite (fun n ↦ (stepCount d n : ℤ)) := by
  rw [LinearRecurrence.isCFinite_iff]
  exact LinearRecurrence.exists_isSolution_of_coe_mul_mk_eq_coe
    (by rw [coeff_zero_polyQPochhammer ℤ d]; exact isUnit_one)
    (by rw [mk_stepSeries]; exact polyQPochhammer_mul_stepSeries ℤ d)

/-! ### Theorem 5.4, Theorem 1.2, and Remark 5.5: First-order asymptotics -/

/-- **Remark 5.5**: for fixed `k ≥ 1`, $f_k(n) = \frac{2^k}{k!(k-1)!} n^{k-1} + O(n^{k-2})$. -/
theorem normDurfeeTriangleCount_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (normDurfeeTriangleCount k n : ℝ) -
        (2 : ℝ) ^ k / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) * (n : ℝ) ^ (k - 1))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℤ) - 2)) := by
  have hc : (QAnalogue.polyQPochhammer ℚ k : PowerSeries ℚ) *
      PowerSeries.mk (fun n ↦ (normDurfeeTriangleCount k n : ℚ)) =
      ((phiPoly ℚ k : ℚ[X]) : PowerSeries ℚ) := by
    have hmk : PowerSeries.mk (fun n ↦ (normDurfeeTriangleCount k n : ℚ)) =
        normDurfeeTriangleSeries ℚ k := by
      ext n; rw [PowerSeries.coeff_mk, coeff_normDurfeeTriangleSeries]
    rw [hmk]; exact polyQPochhammer_mul_normDurfeeTriangleSeries ℚ k
  refine (qPochhammer_rational_coeff_isBigO hk (phiPoly ℚ k)
    (fun n ↦ (normDurfeeTriangleCount k n : ℚ)) hc).congr (fun n ↦ ?_) (fun _ ↦ rfl)
  simp [phiPoly_eval_one ℚ k]

/-- **Theorem 5.4** (`\label{thm:Rk:asy}`) and **Theorem 1.2** (`\label{thm:Rk:asy:intro}`):
for fixed `k ≥ 1`, $R_k(n) = \frac{2^k}{k!(k-1)!} n^{k-1} + O(n^{k-2})$. -/
theorem durfeeTriangleCount_isBigO {k : ℕ} (hk : 1 ≤ k) :
    (fun n : ℕ ↦ (durfeeTriangleCount k n : ℝ) -
        (2 : ℝ) ^ k / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ)) * (n : ℝ) ^ (k - 1))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((k : ℤ) - 2)) := by
  have hc : (QAnalogue.polyQPochhammer ℚ k : PowerSeries ℚ) *
      PowerSeries.mk (fun n ↦ (durfeeTriangleCount k n : ℚ)) =
      (((Polynomial.X ^ triangularNumber k * phiPoly ℚ k : ℚ[X])) : PowerSeries ℚ) := by
    rw [mk_durfeeTriangleSeries]; push_cast; exact polyQPochhammer_mul_durfeeTriangleSeries ℚ k
  refine (qPochhammer_rational_coeff_isBigO hk (Polynomial.X ^ triangularNumber k * phiPoly ℚ k)
    (fun n ↦ (durfeeTriangleCount k n : ℚ)) hc).congr (fun n ↦ ?_) (fun _ ↦ rfl)
  simp [phiPoly_eval_one ℚ k]

/-! ### Example 5.6: Explicit formulas for $R_3(n)$ and small-$k$ asymptotics -/

private lemma normDurfee_three_coeff_rel (m : ℕ) :
    (normDurfeeTriangleCount 3 m : ℤ) -
      (if 1 ≤ m then 2 * (normDurfeeTriangleCount 3 (m - 1) : ℤ) else 0) +
      (if 2 ≤ m then (normDurfeeTriangleCount 3 (m - 2) : ℤ) else 0) -
      (if 3 ≤ m then (normDurfeeTriangleCount 3 (m - 3) : ℤ) else 0) +
      (if 4 ≤ m then 2 * (normDurfeeTriangleCount 3 (m - 4) : ℤ) else 0) -
      (if 5 ≤ m then (normDurfeeTriangleCount 3 (m - 5) : ℤ) else 0) =
      ([1, 2, 1, 2, -1, 0, -1, -1, 1] : List ℤ).getD m 0 := by
  have h := congrArg (PowerSeries.coeff m) (normDurfeeTriangleSeries_three_reduced ℤ)
  have hden : ((1 - PowerSeries.X : PowerSeries ℤ) ^ 3 *
      (1 + PowerSeries.X + PowerSeries.X ^ 2)) = 1 - 2 * PowerSeries.X ^ 1 + PowerSeries.X ^ 2 -
        PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 - PowerSeries.X ^ 5 := by ring
  have hrhs : PowerSeries.coeff m (1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 +
      2 * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 - PowerSeries.X ^ 6 -
      PowerSeries.X ^ 7 + PowerSeries.X ^ 8 : PowerSeries ℤ) =
      ([1, 2, 1, 2, -1, 0, -1, -1, 1] : List ℤ).getD m 0 := by
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | m <;>
      simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
        PowerSeries.coeff_ofNat_mul]
  rw [hden] at h; rw [← hrhs, ← h]
  simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_X_pow_mul', coeff_normDurfeeTriangleSeries]
  split_ifs <;> ring

private def r3Poly3 (n : ℕ) : ℤ :=
  2 * (n : ℤ) ^ 2 - 15 * (n : ℤ) + if 3 ∣ n then 21 else 19

private lemma r3Poly3_rec (n : ℕ) :
    r3Poly3 (n + 5) = 2 * r3Poly3 (n + 4) - r3Poly3 (n + 3) +
      r3Poly3 (n + 2) - 2 * r3Poly3 (n + 1) + r3Poly3 n := by
  have hd3 (m : ℕ) : (3 ∣ m + 3) ↔ (3 ∣ m) := by omega
  simp only [r3Poly3, show n + 5 = n + 2 + 3 by omega, show n + 4 = n + 1 + 3 by omega, hd3]
  push_cast; split_ifs <;> ring

private lemma three_mul_durfeeTriangleCount_three {n : ℕ} (hn : 9 < n) :
    3 * (durfeeTriangleCount 3 n : ℤ) = r3Poly3 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hle : n ≤ 14
    · have h0 := normDurfee_three_coeff_rel 0; have h1 := normDurfee_three_coeff_rel 1
      have h2 := normDurfee_three_coeff_rel 2; have h3 := normDurfee_three_coeff_rel 3
      have h4 := normDurfee_three_coeff_rel 4; have h5 := normDurfee_three_coeff_rel 5
      have h6 := normDurfee_three_coeff_rel 6; have h7 := normDurfee_three_coeff_rel 7
      have h8 := normDurfee_three_coeff_rel 8
      simp only [normDurfeeTriangleCount_def, show triangularNumber 3 = 6 by
        rw [triangularNumber_def]] at h0 h1 h2 h3 h4 h5 h6 h7 h8
      norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8
      rcases (by omega : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) with
        rfl | rfl | rfl | rfl | rfl
      · rw [show (durfeeTriangleCount 3 10 : ℤ) = 23 by omega]; decide
      · rw [show (durfeeTriangleCount 3 11 : ℤ) = 32 by omega]; decide
      · rw [show (durfeeTriangleCount 3 12 : ℤ) = 43 by omega]; decide
      · rw [show (durfeeTriangleCount 3 13 : ℤ) = 54 by omega]; decide
      · rw [show (durfeeTriangleCount 3 14 : ℤ) = 67 by omega]; decide
    · set k := n - 5
      have hrec := durfeeTriangleCount_three_recurrence (by omega : 9 < k)
      have h0 := ih k (by omega) (by omega); have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := ih (k + 2) (by omega) (by omega); have h3 := ih (k + 3) (by omega) (by omega)
      have h4 := ih (k + 4) (by omega) (by omega)
      rw [show n = k + 5 by omega, hrec, r3Poly3_rec]; linarith

/-- **Example 5.6** (`\label{eg:R3:qp}`): $R_3(3m) = 6 m^2 - 15 m + 7$ for $3m > 9$. -/
theorem durfeeTriangleCount_three_mod_zero (m : ℕ) (hm : 9 < 3 * m) :
    (durfeeTriangleCount 3 (3 * m) : ℤ) = 6 * m ^ 2 - 15 * m + 7 := by
  have h := three_mul_durfeeTriangleCount_three hm
  simp only [r3Poly3, dvd_mul_right, ite_true] at h; push_cast at h; linarith

/-- **Example 5.6** (`\label{eg:R3:qp}`): $R_3(3m + 1) = 6 m^2 - 11 m + 2$ for $3m + 1 > 9$. -/
theorem durfeeTriangleCount_three_mod_one (m : ℕ) (hm : 9 < 3 * m + 1) :
    (durfeeTriangleCount 3 (3 * m + 1) : ℤ) = 6 * m ^ 2 - 11 * m + 2 := by
  have h := three_mul_durfeeTriangleCount_three hm
  simp only [r3Poly3, show ¬ 3 ∣ 3 * m + 1 by omega, ite_false] at h; push_cast at h; linarith

/-- **Example 5.6** (`\label{eg:R3:qp}`): $R_3(3m + 2) = 6 m^2 - 7 m - 1$ for $3m + 2 > 9$. -/
theorem durfeeTriangleCount_three_mod_two (m : ℕ) (hm : 9 < 3 * m + 2) :
    (durfeeTriangleCount 3 (3 * m + 2) : ℤ) = 6 * m ^ 2 - 7 * m - 1 := by
  have h := three_mul_durfeeTriangleCount_three hm
  simp only [r3Poly3, show ¬ 3 ∣ 3 * m + 2 by omega, ite_false] at h; push_cast at h; linarith

/-- **Example 5.6** (`\label{eg:R3:qp}`): trigonometric closed form for `R_3(n)` when `n > 9`. -/
theorem durfeeTriangleCount_three_cos (n : ℕ) (hn : 9 < n) :
    (durfeeTriangleCount 3 n : ℝ) =
      2 / 3 * n ^ 2 - 5 * n + 59 / 9 + 4 / 9 * Real.cos (2 * n * Real.pi / 3) := by
  have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hc4 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    rw [show 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 by ring, Real.cos_two_pi_sub, hc2]
  obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 :=
    ⟨n / 3, by omega⟩
  · have h0 : (durfeeTriangleCount 3 (3 * m) : ℝ) = 6 * (m : ℝ) ^ 2 - 15 * (m : ℝ) + 7 := by
      exact_mod_cast durfeeTriangleCount_three_mod_zero m hn
    rw [h0, show 2 * ((3 * m : ℕ) : ℝ) * Real.pi / 3 = m * (2 * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_two_pi]; push_cast; ring
  · have h1 : (durfeeTriangleCount 3 (3 * m + 1) : ℝ) = 6 * (m : ℝ) ^ 2 - 11 * (m : ℝ) + 2 := by
      exact_mod_cast durfeeTriangleCount_three_mod_one m hn
    rw [h1, show 2 * ((3 * m + 1 : ℕ) : ℝ) * Real.pi / 3 =
        2 * Real.pi / 3 + m * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, hc2]; push_cast; ring
  · have h2 : (durfeeTriangleCount 3 (3 * m + 2) : ℝ) = 6 * (m : ℝ) ^ 2 - 7 * (m : ℝ) - 1 := by
      exact_mod_cast durfeeTriangleCount_three_mod_two m hn
    rw [h2, show 2 * ((3 * m + 2 : ℕ) : ℝ) * Real.pi / 3 =
        4 * Real.pi / 3 + m * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_nat_mul_two_pi, hc4]; push_cast; ring

/-- Andrews floor-function formula for `R_3(n)` when `n > 9` (Section 5, lines 1118–1120). -/
theorem durfeeTriangleCount_three_floor (n : ℕ) (hn : 9 < n) :
    (durfeeTriangleCount 3 n : ℚ) =
      1 / 3 * (2 * n - 3) * (n - 7) + 2 / 3 * ⌊((n : ℚ) + 1) / 3⌋ + 4 / 3 * ⌊(n : ℚ) / 3⌋ := by
  have hfl1 : ⌊((n : ℚ) + 1) / 3⌋ = (((n + 1 : ℕ) : ℤ) / 3 : ℤ) := by
    rw [show ((n : ℚ) + 1) / 3 = ((n + 1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by push_cast; ring,
      Int.floor_div_natCast, ← Int.cast_natCast (R := ℚ) (n + 1), Int.floor_intCast]; rfl
  have hfl2 : ⌊(n : ℚ) / 3⌋ = ((n : ℤ) / 3 : ℤ) := by
    rw [show (n : ℚ) / 3 = (n : ℚ) / ((3 : ℕ) : ℚ) by norm_num, Int.floor_div_natCast,
      ← Int.cast_natCast (R := ℚ) n, Int.floor_intCast]; rfl
  rw [hfl1, hfl2]
  obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 :=
    ⟨n / 3, by omega⟩
  · have h0 : (durfeeTriangleCount 3 (3 * m) : ℚ) = 6 * (m : ℚ) ^ 2 - 15 * (m : ℚ) + 7 := by
      exact_mod_cast durfeeTriangleCount_three_mod_zero m hn
    rw [h0, show ((3 * m + 1 : ℕ) : ℤ) / 3 = m by omega,
      show ((3 * m : ℕ) : ℤ) / 3 = m by omega]; push_cast; ring
  · have h1 : (durfeeTriangleCount 3 (3 * m + 1) : ℚ) = 6 * (m : ℚ) ^ 2 - 11 * (m : ℚ) + 2 := by
      exact_mod_cast durfeeTriangleCount_three_mod_one m hn
    rw [h1, show ((3 * m + 1 + 1 : ℕ) : ℤ) / 3 = m by omega,
      show ((3 * m + 1 : ℕ) : ℤ) / 3 = m by omega]; push_cast; ring
  · have h2 : (durfeeTriangleCount 3 (3 * m + 2) : ℚ) = 6 * (m : ℚ) ^ 2 - 7 * (m : ℚ) - 1 := by
      exact_mod_cast durfeeTriangleCount_three_mod_two m hn
    rw [h2, show ((3 * m + 2 + 1 : ℕ) : ℤ) / 3 = m + 1 by omega,
      show ((3 * m + 2 : ℕ) : ℤ) / 3 = m by omega]; push_cast; ring

/-- Specialization of Theorem 5.4 at `k = 3`: $R_3(n) = \frac{2}{3} n^2 + O(n)$. -/
theorem durfeeTriangleCount_three_isBigO :
    (fun n : ℕ ↦ (durfeeTriangleCount 3 n : ℝ) - 2 / 3 * (n : ℝ) ^ 2) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  have h := durfeeTriangleCount_isBigO (k := 3) (by decide)
  norm_num [Nat.factorial] at h; exact h

/-- Specialization of Theorem 5.4 at `k = 4`: $R_4(n) = \frac{1}{9} n^3 + O(n^2)$. -/
theorem durfeeTriangleCount_four_isBigO :
    (fun n : ℕ ↦ (durfeeTriangleCount 4 n : ℝ) - 1 / 9 * (n : ℝ) ^ 3) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  have h := durfeeTriangleCount_isBigO (k := 4) (by decide)
  norm_num [Nat.factorial] at h; exact h

/-! ### Exact root-of-unity sum and Corollary 5.7: Quasi-polynomiality of $R_k(n)$ -/

private lemma rootMultiplicity_pow_eq {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p ≠ 0) (a : R) (n : ℕ) : (p ^ n).rootMultiplicity a = n * p.rootMultiplicity a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Polynomial.rootMultiplicity_mul (mul_ne_zero hp (pow_ne_zero n hp)), ih]; ring

private lemma degree_sum_lt {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) {b : ℕ}
    (hb : ∀ i ∈ s, (f i).degree < (b : WithBot ℕ)) :
    (∑ i ∈ s, f i).degree < (b : WithBot ℕ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (hb a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hb i (Finset.mem_insert_of_mem hi)))

private lemma mem_roots_cyclotomic_of_prod_eval_eq_zero {s : Finset ℕ} {k : ℕ} {ζ : ℂ}
    (heval : (∏ j ∈ s, (Polynomial.cyclotomic j ℂ) ^ (k / j)).eval ζ = 0) :
    ∃ j ∈ s, 0 < k / j ∧ ζ ∈ (Polynomial.cyclotomic j ℂ).roots.toFinset := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at heval
  obtain ⟨j, hj, hzj⟩ := heval; rw [Polynomial.eval_pow] at hzj
  have hpos : 0 < k / j := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at hzj; exact one_ne_zero hzj
  exact ⟨j, hj, hpos, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots
    (Polynomial.cyclotomic_ne_zero j ℂ)).mpr ((pow_eq_zero_iff hpos.ne').mp hzj))⟩

private lemma isPrimitiveRoot_of_mem_cyclotomic_roots {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ}
    (hζ : ζ ∈ (Polynomial.cyclotomic m ℂ).roots.toFinset) : IsPrimitiveRoot ζ m :=
  (Polynomial.isRoot_cyclotomic_iff_charZero hm).mp
    ((Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero m ℂ)).mp (Multiset.mem_toFinset.mp hζ))

/-- Exact root-of-unity expansion (`\label{eq:Rk:exact}`): for `k : ℕ` and `n > k^2`,
$R_k(n) = \sum_{m=1}^k \sum_{\zeta \in \mu_m}
\sum_{r = 0}^{\lfloor k/m \rfloor - 1} c_{\zeta, r} n^r \zeta^n$. -/
theorem durfeeTriangleCount_eq_sum_rootsOfUnity (k : ℕ) :
    ∃ c : ℂ → ℕ → ℂ, ∀ n : ℕ, k ^ 2 < n →
      (durfeeTriangleCount k n : ℂ) =
        ∑ m ∈ Finset.Icc 1 k, ∑ ζ ∈ (Polynomial.cyclotomic m ℂ).roots.toFinset,
          ∑ r ∈ Finset.range (k / m), c ζ r * (n : ℂ) ^ r * ζ ^ n := by
  let E : LinearRecurrence ℂ := (stepCountRecurrence k).map (Int.castRingHom ℂ)
  have hE_char : E.charPoly = ∏ m ∈ Finset.Icc 1 k, (Polynomial.cyclotomic m ℂ) ^ (k / m) := by
    have h1 : (stepCountRecurrence k).charPoly =
        Polynomial.reflect (triangularNumber k) (QAnalogue.polyQPochhammer ℤ k) := by
      have h := (stepCountRecurrence k).denomPoly_eq_reflect.symm.trans
        (stepCountRecurrence_denomPoly k)
      rw [stepCountRecurrence_order] at h; rw [← h, Polynomial.reflect_reflect]
    rw [show E = (stepCountRecurrence k).map (Int.castRingHom ℂ) from rfl,
      LinearRecurrence.charPoly_map, h1, ← Polynomial.reflect_map,
      QAnalogue.map_polyQPochhammer, reflect_polyQPochhammer]
  have hsol_Z : (stepCountRecurrence k).IsSolution
      (fun n ↦ (durfeeTriangleCount k (n + (k ^ 2 + 1)) : ℤ)) := by
    rw [isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk _
        (fun n ↦ (durfeeTriangleCount k n : ℤ)) (k ^ 2 + 1),
      stepCountRecurrence_denomPoly, stepCountRecurrence_order, mk_durfeeTriangleSeries]
    refine ⟨Polynomial.X ^ triangularNumber k * phiPoly ℤ k, ?_,
      by push_cast; exact polyQPochhammer_mul_durfeeTriangleSeries ℤ k⟩
    have := (Polynomial.natDegree_mul_le (p := Polynomial.X ^ triangularNumber k)
      (q := phiPoly ℤ k)).trans (by rw [Polynomial.natDegree_X_pow, natDegree_phiPoly])
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))
  have hsol : E.IsSolution (fun n ↦ (durfeeTriangleCount k (n + (k ^ 2 + 1)) : ℂ)) := by
    simpa [Function.comp_def] using hsol_Z.map (Int.castRingHom ℂ)
  have hsplit : E.charPoly.Splits := by
    rw [hE_char]; refine Polynomial.Splits.prod fun m _ ↦ Polynomial.Splits.pow ?_ _
    rw [← Polynomial.map_cyclotomic_int m ℂ, (Polynomial.int_cyclotomic_spec m).1]
    exact Polynomial.cyclotomic'_splits m
  have hnot0 : (0 : ℂ) ∉ E.charPoly.roots := fun h0 ↦ by
    have hrt := (Polynomial.mem_roots E.charPoly_monic.ne_zero).mp h0
    obtain ⟨m, hm, _, hζm⟩ := mem_roots_cyclotomic_of_prod_eval_eq_zero (hE_char ▸ hrt)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have h01 := (isPrimitiveRoot_of_mem_cyclotomic_roots hm1 hζm).pow_eq_one
    rw [zero_pow (Nat.ne_of_gt hm1)] at h01; exact zero_ne_one h01
  have hmult0 : E.charPoly.rootMultiplicity 0 = 0 := Polynomial.rootMultiplicity_eq_zero fun h ↦
    hnot0 ((Polynomial.mem_roots E.charPoly_monic.ne_zero).mpr h)
  obtain ⟨P, hPdeg, hPeq⟩ :=
    (E.isSolution_iff_exists_eq_sum_eval_mul_pow_of_ge_rootMultiplicity_zero hsplit).mp hsol
  let Q : ℂ → ℂ[X] := fun θ ↦ (θ ^ (k ^ 2 + 1))⁻¹ • (P θ).taylor (-((k ^ 2 + 1 : ℕ) : ℂ))
  have hdisj : (Finset.Icc 1 k : Set ℕ).PairwiseDisjoint
      (fun m ↦ (Polynomial.cyclotomic m ℂ).roots.toFinset) := fun m₁ hm₁ m₂ hm₂ hne ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne
      ((isPrimitiveRoot_of_mem_cyclotomic_roots (Finset.mem_Icc.mp hm₁).1 h1).eq_orderOf.trans
       (isPrimitiveRoot_of_mem_cyclotomic_roots (Finset.mem_Icc.mp hm₂).1 h2).eq_orderOf.symm)
  have hroots : E.charPoly.roots.toFinset.erase 0 =
      (Finset.Icc 1 k).biUnion (fun m ↦ (Polynomial.cyclotomic m ℂ).roots.toFinset) := by
    rw [Finset.erase_eq_of_notMem (by simpa [Multiset.mem_toFinset] using hnot0)]
    ext ζ; rw [Multiset.mem_toFinset, Polynomial.mem_roots E.charPoly_monic.ne_zero,
      Polynomial.IsRoot, hE_char, Finset.mem_biUnion]
    constructor
    · intro h; obtain ⟨m, hm, _, hζ⟩ := mem_roots_cyclotomic_of_prod_eval_eq_zero h
      exact ⟨m, hm, hζ⟩
    · rintro ⟨m, hm, hζm⟩
      have hrt := (Polynomial.mem_roots (Polynomial.cyclotomic_ne_zero m ℂ)).mp
        (Multiset.mem_toFinset.mp hζm)
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hm (by rw [Polynomial.eval_pow, hrt.eq_zero,
        zero_pow (Nat.div_pos (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hm).1).ne'])
  have hmult_eq : ∀ m ∈ Finset.Icc 1 k, ∀ ζ ∈ (Polynomial.cyclotomic m ℂ).roots.toFinset,
      E.charPoly.rootMultiplicity ζ = k / m := by
    intro m hm ζ hζ
    have hprod_ne : ∀ s : Finset ℕ, (∏ j ∈ s, (Polynomial.cyclotomic j ℂ) ^ (k / j)) ≠ 0 :=
      fun s ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦
        pow_ne_zero _ (Polynomial.cyclotomic_ne_zero j ℂ)
    rw [hE_char, ← Finset.mul_prod_erase _ _ hm, Polynomial.rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (Polynomial.cyclotomic_ne_zero m ℂ)) (hprod_ne _)),
      rootMultiplicity_pow_eq (Polynomial.cyclotomic_ne_zero m ℂ)]
    have : NeZero m := NeZero.of_pos (by have := (Finset.mem_Icc.mp hm).1; omega)
    have hm1 : (Polynomial.cyclotomic m ℂ).rootMultiplicity ζ = 1 := by
      rw [← Polynomial.count_roots]
      exact Multiset.count_eq_one_of_mem Polynomial.roots_cyclotomic_nodup
        (Multiset.mem_toFinset.mp hζ)
    have hrest : (∏ j ∈ (Finset.Icc 1 k).erase m,
        (Polynomial.cyclotomic j ℂ) ^ (k / j)).rootMultiplicity ζ = 0 := by
      refine Polynomial.rootMultiplicity_eq_zero fun hrt ↦ ?_
      obtain ⟨j, hj, _, hζj⟩ := mem_roots_cyclotomic_of_prod_eval_eq_zero hrt
      exact Finset.disjoint_left.mp
        (hdisj (Finset.mem_of_mem_erase hj) hm (Finset.mem_erase.mp hj).1) hζj hζ
    rw [hm1, mul_one, hrest, add_zero]
  refine ⟨fun ζ r ↦ (Q ζ).coeff r, fun n hn ↦ ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℕ, n = u + (k ^ 2 + 1) :=
    ⟨n - (k ^ 2 + 1), (Nat.sub_add_cancel hn).symm⟩
  rw [hPeq u (by rw [hmult0]; exact Nat.zero_le u), hroots, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun ζ hζ ↦ ?_
  have hζ_erase : ζ ∈ E.charPoly.roots.toFinset.erase 0 :=
    hroots ▸ Finset.mem_biUnion.mpr ⟨m, hm, hζ⟩
  have hζ0 : ζ ≠ 0 := (Finset.mem_erase.mp hζ_erase).1
  have hζ_mem : ζ ∈ E.charPoly.roots := Multiset.mem_toFinset.mp (Finset.mem_erase.mp hζ_erase).2
  have hQdeg : (Q ζ).degree < (k / m : ℕ) := by
    rw [← hmult_eq m hm ζ hζ]
    exact ((Polynomial.degree_smul_le _ _).trans_eq
      (Polynomial.degree_taylor (P ζ) _)).trans_lt (hPdeg ζ hζ_mem hζ0)
  have hQnat : (Q ζ).natDegree < k / m := by
    by_cases h0 : Q ζ = 0
    · rw [h0, Polynomial.natDegree_zero]
      exact Nat.div_pos (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hm).1
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hQdeg
  rw [← Finset.sum_mul, ← Polynomial.eval_eq_sum_range' hQnat]
  simp only [Q, Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  rw [Nat.cast_add u (k ^ 2 + 1), add_neg_cancel_right, pow_add ζ u (k ^ 2 + 1)]
  calc (P ζ).eval (u : ℂ) * ζ ^ u
      = (ζ ^ (k ^ 2 + 1))⁻¹ * ζ ^ (k ^ 2 + 1) * ((P ζ).eval (u : ℂ) * ζ ^ u) := by
        rw [inv_mul_cancel₀ (pow_ne_zero _ hζ0), one_mul]
    _ = (ζ ^ (k ^ 2 + 1))⁻¹ * (P ζ).eval (u : ℂ) * (ζ ^ u * ζ ^ (k ^ 2 + 1)) := by ring

private lemma poly_eval_rat_isBigO_of_natDegree_le (p : ℚ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
    (fun n : ℕ ↦ ((p.eval (n : ℚ) : ℚ) : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ d) := by
  let C : ℝ := ∑ j ∈ Finset.range (p.natDegree + 1), |(p.coeff j : ℝ)|
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) d),
    Polynomial.eval_eq_sum_range, Rat.cast_sum]
  calc |∑ j ∈ Finset.range (p.natDegree + 1), ((p.coeff j * (n : ℚ) ^ j : ℚ) : ℝ)|
      ≤ ∑ j ∈ Finset.range (p.natDegree + 1), |(p.coeff j : ℝ)| * (n : ℝ) ^ j :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          simp [abs_mul, abs_pow])
    _ ≤ ∑ j ∈ Finset.range (p.natDegree + 1), |(p.coeff j : ℝ)| * (n : ℝ) ^ d :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hn1 (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hp))
          (abs_nonneg _)
    _ = C * (n : ℝ) ^ d := (Finset.sum_mul _ _ _).symm

/-- **Corollary 5.7** (`\label{cor:Rk:qp}`): for fixed `k ≥ 1`, `R_k(n)` agrees for all `n > k^2`
with a quasi-polynomial of degree `k - 1` and period `lcm (1, 2, ..., k)`. -/
theorem durfeeTriangleCount_quasiPolynomial {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Fin ((Finset.Icc 1 k).lcm id) → ℚ[X],
      (∀ r, (P r).natDegree = k - 1) ∧
        ∀ n : ℕ, k ^ 2 < n →
          (durfeeTriangleCount k n : ℚ) =
            (P ⟨n % (Finset.Icc 1 k).lcm id, Nat.mod_lt n (Nat.pos_of_ne_zero <|
              Finset.lcm_ne_zero_iff.mpr fun _ hm ↦
                Nat.ne_of_gt (Finset.mem_Icc.mp hm).1)⟩).eval (n : ℚ) := by
  set δ : ℕ := (Finset.Icc 1 k).lcm id
  have hδ : 0 < δ := Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun _ hm ↦
    Nat.ne_of_gt (Finset.mem_Icc.mp hm).1
  obtain ⟨c, hc⟩ := durfeeTriangleCount_eq_sum_rootsOfUnity k
  let node : Fin δ → ℕ → ℚ := fun r i ↦ (((k ^ 2 + 1 + i) * δ + r.1 : ℕ) : ℚ)
  have hnode_inj (r : Fin δ) : Set.InjOn (node r) (Finset.range k) := fun a _ b _ hab ↦
    Nat.add_left_cancel
      (mul_right_cancel₀ hδ.ne' (Nat.add_right_cancel (Rat.natCast_injective hab)))
  let P : Fin δ → ℚ[X] := fun r ↦ Lagrange.interpolate (Finset.range k) (node r)
    fun i ↦ (durfeeTriangleCount k ((k ^ 2 + 1 + i) * δ + r.1) : ℚ)
  have hP_eval : ∀ (r : Fin δ) (n : ℕ), k ^ 2 < n → n % δ = r.1 →
      (durfeeTriangleCount k n : ℚ) = (P r).eval (n : ℚ) := by
    intro r n hn hmod
    let Q_C : ℂ[X] := ∑ m ∈ Finset.Icc 1 k, ∑ ζ ∈ (Polynomial.cyclotomic m ℂ).roots.toFinset,
      ∑ j ∈ Finset.range (k / m), Polynomial.C (c ζ j * ζ ^ r.1) * Polynomial.X ^ j
    have hQ_eval : ∀ (u : ℕ), k ^ 2 < u → u % δ = r.1 →
        Q_C.eval (u : ℂ) = (durfeeTriangleCount k u : ℂ) := by
      intro u hu humod; rw [hc u hu]
      simp only [Q_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun ζ hζ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      have hprim := isPrimitiveRoot_of_mem_cyclotomic_roots (Finset.mem_Icc.mp hm).1 hζ
      have hζδ : ζ ^ δ = 1 := by
        obtain ⟨t, ht⟩ := Finset.dvd_lcm (f := id) hm
        dsimp only [δ]; rw [id_eq] at ht; rw [ht, pow_mul, hprim.pow_eq_one, one_pow]
      have hζ_pow : ζ ^ u = ζ ^ r.1 := by
        conv_lhs => rw [show u = δ * (u / δ) + r.1 by rw [← humod, Nat.div_add_mod],
          pow_add, pow_mul, hζδ, one_pow, one_mul]
      rw [hζ_pow]; ring
    have hQ_deg : Q_C.degree < (k : WithBot ℕ) :=
      degree_sum_lt _ _ fun m _ ↦ degree_sum_lt _ _ fun ζ _ ↦ degree_sum_lt _ _ fun j hj ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr
          (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.div_le_self k m)))
    have hP_deg : ((P r).map (algebraMap ℚ ℂ)).degree < (k : WithBot ℕ) := by
      have hlt := Lagrange.degree_interpolate_lt
        (fun j ↦ (durfeeTriangleCount k ((k ^ 2 + 1 + j) * δ + r.1) : ℚ)) (hnode_inj r)
      rw [Finset.card_range] at hlt; exact Polynomial.degree_map_le.trans_lt hlt
    have hnodes_eq : ∀ i ∈ Finset.range k,
        ((P r).map (algebraMap ℚ ℂ)).eval ((node r i : ℚ) : ℂ) =
          Q_C.eval ((node r i : ℚ) : ℂ) := by
      intro i hi; let ni : ℕ := (k ^ 2 + 1 + i) * δ + r.1
      have hni_gt : k ^ 2 < ni := by have := Nat.le_mul_of_pos_right (k ^ 2 + 1 + i) hδ; omega
      have hni_mod : ni % δ = r.1 := by
        dsimp only [ni]; rw [add_comm _ r.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      have hnode_val := Lagrange.eval_interpolate_at_node
        (fun j ↦ (durfeeTriangleCount k ((k ^ 2 + 1 + j) * δ + r.1) : ℚ)) (hnode_inj r) hi
      have hLHS : ((P r).map (algebraMap ℚ ℂ)).eval ((node r i : ℚ) : ℂ) =
          (durfeeTriangleCount k ni : ℂ) := by
        rw [← eq_ratCast (algebraMap ℚ ℂ) (node r i), Polynomial.eval_map,
          Polynomial.eval₂_at_apply, eq_ratCast, hnode_val, Rat.cast_natCast]
      exact hLHS.trans (by dsimp only [node]; rw [Rat.cast_natCast, hQ_eval ni hni_gt hni_mod])
    have hmap_eq : (P r).map (algebraMap ℚ ℂ) = Q_C :=
      Polynomial.eq_of_degrees_lt_of_eval_index_eq (Finset.range k)
        (fun _ ha _ hb hab ↦ hnode_inj r ha hb (Rat.cast_injective hab))
        (by simpa [Finset.card_range] using hP_deg) (by simpa [Finset.card_range] using hQ_deg)
        hnodes_eq
    apply Rat.cast_injective (α := ℂ)
    have hmap : ((P r).map (algebraMap ℚ ℂ)).eval (n : ℂ) = (((P r).eval (n : ℚ) : ℚ) : ℂ) := by
      rw [← Rat.cast_natCast (α := ℂ) n, ← eq_ratCast (algebraMap ℚ ℂ) (n : ℚ),
        Polynomial.eval_map, Polynomial.eval₂_at_apply, eq_ratCast]
    rw [← hmap, hmap_eq, hQ_eval n hn hmod, Rat.cast_natCast]
  refine ⟨P, fun r ↦ ?_, fun n hn ↦ hP_eval ⟨n % δ, Nat.mod_lt n hδ⟩ n hn rfl⟩
  have hP_le : (P r).natDegree ≤ k - 1 := by
    have hlt := Lagrange.degree_interpolate_lt
      (fun i ↦ (durfeeTriangleCount k ((k ^ 2 + 1 + i) * δ + r.1) : ℚ)) (hnode_inj r)
    rw [Finset.card_range] at hlt
    by_cases h0 : P r = 0
    · simp [h0]
    · have hlt' := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hlt; omega
  refine le_antisymm hP_le ?_; by_contra hlt; have hk2 : 2 ≤ k := by omega
  let sub : ℕ → ℕ := fun m ↦ (m + (k ^ 2 + 1)) * δ + r.1
  have hsub_ge (t : ℕ) : t ≤ sub t := by
    have := Nat.le_mul_of_pos_right (t + (k ^ 2 + 1)) hδ; dsimp only [sub]; omega
  have hsub_tend : Filter.Tendsto sub Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ hm.trans (hsub_ge m)⟩
  have h1 := (durfeeTriangleCount_isBigO hk).comp_tendsto hsub_tend
  have h2 : (fun m : ℕ ↦ (durfeeTriangleCount k (sub m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (sub m : ℝ) ^ ((k : ℤ) - 2)) := by
    refine ((poly_eval_rat_isBigO_of_natDegree_le (P r) (d := k - 2) (by omega)).comp_tendsto
      hsub_tend).congr' (Eventually.of_forall fun m ↦ ?_) (Eventually.of_forall fun m ↦ ?_)
    · have hgt : k ^ 2 < sub m := by
        have := Nat.le_mul_of_pos_right (m + (k ^ 2 + 1)) hδ; dsimp only [sub]; omega
      have hmod : sub m % δ = r.1 := by
        dsimp only [sub]; rw [add_comm _ r.1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      dsimp only [Function.comp_apply]; rw [← hP_eval r (sub m) hgt hmod, Rat.cast_natCast]
    · dsimp only [Function.comp_apply]
      rw [← zpow_natCast, show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega]
  set L : ℝ := (2 : ℝ) ^ k / ((k.factorial : ℝ) * ((k - 1).factorial : ℝ))
  have hL : 0 < L := by positivity
  obtain ⟨C, hC⟩ := (show (fun m : ℕ ↦ L * (sub m : ℝ) ^ (k - 1)) =O[Filter.atTop]
    (fun m : ℕ ↦ (sub m : ℝ) ^ ((k : ℤ) - 2)) by
      simpa [L, Function.comp_apply, sub_sub_cancel] using h2.sub h1).bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC; obtain ⟨M, hM⟩ := exists_nat_gt (C / L)
  set m : ℕ := max N M
  have hsm_pos : (0 : ℝ) < sub m := by
    have := Nat.le_mul_of_pos_right (m + (k ^ 2 + 1)) hδ
    exact_mod_cast (by dsimp only [sub]; omega : 0 < sub m)
  have hle := hN m (le_max_left N M)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), ← zpow_natCast,
    show ((k - 1 : ℕ) : ℤ) = 1 + ((k : ℤ) - 2) by omega,
    zpow_add₀ hsm_pos.ne', zpow_one, ← mul_assoc] at hle
  have hCL : C < L * (sub m : ℝ) := (div_lt_iff₀' hL).mp
    (lt_of_lt_of_le hM (Nat.cast_le.mpr ((le_max_right N M).trans (hsub_ge m))))
  linarith [mul_lt_mul_of_pos_right hCL (by positivity : (0 : ℝ) < (sub m : ℝ) ^ ((k : ℤ) - 2))]

/-- **Corollary 5.7** (`\label{cor:Rk:qp}`): `n ↦ (R_k(n) : ℚ)` is eventually quasi-polynomial
of period `lcm (1, 2, ..., k)` for every `k ≥ 1`. -/
theorem durfeeTriangleCount_eventuallyIsQuasiPolynomialOfPeriod {k : ℕ} (hk : 1 ≤ k) :
    EventuallyIsQuasiPolynomialOfPeriod ℚ ((Finset.Icc 1 k).lcm id)
      (fun n ↦ (durfeeTriangleCount k n : ℚ)) := by
  obtain ⟨P, _, hP⟩ := durfeeTriangleCount_quasiPolynomial hk
  exact ⟨Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun _ hm ↦
    Nat.ne_of_gt (Finset.mem_Icc.mp hm).1, k ^ 2 + 1, P, fun n hn ↦ hP n hn⟩

/-- **Corollary 5.7** (`\label{cor:Rk:qp}`), period reduction for `k = 3`: for `n > 9`, `R_3(n)`
is given by a quasi-polynomial of degree `2` and period `3`. -/
theorem durfeeTriangleCount_three_quasiPolynomial_period_three :
    ∃ P : Fin 3 → ℚ[X], (∀ r, (P r).natDegree = 2) ∧
      ∀ n : ℕ, 9 < n →
        (durfeeTriangleCount 3 n : ℚ) = (P ⟨n % 3, Nat.mod_lt n (by decide)⟩).eval (n : ℚ) := by
  let p0 : ℚ[X] := Polynomial.C (2 / 3) * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X +
    Polynomial.C 7
  let p1 : ℚ[X] := Polynomial.C (2 / 3) * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X +
    Polynomial.C (19 / 3)
  let P : Fin 3 → ℚ[X] := ![p0, p1, p1]
  have hdeg (c : ℚ) : (Polynomial.C (2 / 3) * Polynomial.X ^ 2 - Polynomial.C 5 * Polynomial.X +
      Polynomial.C c).natDegree = 2 :=
    le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))) (by simp)))
      (Polynomial.le_natDegree_of_ne_zero (by simp))
  refine ⟨P, fun r ↦ by fin_cases r <;> [exact hdeg 7; exact hdeg (19 / 3); exact hdeg (19 / 3)],
    fun n hn ↦ ?_⟩
  obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, n = 3 * m ∨ n = 3 * m + 1 ∨ n = 3 * m + 2 :=
    ⟨n / 3, by omega⟩
  · have h0 : (durfeeTriangleCount 3 (3 * m) : ℚ) = 6 * (m : ℚ) ^ 2 - 15 * (m : ℚ) + 7 := by
      exact_mod_cast durfeeTriangleCount_three_mod_zero m hn
    rw [show (⟨3 * m % 3, Nat.mod_lt (3 * m) (by decide)⟩ : Fin 3) = 0 from
      Fin.ext (by simp [Nat.mul_mod_right])]; simp [P, p0, h0]; ring
  · have h1 : (durfeeTriangleCount 3 (3 * m + 1) : ℚ) = 6 * (m : ℚ) ^ 2 - 11 * (m : ℚ) + 2 := by
      exact_mod_cast durfeeTriangleCount_three_mod_one m hn
    rw [show (⟨(3 * m + 1) % 3, Nat.mod_lt (3 * m + 1) (by decide)⟩ : Fin 3) = 1 from
      Fin.ext (by change (3 * m + 1) % 3 = 1; omega)]; simp [P, p1, h1]; ring
  · have h2 : (durfeeTriangleCount 3 (3 * m + 2) : ℚ) = 6 * (m : ℚ) ^ 2 - 7 * (m : ℚ) - 1 := by
      exact_mod_cast durfeeTriangleCount_three_mod_two m hn
    rw [show (⟨(3 * m + 2) % 3, Nat.mod_lt (3 * m + 2) (by decide)⟩ : Fin 3) = 2 from
      Fin.ext (by change (3 * m + 2) % 3 = 2; omega)]; simp [P, p1, h2]; ring

end Papers.arxiv_2507_19047
