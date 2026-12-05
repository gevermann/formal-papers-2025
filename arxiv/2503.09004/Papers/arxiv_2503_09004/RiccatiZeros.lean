module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Yang, Qipeng Zhang, "Bifurcation of
   limit cycles from a cubic reversible isochrone", arXiv:2503.09004,
   https://arxiv.org/abs/2503.09004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09004.Recurrence
public import Papers.arxiv_2503_09004.EllipticEval
public import Papers.arxiv_2503_09004.PicardFuchs
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Polynomial.Order

/-!
# Proposition 2.1, Riccati–Rolle Zero Bound, Repaired Theorem 1.1 Bound, and Simple Witnesses

Completes the Abelian-integral zero-counting analysis of Jihua Yang and Qipeng Zhang
(`arXiv:2503.09004`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `proposition_2_1_u` and `proposition_2_1_s`: algebraic representations in `u` and `s = u²`.
2. Real-analyticity of `uOfH`, `I_{1, 1}`, `I_{3, 1}`, `abelianIntegral a n`, and Rolle-with-
   multiplicity induction (`analyticOrderNatAt_deriv_eq_sub_one`,
   `sum_analyticOrderNatAt_le_iteratedDeriv`).
3. `riccati_elliptic_zero_bound`: Riccati–Rolle multiplicity bound on `(0, 1)` replacing the
   erroneous Proposition 3.1.
4. `abelianIntegral_zeros_bound`: finiteness and multiplicity bound `≤ 10 * n + 5 ≤ 22 * n + 6`
   (`≤ 1` for `n = 1, 2`; `≤ 10 * n + 1` for odd `n ≥ 3`).
5. `witness_n1_simple_zero`, `witness_n2_simple_zero`, `witness_n3_two_simple_zeros`: simple-zero
   witnesses with `a n ≠ 0`.

## Main declarations
* `hOfS`, `sOfH`, `proposition_2_1_s`, `proposition_2_1_u`
* `analyticOnNhd_uOfH`, `analyticOnNhd_abelianIntegral`, `analyticOrderNatAt_deriv_eq_sub_one`,
  `sum_analyticOrderNatAt_deriv_add_one`, `sum_analyticOrderNatAt_le_iteratedDeriv`
* `riccati_elliptic_zero_bound`
* `abelianIntegral_zeros_bound_le_two`, `abelianIntegral_zeros_bound_odd`,
  `abelianIntegral_zeros_bound`, `abelianIntegral_zeros_bound_22`
* `witness_n1_simple_zero`, `witness_n2_simple_zero`, `witness_n3_two_simple_zeros`

## Source correspondence & errata
* `main.tex`: Proposition 2.1, Theorem 1.1, and Section 3.2.
* Source Proposition 3.1 and Section 3.2 tuples replaced by `riccati_elliptic_zero_bound` and
  verified simple-zero coefficient tuples.
-/

public section

noncomputable section

open Filter intervalIntegral MeasureTheory Polynomial Real Set TauCeti.Real
open scoped ContDiff Topology

namespace Papers.arxiv_2503_09004

/-! ### 1. Proposition 2.1 in `s = u²` and `u` Variables -/

section Proposition21

/-- Energy parameter `h(s) = (s - 1)² / (16 s)` as a function of `s = u² ∈ (0, 1)`. -/
def hOfS (s : ℝ) : ℝ := (s - 1) ^ 2 / (16 * s)

/-- Definitional equation for `hOfS`. -/
lemma hOfS_def : hOfS = fun s ↦ (s - 1) ^ 2 / (16 * s) := by ext s; rw [hOfS]

/-- Pointwise evaluation of `hOfS`. -/
@[simp] lemma hOfS_apply (s : ℝ) : hOfS s = (s - 1) ^ 2 / (16 * s) := by rw [hOfS]

/-- Squared inner endpoint `s(h) = u(h)² ∈ (0, 1)` as a function of `h > 0`. -/
def sOfH (h : ℝ) : ℝ := uOfH h ^ 2

/-- Definitional equation for `sOfH`. -/
lemma sOfH_def : sOfH = fun h ↦ uOfH h ^ 2 := by ext h; rw [sOfH]

/-- Pointwise evaluation of `sOfH`. -/
@[simp] lemma sOfH_apply (h : ℝ) : sOfH h = uOfH h ^ 2 := by rw [sOfH]

/-- Relation `hOfS (u²) = hOfU u`. -/
lemma hOfS_eq_hOfU (u : ℝ) : hOfS (u ^ 2) = hOfU u := by rw [hOfS_apply, hOfU_def]; ring

/-- Positivity of `hOfS s` for `s ∈ (0, 1)`. -/
lemma hOfS_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < hOfS s := by
  rw [hOfS_apply]
  exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hs.2.ne)) (mul_pos (by norm_num) hs.1)

/-- Membership `sOfH h ∈ (0, 1)` for `h > 0`. -/
lemma sOfH_mem_Ioo {h : ℝ} (hh : 0 < h) : sOfH h ∈ Ioo (0 : ℝ) 1 := by
  have hu0 := uOfH_pos hh; have hu1 := uOfH_lt_one hh
  rw [sOfH_apply]; exact ⟨sq_pos_of_pos hu0, by nlinarith⟩

/-- Left inverse `hOfS (sOfH h) = h` for `h > 0`. -/
lemma hOfS_sOfH {h : ℝ} (hh : 0 < h) : hOfS (sOfH h) = h := by
  rw [sOfH_apply, hOfS_eq_hOfU, hOfU_uOfH hh]

/-- Relation `uOfH (hOfS s) = √s` for `s ∈ (0, 1)`. -/
lemma uOfH_hOfS {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : uOfH (hOfS s) = Real.sqrt s := by
  have hsq : Real.sqrt s ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hs.1, (Real.sqrt_lt' one_pos).mpr (by simpa using hs.2)⟩
  rw [show hOfS s = hOfU (Real.sqrt s) by rw [← hOfS_eq_hOfU, Real.sq_sqrt hs.1.le],
    uOfH_hOfU hsq.1 hsq.2]

private lemma periodIntegral_one_one_hOfS {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    periodIntegral 1 1 (hOfS s) =
      s ^ (-1 / 2 : ℝ) * ((s ^ 2 + 1) * KStar s - 2 * EStar s) := by
  rw [periodIntegral_one_one_eq (hOfS_pos hs), uOfH_hOfS hs,
    show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 by ring, Real.sq_sqrt hs.1.le, ← KStar_def,
    ← EStar_def, show s ^ (-1 / 2 : ℝ) = (Real.sqrt s)⁻¹ by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]]
  ring

private lemma periodIntegral_three_one_hOfS {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    periodIntegral 3 1 (hOfS s) =
      s ^ (-1 / 2 : ℝ) * ((-2 * s ^ 2 * KStar s + (s ^ 2 + 1) * EStar s) / (3 * s)) := by
  rw [periodIntegral_three_one_eq (hOfS_pos hs), uOfH_hOfS hs,
    show Real.sqrt s ^ 4 = (Real.sqrt s ^ 2) ^ 2 by ring,
    show Real.sqrt s ^ 3 = Real.sqrt s ^ 2 * Real.sqrt s by ring, Real.sq_sqrt hs.1.le,
    ← KStar_def, ← EStar_def, show s ^ (-1 / 2 : ℝ) = (Real.sqrt s)⁻¹ by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hs.1.le, ← Real.sqrt_eq_rpow]]
  field_simp [hs.1.ne', (Real.sqrt_pos.mpr hs.1).ne']

private def substPoly (d : ℕ) (A : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (d + 1),
    Polynomial.C (A.coeff i * (16 : ℝ)⁻¹ ^ i) * X ^ (d - i) * (X - 1) ^ (2 * i)

private lemma natDegree_substPoly_le {d d' : ℕ} (A : Polynomial ℝ) (hA : A.natDegree ≤ d') :
    (substPoly d A).natDegree ≤ d + d' := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  by_cases hi' : d' < i
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (hA.trans_lt hi')]
  · have h1 : (Polynomial.C (A.coeff i * (16 : ℝ)⁻¹ ^ i) * X ^ (d - i) : Polynomial ℝ).natDegree ≤
        d - i := (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : ((X - 1 : Polynomial ℝ) ^ (2 * i)).natDegree ≤ 2 * i :=
      Polynomial.natDegree_pow_le.trans (by have : (X - 1 : Polynomial ℝ).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp)); nlinarith)
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)).trans (by omega)

private lemma eval_substPoly {d : ℕ} (A : Polynomial ℝ) (hA : A.natDegree ≤ d) {s : ℝ}
    (hs : s ≠ 0) : (substPoly d A).eval s = s ^ d * A.eval (hOfS s) := by
  rw [substPoly, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hA),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_sub, Polynomial.eval_one, hOfS_apply]
  rw [div_pow, mul_pow, inv_pow,
    show s ^ d = s ^ (d - i) * s ^ i by rw [← pow_add, Nat.sub_add_cancel hid],
    show (s - 1) ^ (2 * i) = ((s - 1) ^ 2) ^ i by rw [pow_mul]]
  field_simp [hs]

private lemma prop21_qr_deg {d : ℕ} (qPoly rPoly : Polynomial ℝ) (hq : qPoly.natDegree ≤ d)
    (hr : rPoly.natDegree ≤ d) :
    (X * (X ^ 2 + 1) * qPoly - Polynomial.C (2 / 3 : ℝ) * X ^ 2 * rPoly).natDegree ≤ d + 3 ∧
    (Polynomial.C (-2 : ℝ) * X * qPoly + Polynomial.C (1 / 3 : ℝ) * (X ^ 2 + 1) * rPoly).natDegree
      ≤ d + 2 := by
  have hX21 : (X ^ 2 + 1 : Polynomial ℝ).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hX : (X : Polynomial ℝ).natDegree ≤ 1 := by simp
  have hX2 : (X ^ 2 : Polynomial ℝ).natDegree ≤ 2 := by simp
  exact ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hX hX21)) hq)).trans
      (by omega)) ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add
      ((Polynomial.natDegree_C_mul_le _ _).trans hX2) hr)).trans (by omega))),
    (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add ((Polynomial.natDegree_C_mul_le _ _).trans hX) hq)).trans (by omega))
      ((Polynomial.natDegree_mul_le.trans (Nat.add_le_add
        ((Polynomial.natDegree_C_mul_le _ _).trans hX21) hr)).trans (by omega)))⟩

private lemma prop21_s_branch {a : ℕ → ℝ} {n r : ℕ} (m d : ℕ) (α : ℝ) (T₁ Q₀ R₀ : Polynomial ℝ)
    (hcomb : ∀ s ∈ Ioo (0 : ℝ) 1, abelianIntegral a n (hOfS s) = T₁.eval (hOfS s) +
      Q₀.eval (hOfS s) * periodIntegral 1 1 (hOfS s) +
      R₀.eval (hOfS s) * periodIntegral 3 1 (hOfS s))
    (hT₁k : T₁.natDegree ≤ m) (hQ₀k : Q₀.natDegree ≤ d) (hR₀k : R₀.natDegree ≤ d)
    (hmr : m = r + d) (hr : (r = 1 ∧ α = (-1 / 2 : ℝ)) ∨ (r = 2 ∧ α = (1 / 2 : ℝ))) :
    ∃ P Q R : Polynomial ℝ, P.natDegree ≤ 2 * m ∧ Q.natDegree ≤ 2 * d + 3 ∧
      R.natDegree ≤ 2 * d + 2 ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ m * abelianIntegral a n (hOfS s) =
          P.eval s + s ^ α * (Q.eval s * KStar s + R.eval s * EStar s) := by
  let P := substPoly m T₁; let qP := substPoly d Q₀; let rP := substPoly d R₀
  let Q := X * (X ^ 2 + 1) * qP - Polynomial.C (2 / 3 : ℝ) * X ^ 2 * rP
  let R := Polynomial.C (-2 : ℝ) * X * qP + Polynomial.C (1 / 3 : ℝ) * (X ^ 2 + 1) * rP
  have hqr := prop21_qr_deg (d := 2 * d) qP rP ((natDegree_substPoly_le Q₀ hQ₀k).trans (by omega))
    ((natDegree_substPoly_le R₀ hR₀k).trans (by omega))
  refine ⟨P, Q, R, (natDegree_substPoly_le T₁ hT₁k).trans (by omega), hqr.1, hqr.2, fun s hs ↦ ?_⟩
  rw [hcomb s hs, periodIntegral_one_one_hOfS hs, periodIntegral_three_one_hOfS hs]
  dsimp only [Q, R]; simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  rw [eval_substPoly T₁ hT₁k hs.1.ne', eval_substPoly Q₀ hQ₀k hs.1.ne',
    eval_substPoly R₀ hR₀k hs.1.ne', show s ^ m = s ^ r * s ^ d by rw [hmr, pow_add]]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [pow_one]; field_simp [hs.1.ne']; ring
  · rw [show (1 / 2 : ℝ) = 1 + (-1 / 2 : ℝ) by norm_num, Real.rpow_add hs.1, Real.rpow_one]
    field_simp [hs.1.ne']; ring

/-- Cleared `s = u²` polynomial-elliptic representation of `abelianIntegral a n` (`n ≥ 3`) on
`(0, 1)`, tracking parity and sharp upper degree bounds. -/
theorem proposition_2_1_s (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (Odd n → ∃ P Q R : Polynomial ℝ,
      P.natDegree ≤ n - 1 ∧ Q.natDegree ≤ n ∧ R.natDegree ≤ n - 1 ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ ((n - 1) / 2) * abelianIntegral a n (hOfS s) =
          P.eval s + s ^ (-1 / 2 : ℝ) * (Q.eval s * KStar s + R.eval s * EStar s)) ∧
    (Even n → ∃ P Q R : Polynomial ℝ,
      P.natDegree ≤ n ∧ Q.natDegree ≤ n - 1 ∧ R.natDegree ≤ n - 2 ∧
      ∀ s ∈ Ioo (0 : ℝ) 1,
        s ^ (n / 2) * abelianIntegral a n (hOfS s) =
          P.eval s + s ^ (1 / 2 : ℝ) * (Q.eval s * KStar s + R.eval s * EStar s)) := by
  obtain ⟨P₀, Q₀, R₀, S₀, hP₀, hQ₀, hR₀, hS₀, hrep⟩ := lemma_2_3 a hn
  let T₁ := Polynomial.C (-4 * π) * X * (P₀ + S₀)
  have hPS_deg : (P₀ + S₀).natDegree ≤ (n - 2) / 2 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (hP₀.trans (Nat.div_le_div_right (by omega))) hS₀)
  have hcx : (Polynomial.C (-4 * π) * X : Polynomial ℝ).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hT₁_deg : T₁.natDegree ≤ (n - 2) / 2 + 1 :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hcx hPS_deg)).trans (by omega)
  have hcomb : ∀ s ∈ Ioo (0 : ℝ) 1, abelianIntegral a n (hOfS s) = T₁.eval (hOfS s) +
      Q₀.eval (hOfS s) * periodIntegral 1 1 (hOfS s) +
      R₀.eval (hOfS s) * periodIntegral 3 1 (hOfS s) := fun s hs ↦ by
    have hh := hOfS_pos hs
    rw [hrep hh, periodIntegral_zero_one_eq hh, periodIntegral_two_one_eq hh]
    dsimp only [T₁]; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add]; ring
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨P, Q, R, hP, hQ, hR, hval⟩ := prop21_s_branch m (m - 1) (-1 / 2 : ℝ) T₁ Q₀ R₀ hcomb
      (hT₁_deg.trans (by omega)) (hQ₀.trans (by omega)) (hR₀.trans (by omega)) (r := 1)
      (by omega) (Or.inl ⟨rfl, rfl⟩)
    exact ⟨P, Q, R, by omega, by omega, by omega,
      fun s hs ↦ by rw [show (n - 1) / 2 = m by omega]; exact hval s hs⟩
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨P, Q, R, hP, hQ, hR, hval⟩ := prop21_s_branch m (m - 2) (1 / 2 : ℝ) T₁ Q₀ R₀ hcomb
      (hT₁_deg.trans (by omega)) (hQ₀.trans (by omega)) (hR₀.trans (by omega)) (r := 2)
      (by omega) (Or.inr ⟨rfl, rfl⟩)
    exact ⟨P, Q, R, by omega, by omega, by omega,
      fun s hs ↦ by rw [show n / 2 = m by omega]; exact hval s hs⟩

/-- Proposition 2.1 in the `u ∈ (0, 1)` variable with upper degree bounds (`≤`) and exact parity
in `u`. -/
theorem proposition_2_1_u (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) :
    (Odd n → ∃ P Q R : Polynomial ℝ,
      P.natDegree ≤ (n - 2) / 2 * 2 + 2 ∧ Q.natDegree ≤ (n - 3) / 2 * 2 + 3 ∧
      (Q.comp (X ^ 2)).natDegree ≤ 4 * ((n - 3) / 2) + 6 ∧ R.natDegree ≤ (n - 3) / 2 * 2 + 2 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, abelianIntegral a n (hOfU u) =
        u ^ (-((2 * ((n - 3) / 2) + 3 : ℕ) : ℤ)) *
          (u * P.eval (u ^ 2) + Q.eval (u ^ 2) * KOfZ u + R.eval (u ^ 2) * EOfZ u)) ∧
    (Even n → ∃ P Q R : Polynomial ℝ,
      P.natDegree ≤ (n - 2) / 2 * 2 + 2 ∧ Q.natDegree ≤ n - 1 ∧
      (X * Q.comp (X ^ 2)).natDegree ≤ 4 * ((n - 3) / 2) + 7 ∧ R.natDegree ≤ (n - 3) / 2 * 2 + 2 ∧
      ∀ u ∈ Ioo (0 : ℝ) 1, abelianIntegral a n (hOfU u) =
        u ^ (-((2 * ((n - 2) / 2) + 2 : ℕ) : ℤ)) *
          (P.eval (u ^ 2) + u * Q.eval (u ^ 2) * KOfZ u + u * R.eval (u ^ 2) * EOfZ u)) := by
  obtain ⟨hOdd, hEven⟩ := proposition_2_1_s a hn
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · subst hm; obtain ⟨P, Q, R, hP, hQ, hR, hval⟩ := hOdd ⟨m, rfl⟩; have hm1 : 1 ≤ m := by omega
    have hQc : (Q.comp (X ^ 2)).natDegree ≤ 2 * Q.natDegree :=
      Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)
    refine ⟨P, Q, R, by omega, by omega, by omega, by omega, fun u hu ↦ ?_⟩
    have hvs := hval (u ^ 2) ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1, hu.2]⟩
    have hrpow : (u ^ 2) ^ (-1 / 2 : ℝ) = u⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (sq_nonneg u),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq hu.1.le]
    rw [hOfS_eq_hOfU, ← KOfZ_eq_KStar, ← EOfZ_eq_EStar, hrpow,
      show (2 * m + 1 - 1) / 2 = m by omega,
      show (u ^ 2) ^ m = u ^ (2 * m) by rw [← pow_mul]] at hvs
    rw [show 2 * ((2 * m + 1 - 3) / 2) + 3 = 2 * m + 1 by omega, zpow_neg, zpow_natCast, pow_succ]
    have hvs' : abelianIntegral a (2 * m + 1) (hOfU u) = (u ^ (2 * m))⁻¹ *
        (P.eval (u ^ 2) + u⁻¹ * (Q.eval (u ^ 2) * KOfZ u + R.eval (u ^ 2) * EOfZ u)) := by
      rw [← hvs]; field_simp [hu.1.ne']
    rw [hvs']; field_simp [hu.1.ne']; ring
  · subst hm; obtain ⟨P, Q, R, hP, hQ, hR, hval⟩ := hEven ⟨m, rfl⟩; have hm2 : 2 ≤ m := by omega
    have hXQc : (X * Q.comp (X ^ 2)).natDegree ≤ 1 + 2 * Q.natDegree :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add (by simp)
        (Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_pow]; omega)))
    refine ⟨P, Q, R, by omega, by omega, by omega, by omega, fun u hu ↦ ?_⟩
    have hvs := hval (u ^ 2) ⟨sq_pos_of_pos hu.1, by nlinarith [hu.1, hu.2]⟩
    have hrpow : (u ^ 2) ^ (1 / 2 : ℝ) = u := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hu.1.le]
    rw [hOfS_eq_hOfU, ← KOfZ_eq_KStar, ← EOfZ_eq_EStar, hrpow,
      show (m + m) / 2 = m by omega, show (u ^ 2) ^ m = u ^ (2 * m) by rw [← pow_mul]] at hvs
    rw [show 2 * ((m + m - 2) / 2) + 2 = 2 * m by omega, zpow_neg, zpow_natCast]
    have hvs' : abelianIntegral a (m + m) (hOfU u) = (u ^ (2 * m))⁻¹ *
        (P.eval (u ^ 2) + u * (Q.eval (u ^ 2) * KOfZ u + R.eval (u ^ 2) * EOfZ u)) := by
      rw [← hvs]; field_simp [hu.1.ne']
    rw [hvs']; ring

end Proposition21

/-! ### 2. Real-Analyticity, Analytic Order, and Rolle with Multiplicity -/

section AnalyticRolle

/-- Real-analyticity of `uOfH` on `(0, ∞)`. -/
theorem analyticOnNhd_uOfH : AnalyticOnNhd ℝ uOfH (Ioi 0) := fun h hh ↦
  (((Real.contDiffAt_sqrt (by linarith [hh.out] : 4 * h + 1 ≠ 0)).analyticAt.comp_of_eq
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) rfl).sub
    (analyticAt_const.mul (Real.contDiffAt_sqrt hh.out.ne').analyticAt)).congr
    (Eventually.mono (Ioi_mem_nhds hh) fun _ ht ↦ (uOfH_eq_sub ht.le).symm)

/-- Real-analyticity of `I_{1, 1}(h)` on `(0, ∞)`. -/
theorem analyticOnNhd_periodIntegral_one_one : AnalyticOnNhd ℝ (periodIntegral 1 1) (Ioi 0) :=
  AnalyticOnNhd.congr isOpen_Ioi (fun h hh ↦ by
    have hu := analyticOnNhd_uOfH h hh
    have hum : uOfH h ∈ Ioo (0 : ℝ) 1 := ⟨uOfH_pos hh, uOfH_lt_one hh⟩
    exact ((((hu.pow 4).add analyticAt_const).mul ((analyticOnNhd_KOfZ _ hum).comp hu)).sub
      (analyticAt_const.mul ((analyticOnNhd_EOfZ _ hum).comp hu))).mul
      (hu.inv (uOfH_pos hh).ne') :
    AnalyticOnNhd ℝ (fun h ↦ ((uOfH h ^ 4 + 1) * KOfZ (uOfH h) - 2 * EOfZ (uOfH h)) *
      (uOfH h)⁻¹) (Ioi 0))
    fun h hh ↦ by rw [periodIntegral_one_one_eq hh, KOfZ_def, EOfZ_def, div_eq_mul_inv]

/-- Real-analyticity of `I_{3, 1}(h)` on `(0, ∞)`. -/
theorem analyticOnNhd_periodIntegral_three_one : AnalyticOnNhd ℝ (periodIntegral 3 1) (Ioi 0) :=
  AnalyticOnNhd.congr isOpen_Ioi (fun h hh ↦ by
    have hu := analyticOnNhd_uOfH h hh
    have hum : uOfH h ∈ Ioo (0 : ℝ) 1 := ⟨uOfH_pos hh, uOfH_lt_one hh⟩
    have hu3 : 3 * uOfH h ^ 3 ≠ 0 := by have := uOfH_pos hh; positivity
    exact (((analyticAt_const.mul (hu.pow 4)).mul ((analyticOnNhd_KOfZ _ hum).comp hu)).add
      (((hu.pow 4).add analyticAt_const).mul ((analyticOnNhd_EOfZ _ hum).comp hu))).div
      (analyticAt_const.mul (hu.pow 3)) hu3 :
    AnalyticOnNhd ℝ (fun h ↦ (-2 * uOfH h ^ 4 * KOfZ (uOfH h) +
      (uOfH h ^ 4 + 1) * EOfZ (uOfH h)) / (3 * uOfH h ^ 3)) (Ioi 0))
    fun h hh ↦ by rw [periodIntegral_three_one_eq hh, KOfZ_def, EOfZ_def]

private lemma analyticOnNhd_poly_eval (P : Polynomial ℝ) (U : Set ℝ) :
    AnalyticOnNhd ℝ (fun h ↦ P.eval h) U := fun _ _ ↦ AnalyticOnNhd.eval_polynomial P _ (mem_univ _)

/-- Real-analyticity of `abelianIntegral a n` on `(0, ∞)` for every `n : ℕ`. -/
theorem analyticOnNhd_abelianIntegral (a : ℕ → ℝ) (n : ℕ) :
    AnalyticOnNhd ℝ (abelianIntegral a n) (Ioi 0) := by
  by_cases hn : n ≤ 2
  · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · refine AnalyticOnNhd.congr isOpen_Ioi (fun _ _ ↦ analyticAt_const.mul analyticAt_id :
          AnalyticOnNhd ℝ (fun h : ℝ ↦ -2 * π * a 0 * h) (Ioi 0)) fun h hh ↦ ?_
      rw [abelianIntegral_zero, periodIntegral_zero_one_eq hh]; simp only [Pi.mul_apply]; ring
    · refine AnalyticOnNhd.congr isOpen_Ioi (fun h hh ↦ (analyticAt_const.mul analyticAt_id).add
          (analyticAt_const.mul (analyticOnNhd_periodIntegral_one_one h hh)) : AnalyticOnNhd ℝ
            (fun h ↦ -2 * π * a 0 * h + (1 / 2 : ℝ) * a 1 * periodIntegral 1 1 h) (Ioi 0))
        fun h hh ↦ by
          rw [abelianIntegral_one, periodIntegral_zero_one_eq hh]
          simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring
    · refine AnalyticOnNhd.congr isOpen_Ioi (fun h hh ↦ (analyticAt_const.mul analyticAt_id).add
          (analyticAt_const.mul (analyticOnNhd_periodIntegral_one_one h hh)) : AnalyticOnNhd ℝ
            (fun h ↦ -2 * π * (a 0 + a 2) * h + (1 / 2 : ℝ) * a 1 * periodIntegral 1 1 h)
            (Ioi 0)) fun h hh ↦ by
          rw [abelianIntegral_two, periodIntegral_zero_one_eq hh, periodIntegral_two_one_eq hh]
          simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring
  · obtain ⟨P, Q, R, S, _, _, _, _, hrep⟩ := lemma_2_3 a (by omega : 3 ≤ n)
    refine AnalyticOnNhd.congr isOpen_Ioi (fun h hh ↦
        (((analyticOnNhd_poly_eval P _ h hh).add (analyticOnNhd_poly_eval S _ h hh)).mul
          (analyticAt_const.mul analyticAt_id)).add
          ((analyticOnNhd_poly_eval Q _ h hh).mul (analyticOnNhd_periodIntegral_one_one h hh))
          |>.add ((analyticOnNhd_poly_eval R _ h hh).mul
          (analyticOnNhd_periodIntegral_three_one h hh)) :
        AnalyticOnNhd ℝ (fun h : ℝ ↦ (P.eval h + S.eval h) * (-4 * π * h) +
          Q.eval h * periodIntegral 1 1 h + R.eval h * periodIntegral 3 1 h) (Ioi 0))
      fun h hh ↦ by
        rw [hrep hh, periodIntegral_zero_one_eq hh, periodIntegral_two_one_eq hh]
        simp only [Pi.add_apply, Pi.mul_apply, id_eq]; ring

/-- Non-identically-zero real-analytic function on a preconnected set has finite order at every
point. -/
theorem analyticOrderAt_ne_top_of_analyticOnNhd {f : ℝ → ℝ} {U : Set ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) (hne : ∃ s ∈ U, f s ≠ 0) {x : ℝ}
    (hx : x ∈ U) : analyticOrderAt f x ≠ ⊤ :=
  let ⟨s, hsU, hfs⟩ := hne
  hf.analyticOrderAt_ne_top_of_isPreconnected hU hsU hx
    (by rw [(hf s hsU).analyticOrderAt_eq_zero.mpr hfs]; exact ENat.zero_ne_top)

/-- Specialization of `analyticOrderAt_ne_top_of_analyticOnNhd` to `(0, 1)`. -/
theorem analyticOrderAt_ne_top_of_analyticOnNhd_Ioo {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (Ioo 0 1)) (hne : ∃ s ∈ Ioo (0 : ℝ) 1, f s ≠ 0) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : analyticOrderAt f x ≠ ⊤ :=
  analyticOrderAt_ne_top_of_analyticOnNhd hf isPreconnected_Ioo hne hx

private lemma analyticOrderNatAt_pos_of_zero {f : ℝ → ℝ} {U : Set ℝ} (hf : AnalyticOnNhd ℝ f U)
    (hU : IsPreconnected U) (hne : ∃ s ∈ U, f s ≠ 0) {x : ℝ} (hx : x ∈ U) (hfx : f x = 0) :
    1 ≤ analyticOrderNatAt f x := by
  have hne0 : analyticOrderAt f x ≠ 0 := (hf x hx).analyticOrderAt_ne_zero.mpr hfx
  rw [← Nat.cast_analyticOrderNatAt
    (analyticOrderAt_ne_top_of_analyticOnNhd hf hU hne hx)] at hne0
  exact Nat.pos_of_ne_zero (by exact_mod_cast hne0)

private lemma finite_of_sum_analyticOrderNatAt_le {f : ℝ → ℝ} {U : Set ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) (hne : ∃ s ∈ U, f s ≠ 0) (B : ℕ)
    (hB : ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ U ∧ f x = 0) → ∑ x ∈ S, analyticOrderNatAt f x ≤ B) :
    {x ∈ U | f x = 0}.Finite := by
  by_contra hinf; have hinf' : Set.Infinite {x ∈ U | f x = 0} := hinf
  obtain ⟨S, hS_sub, hS_card⟩ := hinf'.exists_subset_card_eq (B + 1)
  have h1 : S.card ≤ ∑ x ∈ S, analyticOrderNatAt f x :=
    (Finset.card_eq_sum_ones S).trans_le <| Finset.sum_le_sum fun x hx ↦
      analyticOrderNatAt_pos_of_zero hf hU hne (hS_sub (Finset.mem_coe.mpr hx)).1
        (hS_sub (Finset.mem_coe.mpr hx)).2
  have h2 := hB S fun x hx ↦ hS_sub (Finset.mem_coe.mpr hx); omega

/-- At a zero of finite order of an analytic function, differentiating drops the order by `1`. -/
theorem analyticOrderNatAt_deriv_eq_sub_one {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (hfx : f x = 0) (hfin : analyticOrderAt f x ≠ ⊤) :
    analyticOrderNatAt (deriv f) x = analyticOrderNatAt f x - 1 := by
  have hpos : 0 < analyticOrderNatAt f x := by
    have hne0 : analyticOrderAt f x ≠ 0 := hf.analyticOrderAt_ne_zero.mpr hfx
    rw [← Nat.cast_analyticOrderNatAt hfin] at hne0
    exact Nat.pos_of_ne_zero (by exact_mod_cast hne0)
  have hd : analyticOrderAt (deriv f) x = ((analyticOrderNatAt f x - 1 : ℕ) : ℕ∞) := by
    rw [← analyticOrderAt_deriv_eq_iff hf hfx, ← Nat.cast_analyticOrderNatAt hfin]
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  rw [analyticOrderNatAt, hd, ENat.toNat_natCast]

private lemma orderEmb_rolle_gap_inj {k : ℕ} (e : Fin k ↪o ℝ) {ξ : Fin (k - 1) → ℝ}
    (hξ : ∀ j : Fin (k - 1), ξ j ∈ Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩)) :
    Function.Injective ξ := fun j₁ j₂ heq ↦ by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := e.monotone
      (Fin.mk_le_mk.mpr (by omega) : (⟨j₁.1 + 1, by omega⟩ : Fin k) ≤ ⟨j₂.1, by omega⟩)
    linarith [(hξ j₁).2, (hξ j₂).1, heq]
  · have hle := e.monotone
      (Fin.mk_le_mk.mpr (by omega) : (⟨j₂.1 + 1, by omega⟩ : Fin k) ≤ ⟨j₁.1, by omega⟩)
    linarith [(hξ j₂).2, (hξ j₁).1, heq]

private lemma orderEmb_gap_notMem {S : Finset ℝ} {k : ℕ} (hk : S.card = k) (e : Fin k ↪o ℝ)
    (he : e = S.orderEmbOfFin hk) {j : Fin (k - 1)} {ξ : ℝ}
    (hξ : ξ ∈ Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩)) : ξ ∉ S := fun hy ↦ by
  obtain ⟨i, rfl⟩ : ξ ∈ Set.range e := by
    rw [he, Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hy
  have h1 : j.1 < i.1 := e.lt_iff_lt.mp hξ.1
  have h2 : i.1 < j.1 + 1 := e.lt_iff_lt.mp hξ.2; omega

/-- **Rolle's theorem with multiplicity** on `(0, 1)`: any finite zero-set of a non-constant
real-analytic function `f` has total multiplicity bounded by `1 + ∑_{y ∈ S'} ord_y(f')` for a
finite zero-set `S'` of `f'` in `(0, 1)`. -/
theorem sum_analyticOrderNatAt_deriv_add_one {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioo 0 1))
    (hne : ∃ s ∈ Ioo (0 : ℝ) 1, f s ≠ 0) (hderiv : ∃ s ∈ Ioo (0 : ℝ) 1, deriv f s ≠ 0)
    (S₀ : Finset ℝ) (hS₀ : ∀ x ∈ S₀, x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0) :
    ∃ S' : Finset ℝ, (∀ y ∈ S', y ∈ Ioo (0 : ℝ) 1 ∧ deriv f y = 0) ∧
      ∑ x ∈ S₀, analyticOrderNatAt f x ≤ 1 + ∑ y ∈ S', analyticOrderNatAt (deriv f) y := by
  by_cases hne0 : S₀ = ∅
  · subst hne0; exact ⟨∅, by simp, by simp⟩
  have hS₀_ne : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne0
  have hIcc_sub : Icc (S₀.min' hS₀_ne) (S₀.max' hS₀_ne) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨(hS₀ _ (S₀.min'_mem hS₀_ne)).1.1.trans_le hx.1,
      hx.2.trans_lt (hS₀ _ (S₀.max'_mem hS₀_ne)).1.2⟩
  obtain ⟨s₀, hs₀U, hfs₀⟩ := hne
  have hZ_fin : {x ∈ Icc (S₀.min' hS₀_ne) (S₀.max' hS₀_ne) | f x = 0}.Finite :=
    hf.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Ioo hs₀U hfs₀
      isCompact_Icc hIcc_sub
  let S := hZ_fin.toFinset
  have hS_sub : ∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0 := fun x hx ↦
    ⟨hIcc_sub (hZ_fin.mem_toFinset.mp hx).1, (hZ_fin.mem_toFinset.mp hx).2⟩
  have hS₀_sub_S : S₀ ⊆ S := fun x hx ↦ hZ_fin.mem_toFinset.mpr
    ⟨⟨S₀.min'_le x hx, S₀.le_max' x hx⟩, (hS₀ x hx).2⟩
  let k := S.card; let e : Fin k ↪o ℝ := S.orderEmbOfFin rfl
  have hrolle : ∀ j : Fin (k - 1), ∃ ξ ∈ Ioo (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩),
      deriv f ξ = 0 := fun j ↦ by
    have haS := S.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩
    have hbS := S.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩
    exact exists_deriv_eq_zero (e.strictMono (Fin.mk_lt_mk.mpr (by omega) :
        (⟨j.1, by omega⟩ : Fin k) < ⟨j.1 + 1, by omega⟩))
      (fun x hx ↦ (hf x ⟨(hS_sub _ haS).1.1.trans_le hx.1,
        hx.2.trans_lt (hS_sub _ hbS).1.2⟩).continuousAt.continuousWithinAt)
      ((hS_sub _ haS).2.trans (hS_sub _ hbS).2.symm)
  choose ξ hξ_mem hξ_deriv using hrolle; let R := Finset.univ.image ξ
  have hR_card : R.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (orderEmb_rolle_gap_inj e hξ_mem), Finset.card_fin]
  have hR_sub : ∀ y ∈ R, y ∈ Ioo (0 : ℝ) 1 ∧ deriv f y = 0 := fun y hy ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨(hS_sub _ (S.orderEmbOfFin_mem rfl _)).1.1.trans (hξ_mem j).1,
      (hξ_mem j).2.trans (hS_sub _ (S.orderEmbOfFin_mem rfl _)).1.2⟩, hξ_deriv j⟩
  have hdisj : Disjoint S R := Finset.disjoint_left.mpr fun y hyS hyR ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyR
    exact orderEmb_gap_notMem rfl e rfl (hξ_mem j) hyS
  refine ⟨S.filter (fun x ↦ deriv f x = 0) ∪ R, fun y hy ↦ ?_, ?_⟩
  · rcases Finset.mem_union.mp hy with hyS | hyR
    · have hfl := Finset.mem_filter.mp hyS; exact ⟨(hS_sub y hfl.1).1, hfl.2⟩
    · exact hR_sub y hyR
  · have hS_eq :
        ∑ x ∈ S, analyticOrderNatAt f x = (∑ x ∈ S, analyticOrderNatAt (deriv f) x) + k := by
      have hterm : ∀ x ∈ S, analyticOrderNatAt f x = analyticOrderNatAt (deriv f) x + 1 :=
        fun x hx ↦ by
          have hxU := (hS_sub x hx).1; have hfx := (hS_sub x hx).2
          have hd := analyticOrderNatAt_deriv_eq_sub_one (hf x hxU) hfx
            (analyticOrderAt_ne_top_of_analyticOnNhd_Ioo hf ⟨s₀, hs₀U, hfs₀⟩ hxU)
          have hpos :=
            analyticOrderNatAt_pos_of_zero hf isPreconnected_Ioo ⟨s₀, hs₀U, hfs₀⟩ hxU hfx
          omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hS_deriv : ∑ x ∈ S, analyticOrderNatAt (deriv f) x =
        ∑ x ∈ S.filter (fun x ↦ deriv f x = 0), analyticOrderNatAt (deriv f) x := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ deriv f x = 0)]
      have h0 : ∑ x ∈ S.filter (fun x ↦ ¬deriv f x = 0), analyticOrderNatAt (deriv f) x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hfl := Finset.mem_filter.mp hx
          simp [analyticOrderNatAt,
            ((hf.deriv x (hS_sub x hfl.1).1).analyticOrderAt_eq_zero).mpr hfl.2]
      omega
    have hR_le : R.card ≤ ∑ y ∈ R, analyticOrderNatAt (deriv f) y :=
      (Finset.card_eq_sum_ones R).trans_le <| Finset.sum_le_sum fun y hy ↦
        analyticOrderNatAt_pos_of_zero hf.deriv isPreconnected_Ioo hderiv
          (hR_sub y hy).1 (hR_sub y hy).2
    have hdisj' := hdisj.mono_left (Finset.filter_subset (fun x ↦ deriv f x = 0) S)
    have hS₀_le := Finset.sum_le_sum_of_subset hS₀_sub_S (f := analyticOrderNatAt f)
    rw [Finset.sum_union hdisj']; omega

/-- Multiplicity-aware Rolle induction on `(0, 1)`: bounding zeros (with multiplicity) of
`iteratedDeriv l f` by `M` yields the bound `l + M` for `f`. -/
theorem sum_analyticOrderNatAt_le_iteratedDeriv {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Ioo 0 1))
    (hne : ∃ s ∈ Ioo (0 : ℝ) 1, f s ≠ 0) (l M : ℕ)
    (hM : (∃ s ∈ Ioo (0 : ℝ) 1, iteratedDeriv l f s ≠ 0) →
      ∀ S : Finset ℝ, (∀ y ∈ S, y ∈ Ioo (0 : ℝ) 1 ∧ iteratedDeriv l f y = 0) →
        ∑ y ∈ S, analyticOrderNatAt (iteratedDeriv l f) y ≤ M)
    (S₀ : Finset ℝ) (hS₀ : ∀ x ∈ S₀, x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0) :
    ∑ x ∈ S₀, analyticOrderNatAt f x ≤ l + M := by
  induction l generalizing f S₀ with
  | zero => simpa using hM (by simpa using hne) S₀ (by simpa using hS₀)
  | succ l ih =>
    by_cases hderiv : ∃ s ∈ Ioo (0 : ℝ) 1, deriv f s ≠ 0
    · obtain ⟨S', hS', hle⟩ := sum_analyticOrderNatAt_deriv_add_one hf hne hderiv S₀ hS₀
      have hih := ih hf.deriv hderiv (by simpa [← iteratedDeriv_succ'] using hM) S' hS'; omega
    · push Not at hderiv; obtain ⟨s₀, hs₀U, hfs₀⟩ := hne
      have hS₀_empty : S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hfs₀ <|
        (isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun y hy ↦ (hf y hy).differentiableAt.differentiableWithinAt)
          hderiv (hS₀ x hx).1 hs₀U).symm.trans (hS₀ x hx).2
      subst hS₀_empty; simp

end AnalyticRolle

/-! ### 3. Riccati–Rolle Multiplicity Bound on `(0, 1)` -/

section RiccatiRolle

private def riccatiG (A₁ B₁ : Polynomial ℝ) (t : ℝ) : ℝ :=
  A₁.eval t + B₁.eval t * (EStar t / KStar t)

private def riccatiQ (A₁ B₁ : Polynomial ℝ) (t : ℝ) : ℝ :=
  t * (1 - t ^ 2) * B₁.derivative.eval t - 2 * t ^ 2 * B₁.eval t - 2 * A₁.eval t +
    riccatiG A₁ B₁ t

private def riccatiP (A₁ B₁ : Polynomial ℝ) : Polynomial ℝ :=
  X * (1 - X ^ 2) * (B₁ * A₁.derivative - A₁ * B₁.derivative) + A₁ ^ 2 +
    Polynomial.C 2 * X ^ 2 * A₁ * B₁ + X ^ 2 * B₁ ^ 2

private def riccatiPhi (A₁ B₁ : Polynomial ℝ) (t : ℝ) : ℝ :=
  riccatiQ A₁ B₁ t / (t * (1 - t ^ 2) * B₁.eval t)

private lemma sum_rootMultiplicity_le_natDegree (P : Polynomial ℝ) (S : Finset ℝ) :
    ∑ x ∈ S, P.rootMultiplicity x ≤ P.natDegree := by
  simp_rw [← Polynomial.count_roots]
  calc ∑ x ∈ S, P.roots.count x
      = ∑ x ∈ S ∩ P.roots.toFinset, P.roots.count x :=
        (Finset.sum_subset Finset.inter_subset_left fun x hx hni ↦ Multiset.count_eq_zero.mpr
          (by simpa [Finset.mem_inter, Multiset.mem_toFinset, hx] using hni)).symm
    _ ≤ ∑ x ∈ P.roots.toFinset, P.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P

private lemma natDegree_mul_deriv_le (A B : Polynomial ℝ) :
    (B * A.derivative).natDegree ≤ A.natDegree + B.natDegree - 1 := by
  by_cases hA : A.natDegree = 0
  · rw [Polynomial.derivative_eq_zero.mpr hA, mul_zero, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  · have := Polynomial.natDegree_derivative_le A; exact Polynomial.natDegree_mul_le.trans (by omega)

private lemma natDegree_riccatiP_le (A B : Polynomial ℝ) :
    (riccatiP A B).natDegree ≤
      max (2 * A.natDegree) (max (2 * B.natDegree + 2) (A.natDegree + B.natDegree + 2)) := by
  have hX : (X : Polynomial ℝ).natDegree = 1 := Polynomial.natDegree_X
  have hX2 : (X ^ 2 : Polynomial ℝ).natDegree = 2 := Polynomial.natDegree_X_pow 2
  have h12 : (X * (1 - X ^ 2) : Polynomial ℝ).natDegree ≤ 3 :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hX.le
      ((Polynomial.natDegree_sub_le 1 (X ^ 2)).trans (max_le (by simp) hX2.le)))
  have hT1 : (X * (1 - X ^ 2) * (B * A.derivative - A * B.derivative)).natDegree ≤
      A.natDegree + B.natDegree + 2 := by
    by_cases h0 : B * A.derivative - A * B.derivative = 0
    · simp [h0]
    · have hpos : 1 ≤ A.natDegree + B.natDegree := by
        by_contra hlt; apply h0; rw [Polynomial.derivative_eq_zero.mpr (by omega),
          Polynomial.derivative_eq_zero.mpr (by omega)]; simp
      exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h12 ((Polynomial.natDegree_sub_le
        _ _).trans (max_le (natDegree_mul_deriv_le A B)
        ((natDegree_mul_deriv_le B A).trans (by omega)))))).trans (by omega)
  have hT2 : (A ^ 2).natDegree ≤ 2 * A.natDegree := Polynomial.natDegree_pow_le.trans (by omega)
  have hT3 : (Polynomial.C 2 * X ^ 2 * A * B).natDegree ≤ A.natDegree + B.natDegree + 2 :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add (Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add ((Polynomial.natDegree_C_mul_le (2 : ℝ) (X ^ 2)).trans hX2.le) le_rfl))
      le_rfl)).trans (by omega)
  have hB2 : (B ^ 2).natDegree ≤ 2 * B.natDegree := Polynomial.natDegree_pow_le.trans (by omega)
  have hT4 : (X ^ 2 * B ^ 2).natDegree ≤ 2 * B.natDegree + 2 :=
    (Polynomial.natDegree_mul_le.trans (Nat.add_le_add hX2.le hB2)).trans (by omega)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_) <;> omega

private lemma analyticOnNhd_riccatiG (A₁ B₁ : Polynomial ℝ) :
    AnalyticOnNhd ℝ (riccatiG A₁ B₁) (Ioo 0 1) := fun t ht ↦
  (analyticOnNhd_poly_eval A₁ _ t ht).add ((analyticOnNhd_poly_eval B₁ _ t ht).mul
    ((analyticOnNhd_EStar t ht).div (analyticOnNhd_KStar t ht) (KStar_pos ht).ne'))

private lemma riccatiG_exists_ne_zero {A₁ B₁ : Polynomial ℝ} (hB₁ : B₁ ≠ 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, riccatiG A₁ B₁ s ≠ 0 := by
  by_contra h0; push Not at h0
  exact hB₁ (linearIndependent_KStar_EStar_poly A₁ B₁ fun s hs ↦ by
    have hg0 := h0 s hs; have hKs := (KStar_pos hs).ne'
    dsimp only [riccatiG] at hg0; field_simp [hKs] at hg0; linarith).2

private lemma riccati_ode_identity (A₁ B₁ : Polynomial ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    s * (1 - s ^ 2) * B₁.eval s * deriv (riccatiG A₁ B₁) s - riccatiQ A₁ B₁ s * riccatiG A₁ B₁ s =
      (riccatiP A₁ B₁).eval s := by
  have hKs := (KStar_pos hs).ne'; have h1s : 1 - s ^ 2 ≠ 0 := by nlinarith [hs.1, hs.2]
  have hdiv : HasDerivAt (fun t ↦ EStar t / KStar t)
      ((s ^ 2 - 2 * s ^ 2 * (EStar s / KStar s) + (EStar s / KStar s) ^ 2) /
        (s * (1 - s ^ 2))) s := by
    refine ((hasDerivAt_EStar hs).div (hasDerivAt_KStar hs) hKs).congr_deriv ?_
    field_simp [hs.1.ne', h1s, hKs]; ring
  have hdg : HasDerivAt (riccatiG A₁ B₁) (A₁.derivative.eval s + (B₁.derivative.eval s *
      (EStar s / KStar s) + B₁.eval s * ((s ^ 2 - 2 * s ^ 2 * (EStar s / KStar s) +
        (EStar s / KStar s) ^ 2) / (s * (1 - s ^ 2))))) s :=
    (A₁.hasDerivAt s).add ((B₁.hasDerivAt s).mul hdiv)
  rw [hdg.deriv]; dsimp only [riccatiG, riccatiQ, riccatiP]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  field_simp [hs.1.ne', h1s, hKs]; ring

private lemma riccatiPhi_continuousOn {A₁ B₁ : Polynomial ℝ} {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hB₁ : ∀ t ∈ Icc a b, B₁.eval t ≠ 0) :
    ContinuousOn (riccatiPhi A₁ B₁) (Icc a b) := by
  have hIcc : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦ ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hQ_cont : ContinuousOn (riccatiQ A₁ B₁) (Icc a b) :=
    ((((continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul
      B₁.derivative.continuousOn).sub ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
      B₁.continuousOn)).sub (continuousOn_const.mul A₁.continuousOn)).add
      fun t ht ↦ (analyticOnNhd_riccatiG A₁ B₁ t (hIcc ht)).continuousAt.continuousWithinAt
  exact hQ_cont.div ((continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul
    B₁.continuousOn) fun t ht ↦ mul_ne_zero
    (mul_ne_zero (hIcc ht).1.ne' (by nlinarith [(hIcc ht).1, (hIcc ht).2])) (hB₁ t ht)

private lemma riccati_integrating_factor_hasDerivAt (A₁ B₁ : Polynomial ℝ) {x₀ a b s : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Icc a b) (hs : s ∈ Ioo a b)
    (hB₁ : ∀ t ∈ Icc a b, B₁.eval t ≠ 0) :
    let μ : ℝ → ℝ := fun w ↦ Real.exp (-∫ t in x₀..w, riccatiPhi A₁ B₁ t)
    HasDerivAt (fun w ↦ μ w * riccatiG A₁ B₁ w)
      (μ s / (s * (1 - s ^ 2) * B₁.eval s) * (riccatiP A₁ B₁).eval s) s := by
  intro μ; have hsU : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
  have hφ_cont := riccatiPhi_continuousOn (A₁ := A₁) (B₁ := B₁) ha hb hB₁
  have hφ_int : IntervalIntegrable (riccatiPhi A₁ B₁) volume x₀ s :=
    (hφ_cont.intervalIntegrable_of_Icc (hx₀.1.trans hx₀.2)).mono_set (uIcc_subset_uIcc
      (by simpa [uIcc_of_le (hx₀.1.trans hx₀.2)] using hx₀)
      (by simpa [uIcc_of_le (hx₀.1.trans hx₀.2)] using ⟨hs.1.le, hs.2.le⟩))
  have hint_deriv := intervalIntegral.integral_hasDerivAt_right hφ_int
    ((hφ_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hφ_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have hμ_deriv : HasDerivAt μ (-riccatiPhi A₁ B₁ s * μ s) s :=
    hint_deriv.fun_neg.exp.congr_deriv (by dsimp only [μ]; ring)
  have hsden : s * (1 - s ^ 2) * B₁.eval s ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsU.1.ne' (by nlinarith [hsU.1, hsU.2])) (hB₁ s ⟨hs.1.le, hs.2.le⟩)
  have hderiv_g : deriv (riccatiG A₁ B₁) s =
      ((riccatiP A₁ B₁).eval s + riccatiQ A₁ B₁ s * riccatiG A₁ B₁ s) /
        (s * (1 - s ^ 2) * B₁.eval s) :=
    eq_div_of_mul_eq hsden (by linarith [riccati_ode_identity A₁ B₁ hsU])
  refine (hμ_deriv.mul
    (((analyticOnNhd_riccatiG A₁ B₁ s hsU).differentiableAt.hasDerivAt).congr_deriv
      hderiv_g)).congr_deriv ?_
  dsimp only [riccatiPhi]; field_simp [hsden]; ring

private lemma riccati_coprime_elliptic_bound {A₁ B₁ : Polynomial ℝ} (hB₁ : B₁ ≠ 0)
    (hcop : ∃ U V : Polynomial ℝ, U * A₁ + V * B₁ = 1) :
    ∀ S₀ : Finset ℝ, (∀ s ∈ S₀, s ∈ Ioo (0 : ℝ) 1 ∧ riccatiG A₁ B₁ s = 0) →
      ∑ s ∈ S₀, analyticOrderNatAt (riccatiG A₁ B₁) s ≤ B₁.natDegree + 1 +
        max (2 * A₁.natDegree) (max (2 * B₁.natDegree + 2)
          (A₁.natDegree + B₁.natDegree + 2)) := by
  have hg_an := analyticOnNhd_riccatiG A₁ B₁
  have hg_ne := riccatiG_exists_ne_zero (A₁ := A₁) hB₁
  have hdisj_B₁ : ∀ s ∈ Ioo (0 : ℝ) 1, riccatiG A₁ B₁ s = 0 → B₁.eval s ≠ 0 :=
    fun s _ hgs hBs ↦ by
      obtain ⟨U, V, hUV⟩ := hcop; have hev := congrArg (Polynomial.eval s) hUV
      have hAs : A₁.eval s = 0 := by
        dsimp only [riccatiG] at hgs; rw [hBs, zero_mul, add_zero] at hgs; exact hgs
      simp [hAs, hBs] at hev
  by_cases hPR : riccatiP A₁ B₁ = 0
  · intro S₀ hS₀
    have hg_nzero : ∀ x₀ ∈ Ioo (0 : ℝ) 1, riccatiG A₁ B₁ x₀ ≠ 0 := fun x₀ hx₀ hgx₀ ↦ by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_Ioo.inter (B₁.continuous.isOpen_preimage _ isOpen_ne)) x₀
        ⟨hx₀, hdisj_B₁ x₀ hx₀ hgx₀⟩
      have hIcc : Icc (x₀ - r / 2) (x₀ + r / 2) ⊆ Ioo (0 : ℝ) 1 ∩ {t : ℝ | B₁.eval t ≠ 0} :=
        fun t ht ↦ hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
          linarith [ht.1, ht.2])
      let μ : ℝ → ℝ := fun w ↦ Real.exp (-∫ t in x₀..w, riccatiPhi A₁ B₁ t)
      have hd_int : ∀ s ∈ Ioo (x₀ - r / 2) (x₀ + r / 2),
          HasDerivAt (fun w ↦ μ w * riccatiG A₁ B₁ w) 0 s := fun s hs ↦ by
        simpa [hPR] using riccati_integrating_factor_hasDerivAt A₁ B₁
          (hIcc ⟨le_rfl, by linarith⟩).1 (hIcc ⟨by linarith, le_rfl⟩).1
          (⟨by linarith, by linarith⟩ : x₀ ∈ Icc (x₀ - r / 2) (x₀ + r / 2)) hs
          fun t ht ↦ (hIcc ht).2
      have hconst : ∀ s ∈ Ioo (x₀ - r / 2) (x₀ + r / 2),
          μ s * riccatiG A₁ B₁ s = μ x₀ * riccatiG A₁ B₁ x₀ := fun s hs ↦
        isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun w hw ↦ (hd_int w hw).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hd_int w hw).deriv) hs ⟨by linarith, by linarith⟩
      have hfreq : ∃ᶠ s in 𝓝[≠] x₀, riccatiG A₁ B₁ s = 0 :=
        Filter.frequently_iff.mpr fun {U} hU ↦ by
          obtain ⟨δ, hδ, hball'⟩ := Metric.mem_nhdsWithin_iff.mp hU
          let ε := min (r / 4) (δ / 2); have hε : 0 < ε := lt_min (by linarith) (by linarith)
          have hms := hconst (x₀ + ε) ⟨by linarith [hε], by linarith [min_le_left (r / 4) (δ / 2)]⟩
          rw [hgx₀, mul_zero] at hms
          refine ⟨x₀ + ε, hball' ⟨?_, ne_of_gt (by linarith)⟩,
            (mul_eq_zero.mp hms).resolve_left (Real.exp_pos _).ne'⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
            linarith [min_le_right (r / 4) (δ / 2)]
      exact hg_ne.elim fun s ⟨hsU, hgs⟩ ↦ hgs
        (hg_an.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo hx₀ hfreq hsU)
    have hS₀_e : S₀ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun s hs ↦
      hg_nzero s (hS₀ s hs).1 (hS₀ s hs).2
    subst hS₀_e; simp
  · intro S₀ hS₀; by_cases hS₀_ne : S₀ = ∅
    · subst hS₀_ne; simp
    have hS₀_pos : S₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS₀_ne
    have hIcc_sub : Icc (S₀.min' hS₀_pos) (S₀.max' hS₀_pos) ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
      ⟨(hS₀ _ (S₀.min'_mem hS₀_pos)).1.1.trans_le ht.1,
        ht.2.trans_lt (hS₀ _ (S₀.max'_mem hS₀_pos)).1.2⟩
    have ⟨s₀, hs₀U, hgs₀⟩ := hg_ne
    have hZ_fin : {x ∈ Icc (S₀.min' hS₀_pos) (S₀.max' hS₀_pos) | riccatiG A₁ B₁ x = 0}.Finite :=
      hg_an.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Ioo hs₀U hgs₀ isCompact_Icc
        hIcc_sub
    let S := hZ_fin.toFinset
    have hS_sub : ∀ x ∈ S, x ∈ Ioo (0 : ℝ) 1 ∧ riccatiG A₁ B₁ x = 0 := fun x hx ↦
      ⟨hIcc_sub (hZ_fin.mem_toFinset.mp hx).1, (hZ_fin.mem_toFinset.mp hx).2⟩
    have hS₀_sub_S : S₀ ⊆ S := fun x hx ↦ hZ_fin.mem_toFinset.mpr
      ⟨⟨S₀.min'_le x hx, S₀.le_max' x hx⟩, (hS₀ x hx).2⟩
    have hord_eq : ∀ x ∈ S, analyticOrderNatAt (riccatiG A₁ B₁) x =
        (riccatiP A₁ B₁).rootMultiplicity x + 1 := fun x hx ↦ by
      have hxU := (hS_sub x hx).1; have hgx := (hS_sub x hx).2
      have hfin_g := analyticOrderAt_ne_top_of_analyticOnNhd_Ioo hg_an hg_ne hxU
      have hpos_g := analyticOrderNatAt_pos_of_zero hg_an isPreconnected_Ioo hg_ne hxU hgx
      have hQ_an : AnalyticAt ℝ (riccatiQ A₁ B₁) x :=
        ((((analyticAt_id.mul (analyticAt_const.sub (analyticAt_id.pow 2))).mul
          (analyticOnNhd_poly_eval B₁.derivative _ x hxU)).sub ((analyticAt_const.mul
          (analyticAt_id.pow 2)).mul (analyticOnNhd_poly_eval B₁ _ x hxU))).sub
          (analyticAt_const.mul (analyticOnNhd_poly_eval A₁ _ x hxU))).add (hg_an x hxU)
      have hD_an : AnalyticAt ℝ (fun t ↦ t * (1 - t ^ 2) * B₁.eval t) x :=
        (analyticAt_id.mul (analyticAt_const.sub (analyticAt_id.pow 2))).mul
          (analyticOnNhd_poly_eval B₁ _ x hxU)
      have hD_ord : analyticOrderAt (fun t ↦ t * (1 - t ^ 2) * B₁.eval t) x = 0 :=
        hD_an.analyticOrderAt_eq_zero.mpr (mul_ne_zero
          (mul_ne_zero hxU.1.ne' (by nlinarith [hxU.1, hxU.2])) (hdisj_B₁ x hxU hgx))
      have hdg_ord : analyticOrderAt (deriv (riccatiG A₁ B₁)) x =
          (analyticOrderNatAt (riccatiG A₁ B₁) x - 1 : ℕ) := by
        rw [← analyticOrderAt_deriv_eq_iff (hg_an x hxU) hgx,
          ← Nat.cast_analyticOrderNatAt hfin_g]
        exact_mod_cast (Nat.sub_add_cancel hpos_g).symm
      have hT1_ord : analyticOrderAt (fun t ↦ t * (1 - t ^ 2) * B₁.eval t *
          deriv (riccatiG A₁ B₁) t) x = (analyticOrderNatAt (riccatiG A₁ B₁) x - 1 : ℕ) := by
        rw [show (fun t ↦ t * (1 - t ^ 2) * B₁.eval t * deriv (riccatiG A₁ B₁) t) =
            (fun t ↦ t * (1 - t ^ 2) * B₁.eval t) * deriv (riccatiG A₁ B₁) from rfl,
          analyticOrderAt_mul hD_an (hg_an.deriv x hxU), hD_ord, zero_add, hdg_ord]
      have hT2_ord : ((analyticOrderNatAt (riccatiG A₁ B₁) x - 1 : ℕ) : ℕ∞) <
          analyticOrderAt (fun t ↦ -(riccatiQ A₁ B₁ t * riccatiG A₁ B₁ t)) x := by
        rw [show (fun t ↦ -(riccatiQ A₁ B₁ t * riccatiG A₁ B₁ t)) =
            -(riccatiQ A₁ B₁ * riccatiG A₁ B₁) from rfl, analyticOrderAt_neg,
          analyticOrderAt_mul hQ_an (hg_an x hxU), ← Nat.cast_analyticOrderNatAt hfin_g]
        exact (Nat.cast_lt.mpr (Nat.sub_lt hpos_g Nat.one_pos)).trans_le le_add_self
      have hPR_ord := (analyticOrderAt_congr (Eventually.mono (Ioo_mem_nhds hxU.1 hxU.2)
          fun t ht ↦ show (riccatiP A₁ B₁).eval t = t * (1 - t ^ 2) * B₁.eval t *
            deriv (riccatiG A₁ B₁) t + -(riccatiQ A₁ B₁ t * riccatiG A₁ B₁ t) by
              linarith [riccati_ode_identity A₁ B₁ ht])).trans
        (analyticOrderAt_add_eq_left_of_lt (by simpa [hT1_ord] using hT2_ord))
      rw [Polynomial.analyticOrderAt_eval hPR x, hT1_ord] at hPR_ord
      have hnat : (riccatiP A₁ B₁).rootMultiplicity x =
          analyticOrderNatAt (riccatiG A₁ B₁) x - 1 := by exact_mod_cast hPR_ord
      omega
    let Z : Finset ℝ := B₁.roots.toFinset.filter (· ∈ Ioo (0 : ℝ) 1)
    let c : ℝ → ℕ := fun x ↦ (Z.filter (· < x)).card
    have hbucket : ∀ k : ℕ, ∃ Rk : Finset ℝ,
        (∀ ξ ∈ Rk, ξ ∈ Ioo (0 : ℝ) 1 ∧ (riccatiP A₁ B₁).eval ξ = 0 ∧ ξ ∉ S ∧ c ξ = k) ∧
        (S.filter (fun x ↦ c x = k)).card ≤ 1 + Rk.card := fun k ↦ by
      let Sk := S.filter (fun x ↦ c x = k)
      by_cases hSk : Sk = ∅
      · refine ⟨∅, by simp, ?_⟩; change Sk.card ≤ 1 + (∅ : Finset ℝ).card; simp [hSk]
      let mk := Sk.card; let ek : Fin mk ↪o ℝ := Sk.orderEmbOfFin rfl
      have hZ_eq : ∀ {x₁ x₂ : ℝ}, x₁ ∈ Sk → x₂ ∈ Sk → x₁ < x₂ →
          Z.filter (· < x₁) = Z.filter (· < x₂) := fun {x₁ x₂} hx₁ hx₂ h12 ↦ by
        have hc1 : (Z.filter (· < x₁)).card = k := (Finset.mem_filter.mp hx₁).2
        have hc2 : (Z.filter (· < x₂)).card = k := (Finset.mem_filter.mp hx₂).2
        exact Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans h12⟩) (by omega)
      have hrolle_k : ∀ j : Fin (mk - 1),
          ∃ ξ ∈ Ioo (ek ⟨j.1, by omega⟩) (ek ⟨j.1 + 1, by omega⟩),
            (riccatiP A₁ B₁).eval ξ = 0 := fun j ↦ by
        let x₁ := ek ⟨j.1, by omega⟩; let x₂ := ek ⟨j.1 + 1, by omega⟩
        have hx₁_m := Sk.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩
        have hx₂_m := Sk.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩
        have hx₁_S := (Finset.mem_filter.mp hx₁_m).1
        have hx₂_S := (Finset.mem_filter.mp hx₂_m).1
        have hx₁₂ := ek.strictMono (show (⟨j.1, by omega⟩ : Fin mk) < ⟨j.1 + 1, by omega⟩ from
          Fin.mk_lt_mk.mpr (by omega))
        have hIcc12 : Icc x₁ x₂ ⊆ Ioo (0 : ℝ) 1 := fun t ht ↦
          ⟨(hS_sub x₁ hx₁_S).1.1.trans_le ht.1, ht.2.trans_lt (hS_sub x₂ hx₂_S).1.2⟩
        have hB₁12 : ∀ t ∈ Icc x₁ x₂, B₁.eval t ≠ 0 := fun t ht hBt ↦ by
          have htZ : t ∈ Z := Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB₁).mpr hBt), hIcc12 ht⟩
          rcases eq_or_lt_of_le ht.1 with rfl | h1t
          · exact hdisj_B₁ _ (hS_sub _ hx₁_S).1 (hS_sub _ hx₁_S).2 hBt
          · rcases eq_or_lt_of_le ht.2 with rfl | ht2
            · exact hdisj_B₁ _ (hS_sub _ hx₂_S).1 (hS_sub _ hx₂_S).2 hBt
            · have hm2 : t ∈ Z.filter (· < x₂) := Finset.mem_filter.mpr ⟨htZ, ht2⟩
              rw [← hZ_eq hx₁_m hx₂_m hx₁₂, Finset.mem_filter] at hm2; linarith [hm2.2]
        let μ : ℝ → ℝ := fun w ↦ Real.exp (-∫ t in x₁..w, riccatiPhi A₁ B₁ t)
        have hφ_int : IntervalIntegrable (riccatiPhi A₁ B₁) volume x₁ x₂ :=
          (riccatiPhi_continuousOn (A₁ := A₁) (B₁ := B₁) (hS_sub x₁ hx₁_S).1
            (hS_sub x₂ hx₂_S).1 hB₁12).intervalIntegrable_of_Icc hx₁₂.le
        have hμ_cont : ContinuousOn μ (Icc x₁ x₂) := by
          have hp := intervalIntegral.continuousOn_primitive_interval' hφ_int
            (by rw [uIcc_of_le hx₁₂.le]; exact ⟨le_rfl, hx₁₂.le⟩)
          rw [uIcc_of_le hx₁₂.le] at hp; exact Real.continuous_exp.comp_continuousOn hp.neg
        have hμg_eq : (μ * riccatiG A₁ B₁) x₁ = (μ * riccatiG A₁ B₁) x₂ := by
          dsimp only [Pi.mul_apply]
          rw [(hS_sub x₁ hx₁_S).2, (hS_sub x₂ hx₂_S).2, mul_zero, mul_zero]
        obtain ⟨ξ, hξ_m, hξ_d⟩ := exists_deriv_eq_zero hx₁₂ (hμ_cont.mul fun t ht ↦
          (hg_an t (hIcc12 ht)).continuousAt.continuousWithinAt) hμg_eq
        change deriv (fun w ↦ μ w * riccatiG A₁ B₁ w) ξ = 0 at hξ_d
        rw [(riccati_integrating_factor_hasDerivAt A₁ B₁ (hS_sub x₁ hx₁_S).1
          (hS_sub x₂ hx₂_S).1 ⟨le_rfl, hx₁₂.le⟩ hξ_m hB₁12).deriv] at hξ_d
        have hξU := hIcc12 ⟨hξ_m.1.le, hξ_m.2.le⟩
        exact ⟨ξ, hξ_m, (mul_eq_zero.mp hξ_d).resolve_left (div_ne_zero (Real.exp_pos _).ne'
          (mul_ne_zero (mul_ne_zero hξU.1.ne' (by nlinarith [hξU.1, hξU.2]))
            (hB₁12 ξ ⟨hξ_m.1.le, hξ_m.2.le⟩)))⟩
      choose ξk hξk_mem hξk_root using hrolle_k
      refine ⟨Finset.univ.image ξk, fun ξ hξ ↦ ?_, ?_⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hξ
        have hx₁_m := Sk.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩
        have hx₂_m := Sk.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩
        have hc_ξ : c (ξk j) = k := by
          have h1 : Z.filter (· < ek ⟨j.1, by omega⟩) ⊆ Z.filter (· < ξk j) := fun z hz ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              (Finset.mem_filter.mp hz).2.trans (hξk_mem j).1⟩
          have h2 : Z.filter (· < ξk j) ⊆ Z.filter (· < ek ⟨j.1 + 1, by omega⟩) := fun z hz ↦
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,
              (Finset.mem_filter.mp hz).2.trans (hξk_mem j).2⟩
          rw [← hZ_eq hx₁_m hx₂_m ((hξk_mem j).1.trans (hξk_mem j).2)] at h2
          rw [show c (ξk j) = (Z.filter (· < ξk j)).card from rfl, Finset.Subset.antisymm h2 h1]
          exact (Finset.mem_filter.mp hx₁_m).2
        exact ⟨⟨(hS_sub _ (Finset.mem_filter.mp hx₁_m).1).1.1.trans (hξk_mem j).1,
          (hξk_mem j).2.trans (hS_sub _ (Finset.mem_filter.mp hx₂_m).1).1.2⟩, hξk_root j,
          fun hmS ↦ orderEmb_gap_notMem rfl ek rfl (hξk_mem j)
            (Finset.mem_filter.mpr ⟨hmS, hc_ξ⟩), hc_ξ⟩
      · change Sk.card ≤ 1 + (Finset.univ.image ξk).card
        rw [Finset.card_image_of_injective _ (orderEmb_rolle_gap_inj ek hξk_mem), Finset.card_fin]
        omega
    choose Rf hRf_prop hRf_card using hbucket
    let K_idx := Finset.range (Z.card + 1); let R := K_idx.biUnion Rf
    have hR_card : R.card = ∑ k ∈ K_idx, (Rf k).card :=
      Finset.card_biUnion fun k₁ _ k₂ _ hne_k ↦ Finset.disjoint_left.mpr fun ξ hξ₁ hξ₂ ↦
        hne_k ((hRf_prop k₁ ξ hξ₁).2.2.2.symm.trans (hRf_prop k₂ ξ hξ₂).2.2.2)
    have hdisj_SR : Disjoint S R := Finset.disjoint_left.mpr fun ξ hξS hξR ↦ by
      obtain ⟨k, _, hξ_k⟩ := Finset.mem_biUnion.mp hξR; exact (hRf_prop k ξ hξ_k).2.2.1 hξS
    have hR_roots : R.card ≤ ∑ ξ ∈ R, (riccatiP A₁ B₁).rootMultiplicity ξ :=
      (Finset.card_eq_sum_ones R).trans_le <| Finset.sum_le_sum fun ξ hξ ↦ by
        obtain ⟨k, _, hξ_k⟩ := Finset.mem_biUnion.mp hξ
        exact (Polynomial.rootMultiplicity_pos hPR).mpr (hRf_prop k ξ hξ_k).2.1
    have hS_card : S.card ≤ Z.card + 1 + R.card := by
      calc S.card = ∑ k ∈ K_idx, (S.filter (fun x ↦ c x = k)).card :=
            Finset.card_eq_sum_card_fiberwise fun x _ ↦ Finset.mem_range.mpr
              (Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _)))
        _ ≤ ∑ k ∈ K_idx, (1 + (Rf k).card) := Finset.sum_le_sum fun k _ ↦ hRf_card k
        _ = Z.card + 1 + R.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              Finset.card_range, hR_card]
    have hZ_card : Z.card ≤ B₁.natDegree := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      ((Multiset.toFinset_card_le B₁.roots).trans (Polynomial.card_roots' B₁))
    have hPR_sum : ∑ x ∈ S, (riccatiP A₁ B₁).rootMultiplicity x + R.card ≤
        (riccatiP A₁ B₁).natDegree := by
      calc ∑ x ∈ S, (riccatiP A₁ B₁).rootMultiplicity x + R.card
          ≤ ∑ x ∈ S, (riccatiP A₁ B₁).rootMultiplicity x +
              ∑ ξ ∈ R, (riccatiP A₁ B₁).rootMultiplicity ξ := by omega
        _ = ∑ x ∈ S ∪ R, (riccatiP A₁ B₁).rootMultiplicity x := (Finset.sum_union hdisj_SR).symm
        _ ≤ (riccatiP A₁ B₁).natDegree :=
            sum_rootMultiplicity_le_natDegree (riccatiP A₁ B₁) (S ∪ R)
    have hS_ord : ∑ x ∈ S, analyticOrderNatAt (riccatiG A₁ B₁) x =
        ∑ x ∈ S, (riccatiP A₁ B₁).rootMultiplicity x + S.card := by
      rw [Finset.sum_congr rfl hord_eq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one]
    have hPR_deg := natDegree_riccatiP_le A₁ B₁
    have hS₀_sum :=
      Finset.sum_le_sum_of_subset hS₀_sub_S (f := analyticOrderNatAt (riccatiG A₁ B₁))
    omega

/-- **Riccati–Rolle multiplicity bound** on `(0, 1)`: for any `(A, B) ≠ (0, 0)`,
`A(s) K*(s) + B(s) E*(s)` has finitely many zeros in `(0, 1)` and total multiplicity bounded by
`B.natDegree + 1 + max (2 * A.natDegree) (max (2 * B.natDegree + 2)
(A.natDegree + B.natDegree + 2))`. -/
theorem riccati_elliptic_zero_bound (A B : Polynomial ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    {s ∈ Ioo (0 : ℝ) 1 | A.eval s * KStar s + B.eval s * EStar s = 0}.Finite ∧
      ∀ S : Finset ℝ,
        (∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1 ∧ A.eval s * KStar s + B.eval s * EStar s = 0) →
        ∑ s ∈ S, analyticOrderNatAt (fun t ↦ A.eval t * KStar t + B.eval t * EStar t) s ≤
          B.natDegree + 1 + max (2 * A.natDegree)
            (max (2 * B.natDegree + 2) (A.natDegree + B.natDegree + 2)) := by
  let F : ℝ → ℝ := fun t ↦ A.eval t * KStar t + B.eval t * EStar t
  have hF_an : AnalyticOnNhd ℝ F (Ioo 0 1) := fun t ht ↦
    ((analyticOnNhd_poly_eval A _ t ht).mul (analyticOnNhd_KStar t ht)).add
      ((analyticOnNhd_poly_eval B _ t ht).mul (analyticOnNhd_EStar t ht))
  have hF_ne : ∃ s ∈ Ioo (0 : ℝ) 1, F s ≠ 0 := by
    by_contra h0; push Not at h0
    have ⟨hA0, hB0⟩ := linearIndependent_KStar_EStar_poly A B h0; exact hAB.elim (· hA0) (· hB0)
  let N := B.natDegree + 1 +
    max (2 * A.natDegree) (max (2 * B.natDegree + 2) (A.natDegree + B.natDegree + 2))
  have hbound : ∀ S : Finset ℝ, (∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1 ∧ F s = 0) →
      ∑ s ∈ S, analyticOrderNatAt F s ≤ N := fun S hS ↦ by
    by_cases hB : B = 0
    · have hA : A ≠ 0 := hAB.elim id (fun h ↦ absurd hB h)
      have hord : ∀ s ∈ S, analyticOrderNatAt F s = A.rootMultiplicity s := fun s hs ↦ by
        have hsU := (hS s hs).1
        have hF_ord : analyticOrderAt F s = A.rootMultiplicity s := by
          rw [show F = (fun t ↦ A.eval t) * KStar from by ext t; simp [F, hB],
            analyticOrderAt_mul (analyticOnNhd_poly_eval A _ s hsU) (analyticOnNhd_KStar s hsU),
            (analyticOnNhd_KStar s hsU).analyticOrderAt_eq_zero.mpr (KStar_pos hsU).ne', add_zero,
            Polynomial.analyticOrderAt_eval hA s]
        rw [analyticOrderNatAt, hF_ord, ENat.toNat_natCast]
      rw [Finset.sum_congr rfl hord]
      exact (sum_rootMultiplicity_le_natDegree A S).trans (by dsimp only [N]; omega)
    · let D := EuclideanDomain.gcd A B
      have hD : D ≠ 0 := fun h0 ↦ hB (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      obtain ⟨A₁, hA₁_eq⟩ := EuclideanDomain.gcd_dvd_left A B
      obtain ⟨B₁, hB₁_eq⟩ := EuclideanDomain.gcd_dvd_right A B
      have hB₁ : B₁ ≠ 0 := fun h0 ↦ hB (by rw [hB₁_eq, h0, mul_zero])
      have hcop : ∃ U V : Polynomial ℝ, U * A₁ + V * B₁ = 1 := ⟨EuclideanDomain.gcdA A B,
        EuclideanDomain.gcdB A B, mul_left_cancel₀ hD <| by
          have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
          calc D * (EuclideanDomain.gcdA A B * A₁ + EuclideanDomain.gcdB A B * B₁)
              = (D * A₁) * EuclideanDomain.gcdA A B + (D * B₁) * EuclideanDomain.gcdB A B :=
                  by ring
            _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by
                rw [← hA₁_eq, ← hB₁_eq]
            _ = D * 1 := by rw [mul_one]; exact hbez.symm⟩
      have hg_an := analyticOnNhd_riccatiG A₁ B₁
      have hg_ne := riccatiG_exists_ne_zero (A₁ := A₁) hB₁
      have hord_decomp : ∀ s ∈ S, analyticOrderNatAt F s =
          D.rootMultiplicity s + analyticOrderNatAt (riccatiG A₁ B₁) s := fun s hs ↦ by
        have hsU := (hS s hs).1
        have hF_ev : F =ᶠ[𝓝 s] (fun t ↦ D.eval t) * (KStar * riccatiG A₁ B₁) :=
          Eventually.mono (Ioo_mem_nhds hsU.1 hsU.2) fun t ht ↦ by
            have hKs := (KStar_pos ht).ne'
            have hA_ev : A.eval t = D.eval t * A₁.eval t := by rw [hA₁_eq, Polynomial.eval_mul]
            have hB_ev : B.eval t = D.eval t * B₁.eval t := by rw [hB₁_eq, Polynomial.eval_mul]
            dsimp only [F, riccatiG, Pi.mul_apply]; rw [hA_ev, hB_ev]; field_simp [hKs]
        have hF_ord : analyticOrderAt F s =
            ((D.rootMultiplicity s + analyticOrderNatAt (riccatiG A₁ B₁) s : ℕ) : ℕ∞) := by
          rw [analyticOrderAt_congr hF_ev, analyticOrderAt_mul
              (analyticOnNhd_poly_eval D _ s hsU) ((analyticOnNhd_KStar s hsU).mul (hg_an s hsU)),
            analyticOrderAt_mul (analyticOnNhd_KStar s hsU) (hg_an s hsU),
            (analyticOnNhd_KStar s hsU).analyticOrderAt_eq_zero.mpr (KStar_pos hsU).ne', zero_add,
            Polynomial.analyticOrderAt_eval hD s, ← Nat.cast_analyticOrderNatAt
              (analyticOrderAt_ne_top_of_analyticOnNhd_Ioo hg_an hg_ne hsU), Nat.cast_add]
        rw [analyticOrderNatAt, hF_ord, ENat.toNat_natCast]
      let Sg := S.filter (fun s ↦ riccatiG A₁ B₁ s = 0)
      have hSg_sum : ∑ s ∈ S, analyticOrderNatAt (riccatiG A₁ B₁) s =
          ∑ s ∈ Sg, analyticOrderNatAt (riccatiG A₁ B₁) s := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun s ↦ riccatiG A₁ B₁ s = 0)]
        have h0 : ∑ s ∈ S.filter (fun s ↦ ¬riccatiG A₁ B₁ s = 0),
            analyticOrderNatAt (riccatiG A₁ B₁) s = 0 := Finset.sum_eq_zero fun s hs ↦ by
          have hfl := Finset.mem_filter.mp hs
          simp [analyticOrderNatAt, (hg_an s (hS s hfl.1).1).analyticOrderAt_eq_zero.mpr hfl.2]
        dsimp only [Sg]; omega
      have hSg_bd := riccati_coprime_elliptic_bound hB₁ hcop Sg fun s hs ↦
        ⟨(hS s (Finset.mem_filter.mp hs).1).1, (Finset.mem_filter.mp hs).2⟩
      have hD_sum := sum_rootMultiplicity_le_natDegree D S
      have hB_deg : B.natDegree = D.natDegree + B₁.natDegree := by
        rw [hB₁_eq, Polynomial.natDegree_mul hD hB₁]
      have hA_deg : A₁.natDegree ≤ A.natDegree := by
        by_cases hA₁0 : A₁ = 0
        · simp [hA₁0]
        · rw [hA₁_eq, Polynomial.natDegree_mul hD hA₁0]; omega
      rw [Finset.sum_congr rfl hord_decomp, Finset.sum_add_distrib, hSg_sum]; omega
  exact ⟨finite_of_sum_analyticOrderNatAt_le hF_an isPreconnected_Ioo hF_ne N hbound, hbound⟩

end RiccatiRolle

/-! ### 4. Repaired Theorem 1.1 Abelian-Integral Zero Bound -/

section AbelianIntegralBound

private lemma hasDerivAt_hOfS {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt hOfS ((s ^ 2 - 1) / (16 * s ^ 2)) s := by
  have hs0 := hs.1.ne'; rw [hOfS_def]
  have hnum : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ 2) (2 * (s - 1)) s := by
    simpa using ((hasDerivAt_id s).sub_const 1).fun_pow 2
  have hden : HasDerivAt (fun t : ℝ ↦ 16 * t) 16 s := by
    simpa using (hasDerivAt_id s).const_mul 16
  refine (hnum.div hden (mul_ne_zero (by norm_num) hs0)).congr_deriv ?_; field_simp [hs0]; ring

private lemma deriv_hOfS_ne_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : deriv hOfS s ≠ 0 := by
  rw [(hasDerivAt_hOfS hs).deriv]
  exact div_ne_zero (by nlinarith [hs.1, hs.2])
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs.1.ne'))

private lemma analyticOnNhd_hOfS : AnalyticOnNhd ℝ hOfS (Ioo 0 1) := fun s hs ↦ by
  rw [hOfS_def]
  exact ((analyticAt_id.sub analyticAt_const).pow 2).div (analyticAt_const.mul analyticAt_id)
    (mul_ne_zero (by norm_num) hs.1.ne')

private lemma analyticOrderNatAt_halfPow_elliptic (α₀ : ℝ) (l : ℕ) (Al Bl : Polynomial ℝ)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    analyticOrderNatAt (fun t ↦ t ^ (α₀ - (l : ℝ)) * (1 - t ^ 2) ^ (-(l : ℝ)) *
        (Al.eval t * KStar t + Bl.eval t * EStar t)) s =
      analyticOrderNatAt (fun t ↦ Al.eval t * KStar t + Bl.eval t * EStar t) s := by
  have h1s : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  have h12 : AnalyticAt ℝ (fun t ↦ t ^ (α₀ - (l : ℝ)) * (1 - t ^ 2) ^ (-(l : ℝ))) s :=
    (Real.contDiffAt_rpow_const_of_ne hs.1.ne').analyticAt.mul
      ((Real.contDiffAt_rpow_const_of_ne h1s.ne').analyticAt.comp_of_eq
        (analyticAt_const.sub (analyticAt_id.pow 2)) rfl)
  have hF_an : AnalyticAt ℝ (fun t ↦ Al.eval t * KStar t + Bl.eval t * EStar t) s :=
    ((analyticOnNhd_poly_eval Al _ s hs).mul (analyticOnNhd_KStar s hs)).add
      ((analyticOnNhd_poly_eval Bl _ s hs).mul (analyticOnNhd_EStar s hs))
  rw [analyticOrderNatAt, show (fun t ↦ t ^ (α₀ - (l : ℝ)) * (1 - t ^ 2) ^ (-(l : ℝ)) *
      (Al.eval t * KStar t + Bl.eval t * EStar t)) = (fun t ↦ t ^ (α₀ - (l : ℝ)) *
      (1 - t ^ 2) ^ (-(l : ℝ))) * (fun t ↦ Al.eval t * KStar t + Bl.eval t * EStar t) from rfl,
    analyticOrderAt_mul h12 hF_an, h12.analyticOrderAt_eq_zero.mpr (mul_ne_zero
      (Real.rpow_pos_of_pos hs.1 _).ne' (Real.rpow_pos_of_pos h1s _).ne'), zero_add]; rfl

private lemma abelianIntegral_ge_three_s_bound (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) :
    (Odd n → ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
      ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 10 * n + 1) ∧
    (Even n → ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
      ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 10 * n + 5) := by
  have han_I := analyticOnNhd_abelianIntegral a n
  have hpull : ∀ (k : ℕ) (S : Finset ℝ), (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
      let G : ℝ → ℝ := fun s ↦ s ^ k * abelianIntegral a n (hOfS s)
      AnalyticOnNhd ℝ G (Ioo 0 1) ∧ (∃ s ∈ Ioo (0 : ℝ) 1, G s ≠ 0) ∧
        (∀ s ∈ S.image sOfH, s ∈ Ioo (0 : ℝ) 1 ∧ G s = 0) ∧
        ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h =
          ∑ s ∈ S.image sOfH, analyticOrderNatAt G s := by
    intro k S hS G
    refine ⟨fun s hs ↦ (analyticAt_id.pow k).mul
        ((han_I (hOfS s) (hOfS_pos hs)).comp (analyticOnNhd_hOfS s hs)), ?_, ?_, ?_⟩
    · obtain ⟨h₀, hh₀, hne₀⟩ := hne; refine ⟨sOfH h₀, sOfH_mem_Ioo hh₀, ?_⟩
      dsimp only [G]; rw [hOfS_sOfH hh₀]
      exact mul_ne_zero (pow_ne_zero k (sOfH_mem_Ioo hh₀).1.ne') hne₀
    · intro s hs; obtain ⟨h, hhS, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨sOfH_mem_Ioo (hS h hhS).1, ?_⟩
      dsimp only [G]; rw [hOfS_sOfH (hS h hhS).1, (hS h hhS).2, mul_zero]
    · have hinj : Set.InjOn sOfH (S : Set ℝ) := fun h₁ hh₁ h₂ hh₂ heq ↦ by
        have h1 := hOfS_sOfH (hS h₁ hh₁).1; rw [heq, hOfS_sOfH (hS h₂ hh₂).1] at h1; exact h1.symm
      rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hhU := (hS h hh).1; have hsU := sOfH_mem_Ioo hhU
      have hcomp_ord : analyticOrderAt (fun s ↦ abelianIntegral a n (hOfS s)) (sOfH h) =
          analyticOrderAt (abelianIntegral a n) h := by
        have hc := analyticOrderAt_comp_of_deriv_ne_zero (f := abelianIntegral a n)
          (analyticOnNhd_hOfS (sOfH h) hsU) (deriv_hOfS_ne_zero hsU)
        rw [hOfS_sOfH hhU] at hc; exact hc
      have hpow_an : AnalyticAt ℝ (fun t : ℝ ↦ t ^ k) (sOfH h) := analyticAt_id.pow k
      have hcomp_an : AnalyticAt ℝ (fun s ↦ abelianIntegral a n (hOfS s)) (sOfH h) :=
        (han_I h hhU).comp_of_eq (analyticOnNhd_hOfS (sOfH h) hsU) (hOfS_sOfH hhU)
      rw [analyticOrderNatAt, analyticOrderNatAt, show G = (fun t : ℝ ↦ t ^ k) *
          (fun s ↦ abelianIntegral a n (hOfS s)) from rfl, analyticOrderAt_mul hpow_an hcomp_an,
        hpow_an.analyticOrderAt_eq_zero.mpr (pow_ne_zero k hsU.1.ne'), zero_add, hcomp_ord]
  obtain ⟨hOdd, hEven⟩ := proposition_2_1_s a hn
  have hderiv_bd : ∀ (α₀ : ℝ) (l : ℕ) (P Q R Al Bl : Polynomial ℝ) (G : ℝ → ℝ)
      (_hP : P.natDegree < l)
      (_hG : ∀ s ∈ Ioo (0 : ℝ) 1,
        G s = P.eval s + s ^ α₀ * (Q.eval s * KStar s + R.eval s * EStar s))
      (_hit : ∀ s ∈ Ioo (0 : ℝ) 1,
        iteratedDeriv l (fun t ↦ t ^ α₀ * (Q.eval t * KStar t + R.eval t * EStar t)) s =
          s ^ (α₀ - (l : ℝ)) * (1 - s ^ 2) ^ (-(l : ℝ)) *
            (Al.eval s * KStar s + Bl.eval s * EStar s))
      (_hneG : ∃ s ∈ Ioo (0 : ℝ) 1, G s ≠ 0) (_hGa : AnalyticOnNhd ℝ G (Ioo 0 1))
      (S₀ : Finset ℝ) (_hS₀ : ∀ s ∈ S₀, s ∈ Ioo (0 : ℝ) 1 ∧ G s = 0),
      ∑ s ∈ S₀, analyticOrderNatAt G s ≤ l + (Bl.natDegree + 1 + max (2 * Al.natDegree)
        (max (2 * Bl.natDegree + 2) (Al.natDegree + Bl.natDegree + 2))) := by
    intro α₀ l P Q R Al Bl G hP hG_eq hiter hneG hG_an S₀ hS₀
    refine sum_analyticOrderNatAt_le_iteratedDeriv hG_an hneG l _ (fun hne_l S hS ↦ ?_) S₀ hS₀
    have hiter_G : ∀ s ∈ Ioo (0 : ℝ) 1, iteratedDeriv l G s = s ^ (α₀ - (l : ℝ)) *
        (1 - s ^ 2) ^ (-(l : ℝ)) * (Al.eval s * KStar s + Bl.eval s * EStar s) := fun s hs ↦ by
      have hev : G =ᶠ[𝓝 s] (fun t ↦ P.eval t) +
          (fun t ↦ t ^ α₀ * (Q.eval t * KStar t + R.eval t * EStar t)) :=
        Eventually.mono (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦ hG_eq t ht
      have hE_an : AnalyticAt ℝ (fun t ↦ t ^ α₀ * (Q.eval t * KStar t + R.eval t * EStar t)) s :=
        (Real.contDiffAt_rpow_const_of_ne hs.1.ne').analyticAt.mul
          (((analyticOnNhd_poly_eval Q _ s hs).mul (analyticOnNhd_KStar s hs)).add
            ((analyticOnNhd_poly_eval R _ s hs).mul (analyticOnNhd_EStar s hs)))
      have hP0 : iteratedDeriv l (fun t ↦ P.eval t) s = 0 := by
        rw [Polynomial.iteratedDeriv, Polynomial.iterate_derivative_eq_zero hP]; simp
      rw [hev.iteratedDeriv_eq l, iteratedDeriv_add
        ((analyticOnNhd_poly_eval P _ s hs).contDiffAt.of_le le_top)
        (hE_an.contDiffAt.of_le le_top), hP0, zero_add, hiter s hs]
    have hAB_ne : Al ≠ 0 ∨ Bl ≠ 0 := by
      by_contra h0; rcases not_or.mp h0 with ⟨hA0, hB0⟩; rw [not_not] at hA0 hB0
      obtain ⟨s, hsU, hne_s⟩ := hne_l; exact hne_s (by rw [hiter_G s hsU, hA0, hB0]; simp)
    have hric := (riccati_elliptic_zero_bound Al Bl hAB_ne).2 S fun s hs ↦ by
      have hsU := (hS s hs).1; have hGs := (hS s hs).2; rw [hiter_G s hsU] at hGs
      exact ⟨hsU, (mul_eq_zero.mp hGs).resolve_left (mul_ne_zero
        (Real.rpow_pos_of_pos hsU.1 _).ne'
        (Real.rpow_pos_of_pos (by nlinarith [hsU.1, hsU.2]) _).ne')⟩
    have hord_S : ∀ s ∈ S, analyticOrderNatAt (iteratedDeriv l G) s =
        analyticOrderNatAt (fun t ↦ Al.eval t * KStar t + Bl.eval t * EStar t) s := fun s hs ↦ by
      have hsU := (hS s hs).1
      rw [TauCeti.analyticOrderNatAt_congr (Eventually.mono (Ioo_mem_nhds hsU.1 hsU.2) hiter_G),
        analyticOrderNatAt_halfPow_elliptic α₀ l Al Bl hsU]
    rwa [Finset.sum_congr rfl hord_S]
  refine ⟨fun hnOdd S hS ↦ ?_, fun hnEven S hS ↦ ?_⟩
  · obtain ⟨P, Q, R, hP, hQ, hR, hval⟩ := hOdd hnOdd
    obtain ⟨hG_an, hG_ne, hS'_sub, hsum_eq⟩ := hpull ((n - 1) / 2) S hS
    obtain ⟨Al, Bl, hAl, hBl, hiter⟩ := iteratedDeriv_halfPow_elliptic (-1 / 2 : ℝ) n Q R
      (dA := n) (dB := n - 1) hQ hR (by omega) (by omega)
    have hbd := hderiv_bd (-1 / 2 : ℝ) n P Q R Al Bl _ (by omega) hval hiter hG_ne hG_an
      (S.image sOfH) hS'_sub; rw [hsum_eq]; omega
  · obtain ⟨P, Q, R, hP, hQ, hR, hval⟩ := hEven hnEven
    obtain ⟨hG_an, hG_ne, hS'_sub, hsum_eq⟩ := hpull (n / 2) S hS
    obtain ⟨Al, Bl, hAl, hBl, hiter⟩ := iteratedDeriv_halfPow_elliptic (1 / 2 : ℝ) (n + 1) Q R
      (dA := n - 1) (dB := n - 2) hQ hR (by omega) (by omega)
    have hbd := hderiv_bd (1 / 2 : ℝ) (n + 1) P Q R Al Bl _ (by omega) hval hiter hG_ne hG_an
      (S.image sOfH) hS'_sub; rw [hsum_eq]; omega

/-- Sharp `n ≤ 2` multiplicity-counted zero bound (`≤ 1`) for `abelianIntegral a n` on
`(0, ∞)`. -/
theorem abelianIntegral_zeros_bound_le_two (a : ℕ → ℝ) {n : ℕ} (hn : n ≤ 2)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) :
    {h ∈ Ioi (0 : ℝ) | abelianIntegral a n h = 0}.Finite ∧
      ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
        ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 1 := by
  obtain ⟨hsub, hsimp⟩ := abelianIntegral_le_two_zeros_le_one hn hne
  refine ⟨hsub.finite, fun S hS ↦ ?_⟩
  have hord1 : ∀ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h = 1 := fun h hh ↦ by
    rw [analyticOrderNatAt, ((analyticOnNhd_abelianIntegral a n) h
      (hS h hh).1).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (hS h hh).2
      (hsimp h (hS h hh).1 (hS h hh).2)]; rfl
  rw [Finset.sum_congr rfl hord1, Finset.sum_const, smul_eq_mul, mul_one]
  exact Finset.card_le_one.mpr fun h₁ hh₁ h₂ hh₂ ↦ hsub (hS h₁ hh₁) (hS h₂ hh₂)

/-- Sharp odd-degree (`n ≥ 3`) multiplicity-counted zero bound (`≤ 10 * n + 1`) for
`abelianIntegral a n` on `(0, ∞)`. -/
theorem abelianIntegral_zeros_bound_odd (a : ℕ → ℝ) {n : ℕ} (hn : 3 ≤ n) (hnOdd : Odd n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) :
    {h ∈ Ioi (0 : ℝ) | abelianIntegral a n h = 0}.Finite ∧
      ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
        ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 10 * n + 1 :=
  have hbd := (abelianIntegral_ge_three_s_bound a hn hne).1 hnOdd
  ⟨finite_of_sum_analyticOrderNatAt_le (analyticOnNhd_abelianIntegral a n) isPreconnected_Ioi
    hne (10 * n + 1) hbd, hbd⟩

/-- **Repaired Theorem 1.1 Abelian-integral zero bound**: for `n ≥ 1` and any non-identically-zero
Abelian integral `abelianIntegral a n` on `(0, ∞)`, its zero set is finite and its total
multiplicity is at most `10 * n + 5` (hence `≤ 22 * n + 6`). -/
theorem abelianIntegral_zeros_bound (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) :
    {h ∈ Ioi (0 : ℝ) | abelianIntegral a n h = 0}.Finite ∧
      ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
        ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 10 * n + 5 := by
  by_cases hn2 : n ≤ 2
  · obtain ⟨hfin, hbd⟩ := abelianIntegral_zeros_bound_le_two a hn2 hne
    exact ⟨hfin, fun S hS ↦ (hbd S hS).trans (by omega)⟩
  · have hbd : ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
        ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 10 * n + 5 := fun S hS ↦ by
      rcases Nat.even_or_odd n with hnEven | hnOdd
      · exact (abelianIntegral_ge_three_s_bound a (by omega) hne).2 hnEven S hS
      · exact ((abelianIntegral_ge_three_s_bound a (by omega) hne).1 hnOdd S hS).trans (by omega)
    exact ⟨finite_of_sum_analyticOrderNatAt_le (analyticOnNhd_abelianIntegral a n)
      isPreconnected_Ioi hne (10 * n + 5) hbd, hbd⟩

/-- Corollary matching the source Theorem 1.1 headline upper bound `22 * n + 6` for `n ≥ 1`. -/
theorem abelianIntegral_zeros_bound_22 (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hne : ∃ h ∈ Ioi (0 : ℝ), abelianIntegral a n h ≠ 0) :
    {h ∈ Ioi (0 : ℝ) | abelianIntegral a n h = 0}.Finite ∧
      ∀ S : Finset ℝ, (∀ h ∈ S, h ∈ Ioi (0 : ℝ) ∧ abelianIntegral a n h = 0) →
        ∑ h ∈ S, analyticOrderNatAt (abelianIntegral a n) h ≤ 22 * n + 6 :=
  let ⟨hfin, hbd⟩ := abelianIntegral_zeros_bound a hn hne
  ⟨hfin, fun S hS ↦ (hbd S hS).trans (by omega)⟩

end AbelianIntegralBound

/-! ### 5. Repaired Simple-Zero Witnesses for `n = 1, 2, 3` -/

section SimpleZeroWitnesses

private lemma tendsto_periodIntegral_three_one_div_h_atTop :
    Tendsto (fun h ↦ periodIntegral 3 1 h / h) atTop atTop := by
  have hlb : ∀ h : ℝ, 1 ≤ h → 4 * Real.sqrt h ≤ periodIntegral 3 1 h / h := fun h hh1 ↦ by
    have hh : 0 < h := by linarith
    have hu0 := uOfH_pos hh; set u := uOfH h; set v := (uOfH h)⁻¹
    have hv_gt : 4 * Real.sqrt h < v := by
      have h41 : 2 * Real.sqrt h < Real.sqrt (4 * h + 1) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt h),
          show (2 * Real.sqrt h) ^ 2 = 4 * h by rw [mul_pow, Real.sq_sqrt hh.le]; norm_num]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      rw [show v = (uOfH h)⁻¹ from rfl, inv_uOfH_eq_add hh.le]; linarith
    have hsr1 : 1 ≤ Real.sqrt h := by simpa using Real.sqrt_le_sqrt hh1
    have hv4 : 4 < v := by linarith
    have hu_lt4 : u < 1 / 4 := by
      rw [show u = v⁻¹ from (inv_inv u).symm, inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    have huv1 : u ≤ v / 3 := by linarith
    have huv2 : v / 3 ≤ 2 * v / 3 := by linarith
    have huv3 : 2 * v / 3 ≤ v := by linarith
    have hu_le6 : u ≤ v / 6 := by linarith
    have hrad_cont : ContinuousOn (fun t ↦ Real.sqrt (radicand h t)) (Icc u v) := by
      rw [show radicand h = fun t ↦ -t ^ 4 + (16 * h + 2) * t ^ 2 - 1 from
        funext (radicand_def h)]; fun_prop
    have hint_ge : ∫ t in (v / 3)..(2 * v / 3), Real.sqrt (radicand h t) ≤
        ∫ t in u..v, Real.sqrt (radicand h t) :=
      intervalIntegral.integral_mono_interval huv1 huv2 huv3
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
        (hrad_cont.intervalIntegrable_of_Icc (huv1.trans (huv2.trans huv3)))
    have hpt_lb : ∀ t ∈ Icc (v / 3) (2 * v / 3), v ^ 2 / 5 ≤ Real.sqrt (radicand h t) :=
      fun t ht ↦ by
        rw [Real.le_sqrt' (by positivity), radicand_eq_factor hh t]
        have h1 : v ^ 2 / 12 ≤ t ^ 2 - u ^ 2 := by
          have := (by nlinarith [ht.1, hv4] : (v / 3) ^ 2 ≤ t ^ 2)
          have := (by nlinarith [hu0, hu_le6] : u ^ 2 ≤ (v / 6) ^ 2); linarith
        have h2 : 5 * v ^ 2 / 9 ≤ v ^ 2 - t ^ 2 := by
          have := (by nlinarith [ht.1, ht.2, hv4] : t ^ 2 ≤ (2 * v / 3) ^ 2); linarith
        have hmul := mul_le_mul h1 h2 (by positivity) (by nlinarith)
        linarith [show (v ^ 2 / 5) ^ 2 = v ^ 4 / 25 by ring, show 0 ≤ v ^ 4 by positivity,
          show v ^ 2 / 12 * (5 * v ^ 2 / 9) = 5 * v ^ 4 / 108 by ring]
    have hconst_le : v ^ 3 / 15 ≤ ∫ t in (v / 3)..(2 * v / 3), Real.sqrt (radicand h t) := by
      have hm := intervalIntegral.integral_mono_on huv2
        (continuousOn_const.intervalIntegrable_of_Icc (μ := volume) huv2)
        ((hrad_cont.mono (Set.Icc_subset_Icc huv1 huv3)).intervalIntegrable_of_Icc huv2) hpt_lb
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hm; linarith
    have hI31 : v ^ 3 / 15 ≤ periodIntegral 3 1 h := by
      rw [periodIntegral_one_eq 3 hh]
      simp only [sub_self, zpow_zero, one_mul, show (-1 : ℝ) ^ ((3 : ℤ) - 1) = 1 by norm_num]
      exact hconst_le.trans hint_ge
    have hv3 : 64 * h * Real.sqrt h ≤ v ^ 3 := by
      calc 64 * h * Real.sqrt h = 64 * Real.sqrt h ^ 2 * Real.sqrt h := by rw [Real.sq_sqrt hh.le]
        _ = (4 * Real.sqrt h) ^ 3 := by ring
        _ ≤ v ^ 3 := pow_le_pow_left₀ (by positivity) hv_gt.le 3
    exact ((le_div_iff₀ hh).mpr (by nlinarith [Real.sqrt_nonneg h])).trans
      (div_le_div_of_nonneg_right hI31 hh.le)
  exact tendsto_atTop_mono' atTop ((eventually_ge_atTop (1 : ℝ)).mono hlb)
    (tendsto_const_nhds.pos_mul_atTop (by norm_num) Real.tendsto_sqrt_atTop)

private lemma witness_n1_n2_aux {a : ℕ → ℝ} {n : ℕ} (hn : n ≤ 2)
    (hform : ∀ h ∈ Ioi (0 : ℝ),
      abelianIntegral a n h = -π * h + (1 / 2 : ℝ) * periodIntegral 1 1 h) :
    ∃ h₀ ∈ Ioi (0 : ℝ), abelianIntegral a n h₀ = 0 ∧ deriv (abelianIntegral a n) h₀ ≠ 0 := by
  have ht0 : Tendsto (fun h ↦ -π + (1 / 2 : ℝ) * (periodIntegral 1 1 h / h)) (𝓝[>] 0) (𝓝 π) := by
    have h1 := (tendsto_const_nhds (x := -π)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_periodIntegral_one_one_div_h_zero)
    rwa [show -π + (1 / 2 : ℝ) * (4 * π) = π by ring] at h1
  obtain ⟨h₁, hpos, hh₁_pos⟩ :=
    ((ht0.eventually (Ioi_mem_nhds Real.pi_pos)).and self_mem_nhdsWithin).exists
  have hI_pos : 0 < abelianIntegral a n h₁ := by
    rw [hform h₁ hh₁_pos, show -π * h₁ + (1 / 2 : ℝ) * periodIntegral 1 1 h₁ =
      h₁ * (-π + (1 / 2 : ℝ) * (periodIntegral 1 1 h₁ / h₁)) by field_simp [hh₁_pos.ne']]
    exact mul_pos hh₁_pos hpos
  have htInf : Tendsto (fun h ↦ -π + (1 / 2 : ℝ) * (periodIntegral 1 1 h / h))
      atTop (𝓝 (-π)) := by
    have h1 := (tendsto_const_nhds (x := -π)).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_periodIntegral_one_one_div_h_atTop)
    rwa [show -π + (1 / 2 : ℝ) * 0 = -π by ring] at h1
  obtain ⟨h₂, hneg, hh₂_gt⟩ := ((htInf.eventually (Iio_mem_nhds (neg_neg_of_pos Real.pi_pos))).and
    (eventually_gt_atTop h₁)).exists
  have hh₂_pos : 0 < h₂ := hh₁_pos.trans hh₂_gt
  have hI_neg : abelianIntegral a n h₂ < 0 := by
    rw [hform h₂ hh₂_pos, show -π * h₂ + (1 / 2 : ℝ) * periodIntegral 1 1 h₂ =
      h₂ * (-π + (1 / 2 : ℝ) * (periodIntegral 1 1 h₂ / h₂)) by field_simp [hh₂_pos.ne']]
    exact mul_neg_of_pos_of_neg hh₂_pos hneg
  obtain ⟨h₀, hh₀_mem, hh₀_eq⟩ := intermediate_value_Icc' hh₂_gt.le (fun h hh ↦
    ((analyticOnNhd_abelianIntegral a n) h (hh₁_pos.trans_le hh.1)).continuousAt.continuousWithinAt)
    ⟨hI_neg.le, hI_pos.le⟩
  exact ⟨h₀, hh₁_pos.trans_le hh₀_mem.1, hh₀_eq,
    (abelianIntegral_le_two_zeros_le_one hn ⟨h₁, hh₁_pos, hI_pos.ne'⟩).2 h₀
      (hh₁_pos.trans_le hh₀_mem.1) hh₀_eq⟩

/-- Repaired simple-zero witness for `n = 1` (`a 1 ≠ 0`). -/
theorem witness_n1_simple_zero :
    ∃ a : ℕ → ℝ, a 1 ≠ 0 ∧ ∃ h₀ ∈ Ioi (0 : ℝ),
      abelianIntegral a 1 h₀ = 0 ∧ deriv (abelianIntegral a 1) h₀ ≠ 0 := by
  let a : ℕ → ℝ := fun i ↦ if i = 0 then (1 / 2 : ℝ) else if i = 1 then 1 else 0
  refine ⟨a, by simp [a], witness_n1_n2_aux (n := 1) (by omega) fun h hh ↦ ?_⟩
  rw [abelianIntegral_one, periodIntegral_zero_one_eq hh]
  simp only [a, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]; ring

/-- Repaired simple-zero witness for `n = 2` (`a 2 ≠ 0`). -/
theorem witness_n2_simple_zero :
    ∃ a : ℕ → ℝ, a 2 ≠ 0 ∧ ∃ h₀ ∈ Ioi (0 : ℝ),
      abelianIntegral a 2 h₀ = 0 ∧ deriv (abelianIntegral a 2) h₀ ≠ 0 := by
  let a : ℕ → ℝ := fun i ↦
    if i = 0 then 0 else if i = 1 then 1 else if i = 2 then (1 / 2 : ℝ) else 0
  refine ⟨a, by simp [a], witness_n1_n2_aux (n := 2) (by omega) fun h hh ↦ ?_⟩
  rw [abelianIntegral_two, periodIntegral_zero_one_eq hh, periodIntegral_two_one_eq hh]
  simp only [a, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide,
    show (2 : ℕ) ≠ 1 by decide]; ring

/-- Repaired two-simple-zeros witness for `n = 3` (`a 3 ≠ 0`), proved conceptually via
non-constant analytic critical-value avoidance. -/
theorem witness_n3_two_simple_zeros :
    ∃ a : ℕ → ℝ, a 3 ≠ 0 ∧ ∃ h₁ h₂ : ℝ,
      h₁ ∈ Ioi (0 : ℝ) ∧ h₂ ∈ Ioi (0 : ℝ) ∧ h₁ < h₂ ∧
      abelianIntegral a 3 h₁ = 0 ∧ deriv (abelianIntegral a 3) h₁ ≠ 0 ∧
      abelianIntegral a 3 h₂ = 0 ∧ deriv (abelianIntegral a 3) h₂ ≠ 0 := by
  have hev_h2 : ∀ᶠ h in atTop, (periodIntegral 1 1 h / h) / 2 < π :=
    (tendsto_periodIntegral_one_one_div_h_atTop.div_const 2).eventually
      (Iio_mem_nhds (by linarith [Real.pi_pos] : (0 : ℝ) / 2 < π))
  obtain ⟨h₂, hh₂_lt, hh₂_ge1⟩ := (hev_h2.and (eventually_ge_atTop (1 : ℝ))).exists
  have hh₂_pos : 0 < h₂ := by linarith
  have hI31_h2 := periodIntegral_three_one_pos hh₂_pos
  let a₃ : ℝ := π * h₂ / (4 * periodIntegral 3 1 h₂); have ha₃_pos : 0 < a₃ := by positivity
  let φ : ℝ → ℝ := fun h ↦ (periodIntegral 1 1 h + a₃ * periodIntegral 3 1 h) / (2 * h)
  have hφ_h2 : φ h₂ < 5 * π / 4 := by
    have h2 : a₃ * periodIntegral 3 1 h₂ / (2 * h₂) = π / 8 := by
      dsimp only [a₃]; field_simp [hh₂_pos.ne', hI31_h2.ne']; ring
    have h1 : φ h₂ = (periodIntegral 1 1 h₂ / h₂) / 2 + a₃ * periodIntegral 3 1 h₂ / (2 * h₂) :=
      by dsimp only [φ]; ring
    linarith [Real.pi_pos]
  have ht0 : Tendsto (fun h ↦ (periodIntegral 1 1 h / h) / 2) (𝓝[>] 0) (𝓝 (2 * π)) := by
    simpa [show (4 * π) / 2 = 2 * π by ring] using
      tendsto_periodIntegral_one_one_div_h_zero.div_const 2
  have hself : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨h₁, h1_gt, hh₁_pos, hh₁_lt⟩ := ((ht0.eventually (Ioi_mem_nhds
    (by linarith [Real.pi_pos] : 3 * π / 2 < 2 * π))).and (hself.and
    ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hh₂_pos)))).exists
  have hφ_h1 : 3 * π / 2 < φ h₁ := by
    have h1 : φ h₁ = (periodIntegral 1 1 h₁ / h₁) / 2 + a₃ * periodIntegral 3 1 h₁ / (2 * h₁) :=
      by dsimp only [φ]; ring
    have h2 : 0 < a₃ * periodIntegral 3 1 h₁ / (2 * h₁) := div_pos
      (mul_pos ha₃_pos (periodIntegral_three_one_pos hh₁_pos)) (mul_pos two_pos hh₁_pos.out)
    linarith
  have htTop : Tendsto φ atTop atTop := by
    refine tendsto_atTop_mono' atTop ((eventually_gt_atTop (0 : ℝ)).mono fun h hh ↦ ?_)
      ((tendsto_const_nhds (x := a₃ / 2)).pos_mul_atTop (div_pos ha₃_pos two_pos)
        tendsto_periodIntegral_three_one_div_h_atTop)
    dsimp only [φ]; rw [show (a₃ / 2) * (periodIntegral 3 1 h / h) =
      (0 + a₃ * periodIntegral 3 1 h) / (2 * h) by ring]
    exact div_le_div_of_nonneg_right (add_le_add_left (periodIntegral_one_one_pos hh).le _)
      (mul_pos two_pos hh).le
  obtain ⟨h₃, hh₃_lt, hh₃_gt⟩ :=
    ((htTop.eventually_gt_atTop (3 * π / 2)).and (eventually_gt_atTop h₂)).exists
  have hφ_an : AnalyticOnNhd ℝ φ (Ioi 0) := fun h hh ↦
    ((analyticOnNhd_periodIntegral_one_one h hh).add
      (analyticAt_const.mul (analyticOnNhd_periodIntegral_three_one h hh))).div
      (analyticAt_const.mul analyticAt_id) (mul_ne_zero two_ne_zero hh.out.ne')
  have hd_ne : ∃ h ∈ Ioi (0 : ℝ), deriv φ h ≠ 0 := by
    by_contra h0; push Not at h0
    have heq := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun h hh ↦ (hφ_an h hh).differentiableAt.differentiableWithinAt) h0 hh₁_pos hh₂_pos
    linarith [Real.pi_pos]
  obtain ⟨h_d, hh_dU, hhd⟩ := hd_ne
  have hK_fin : {h ∈ Icc h₁ h₃ | deriv φ h = 0}.Finite :=
    hφ_an.deriv.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_Ioi hh_dU hhd
      isCompact_Icc (fun h hh ↦ hh₁_pos.trans_le hh.1)
  obtain ⟨c, hc_mem, hc_ncrit⟩ := ((Set.Ioo_infinite
    (by linarith [Real.pi_pos] : 5 * π / 4 < 3 * π / 2)).sdiff (hK_fin.image φ)).nonempty
  let a : ℕ → ℝ := fun i ↦
    if i = 0 then c / (2 * π) else if i = 1 then 1 else if i = 3 then a₃ else 0
  have hI_eq : ∀ h ∈ Ioi (0 : ℝ), abelianIntegral a 3 h = h * (φ h - c) := fun h hh ↦ by
    rw [abelianIntegral_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, periodIntegral_zero_one_eq hh,
      periodIntegral_two_one_eq hh, a, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide]
    dsimp only [φ]; field_simp [hh.ne', Real.pi_pos.ne']; ring
  have hI_h1 : 0 < abelianIntegral a 3 h₁ := by
    rw [hI_eq h₁ hh₁_pos]; exact mul_pos hh₁_pos (by linarith [hc_mem.2])
  have hI_h2 : abelianIntegral a 3 h₂ < 0 := by
    rw [hI_eq h₂ hh₂_pos]; exact mul_neg_of_pos_of_neg hh₂_pos (by linarith [hc_mem.1])
  have hI_h3 : 0 < abelianIntegral a 3 h₃ := by
    rw [hI_eq h₃ (hh₂_pos.trans hh₃_gt)]
    exact mul_pos (hh₂_pos.trans hh₃_gt) (by linarith [hc_mem.2])
  have hcont : ContinuousOn (abelianIntegral a 3) (Icc h₁ h₃) := fun h hh ↦
    ((analyticOnNhd_abelianIntegral a 3) h (hh₁_pos.trans_le hh.1)).continuousAt.continuousWithinAt
  obtain ⟨z₁, hz₁_mem, hz₁_eq⟩ := intermediate_value_Icc' hh₁_lt.le
    (hcont.mono (Set.Icc_subset_Icc_right hh₃_gt.le)) ⟨hI_h2.le, hI_h1.le⟩
  obtain ⟨z₂, hz₂_mem, hz₂_eq⟩ := intermediate_value_Icc hh₃_gt.le
    (hcont.mono (Set.Icc_subset_Icc_left hh₁_lt.le)) ⟨hI_h2.le, hI_h3.le⟩
  have hz₁_lt_h2 : z₁ < h₂ := lt_of_le_of_ne hz₁_mem.2 fun h ↦ by subst h; linarith
  have hh2_lt_z₂ : h₂ < z₂ := lt_of_le_of_ne hz₂_mem.1 fun h ↦ by subst h; linarith
  have hderiv_nz : ∀ z ∈ Icc h₁ h₃, abelianIntegral a 3 z = 0 →
      deriv (abelianIntegral a 3) z ≠ 0 := fun z hzI hIz ↦ by
    have hz_pos : 0 < z := hh₁_pos.trans_le hzI.1
    have hφz : φ z = c := by
      rw [hI_eq z hz_pos] at hIz; linarith [(mul_eq_zero.mp hIz).resolve_left hz_pos.ne']
    have hd_φ : deriv φ z ≠ 0 := fun hd0 ↦ hc_ncrit ⟨z, ⟨hzI, hd0⟩, hφz⟩
    have hd_prod := (hasDerivAt_id z).mul
      ((hφ_an z hz_pos).differentiableAt.hasDerivAt.sub_const c)
    have hd_I :=
      (hd_prod.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hz_pos) hI_eq)).deriv
    rw [hφz, sub_self, mul_zero, zero_add] at hd_I
    rw [hd_I]; exact mul_ne_zero hz_pos.ne' hd_φ
  refine ⟨a, by simp [a, ha₃_pos.ne'], z₁, z₂, hh₁_pos.trans_le hz₁_mem.1,
    hh₂_pos.trans_le hz₂_mem.1, hz₁_lt_h2.trans hh2_lt_z₂,
    hz₁_eq, hderiv_nz z₁ ⟨hz₁_mem.1, hz₁_mem.2.trans hh₃_gt.le⟩ hz₁_eq,
    hz₂_eq, hderiv_nz z₂ ⟨hh₁_lt.le.trans hz₂_mem.1, hz₂_mem.2⟩ hz₂_eq⟩

end SimpleZeroWitnesses

end Papers.arxiv_2503_09004
