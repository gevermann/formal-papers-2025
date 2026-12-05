module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2505_23445.IteratedIBP

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotic Heavy-Tail Integrals (–)

Formalization of Lemmas 6.8–6.14 (`appendix.tex:536-668`, `results.tex:236-245`) of Majka and
El-Mhamdi (`arXiv:2505.23445v2`): `heavyUnitPoly`, `lemma_EHT_3`, `lemma_EHT_3_poly`,
`not_lemma_EHT_3_without_alternating_sign`, `lemma_EHT_4`, `not_lemma_EHT_4_paper`,
`lemma_EHT_5`, `lemma_EHT_5_four`, `lemma_EHT_6`, `lemma_EHT_7`, `lemma_EHT_8`, `lemma_EHT_9`.
Repairs the omitted $(-1)^n$ in `lma:EHT:3`, the $m^{1-2b}$ denominator typo in
`lma:EHT:4`, uses $N = 2$ in `lma:EHT:7`, and adds four-term `lemma_EHT_5_four`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Polynomial Real Set
open scoped Topology

namespace Papers.arxiv_2505_23445

/-! ### Section 1: Polynomial Numerator Recurrence and Exact $f_{Q'}^n$ Formula -/

/-- Dimensionless numerator polynomial $U_n(t)$ such that
$f_{Q'}^n(g^l / (m - g)^s) = (-1)^n m^{l - s} (\eta^{b-1} / m^b)^n (1 - t)^{-s - n(b-1)}
(1 - b t)^{-2n} U_n(t)$ with $t = g / m$. -/
def heavyUnitPoly (b s : ℝ) (l : ℕ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X ^ l
  | n + 1 => Polynomial.C (s + ((n + 1 : ℕ) : ℝ) * (b - 1) - 1) *
      (1 - Polynomial.C b * Polynomial.X) * heavyUnitPoly b s l n +
    Polynomial.C ((2 * (n : ℝ) + 1) * b) * (1 - Polynomial.X) * heavyUnitPoly b s l n +
    (1 - Polynomial.X) * (1 - Polynomial.C b * Polynomial.X) *
      Polynomial.derivative (heavyUnitPoly b s l n)

@[simp] theorem heavyUnitPoly_zero (b s : ℝ) (l : ℕ) :
    heavyUnitPoly b s l 0 = Polynomial.X ^ l := by rfl

theorem heavyUnitPoly_succ (b s : ℝ) (l n : ℕ) : heavyUnitPoly b s l (n + 1) =
    Polynomial.C (s + ((n + 1 : ℕ) : ℝ) * (b - 1) - 1) * (1 - Polynomial.C b * Polynomial.X) *
        heavyUnitPoly b s l n + Polynomial.C ((2 * (n : ℝ) + 1) * b) * (1 - Polynomial.X) *
        heavyUnitPoly b s l n + (1 - Polynomial.X) * (1 - Polynomial.C b * Polynomial.X) *
        Polynomial.derivative (heavyUnitPoly b s l n) := by rfl

private lemma heavyUnitPoly_coeff (b s : ℝ) (l n k : ℕ) : (heavyUnitPoly b s l (n + 1)).coeff k =
    (s + ((n + 1 : ℕ) : ℝ) * (b - 1) - 1 + (2 * (n : ℝ) + 1) * b - (k : ℝ) * (b + 1)) *
        (heavyUnitPoly b s l n).coeff k + ((k : ℝ) + 1) * (heavyUnitPoly b s l n).coeff (k + 1) -
      if 1 ≤ k then ((s + ((n + 1 : ℕ) : ℝ) * (b - 1) - 1) * b + (2 * (n : ℝ) + 1) * b -
        ((k : ℝ) - 1) * b) * (heavyUnitPoly b s l n).coeff (k - 1) else 0 := by
  have hCX (a : ℝ) (p : ℝ[X]) (m : ℕ) : ((1 - C a * X) * p).coeff m =
      p.coeff m - if 1 ≤ m then a * p.coeff (m - 1) else 0 := by
    rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul]; rcases m with _ | m <;> simp
  rw [heavyUnitPoly_succ, coeff_add, coeff_add, mul_assoc, coeff_C_mul, mul_assoc, coeff_C_mul,
    show (1 - X : ℝ[X]) = 1 - C 1 * X by simp, mul_assoc (1 - C 1 * _)]
  simp only [hCX, one_mul, coeff_derivative]; rcases k with _ | _ | k <;> simp <;> ring

private lemma heavyUnitPoly_evals (b s : ℝ) :
    ((heavyUnitPoly b s 0 0).eval 0 = 1 ∧ (heavyUnitPoly b s 0 1).eval 0 = 2 * b + s - 2 ∧
      (heavyUnitPoly b s 0 2).eval 0 = (3 * b + s - 3) * (3 * b + s - 2) ∧
      (heavyUnitPoly b s 0 3).eval 0 = (4 * b + s - 4) * (4 * b + s - 3) * (4 * b + s - 2)) ∧
    ((heavyUnitPoly b s 1 0).eval 0 = 0 ∧ (heavyUnitPoly b s 1 1).eval 0 = 1 ∧
      (heavyUnitPoly b s 1 2).eval 0 = 2 * (3 * b + s - 3) ∧
      (heavyUnitPoly b s 1 3).eval 0 = 3 * (4 * b + s - 4) * (4 * b + s - 3) ∧
      (heavyUnitPoly b s 1 4).eval 0 = 4 * (5 * b + s - 5) * (5 * b + s - 4) * (5 * b + s - 3)) ∧
    ((heavyUnitPoly b s 2 0).eval 0 = 0 ∧ (heavyUnitPoly b s 2 1).eval 0 = 0 ∧
      (heavyUnitPoly b s 2 2).eval 0 = 2 ∧
      (heavyUnitPoly b s 2 3).eval 0 = 6 * (4 * b + s - 4)) := by
  have hc := heavyUnitPoly_coeff b s; refine ⟨?_, ?_, ?_⟩
  · simp only [← coeff_zero_eq_eval_zero, hc 0 _ 0, hc 0 _ 1, hc 0 _ 2, heavyUnitPoly_zero,
      pow_zero, coeff_one]; exact ⟨by simp, by simp; ring, by simp; ring, by simp; ring⟩
  · simp only [← coeff_zero_eq_eval_zero, hc 1 _ 0, hc 1 _ 1, hc 1 _ 2, hc 1 _ 3,
      heavyUnitPoly_zero, pow_one, coeff_X]; exact ⟨by simp, by simp, by simp; ring,
        by simp; ring, by simp; ring⟩
  · simp only [← coeff_zero_eq_eval_zero, hc 2 _ 0, hc 2 _ 1, hc 2 _ 2, heavyUnitPoly_zero,
      coeff_X_pow]; exact ⟨by simp, by simp, by simp; norm_num, by norm_num; ring⟩

private lemma one_sub_div_pos {b m g : ℝ} (hb : 0 < b) (hm : 0 < m) (hg : g < min m (m / b)) :
    0 < 1 - g / m ∧ 0 < 1 - b * (g / m) :=
  ⟨sub_pos.mpr ((div_lt_one hm).mpr (lt_of_lt_of_le hg (min_le_left _ _))), by
    rw [sub_pos, ← mul_div_assoc, div_lt_one hm]
    exact (lt_div_iff₀' hb).mp (lt_of_lt_of_le hg (min_le_right _ _))⟩

private lemma rpow_split_sub_one {x : ℝ} (hx : x ≠ 0) (p : ℝ) : x ^ p = x ^ (p - 1) * x := by
  rw [← Real.rpow_add_one hx (p - 1), sub_add_cancel]

private lemma rpow_split_pow {x : ℝ} (hx : 0 < x) (p : ℝ) (n : ℕ) (q : ℝ) :
    (x ^ p) ^ n = x ^ q / x ^ (q - (n : ℝ) * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, ← Real.rpow_sub hx]; congr 1; ring

private lemma deriv_heavyPhase_eq_unit {η b m g : ℝ} (hη : 0 < η) (hm : 0 < m) (hgm : g < m) :
    deriv (heavyPhase η b m) g =
      -(m ^ (b - 1) / η ^ (b - 1)) * (1 - g / m) ^ (b - 2) * (1 - b * (g / m)) := by
  rw [deriv_heavyPhase hη hgm, show m - g = m * (1 - g / m) by field_simp [hm.ne'],
    Real.mul_rpow hm.le (sub_pos.mpr ((div_lt_one hm).mpr hgm)).le,
    show b * g - m = -m * (1 - b * (g / m)) by field_simp [hm.ne']; ring,
    ← show m ^ (b - 2) * m = m ^ (b - 1) by rw [rpow_split_sub_one hm.ne' (b - 1)]; congr 2; ring]
  ring

private lemma hasDerivAt_heavyUnitTerm_eq {η b m g : ℝ} (hη : 0 < η) (hb : 0 < b) (hm : 0 < m)
    (l n : ℕ) (s : ℝ) (hg : g < min m (m / b))
    (hIH : ∀ x < min m (m / b), iterDivDeriv (deriv (heavyPhase η b m)) n
        (fun y ↦ y ^ l / (m - y) ^ s) x = (-1 : ℝ) ^ n * m ^ ((l : ℝ) - s) *
          (η ^ (b - 1) / m ^ b) ^ n * (1 - x / m) ^ (-s - (n : ℝ) * (b - 1)) *
          (1 - b * (x / m)) ^ (-(2 * (n : ℤ))) * (heavyUnitPoly b s l n).eval (x / m)) :
    HasDerivAt (fun x ↦ iterDivDeriv (deriv (heavyPhase η b m)) n (fun y ↦ y ^ l / (m - y) ^ s) x /
        deriv (heavyPhase η b m) x) ((-1 : ℝ) ^ (n + 1) * m ^ ((l : ℝ) - s) *
      (η ^ (b - 1) / m ^ b) ^ (n + 1) * (1 - g / m) ^ (-s - ((n + 1 : ℕ) : ℝ) * (b - 1)) *
      (1 - b * (g / m)) ^ (-(2 * ((n + 1 : ℕ) : ℤ))) * (heavyUnitPoly b s l (n + 1)).eval (g / m))
      g := by
  obtain ⟨h1t, h2t⟩ := one_sub_div_pos hb hm hg
  let p : ℝ := -(s + ((n + 1 : ℕ) : ℝ) * (b - 1) - 1); let q : ℤ := -(2 * (n : ℤ) + 1)
  let U := heavyUnitPoly b s l n
  have hd_t : HasDerivAt (fun x : ℝ ↦ x / m) (1 / m) g := by
    simpa [one_div] using (hasDerivAt_id g).div_const m
  have hd_p1 : HasDerivAt (fun x : ℝ ↦ (1 - x / m) ^ p) (p * (1 - g / m) ^ (p - 1) * (-1 / m))
      g := by
    convert ((hasDerivAt_const g (1 : ℝ)).fun_sub hd_t).rpow_const (p := p) (Or.inl h1t.ne')
      using 1; ring
  have hd_p2 : HasDerivAt (fun x : ℝ ↦ (1 - b * (x / m)) ^ q)
      ((q : ℝ) * (1 - b * (g / m)) ^ (q - 1) * (-b / m)) g := by
    simpa [Function.comp_def] using ((hasDerivAt_zpow q _ (Or.inl h2t.ne')).comp g
      ((hasDerivAt_const g (1 : ℝ)).fun_sub (hd_t.const_mul b))).congr_deriv (by ring)
  have hd_U : HasDerivAt (fun x ↦ U.eval (x / m)) (U.derivative.eval (g / m) * (1 / m)) g := by
    simpa [Function.comp_def] using (U.hasDerivAt (g / m)).comp g hd_t
  refine ((((hd_p1.mul hd_p2).mul hd_U).const_mul ((-1 : ℝ) ^ (n + 1) * m ^ ((l : ℝ) - s + 1) *
      (η ^ (b - 1) / m ^ b) ^ (n + 1))).congr_deriv ?_).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm ?_)
  · simp only [Pi.mul_apply]; rw [rpow_split_sub_one h1t.ne' p, show (1 - b * (g / m)) ^ q =
        (1 - b * (g / m)) ^ (q - 1) * (1 - b * (g / m)) by
          rw [← zpow_add_one₀ h2t.ne' (q - 1), sub_add_cancel], heavyUnitPoly_succ,
      Real.rpow_add_one hm.ne' ((l : ℝ) - s), show p - 1 = -s - ((n + 1 : ℕ) : ℝ) * (b - 1) by
        dsimp [p]; ring, show q - 1 = -(2 * ((n + 1 : ℕ) : ℤ)) by dsimp [q]; ring]
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X]
    dsimp [p, q, U]; push_cast; field_simp [hm.ne']
  · filter_upwards [Iio_mem_nhds hg] with x hx; obtain ⟨h1x, h2x⟩ := one_sub_div_pos hb hm hx
    simp only [Pi.mul_apply]; rw [hIH x hx, deriv_heavyPhase_eq_unit hη hm
      (lt_of_lt_of_le hx (min_le_left _ _)), Real.rpow_add_one hm.ne' ((l : ℝ) - s),
      show (η ^ (b - 1) / m ^ b) ^ (n + 1) = (η ^ (b - 1) / m ^ b) ^ n /
          (m ^ (b - 1) / η ^ (b - 1)) / m by
        rw [pow_succ, rpow_split_sub_one hm.ne' b]; field_simp [hm.ne',
          (Real.rpow_pos_of_pos hm (b - 1)).ne', (Real.rpow_pos_of_pos hη (b - 1)).ne'],
      ← show (1 - x / m) ^ (-s - (n : ℝ) * (b - 1)) / (1 - x / m) ^ (b - 2) = (1 - x / m) ^ p by
        rw [← Real.rpow_sub h1x]; congr 1; dsimp [p]; push_cast; ring,
      ← show (1 - b * (x / m)) ^ (-(2 * (n : ℤ))) / (1 - b * (x / m)) = (1 - b * (x / m)) ^ q by
        rw [show q = -(2 * (n : ℤ)) - 1 by dsimp [q]; omega, zpow_sub_one₀ h2x.ne', div_eq_mul_inv],
      pow_succ (-1 : ℝ)]
    dsimp [U]; field_simp [hm.ne', (Real.rpow_pos_of_pos h1x (b - 2)).ne',
      (Real.rpow_pos_of_pos hm (b - 1)).ne', (Real.rpow_pos_of_pos hη (b - 1)).ne', h2x.ne']

private lemma iterDivDeriv_heavyIntegrand_eq {η b m g : ℝ} (hη : 0 < η) (hb : 0 < b) (hm : 0 < m)
    (l : ℕ) (s : ℝ) : ∀ (n : ℕ), g < min m (m / b) →
      iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) g =
        (-1 : ℝ) ^ n * m ^ ((l : ℝ) - s) * (η ^ (b - 1) / m ^ b) ^ n *
          (1 - g / m) ^ (-s - (n : ℝ) * (b - 1)) * (1 - b * (g / m)) ^ (-(2 * (n : ℤ))) *
          (heavyUnitPoly b s l n).eval (g / m)
  | 0, hg => by
    obtain ⟨h1t, _⟩ := one_sub_div_pos hb hm hg
    rw [iterDivDeriv_zero, heavyUnitPoly_zero, eval_X_pow]
    simp only [pow_zero, one_mul, mul_one, Nat.cast_zero, zero_mul, sub_zero,
      show -(2 * (0 : ℤ)) = 0 by omega, zpow_zero]
    rw [Real.rpow_sub hm, Real.rpow_natCast, show m - g = m * (1 - g / m) by field_simp [hm.ne'],
      Real.mul_rpow hm.le h1t.le, Real.rpow_neg h1t.le, div_pow]
    field_simp [hm.ne', (Real.rpow_pos_of_pos h1t s).ne']
  | n + 1, hg => by
    rw [iterDivDeriv_succ_apply]; exact (hasDerivAt_heavyUnitTerm_eq hη hb hm l n s hg
      (fun _ hx ↦ iterDivDeriv_heavyIntegrand_eq hη hb hm l s n hx)).deriv

/-! ### Section 2: Iterated IBP Identity, Remainder Decay, and Tail Estimates -/

private lemma div_b_add_one_lt_min {b m : ℝ} (hb : 1 < b) (hm : 0 < m) :
    m / (b + 1) < min m (m / b) :=
  lt_min (div_lt_self hm (by linarith)) (div_lt_div_of_pos_left hm (by linarith) (by linarith))

private lemma div_b_add_one_le_sub {η b m : ℝ} (hb : 1 < b) (hm : (b + 1) / b * η < m) :
    m / (b + 1) ≤ m - η := by
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at hm
  have h2 : η < b * m / (b + 1) := (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have h3 : m - m / (b + 1) = b * m / (b + 1) := by field_simp; ring
  linarith

private lemma continuousOn_exp_heavyPhase {η b m a c : ℝ} (hη : 0 < η) (hc : c < m) :
    ContinuousOn (fun g ↦ Real.exp (heavyPhase η b m g)) (Icc a c) :=
  (ContinuousOn.congr (f := fun g ↦ -g * ((m - g) / η) ^ (b - 1)) (continuousOn_id.neg.mul
    (ContinuousOn.rpow_const ((continuousOn_const.sub continuousOn_id).div_const η)
      fun _ (hg : _ ∈ Icc a c) ↦ Or.inl (div_pos (sub_pos.mpr (lt_of_le_of_lt hg.2 hc)) hη).ne'))
    fun _ _ ↦ heavyPhase_def _ _ _ _).rexp

private lemma continuousOn_heavyIntegrand {η b m : ℝ} (a c : ℝ) (hη : 0 < η) (hc : c < m)
    (l : ℕ) (s : ℝ) :
    ContinuousOn (fun g ↦ (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)) (Icc a c) :=
  ((continuousOn_pow l).div (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    fun _ (hg : _ ∈ Icc a c) ↦ Or.inl (sub_pos.mpr (lt_of_le_of_lt hg.2 hc)).ne')
    fun _ (hg : _ ∈ Icc a c) ↦ (Real.rpow_pos_of_pos (sub_pos.mpr (lt_of_le_of_lt hg.2 hc))
      s).ne').mul (continuousOn_exp_heavyPhase hη hc)

private lemma continuousOn_iterDivDeriv {η b m : ℝ} (hη : 0 < η) (hb : 1 < b) (hm : 0 < m)
    (l n : ℕ) (s : ℝ) : ContinuousOn (iterDivDeriv (deriv (heavyPhase η b m)) n
      (fun x ↦ x ^ l / (m - x) ^ s)) (Icc 0 (m / (b + 1))) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hsub : Icc 0 (m / (b + 1)) ⊆ Iio (min m (m / b)) :=
    fun _ hx ↦ lt_of_le_of_lt hx.2 (div_b_add_one_lt_min hb hm)
  exact ContinuousOn.congr (((continuousOn_const.mul (ContinuousOn.rpow_const
    (continuousOn_const.sub (continuousOn_id.div_const m)) fun _ hx ↦
      Or.inl (one_sub_div_pos hb0 hm (hsub hx)).1.ne')).mul (ContinuousOn.zpow₀
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_id.div_const m))) _ fun _ hx ↦
      Or.inl (one_sub_div_pos hb0 hm (hsub hx)).2.ne')).mul
    ((heavyUnitPoly b s l n).continuous.comp (continuous_id.div_const m)).continuousOn)
    fun _ hx ↦ iterDivDeriv_heavyIntegrand_eq hη hb0 hm l s n (hsub hx)

private lemma heavyIntegrand_iterated_ibp {η b m : ℝ} (hη : 0 < η) (hb : 1 < b) (hm : 0 < m)
    (l : ℕ) (s : ℝ) : ∀ N : ℕ,
      (∫ g in (0 : ℝ)..(m / (b + 1)), (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)) =
        (∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n *
          (iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) /
              deriv (heavyPhase η b m) (m / (b + 1)) * Real.exp (heavyPhase η b m (m / (b + 1))) -
            iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) 0 /
              deriv (heavyPhase η b m) 0 * Real.exp (heavyPhase η b m 0))) +
          (-1 : ℝ) ^ (N + 1) * ∫ g in (0 : ℝ)..(m / (b + 1)),
            iterDivDeriv (deriv (heavyPhase η b m)) (N + 1) (fun x ↦ x ^ l / (m - x) ^ s) g *
              Real.exp (heavyPhase η b m g) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb; have hle : 0 ≤ m / (b + 1) := by positivity
  have hIcc : uIcc (0 : ℝ) (m / (b + 1)) = Icc 0 (m / (b + 1)) := uIcc_of_le hle
  have hsub : Icc 0 (m / (b + 1)) ⊆ Iio (min m (m / b)) :=
    fun _ hx ↦ lt_of_le_of_lt hx.2 (div_b_add_one_lt_min hb hm)
  have hstep (n : ℕ) : (∫ g in (0 : ℝ)..(m / (b + 1)), iterDivDeriv (deriv (heavyPhase η b m)) n
        (fun x ↦ x ^ l / (m - x) ^ s) g * Real.exp (heavyPhase η b m g)) =
      (iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) /
          deriv (heavyPhase η b m) (m / (b + 1)) * Real.exp (heavyPhase η b m (m / (b + 1))) -
        iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) 0 /
          deriv (heavyPhase η b m) 0 * Real.exp (heavyPhase η b m 0)) -
      ∫ g in (0 : ℝ)..(m / (b + 1)), iterDivDeriv (deriv (heavyPhase η b m)) (n + 1)
        (fun x ↦ x ^ l / (m - x) ^ s) g * Real.exp (heavyPhase η b m g) := by
    have hne (g : ℝ) (hg : g ∈ uIcc (0 : ℝ) (m / (b + 1))) : deriv (heavyPhase η b m) g ≠ 0 := by
      have hlt := hsub (hIcc ▸ hg); rw [deriv_heavyPhase hη (lt_of_lt_of_le hlt (min_le_left _ _))]
      exact mul_ne_zero (div_ne_zero (Real.rpow_pos_of_pos (sub_pos.mpr
        (lt_of_lt_of_le hlt (min_le_left _ _))) _).ne' (Real.rpow_pos_of_pos hη _).ne')
        (sub_ne_zero.mpr (((lt_div_iff₀' hb0).mp (lt_of_lt_of_le hlt (min_le_right _ _)))).ne)
    refine (intervalIntegral.integral_congr (g := fun g ↦ (iterDivDeriv (deriv (heavyPhase η b m)) n
        (fun y ↦ y ^ l / (m - y) ^ s) g / deriv (heavyPhase η b m) g) *
        (Real.exp (heavyPhase η b m g) * deriv (heavyPhase η b m) g)) fun g hg ↦ by
        field_simp [hne g hg]).trans (intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (v' := fun g ↦ Real.exp (heavyPhase η b m g) * deriv (heavyPhase η b m) g)
      (fun g hg ↦ (iterDivDeriv_heavyIntegrand_eq hη hb0 hm l s (n + 1) (hsub (hIcc ▸ hg))).symm ▸
        hasDerivAt_heavyUnitTerm_eq hη hb0 hm l n s (hsub (hIcc ▸ hg))
          (fun _ hx ↦ iterDivDeriv_heavyIntegrand_eq hη hb0 hm l s n hx))
      (fun g hg ↦ by have hq := hasDerivAt_heavyPhase (b := b) hη (lt_of_lt_of_le
        (hsub (hIcc ▸ hg)) (min_le_left _ _)); rw [← hq.deriv] at hq; exact hq.exp)
      ((continuousOn_iterDivDeriv hη hb hm l (n + 1) s).intervalIntegrable_of_Icc hle)
      (((continuousOn_exp_heavyPhase hη (lt_of_lt_of_le (div_b_add_one_lt_min hb hm)
        (min_le_left _ _))).mul (ContinuousOn.congr (((ContinuousOn.rpow_const
        (continuousOn_const.sub continuousOn_id) fun _ hx ↦ Or.inl (sub_pos.mpr
          (lt_of_lt_of_le (hsub hx) (min_le_left _ _))).ne').div_const _).mul
        ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)) fun _ hx ↦
          deriv_heavyPhase hη (lt_of_lt_of_le (hsub hx) (min_le_left _ _))))
        |>.intervalIntegrable_of_Icc hle))
  intro N; induction N with
  | zero => simpa [iterDivDeriv_zero, pow_one, one_mul, sub_eq_add_neg] using hstep 0
  | succ N ih => rw [ih, hstep (N + 1), Finset.sum_range_succ _ (N + 1), pow_succ (-1 : ℝ)]; ring

private lemma isLittleO_inv_rpow_of_lt {p q : ℝ} (hpq : p < q) :
    (fun m : ℝ ↦ m ^ (-q)) =o[atTop] fun m ↦ 1 / m ^ p := by
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).congr' ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm h0
    exact absurd h0 (one_div_ne_zero (Real.rpow_pos_of_pos hm p).ne')
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [div_eq_mul_inv, one_div, inv_inv, ← Real.rpow_add hm]; congr 1; ring

private lemma isLittleO_rpow_mul_exp_neg_of_bound {c α a r : ℝ} (hc : 0 < c) (hα : 0 < α)
    (C : ℝ) (f : ℝ → ℝ) (hf : ∀ᶠ m in atTop, ‖f m‖ ≤ C * m ^ a * Real.exp (-c * m ^ α)) :
    f =o[atTop] fun m ↦ 1 / m ^ r := by
  have h1 : (fun m : ℝ ↦ m ^ a * Real.exp (-c * m ^ α)) =o[atTop] fun m ↦ 1 / m ^ r := by
    refine (((Asymptotics.isBigO_refl (fun m : ℝ ↦ m ^ a) atTop).mul_isLittleO
      (TauCeti.isLittleO_exp_neg_mul_rpow_rpow_atTop hc hα (-r - 1 - a))).trans_eventuallyEq
        ?_).trans (isLittleO_inv_rpow_of_lt (by linarith : r < r + 1))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; rw [← Real.rpow_add hm]; congr 1; ring
  refine (Asymptotics.IsBigO.of_bound (|C|) ?_).trans_isLittleO h1
  filter_upwards [hf, eventually_gt_atTop (0 : ℝ)] with m hm0 hmpos
  have hnn : 0 ≤ m ^ a * Real.exp (-c * m ^ α) :=
    mul_nonneg (Real.rpow_nonneg hmpos.le a) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  exact (hm0.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) hnn)

private lemma heavy_tail_integral_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (l : ℕ)
    (s r : ℝ) : (fun m ↦ ∫ g in (m / (b + 1))..(m - η),
      (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)) =o[atTop] fun m ↦ 1 / m ^ r := by
  let C : ℝ := 1 + η ^ (-s)
  refine isLittleO_rpow_mul_exp_neg_of_bound (a := (l : ℝ) + 1 + max (-s) 0)
    (by positivity : 0 < 1 / (b + 1)) zero_lt_one C _ ?_
  filter_upwards [eventually_gt_atTop (max ((b + 1) / b * η) (max 1 (η + 1)))] with m hm
  have hm1 : 1 < m := lt_of_le_of_lt (le_max_of_le_right (le_max_left _ _)) hm
  have hm0 : 0 < m := lt_trans zero_lt_one hm1
  have hle := div_b_add_one_le_sub hb (lt_of_le_of_lt (le_max_left _ _) hm)
  have hbound (g : ℝ) (hg : g ∈ Icc (m / (b + 1)) (m - η)) : (g ^ l / (m - g) ^ s) *
      Real.exp (heavyPhase η b m g) ≤ max (m ^ (-s)) (η ^ (-s)) * m ^ l *
        Real.exp (-(1 / (b + 1)) * m ^ (1 : ℝ)) := by
    have hrs : (m - g) ^ (-s) ≤ max (m ^ (-s)) (η ^ (-s)) := by
      by_cases hs : 0 ≤ s
      · exact le_max_of_le_right (Real.rpow_le_rpow_of_nonpos hη
          (by linarith [hg.2]) (neg_nonpos.mpr hs))
      · exact le_max_of_le_left (Real.rpow_le_rpow (by linarith [hg.2])
          (by linarith [hg.1, show 0 ≤ m / (b + 1) by positivity]) (by linarith))
    have hexp : Real.exp (heavyPhase η b m g) ≤ Real.exp (-(1 / (b + 1)) * m ^ (1 : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_; rw [heavyPhase_def, Real.rpow_one]
      have h1_le : 1 ≤ ((m - g) / η) ^ (b - 1) :=
        Real.one_le_rpow ((one_le_div hη).mpr (by linarith [hg.2])) (by linarith)
      have hg1 : 1 / (b + 1) * m ≤ g := by
        linarith [hg.1, show 1 / (b + 1) * m = m / (b + 1) by ring]
      nlinarith [hg1, h1_le, show (0 : ℝ) ≤ g from le_trans (by positivity) hg.1]
    rw [div_eq_mul_inv, ← Real.rpow_neg (by linarith [hg.2] : 0 ≤ m - g)]
    exact (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (le_trans (by positivity) hg.1)
      (by linarith [hg.2]) l) hrs (Real.rpow_nonneg (by linarith [hg.2]) _) (pow_nonneg hm0.le l))
      hexp (Real.exp_pos _).le (mul_nonneg (pow_nonneg hm0.le l)
      (le_max_of_le_left (Real.rpow_nonneg hm0.le _)))).trans_eq (by ring)
  have hint_pos : 0 ≤ ∫ g in (m / (b + 1))..(m - η), (g ^ l / (m - g) ^ s) *
      Real.exp (heavyPhase η b m g) := intervalIntegral.integral_nonneg hle fun _ hg ↦
    mul_nonneg (div_nonneg (pow_nonneg (le_trans (by positivity) hg.1) l)
      (Real.rpow_nonneg (by linarith [hg.2]) s)) (Real.exp_pos _).le
  have hint_le := (intervalIntegral.integral_mono_on hle ((continuousOn_heavyIntegrand (b := b)
    (m / (b + 1)) (m - η) hη (sub_lt_self m hη) l s).intervalIntegrable_of_Icc hle)
    (intervalIntegrable_const (μ := volume)) hbound).trans_eq
    (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have hmax : max (m ^ (-s)) (η ^ (-s)) ≤ C * m ^ max (-s) 0 := max_le
    ((Real.rpow_le_rpow_of_exponent_le hm1.le (le_max_left _ _)).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg hm0.le _) (by linarith [(Real.rpow_pos_of_pos hη (-s)).le])))
    ((by linarith : η ^ (-s) ≤ C).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hm1.le (le_max_right _ _))))
  rw [Real.norm_of_nonneg hint_pos]
  refine (hint_le.trans_eq (mul_assoc _ _ _).symm).trans <| (mul_le_mul_of_nonneg_right (mul_le_mul
    (by linarith [show 0 ≤ m / (b + 1) by positivity]) (mul_le_mul_of_nonneg_right hmax
      (pow_nonneg hm0.le l)) (mul_nonneg (le_max_of_le_left (Real.rpow_nonneg hm0.le _))
        (pow_nonneg hm0.le l)) hm0.le) (Real.exp_pos _).le).trans_eq ?_
  rw [show m * (C * m ^ max (-s) 0 * m ^ l) = C * (m ^ (l : ℝ) * m ^ (1 : ℝ) * m ^ max (-s) 0) by
      rw [Real.rpow_natCast, Real.rpow_one]; ring, ← Real.rpow_add hm0, ← Real.rpow_add hm0]

private lemma heavy_upper_term_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (l n : ℕ)
    (s r : ℝ) : (fun m ↦ iterDivDeriv (deriv (heavyPhase η b m)) n
      (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) / deriv (heavyPhase η b m) (m / (b + 1)) *
      Real.exp (heavyPhase η b m (m / (b + 1)))) =o[atTop] fun m ↦ 1 / m ^ r := by
  let c : ℝ := (1 / (b + 1)) * (b / ((b + 1) * η)) ^ (b - 1)
  let K : ℝ := η ^ (((n : ℝ) + 1) * (b - 1)) * (b / (b + 1)) ^ (-s - ((n + 1 : ℕ) : ℝ) *
    (b - 1) + 1) * (1 / (b + 1)) ^ (-(2 * (n : ℤ) + 1)) *
    |(heavyUnitPoly b s l n).eval (1 / (b + 1))|
  let a : ℝ := (l : ℝ) - s + 1 - ((n : ℝ) + 1) * b
  refine isLittleO_rpow_mul_exp_neg_of_bound (a := a) (by positivity : 0 < c) (by linarith) K _ ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hlt := div_b_add_one_lt_min hb hm
  have hQ : heavyPhase η b m (m / (b + 1)) = -c * m ^ b := by
    rw [heavyPhase_def, show (m - m / (b + 1)) / η = (b / ((b + 1) * η)) * m by
        field_simp [hm.ne', hη.ne', show b + 1 ≠ 0 by linarith]; ring,
      Real.mul_rpow (by positivity) hm.le, rpow_split_sub_one hm.ne' b]
    dsimp [c]; field_simp [hm.ne']
  have hnum : iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s)
        (m / (b + 1)) / deriv (heavyPhase η b m) (m / (b + 1)) = (-1 : ℝ) ^ (n + 1) *
      (η ^ (((n : ℝ) + 1) * (b - 1)) * (b / (b + 1)) ^ (-s - ((n + 1 : ℕ) : ℝ) * (b - 1) + 1) *
        (1 / (b + 1)) ^ (-(2 * (n : ℤ) + 1)) * (heavyUnitPoly b s l n).eval (1 / (b + 1))) *
        m ^ a := by
    rw [iterDivDeriv_heavyIntegrand_eq hη (by linarith) hm l s n hlt,
      deriv_heavyPhase_eq_unit hη hm (lt_of_lt_of_le hlt (min_le_left _ _)),
      show (m / (b + 1)) / m = 1 / (b + 1) by field_simp [hm.ne'],
      show 1 - (1 : ℝ) / (b + 1) = b / (b + 1) by field_simp [show b + 1 ≠ 0 by linarith]; ring,
      show 1 - b * ((1 : ℝ) / (b + 1)) = 1 / (b + 1) by
        field_simp [show b + 1 ≠ 0 by linarith]; ring, div_pow, pow_succ (-1 : ℝ),
      show (b / (b + 1)) ^ (-s - (n : ℝ) * (b - 1)) = (b / (b + 1)) ^ (-s - ((n + 1 : ℕ) : ℝ) *
        (b - 1) + 1) * (b / (b + 1)) ^ (b - 2) by
        rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring,
      show (1 / (b + 1)) ^ (-(2 * (n : ℤ))) =
          (1 / (b + 1)) ^ (-(2 * (n : ℤ) + 1)) * (1 / (b + 1)) by
        rw [show -(2 * (n : ℤ) + 1) = -(2 * (n : ℤ)) - 1 by omega, zpow_sub_one₀ (by positivity),
          inv_mul_cancel_right₀ (by positivity)],
      show (η ^ (b - 1)) ^ n = η ^ (((n : ℝ) + 1) * (b - 1)) / η ^ (b - 1) by
        rw [rpow_split_pow hη (b - 1) n (((n : ℝ) + 1) * (b - 1))]; congr 2; ring,
      show m ^ ((l : ℝ) - s) = m ^ a * (m ^ b) ^ n * m ^ (b - 1) by
        rw [← Real.rpow_natCast (m ^ b), ← Real.rpow_mul hm.le, ← Real.rpow_add hm,
          ← Real.rpow_add hm]; congr 1; dsimp [a]; ring]
    field_simp [(Real.rpow_pos_of_pos hη (b - 1)).ne', (Real.rpow_pos_of_pos hm (b - 1)).ne',
      (pow_ne_zero n (Real.rpow_pos_of_pos hm b).ne'), (Real.rpow_pos_of_pos
        (by positivity : 0 < b / (b + 1)) (b - 2)).ne', (show (1 : ℝ) / (b + 1) ≠ 0 by positivity)]
  rw [hQ, hnum, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hm.le a), Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hη.le _),
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    abs_of_nonneg (zpow_nonneg (by positivity) _)]

private lemma heavy_lower_term_eq {η b m : ℝ} (hη : 0 < η) (hb : 1 < b) (hm : 0 < m)
    (l n : ℕ) (s : ℝ) : -((-1 : ℝ) ^ n * (iterDivDeriv (deriv (heavyPhase η b m)) n
      (fun x ↦ x ^ l / (m - x) ^ s) 0 / deriv (heavyPhase η b m) 0 *
      Real.exp (heavyPhase η b m 0))) = (heavyUnitPoly b s l n).eval 0 *
      η ^ (((n : ℝ) + 1) * (b - 1)) / m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1) := by
  rw [iterDivDeriv_heavyIntegrand_eq hη (by linarith) hm l s n
      (lt_min hm (div_pos hm (by linarith))), deriv_heavyPhase_zero hη hm, heavyPhase_zero,
    Real.exp_zero, mul_one]
  simp only [zero_div, mul_zero, sub_zero, Real.one_rpow, one_zpow, mul_one]
  rw [div_pow, div_neg, show (η ^ (b - 1)) ^ n = η ^ (((n : ℝ) + 1) * (b - 1)) / η ^ (b - 1) by
      rw [rpow_split_pow hη (b - 1) n (((n : ℝ) + 1) * (b - 1))]; congr 2; ring,
    show (m ^ b) ^ n = m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1) * m ^ ((l : ℝ) - s) /
        m ^ (b - 1) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, ← Real.rpow_add hm, ← Real.rpow_sub hm]
      congr 1; ring,
    show -((-1 : ℝ) ^ n * -((-1 : ℝ) ^ n * m ^ ((l : ℝ) - s) * (η ^ (((n : ℝ) + 1) * (b - 1)) /
        η ^ (b - 1) / (m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1) * m ^ ((l : ℝ) - s) /
          m ^ (b - 1))) * (heavyUnitPoly b s l n).eval 0 / (m ^ (b - 1) / η ^ (b - 1)))) =
      ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (heavyUnitPoly b s l n).eval 0 *
        η ^ (((n : ℝ) + 1) * (b - 1)) / m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1) by
      field_simp [hm.ne', (Real.rpow_pos_of_pos hm (b - 1)).ne',
        (Real.rpow_pos_of_pos hη (b - 1)).ne', (Real.rpow_pos_of_pos hm ((l : ℝ) - s)).ne'],
    ← mul_pow, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_pow, one_mul]

private lemma heavy_rem_integral_isLittleO {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (l N : ℕ) (s : ℝ) :
    (fun m ↦ ∫ g in (0 : ℝ)..(m / (b + 1)), iterDivDeriv (deriv (heavyPhase η b m)) (N + 1)
      (fun x ↦ x ^ l / (m - x) ^ s) g * Real.exp (heavyPhase η b m g)) =o[atTop]
      fun m ↦ 1 / m ^ (((N : ℝ) + 1) * b - (l : ℝ) + s - 1) := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) ^ (-s - ((N + 1 : ℕ) : ℝ) * (b - 1)) *
    (1 - b * t) ^ (-(2 * ((N + 1 : ℕ) : ℤ))) * (heavyUnitPoly b s l (N + 1)).eval t
  have hf_cont : ContinuousOn f (Icc 0 (1 / (b + 1))) :=
    ((ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun t (ht : t ∈ Icc 0 (1 / (b + 1))) ↦ Or.inl (sub_ne_zero.mpr (lt_of_le_of_lt ht.2
          ((div_lt_one (by linarith)).mpr (by linarith))).ne')).mul
      (ContinuousOn.zpow₀ (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) _
        fun t (ht : t ∈ Icc 0 (1 / (b + 1))) ↦ Or.inl (sub_ne_zero.mpr (lt_of_le_of_lt
          ((mul_le_mul_of_nonneg_left ht.2 (by linarith)).trans_eq (mul_one_div b (b + 1)))
          ((div_lt_one (by linarith)).mpr (by linarith))).ne'))).mul
      (heavyUnitPoly b s l (N + 1)).continuous.continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1 / (b + 1))).bddAbove_image hf_cont.norm
  let K : ℝ := max C 0 * η ^ (((N + 1 : ℕ) : ℝ) * (b - 1)) * ((b + 1) * η / b) ^ (b - 1)
  refine (Asymptotics.IsBigO.of_bound K ?_).trans_isLittleO (isLittleO_inv_rpow_of_lt
    (p := ((N : ℝ) + 1) * b - (l : ℝ) + s - 1) (q := ((N : ℝ) + 2) * b - (l : ℝ) + s - 1)
    (by linarith))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hb0 : 0 < b := lt_trans zero_lt_one hb; have hle : 0 ≤ m / (b + 1) := by positivity
  have hsub : Icc 0 (m / (b + 1)) ⊆ Iio (min m (m / b)) :=
    fun _ hg ↦ lt_of_le_of_lt hg.2 (div_b_add_one_lt_min hb hm)
  let c₀ : ℝ := (b / ((b + 1) * η)) ^ (b - 1) * m ^ (b - 1); have hc₀ : 0 < c₀ := by positivity
  have hbound (g : ℝ) (hg : g ∈ Icc 0 (m / (b + 1))) :
      ‖iterDivDeriv (deriv (heavyPhase η b m)) (N + 1) (fun x ↦ x ^ l / (m - x) ^ s) g *
        Real.exp (heavyPhase η b m g)‖ ≤ (max C 0 * η ^ (((N + 1 : ℕ) : ℝ) * (b - 1)) *
        m ^ ((l : ℝ) - s - ((N + 1 : ℕ) : ℝ) * b)) * Real.exp (-c₀ * g) := by
    rw [iterDivDeriv_heavyIntegrand_eq hη hb0 hm l s (N + 1) (hsub hg), norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have ht : g / m ∈ Icc 0 (1 / (b + 1)) := ⟨div_nonneg hg.1 hm.le, by
      rw [div_le_iff₀ hm]; nlinarith [hg.2, show m / (b + 1) = (1 / (b + 1)) * m by ring]⟩
    have hexp_le : Real.exp (heavyPhase η b m g) ≤ Real.exp (-c₀ * g) := by
      refine Real.exp_le_exp.mpr ?_; rw [heavyPhase_def]
      have hmg : b / ((b + 1) * η) * m ≤ (m - g) / η := by
        have hmp : b / ((b + 1) * η) * m * η = m - m / (b + 1) := by field_simp [hη.ne']; ring
        rw [le_div_iff₀ hη]; linarith [hg.2]
      have hc0_le : c₀ ≤ ((m - g) / η) ^ (b - 1) := by
        simpa [c₀, Real.mul_rpow (by positivity : 0 ≤ b / ((b + 1) * η)) hm.le] using
          Real.rpow_le_rpow (by positivity) hmg (by linarith : 0 ≤ b - 1)
      nlinarith [hg.1]
    have hpow_pref : ‖(-1 : ℝ) ^ (N + 1) * m ^ ((l : ℝ) - s) * (η ^ (b - 1) / m ^ b) ^ (N + 1)‖ =
        η ^ (((N + 1 : ℕ) : ℝ) * (b - 1)) * m ^ ((l : ℝ) - s - ((N + 1 : ℕ) : ℝ) * b) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hm.le _),
        Real.norm_of_nonneg (pow_nonneg (by positivity) _), div_pow,
        ← Real.rpow_natCast (η ^ (b - 1)), ← Real.rpow_mul hη.le, ← Real.rpow_natCast (m ^ b),
        ← Real.rpow_mul hm.le, mul_comm (m ^ ((l : ℝ) - s)), div_mul_eq_mul_div, mul_div_assoc,
        ← Real.rpow_sub hm, mul_comm (b - 1)]; congr 2; ring_nf
    rw [show ‖(-1 : ℝ) ^ (N + 1) * m ^ ((l : ℝ) - s) * (η ^ (b - 1) / m ^ b) ^ (N + 1) *
          (1 - g / m) ^ (-s - ((N + 1 : ℕ) : ℝ) * (b - 1)) * (1 - b * (g / m)) ^
          (-(2 * ((N + 1 : ℕ) : ℤ))) * (heavyUnitPoly b s l (N + 1)).eval (g / m)‖ =
        ‖(-1 : ℝ) ^ (N + 1) * m ^ ((l : ℝ) - s) * (η ^ (b - 1) / m ^ b) ^ (N + 1)‖ * ‖f (g / m)‖ by
          simp only [f, norm_mul, mul_assoc], hpow_pref]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_trans (hC ⟨g / m, ht, rfl⟩)
      (le_max_left C 0)) (by positivity)) hexp_le (Real.exp_pos _).le (by positivity)).trans_eq
      (by ring)
  have hint_le : ‖∫ g in (0 : ℝ)..(m / (b + 1)), _‖ ≤ _ :=
    (intervalIntegral.norm_integral_le_integral_norm hle).trans ((intervalIntegral.integral_mono_on
      hle (((continuousOn_iterDivDeriv hη hb hm l (N + 1) s).mul (continuousOn_exp_heavyPhase hη
        (lt_of_lt_of_le (div_b_add_one_lt_min hb hm) (min_le_left _ _)))).norm
        |>.intervalIntegrable_of_Icc hle) ((continuous_const.mul
        ((continuous_id.const_mul (-c₀)).rexp)).continuousOn.intervalIntegrable) hbound).trans_eq
      (intervalIntegral.integral_const_mul _ _))
  have hexp_int : ∫ g in (0 : ℝ)..(m / (b + 1)), Real.exp (-c₀ * g) ≤
      ((b + 1) * η / b) ^ (b - 1) * m ^ (-(b - 1)) := by
    rw [TauCeti.integral_exp_mul (neg_ne_zero.mpr hc₀.ne'), mul_zero, Real.exp_zero,
      ← neg_div_neg_eq, neg_sub, neg_neg]
    refine (div_le_div_of_nonneg_right
      (sub_le_self 1 (Real.exp_pos (-c₀ * (m / (b + 1)))).le) hc₀.le).trans_eq ?_
    dsimp [c₀]; rw [one_div, mul_inv, ← Real.inv_rpow (by positivity), inv_div,
      ← Real.rpow_neg hm.le]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hm.le _)]
  refine (hint_le.trans (mul_le_mul_of_nonneg_left hexp_int (by positivity))).trans_eq ?_
  dsimp [K]; rw [show -(((N : ℝ) + 2) * b - (l : ℝ) + s - 1) =
    ((l : ℝ) - s - ((N + 1 : ℕ) : ℝ) * b) + -(b - 1) by push_cast; ring, Real.rpow_add hm]; ring

/-! ### Section 3: Main Iterated-IBP Theorems and Heavy-Tail Expansions (`EHT:3`–`EHT:9`) -/

/-- Sharp repair of Lemma 6.8 (, `appendix.tex:536-540`): for $\eta > 0$,
$b > 1$, $l, N \in \mathbb{N}$, and $s \in \mathbb{R}$,
$\int_0^{m-\eta} \frac{g^l}{(m-g)^s} \exp(Q(g))\,\mathrm{d}g$ equals the alternating iterated
IBP boundary sum
$\sum_{n=0}^N (-1)^n \left[\frac{f_{Q'}^n(P_l)(g)}{Q'(g)}\exp(Q(g))\right]_0^{m/(b+1)}$
up to $o(1 / m^{(N+1)b - l + s - 1})$. -/
theorem lemma_EHT_3 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (l N : ℕ) (s : ℝ) :
    (fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)) -
      ∑ n ∈ Finset.range (N + 1), (-1 : ℝ) ^ n *
        (iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) /
            deriv (heavyPhase η b m) (m / (b + 1)) * Real.exp (heavyPhase η b m (m / (b + 1))) -
          iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) 0 /
            deriv (heavyPhase η b m) 0 * Real.exp (heavyPhase η b m 0)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (((N : ℝ) + 1) * b - (l : ℝ) + s - 1) := by
  refine Asymptotics.IsLittleO.congr' (((heavy_rem_integral_isLittleO hη hb l N s).const_mul_left
    ((-1 : ℝ) ^ (N + 1))).add (heavy_tail_integral_isLittleO hη hb l s _)) ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (max ((b + 1) / b * η) 0)] with m hm
  have hm0 : 0 < m := lt_of_le_of_lt (le_max_right _ _) hm
  rw [← intervalIntegral.integral_add_adjacent_intervals ((continuousOn_heavyIntegrand (b := b) 0
      (m / (b + 1)) hη (by linarith [div_b_add_one_lt_min hb hm0, min_le_left m (m / b)]) l s)
      |>.intervalIntegrable_of_Icc (by positivity))
    ((continuousOn_heavyIntegrand (b := b) (m / (b + 1)) (m - η) hη (by linarith) l s)
      |>.intervalIntegrable_of_Icc (div_b_add_one_le_sub hb (lt_of_le_of_lt (le_max_left _ _) hm))),
    heavyIntegrand_iterated_ibp hη hb hm0 l s N]; ring

/-- Explicit polynomial-evaluation form of `lemma_EHT_3`, replacing upper boundary terms at
$g = m / (b + 1)$ with closed-form $g = 0$ contributions
$U_n(0) \eta^{(n+1)(b-1)} / m^{(n+1)b - l + s - 1}$. -/
theorem lemma_EHT_3_poly {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (l N : ℕ) (s : ℝ) :
    (fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)) -
      ∑ n ∈ Finset.range (N + 1), (heavyUnitPoly b s l n).eval 0 * η ^ (((n : ℝ) + 1) * (b - 1)) /
        m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (((N : ℝ) + 1) * b - (l : ℝ) + s - 1) := by
  have hup := (Asymptotics.IsLittleO.sum (s := Finset.range (N + 1)) fun n _ ↦
    (heavy_upper_term_isLittleO hη hb l n s (((N : ℝ) + 1) * b - (l : ℝ) + s - 1)).const_mul_left
      ((-1 : ℝ) ^ n)).congr_left fun m ↦ Finset.sum_apply m (Finset.range (N + 1)) _
  refine ((lemma_EHT_3 hη hb l N s).add hup).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have hsum : ∑ n ∈ Finset.range (N + 1), ((-1 : ℝ) ^ n * (iterDivDeriv (deriv (heavyPhase η b m)) n
          (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) / deriv (heavyPhase η b m) (m / (b + 1)) *
          Real.exp (heavyPhase η b m (m / (b + 1))) - iterDivDeriv (deriv (heavyPhase η b m)) n
          (fun x ↦ x ^ l / (m - x) ^ s) 0 / deriv (heavyPhase η b m) 0 *
          Real.exp (heavyPhase η b m 0)) - (-1 : ℝ) ^ n * (iterDivDeriv (deriv (heavyPhase η b m)) n
          (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) / deriv (heavyPhase η b m) (m / (b + 1)) *
          Real.exp (heavyPhase η b m (m / (b + 1))))) =
      ∑ n ∈ Finset.range (N + 1), (heavyUnitPoly b s l n).eval 0 *
        η ^ (((n : ℝ) + 1) * (b - 1)) / m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1) :=
    Finset.sum_congr rfl fun n _ ↦ by rw [← heavy_lower_term_eq hη hb hm l n s]; ring
  rw [Finset.sum_sub_distrib] at hsum; change (_ - _) + _ = _ - _; linarith

/-- Counterexample showing the alternating sign $(-1)^n$ omitted in `appendix.tex:539` is
necessary: for $\eta = 1$, $b = 2$, $l = 0$, $s = 0$, $N = 1$, omitting
$(-1)^n$ flips the $n = 1$ contribution, giving a discrepancy $-4 / m^3 \neq o(1 / m^3)$. -/
theorem not_lemma_EHT_3_without_alternating_sign :
    let η : ℝ := 1; let b : ℝ := 2; let l : ℕ := 0; let s : ℝ := 0; let N : ℕ := 1
    0 < η ∧ 1 < b ∧ ¬ ((fun m : ℝ ↦
      (∫ g in (0 : ℝ)..(m - η), (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)) -
        ∑ n ∈ Finset.range (N + 1),
          (iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) (m / (b + 1)) /
              deriv (heavyPhase η b m) (m / (b + 1)) * Real.exp (heavyPhase η b m (m / (b + 1))) -
            iterDivDeriv (deriv (heavyPhase η b m)) n (fun x ↦ x ^ l / (m - x) ^ s) 0 /
              deriv (heavyPhase η b m) 0 * Real.exp (heavyPhase η b m 0)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (((N : ℝ) + 1) * b - (l : ℝ) + s - 1)) := by
  dsimp only; refine ⟨by norm_num, by norm_num, fun ho_paper ↦ ?_⟩
  have hdiff := (((lemma_EHT_3 (η := 1) (b := 2) (by norm_num) (by norm_num) 0 1 0).sub
    ho_paper).congr_right fun m ↦ show 1 / m ^ ((((1 : ℕ) : ℝ) + 1) * 2 - (0 : ℕ) + 0 - 1) =
      1 / m ^ (3 : ℝ) by congr 2; norm_num).sub ((heavy_upper_term_isLittleO (η := 1) (b := 2)
        (by norm_num) (by norm_num) 0 1 0 3).const_mul_left 2)
  have h4 : (fun m : ℝ ↦ (-4 : ℝ) / m ^ (3 : ℝ)) =o[atTop] fun m ↦ 1 / m ^ (3 : ℝ) := by
    refine hdiff.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have hlow1 := heavy_lower_term_eq (η := 1) (b := 2) (by norm_num) (by norm_num) hm 0 1 0
    rw [(heavyUnitPoly_evals 2 0).1.2.1] at hlow1; change _ - _ = _
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, one_mul, pow_one, neg_mul] at hlow1 ⊢; norm_num at hlow1 ⊢
    rw [(by simpa using hlow1 :
      deriv (fun y ↦ (deriv (heavyPhase 1 2 m) y)⁻¹) 0 / deriv (heavyPhase 1 2 m) 0 = 2 / m ^ 3)]
    ring
  obtain ⟨M, hM⟩ :=
    ((Asymptotics.isLittleO_iff.mp h4) (by norm_num : (0 : ℝ) < 2)).exists_forall_of_atTop
  have hp0 : 0 < (max M (1 : ℝ)) ^ (3 : ℝ) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) 3
  have hlt := hM (max M 1) (le_max_left _ _)
  simp only [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4),
    abs_one, abs_of_pos hp0, mul_one_div] at hlt
  linarith [(div_le_div_iff_of_pos_right hp0).mp (hlt.trans_eq (div_eq_mul_inv _ _).symm)]

private lemma lemma_EHT_3_poly_scale {η b : ℝ} {F : ℝ → ℝ → ℝ} {rhs err : ℝ → ℝ}
    (hη : 0 < η) (hb : 1 < b) (l N : ℕ) (s k : ℝ)
    (hF : ∀ m g, F m g = η ^ k * ((g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)))
    (hrhs : ∀ m, (∑ n ∈ Finset.range (N + 1), (heavyUnitPoly b s l n).eval 0 *
        η ^ (k + ((n : ℝ) + 1) * (b - 1)) / m ^ (((n : ℝ) + 1) * b - (l : ℝ) + s - 1)) = rhs m)
    (herr : ∀ m, (1 : ℝ) / m ^ (((N : ℝ) + 1) * b - (l : ℝ) + s - 1) = err m) :
    (fun m ↦ (∫ g in (0 : ℝ)..(m - η), F m g) - rhs m) =o[atTop] err := by
  refine ((lemma_EHT_3_poly hη hb l N s).const_mul_left (η ^ k)).congr (fun m ↦ ?_) fun m ↦ ?_
  · rw [← hrhs m, show ∫ g in (0 : ℝ)..(m - η), F m g = η ^ k * ∫ g in (0 : ℝ)..(m - η),
        (g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun g _ ↦ hF m g, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← mul_div_assoc, mul_left_comm (η ^ k), ← Real.rpow_add hη]
  · rw [← herr m]

private lemma lemma_EHT_3_poly_3 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) (l : ℕ) (s k : ℝ)
    {F : ℝ → ℝ → ℝ}
    (hF : ∀ m g, F m g = η ^ k * ((g ^ l / (m - g) ^ s) * Real.exp (heavyPhase η b m g)))
    {rhs err : ℝ → ℝ}
    (hrhs : ∀ m, (heavyUnitPoly b s l 0).eval 0 * η ^ (k + (b - 1)) / m ^ (b - (l : ℝ) + s - 1) +
        (heavyUnitPoly b s l 1).eval 0 * η ^ (k + 2 * (b - 1)) / m ^ (2 * b - (l : ℝ) + s - 1) +
        (heavyUnitPoly b s l 2).eval 0 * η ^ (k + 3 * (b - 1)) / m ^ (3 * b - (l : ℝ) + s - 1) +
        (heavyUnitPoly b s l 3).eval 0 * η ^ (k + 4 * (b - 1)) / m ^ (4 * b - (l : ℝ) + s - 1) =
          rhs m) (herr : ∀ m, (1 : ℝ) / m ^ (4 * b - (l : ℝ) + s - 1) = err m) :
    (fun m ↦ (∫ g in (0 : ℝ)..(m - η), F m g) - rhs m) =o[atTop] err := by
  refine lemma_EHT_3_poly_scale hη hb l 3 s k hF (fun m ↦ ?_) fun m ↦ by
    rw [← herr m]; congr 2; push_cast; ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add, one_mul]; rw [← hrhs m]; ring_nf

/-- Sharp repair of Lemma 6.9 (, `appendix.tex:612-621`): four-term expansion
of $\int_0^{m-\eta} \exp(-g((m-g)/\eta)^{b-1})\,\mathrm{d}g$ with repaired denominator $m^{2b-1}$
in the second term. -/
theorem lemma_EHT_4 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), Real.exp (-g * ((m - g) / η) ^ (b - 1))) -
      (η ^ (b - 1) / m ^ (b - 1) + 2 * η ^ (2 * b - 2) * (b - 1) / m ^ (2 * b - 1) +
        3 * η ^ (3 * b - 3) * (b - 1) * (3 * b - 2) / m ^ (3 * b - 1) +
        8 * η ^ (4 * b - 4) * (b - 1) * (2 * b - 1) * (4 * b - 3) / m ^ (4 * b - 1)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1) :=
  have he := (heavyUnitPoly_evals b 0).1; lemma_EHT_3_poly_3 hη hb 0 0 0
    (fun _ _ ↦ by simp [heavyPhase_def]) (fun _ ↦ by
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2]; ring_nf) fun _ ↦ by simp

/-- Counterexample refuting the printed $m^{1-2b}$ denominator in the second term of Lemma 6.9
(, `appendix.tex:614`) for all $\eta > 0$ and $b > 1$. -/
theorem not_lemma_EHT_4_paper {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    ¬ ((fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), Real.exp (-g * ((m - g) / η) ^ (b - 1))) -
        (η ^ (b - 1) / m ^ (b - 1) + 2 * η ^ (2 * b - 2) * (b - 1) / m ^ (1 - 2 * b) +
          3 * η ^ (3 * b - 3) * (b - 1) * (3 * b - 2) / m ^ (3 * b - 1) +
          8 * η ^ (4 * b - 4) * (b - 1) * (2 * b - 1) * (4 * b - 3) / m ^ (4 * b - 1)))
        =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 1)) := by
  intro hpaper; let c : ℝ := 2 * η ^ (2 * b - 2) * (b - 1); have hc : 0 < c := by positivity
  have hrp (p : ℝ) (hp : 0 < p) : Tendsto (fun m : ℝ ↦ 1 / m ^ p) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm; rw [Real.rpow_neg hm.le, one_div])
  have hlim0 : Tendsto (fun m : ℝ ↦ c / m ^ (2 * b - 1) - c / m ^ (1 - 2 * b)) atTop (𝓝 0) :=
    ((hpaper.sub (lemma_EHT_4 hη hb)).congr_left fun _ ↦ by dsimp [c]; ring).tendsto_zero_of_tendsto
      (hrp (4 * b - 1) (by linarith))
  have hpow0 : Tendsto (fun m : ℝ ↦ m ^ (2 * b - 1)) atTop (𝓝 0) := by
    have hsub := (hrp (2 * b - 1) (by linarith)).sub (hlim0.div_const c)
    simp only [zero_div, sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [show m ^ (1 - 2 * b) = (m ^ (2 * b - 1))⁻¹ by
      rw [show 1 - 2 * b = -(2 * b - 1) by ring, Real.rpow_neg hm.le]]; field_simp [hc.ne']; ring
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_rpow_atTop (by linarith : 0 < 2 * b - 1)) 0 hpow0

/-- Lemma 6.10 (, `appendix.tex:623-626`): three-term expansion of
$\int_0^{m-\eta} g\exp(-g((m-g)/\eta)^{b-1})\,\mathrm{d}g$. -/
theorem lemma_EHT_5 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), g * Real.exp (-g * ((m - g) / η) ^ (b - 1))) -
      (η ^ (2 * b - 2) / m ^ (2 * b - 2) + 6 * (b - 1) * η ^ (3 * b - 3) / m ^ (3 * b - 2) +
        12 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 2) :=
  have he := (heavyUnitPoly_evals b 0).2.1; lemma_EHT_3_poly_3 hη hb 1 0 0
    (fun _ _ ↦ by simp [heavyPhase_def]) (fun _ ↦ by
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2.1]; ring_nf) fun _ ↦ by congr 2; norm_num; ring

/-- Four-term extension ($N = 4$) of Lemma 6.10 needed to retain
$o(1 / m^{5b - 2})$ precision for `lma:esp_goal_heavy`. -/
theorem lemma_EHT_5_four {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), g * Real.exp (-g * ((m - g) / η) ^ (b - 1))) -
      (η ^ (2 * b - 2) / m ^ (2 * b - 2) + 6 * (b - 1) * η ^ (3 * b - 3) / m ^ (3 * b - 2) +
        12 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2) +
        20 * η ^ (5 * b - 5) * (b - 1) * (5 * b - 4) * (5 * b - 3) / m ^ (5 * b - 2)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (5 * b - 2) :=
  lemma_EHT_3_poly_scale hη hb 1 4 0 0 (fun _ _ ↦ by simp [heavyPhase_def]) (fun _ ↦ by
    have he := (heavyUnitPoly_evals b 0).2.1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he.1, he.2.1, he.2.2.1,
      he.2.2.2.1, he.2.2.2.2, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]; ring_nf)
    fun _ ↦ by congr 2; norm_num; ring

/-- Lemma 6.11 (, `appendix.tex:632-634`): two-term expansion of
$\int_0^{m-\eta} g^2\exp(-g((m-g)/\eta)^{b-1})\,\mathrm{d}g$. -/
theorem lemma_EHT_6 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ g in (0 : ℝ)..(m - η), g ^ 2 * Real.exp (-g * ((m - g) / η) ^ (b - 1))) -
      (2 * η ^ (3 * b - 3) / m ^ (3 * b - 3) + 24 * η ^ (4 * b - 4) * (b - 1) / m ^ (4 * b - 3)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 3) :=
  have he := (heavyUnitPoly_evals b 0).2.2; lemma_EHT_3_poly_3 hη hb 2 0 0
    (fun _ _ ↦ by simp [heavyPhase_def]) (fun _ ↦ by
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2]; ring_nf) fun _ ↦ by congr 2; norm_num; ring

/-- Lemma 6.12 (, `appendix.tex:640-642`): three-term expansion of
$\int_0^{m-\eta} \frac{\eta^{b-1}}{(m-u)^{b-1}} \exp(-u((m-u)/\eta)^{b-1})\,\mathrm{d}u$. -/
theorem lemma_EHT_7 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ u in (0 : ℝ)..(m - η),
        η ^ (b - 1) / (m - u) ^ (b - 1) * Real.exp (-u * ((m - u) / η) ^ (b - 1))) -
      (η ^ (2 * b - 2) / m ^ (2 * b - 2) + 3 * η ^ (3 * b - 3) * (b - 1) / m ^ (3 * b - 2) +
        4 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 3) / m ^ (4 * b - 2)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (4 * b - 2) :=
  lemma_EHT_3_poly_scale hη hb 0 2 (b - 1) (b - 1) (fun _ _ ↦ by simp [heavyPhase_def]; ring)
    (fun _ ↦ by have he := (heavyUnitPoly_evals b (b - 1)).1; simp only [Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, he.1, he.2.1, he.2.2.1, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat]; ring_nf) fun _ ↦ by congr 2; norm_num; ring

/-- Lemma 6.13 (, `appendix.tex:648-653`): four-term expansion of
$\int_0^{m-\eta} \frac{\eta^{b-1}}{(m-u)^{b-2}} \exp(-u((m-u)/\eta)^{b-1})\,\mathrm{d}u$. -/
theorem lemma_EHT_8 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ u in (0 : ℝ)..(m - η),
        η ^ (b - 1) / (m - u) ^ (b - 2) * Real.exp (-u * ((m - u) / η) ^ (b - 1))) -
      (η ^ (2 * b - 2) / m ^ (2 * b - 3) - η ^ (3 * b - 3) * (4 - 3 * b) / m ^ (3 * b - 3) +
        4 * η ^ (4 * b - 4) * (b - 1) * (4 * b - 5) / m ^ (4 * b - 3) +
        5 * η ^ (5 * b - 5) * (b - 1) * (5 * b - 6) * (5 * b - 4) / m ^ (5 * b - 3)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (5 * b - 3) :=
  have he := (heavyUnitPoly_evals b (b - 2)).1; lemma_EHT_3_poly_3 hη hb 0 (b - 2) (b - 1)
    (fun _ _ ↦ by simp [heavyPhase_def]; ring) (fun _ ↦ by
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2]; ring_nf) fun _ ↦ by congr 2; norm_num; ring

/-- Lemma 6.14 (, `appendix.tex:659-664`): four-term expansion of
$\int_0^{m-\eta} \frac{\eta^{2b-2}}{(m-u)^{2b-2}} \exp(-u((m-u)/\eta)^{b-1})\,\mathrm{d}u$. -/
theorem lemma_EHT_9 {η b : ℝ} (hη : 0 < η) (hb : 1 < b) :
    (fun m : ℝ ↦ (∫ u in (0 : ℝ)..(m - η),
        η ^ (2 * b - 2) / (m - u) ^ (2 * b - 2) * Real.exp (-u * ((m - u) / η) ^ (b - 1))) -
      (η ^ (3 * b - 3) / m ^ (3 * b - 3) + 4 * η ^ (4 * b - 4) * (b - 1) / m ^ (4 * b - 3) +
        5 * η ^ (5 * b - 5) * (b - 1) * (5 * b - 4) / m ^ (5 * b - 3) +
        12 * (b - 1) * (3 * b - 2) * (6 * b - 5) * η ^ (6 * b - 6) / m ^ (6 * b - 3)))
      =o[atTop] fun m : ℝ ↦ 1 / m ^ (6 * b - 3) :=
  have he := (heavyUnitPoly_evals b (2 * b - 2)).1; lemma_EHT_3_poly_3 hη hb 0 (2 * b - 2)
    (2 * b - 2) (fun _ _ ↦ by simp [heavyPhase_def]; ring) (fun _ ↦ by
      rw [he.1, he.2.1, he.2.2.1, he.2.2.2]; ring_nf) fun _ ↦ by congr 2; norm_num; ring

end Papers.arxiv_2505_23445

end
