/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Sezik, Jacob Knight, Henry Alston,
   Connor Roberts, Thibault Bertrand, Gunnar Pruessner, Luca Cocconi, "Conditional splitting
   probabilities for hidden-state inference in drift-diffusive processes", arXiv:2508.07386,
   https://arxiv.org/abs/2508.07386, DOI: https://doi.org/10.1098/rspa.2025.0716. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07386.Formalism
public import Papers.arxiv_2508_07386.IntermittentRatchetModes

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2508_07386.EllipticUniqueness

/-!
# Intermittent Piecewise-Linear Potential: Gluing, Uniqueness, and Conditional Splitting

This module completes the formalization of Section 4.2 (`\label{ss:intermittent}`, lines
565--634) of Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386): exponential linear independence, 8×8 gluing invertibility
(`\eqref{eq:bcforpi_also}`, `\eqref{eq:bcforpi}`), free limit `h = 0`, parity symmetry
(`main.tex:506`), normalization, comparison principles, `[0, 1]` bounds, Bayes conditional
splitting (`main.tex:621`), and Fig. 5/6 witness. Positivity and symmetric `a = 0` bias reside in
`IntermittentRatchetQualitative.lean`.

## Main declarations

* `Papers.«arxiv-2508.07386».eq_zero_of_sum_exp_eq_zero_on_Ioo`,
  `Papers.«arxiv-2508.07386».eq_zero_of_ratchet_piecewise_dirichlet`,
  `Papers.«arxiv-2508.07386».ratchetBoundaryMap`,
  `Papers.«arxiv-2508.07386».ker_ratchetBoundaryMap_eq_bot`,
  `Papers.«arxiv-2508.07386».existsUnique_ratchetGluing`,
  `Papers.«arxiv-2508.07386».ratchetFreeLeft`,
  `Papers.«arxiv-2508.07386».ratchetJointLeft`,
  `Papers.«arxiv-2508.07386».eq_ratchetJointLeft_of_piecewiseODE`,
  `Papers.«arxiv-2508.07386».ratchetJoint`,
  `Papers.«arxiv-2508.07386».ratchetJoint_symm`,
  `Papers.«arxiv-2508.07386».eq_ratchetJoint_right_of_piecewiseODE`,
  `Papers.«arxiv-2508.07386».le_ratchetJointLeft_of_piecewise_subsolution`,
  `Papers.«arxiv-2508.07386».ratchetJointLeft_le_of_piecewise_supersolution`,
  `Papers.«arxiv-2508.07386».ratchetJointLeft_nonneg`,
  `Papers.«arxiv-2508.07386».ratchetJoint_nonneg`,
  `Papers.«arxiv-2508.07386».ratchetJoint_le_one`,
  `Papers.«arxiv-2508.07386».sum_marginalSplit_ratchetJoint_eq_one`,
  `Papers.«arxiv-2508.07386».rntUniformBoolPrior`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_dirac`,
  `Papers.«arxiv-2508.07386».condSplitPrior_ratchetJoint_zero_h`,
  `Papers.«arxiv-2508.07386».exists_intermittentRatchet_witness`.

## Source correspondence

* `main.tex` (`\label{ss:intermittent}`, lines 480--634):
  `\label{eq:bcforpi_also}`, `\label{eq:bcforpi}`, parity (`main.tex:506`), and `h = 0`
  (`main.tex:621`).

## Formalization notes

See `README.md#formalization-notes`, `IntermittentRatchetModes.lean`, and
`RatchetErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2508_07386

private lemma sum_bool (f : Bool → ℝ) : ∑ b : Bool, f b = f true + f false := by simp
private lemma sum_splitSide (f : SplitSide → ℝ) : ∑ s : SplitSide, f s = f .left + f .right := by
  have huniv : (Finset.univ : Finset SplitSide) = {.left, .right} := rfl
  rw [huniv, Finset.sum_pair (by decide)]
private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (c * z)) (c * Real.exp (c * x)) x :=
  (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (by dsimp [id]; ring)

/-! ### 4. Exponential Linear Independence, Piecewise Uniqueness, and 8×8 Gluing -/

/-- Linear independence of distinct real exponentials `{exp(λᵢ x)}` on `(p, q)`. -/
theorem eq_zero_of_sum_exp_eq_zero_on_Ioo :
    ∀ {n : ℕ} {p q : ℝ}, p < q → ∀ {lam a : Fin n → ℝ}, Function.Injective lam →
      (∀ x ∈ Ioo p q, ∑ i : Fin n, a i * Real.exp (lam i * x) = 0) → ∀ i, a i = 0
  | 0, _, _, _, _, _, _, _ => fun i ↦ Fin.elim0 i
  | n + 1, p, q, hpq, lam, a, hlam, hsum => by
    let lam' : Fin n → ℝ := fun j ↦ lam j.succ - lam 0
    let a' : Fin n → ℝ := fun j ↦ a j.succ * (lam j.succ - lam 0)
    let g : ℝ → ℝ := fun x ↦ a 0 + ∑ j : Fin n, a j.succ * Real.exp (lam' j * x)
    have hlam' : Function.Injective lam' := fun j₁ j₂ h ↦
      Fin.succ_injective _ (hlam (by dsimp [lam'] at h; linarith))
    have hg_zero : ∀ x ∈ Ioo p q, g x = 0 := fun x hx ↦ by
      have hmul : Real.exp (-lam 0 * x) * ∑ i : Fin (n + 1), a i * Real.exp (lam i * x) = 0 := by
        rw [hsum x hx, mul_zero]
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum] at hmul
      have h0 : Real.exp (-lam 0 * x) * (a 0 * Real.exp (lam 0 * x)) = a 0 := by
        rw [← mul_assoc, mul_comm (Real.exp (-lam 0 * x)) (a 0), mul_assoc, ← Real.exp_add]; simp
      have hj : ∀ j : Fin n, Real.exp (-lam 0 * x) * (a j.succ * Real.exp (lam j.succ * x)) =
          a j.succ * Real.exp (lam' j * x) := fun j ↦ by
        rw [← mul_assoc, mul_comm (Real.exp (-lam 0 * x)) (a j.succ), mul_assoc, ← Real.exp_add]
        congr 2; dsimp [lam']; ring
      simpa only [g, h0, hj] using hmul
    have hderiv_zero : ∀ x ∈ Ioo p q, ∑ j : Fin n, a' j * Real.exp (lam' j * x) = 0 := fun x hx ↦ by
      have hdg0 : deriv g x = 0 := by
        rw [Filter.EventuallyEq.deriv_eq
          (Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) hg_zero)]; simp
      have hsumd0 : HasDerivAt (fun z ↦ ∑ j : Fin n, a j.succ * Real.exp (lam' j * z))
          (∑ j : Fin n, a j.succ * (lam' j * Real.exp (lam' j * x))) x :=
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_exp_mul (lam' j) x).const_mul (a j.succ)
      have hsumd : HasDerivAt (fun z ↦ ∑ j : Fin n, a j.succ * Real.exp (lam' j * z))
          (∑ j : Fin n, a' j * Real.exp (lam' j * x)) x :=
        hsumd0.congr_deriv (Finset.sum_congr rfl fun j _ ↦ by dsimp [a']; ring)
      rw [(by simpa [g] using hsumd.const_add (a 0) : HasDerivAt g _ x).deriv] at hdg0; exact hdg0
    have ih := eq_zero_of_sum_exp_eq_zero_on_Ioo (n := n) hpq hlam' hderiv_zero
    have ha_succ : ∀ j : Fin n, a j.succ = 0 := fun j ↦
      (mul_eq_zero.mp (ih j)).resolve_right (sub_ne_zero.mpr (hlam.ne (Fin.succ_ne_zero j)))
    have ha0 : a 0 = 0 := by
      simpa [g, ha_succ] using hg_zero ((p + q) / 2)
        ⟨left_lt_add_div_two.mpr hpq, add_div_two_lt_right.mpr hpq⟩
    exact Fin.cases ha0 ha_succ

/-- Linear independence of `{1, exp(k₀ ·), exp(k₁ ·), exp(k₂ ·)}` on `(p, q)`. -/
theorem eq_zero_of_const_add_sum_exp_eq_zero_on_Ioo {p q c0 : ℝ} (hpq : p < q)
    {k c : Fin 3 → ℝ} (hk_inj : Function.Injective k) (hk_nz : ∀ i, k i ≠ 0)
    (hsum : ∀ x ∈ Ioo p q, c0 + ∑ i : Fin 3, c i * Real.exp (k i * x) = 0) :
    c0 = 0 ∧ ∀ i, c i = 0 := by
  let lam : Fin 4 → ℝ := Fin.cons 0 k
  let a : Fin 4 → ℝ := Fin.cons c0 c
  have hlam_inj : Function.Injective lam := fun i j hij ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · rfl
    · simp only [lam, Fin.cons_zero, Fin.cons_succ] at hij; exact absurd hij.symm (hk_nz j')
    · simp only [lam, Fin.cons_zero, Fin.cons_succ] at hij; exact absurd hij (hk_nz i')
    · simp only [lam, Fin.cons_succ] at hij; exact congrArg Fin.succ (hk_inj hij)
  have hsum4 : ∀ x ∈ Ioo p q, ∑ i : Fin 4, a i * Real.exp (lam i * x) = 0 := fun x hx ↦ by
    rw [Fin.sum_univ_succ]; simpa [a, lam] using hsum x hx
  have hz := eq_zero_of_sum_exp_eq_zero_on_Ioo hpq hlam_inj hsum4
  exact ⟨hz 0, fun i ↦ hz i.succ⟩

/-- **Piecewise $C^1$ uniqueness theorem** for `\eqref{eq:couped_pm_ratchet}` via
`eq_zero_of_cooperative_elliptic_piecewise_dirichlet`. -/
theorem eq_zero_of_ratchet_piecewise_dirichlet {D r L a h : ℝ}
    (hD : 0 < D) (hr : 0 ≤ r) (ha : a ∈ Ioo (-L / 2) (L / 2)) {u₁ u₂ : ℝ → Bool → ℝ}
    (hu₁ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₁ x y₀))
    (hu₂ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₂ x y₀))
    (hODE₁ : ∀ x ∈ Ioo (-L / 2) a, ∀ y₀,
      D * deriv (deriv (fun z ↦ u₁ z y₀)) x +
        (if y₀ then -(h / (L / 2 + a)) else 0) * deriv (fun z ↦ u₁ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₁ x y' = 0)
    (hODE₂ : ∀ x ∈ Icc a (L / 2), ∀ y₀,
      D * deriv (deriv (fun z ↦ u₂ z y₀)) x +
        (if y₀ then h / (L / 2 - a) else 0) * deriv (fun z ↦ u₂ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₂ x y' = 0)
    (hglue_val : ∀ y₀, u₁ a y₀ = u₂ a y₀)
    (hglue_deriv : ∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a)
    (hbc_left : ∀ y₀, u₁ (-L / 2) y₀ = 0) (hbc_right : ∀ y₀, u₂ (L / 2) y₀ = 0) :
    (∀ x ∈ Icc (-L / 2) a, ∀ y₀, u₁ x y₀ = 0) ∧ (∀ x ∈ Icc a (L / 2), ∀ y₀, u₂ x y₀ = 0) := by
  have hgen := isMarkovGenerator_ratchetGenerator hr
  exact eq_zero_of_cooperative_elliptic_piecewise_dirichlet ha.1 ha.2 hD hu₁ hu₂
    (fun _ _ hij ↦ hgen.offDiag hij) (fun y ↦ (hgen.row_sum y).le)
    hODE₁ hODE₂ hglue_val hglue_deriv hbc_left hbc_right

/-- Left constant integration coefficient `c₀` extracted from `v : Fin 8 → ℝ`. -/
def ratchetCoeffC0 (v : Fin 8 → ℝ) : ℝ := v 0
/-- Left exponential coefficients `c₁, c₂, c₃` extracted from `v : Fin 8 → ℝ`. -/
def ratchetCoeffC (v : Fin 8 → ℝ) : Fin 3 → ℝ | 0 => v 1 | 1 => v 2 | 2 => v 3
/-- Right constant integration coefficient `d₀` extracted from `v : Fin 8 → ℝ`. -/
def ratchetCoeffD0 (v : Fin 8 → ℝ) : ℝ := v 4
/-- Right exponential coefficients `d₁, d₂, d₃` extracted from `v : Fin 8 → ℝ`. -/
def ratchetCoeffD (v : Fin 8 → ℝ) : Fin 3 → ℝ | 0 => v 5 | 1 => v 6 | 2 => v 7
@[simp, grind =] lemma ratchetCoeffC0_apply (v : Fin 8 → ℝ) : ratchetCoeffC0 v = v 0 := rfl
@[simp, grind =] lemma ratchetCoeffD0_apply (v : Fin 8 → ℝ) : ratchetCoeffD0 v = v 4 := rfl
private lemma ratchetPi1_linear (D alpha : ℝ) (k : Fin 3 → ℝ) (s c0 c0' : ℝ)
    (c c' : Fin 3 → ℝ) (x : ℝ) (y₀ : Bool) :
    ratchetPi1 D alpha k (s * c0 + c0') (s • c + c') x y₀ =
      s * ratchetPi1 D alpha k c0 c x y₀ + ratchetPi1 D alpha k c0' c' x y₀ := by
  cases y₀ <;>
    simp only [ratchetPi1_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring
private lemma ratchetBoundary_comb (D L a h : ℝ) (k kt : Fin 3 → ℝ) (s : ℝ) (v w : Fin 8 → ℝ) :
    let u₁ := fun x ↦ ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 x) (ratchetCoeffC x)
    let u₂ := fun x ↦ ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 x) (ratchetCoeffD x)
    (∀ z y₀, u₁ (s • v + w) z y₀ = s * u₁ v z y₀ + u₁ w z y₀) ∧
    (∀ z y₀, u₂ (s • v + w) z y₀ = s * u₂ v z y₀ + u₂ w z y₀) ∧
    (∀ y₀, deriv (fun z ↦ u₁ (s • v + w) z y₀) a =
      s * deriv (fun z ↦ u₁ v z y₀) a + deriv (fun z ↦ u₁ w z y₀) a) ∧
    (∀ y₀, deriv (fun z ↦ u₂ (s • v + w) z y₀) a =
      s * deriv (fun z ↦ u₂ v z y₀) a + deriv (fun z ↦ u₂ w z y₀) a) := by
  have hc : ratchetCoeffC (s • v + w) = s • ratchetCoeffC v + ratchetCoeffC w := by
    ext i; fin_cases i <;> rfl
  have hd : ratchetCoeffD (s • v + w) = s • ratchetCoeffD v + ratchetCoeffD w := by
    ext i; fin_cases i <;> rfl
  have h1 : ∀ z y₀, ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 (s • v + w))
      (ratchetCoeffC (s • v + w)) z y₀ =
      s * ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 v) (ratchetCoeffC v) z y₀ +
      ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 w) (ratchetCoeffC w) z y₀ := fun z y₀ ↦ by
    rw [show ratchetCoeffC0 (s • v + w) = s * ratchetCoeffC0 v + ratchetCoeffC0 w from rfl,
      hc, ratchetPi1_linear]
  have h2 : ∀ z y₀, ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 (s • v + w))
      (ratchetCoeffD (s • v + w)) z y₀ =
      s * ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 v) (ratchetCoeffD v) z y₀ +
      ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 w) (ratchetCoeffD w) z y₀ := fun z y₀ ↦ by
    simp only [ratchetPi2_eq_ratchetPi1]
    rw [show ratchetCoeffD0 (s • v + w) = s * ratchetCoeffD0 v + ratchetCoeffD0 w from rfl,
      hd, ratchetPi1_linear]
  refine ⟨h1, h2, fun y₀ ↦ (((((contDiff_ratchetPi1 D _ k (ratchetCoeffC0 v)
      (ratchetCoeffC v) y₀).differentiable (by decide) a).hasDerivAt.const_mul s).add
      ((contDiff_ratchetPi1 D _ k (ratchetCoeffC0 w) (ratchetCoeffC w) y₀).differentiable
      (by decide) a).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ h1 z y₀)).deriv,
    fun y₀ ↦ (((((contDiff_ratchetPi2 D _ kt (ratchetCoeffD0 v) (ratchetCoeffD v) y₀).differentiable
      (by decide) a).hasDerivAt.const_mul s).add ((contDiff_ratchetPi2 D _ kt (ratchetCoeffD0 w)
      (ratchetCoeffD w) y₀).differentiable (by decide) a).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ h2 z y₀)).deriv⟩

/-- Linear 8×8 boundary-and-gluing map encoding `\eqref{eq:bcforpi_also}` and `\eqref{eq:bcforpi}`.
-/
def ratchetBoundaryMap (D L a h : ℝ) (k kt : Fin 3 → ℝ) : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) where
  toFun v i :=
    let u₁ := ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 v) (ratchetCoeffC v)
    let u₂ := ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 v) (ratchetCoeffD v)
    match i with
    | 0 => u₁ (-L / 2) true
    | 1 => u₁ (-L / 2) false
    | 2 => u₂ (L / 2) true
    | 3 => u₂ (L / 2) false
    | 4 => u₁ a true - u₂ a true
    | 5 => u₁ a false - u₂ a false
    | 6 => deriv (fun z ↦ u₁ z true) a - deriv (fun z ↦ u₂ z true) a
    | 7 => deriv (fun z ↦ u₁ z false) a - deriv (fun z ↦ u₂ z false) a
  map_add' v w := by
    obtain ⟨h1, h2, hd1, hd2⟩ := ratchetBoundary_comb D L a h k kt 1 v w
    simp only [one_smul, one_mul] at h1 h2 hd1 hd2
    ext i; fin_cases i <;> first | exact h1 _ _ | exact h2 _ _ |
      (exact Eq.trans (congrArg₂ (· - ·) (h1 _ _) (h2 _ _)) (by simp only [Pi.add_apply]; ring)) |
      (exact Eq.trans (congrArg₂ (· - ·) (hd1 _) (hd2 _)) (by simp only [Pi.add_apply]; ring))
  map_smul' s v := by
    obtain ⟨h1, h2, hd1, hd2⟩ := ratchetBoundary_comb D L a h k kt s v 0
    have hz1 : ∀ z y₀, ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 0)
        (ratchetCoeffC 0) z y₀ = 0 := fun z y₀ ↦ by
      cases y₀ <;> simp [ratchetPi1_apply, Fin.sum_univ_three, ratchetCoeffC0, ratchetCoeffC]
    have hz2 : ∀ z y₀, ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 0)
        (ratchetCoeffD 0) z y₀ = 0 := fun z y₀ ↦ by
      cases y₀ <;> simp [ratchetPi2_apply, Fin.sum_univ_three, ratchetCoeffD0, ratchetCoeffD]
    have hdz1 : ∀ y₀, deriv (fun z ↦ ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 0)
        (ratchetCoeffC 0) z y₀) a = 0 := fun y₀ ↦ by
      rw [show (fun z ↦ ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 0)
        (ratchetCoeffC 0) z y₀) = 0 from funext fun z ↦ hz1 z y₀]; simp
    have hdz2 : ∀ y₀, deriv (fun z ↦ ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 0)
        (ratchetCoeffD 0) z y₀) a = 0 := fun y₀ ↦ by
      rw [show (fun z ↦ ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 0)
        (ratchetCoeffD 0) z y₀) = 0 from funext fun z ↦ hz2 z y₀]; simp
    simp only [add_zero] at h1 h2 hd1 hd2
    ext i; fin_cases i <;> first
      | (exact Eq.trans (h1 _ _) (by rw [hz1, add_zero]; rfl))
      | (exact Eq.trans (h2 _ _) (by rw [hz2, add_zero]; rfl))
      | (exact Eq.trans (congrArg₂ (· - ·) (h1 _ _) (h2 _ _))
          (by rw [hz1, hz2]; simp [smul_eq_mul]; ring))
      | (exact Eq.trans (congrArg₂ (· - ·) (hd1 _) (hd2 _))
          (by rw [hdz1, hdz2]; simp [smul_eq_mul]; ring))

lemma ratchetBoundaryMap_apply (D L a h : ℝ) (k kt : Fin 3 → ℝ) (v : Fin 8 → ℝ) :
    ratchetBoundaryMap D L a h k kt v =
      let u₁ := ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 v) (ratchetCoeffC v)
      let u₂ := ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 v) (ratchetCoeffD v)
      ![u₁ (-L / 2) true, u₁ (-L / 2) false, u₂ (L / 2) true, u₂ (L / 2) false,
        u₁ a true - u₂ a true, u₁ a false - u₂ a false,
        deriv (fun z ↦ u₁ z true) a - deriv (fun z ↦ u₂ z true) a,
        deriv (fun z ↦ u₁ z false) a - deriv (fun z ↦ u₂ z false) a] := by
  ext i; fin_cases i <;> rfl

/-- **Trivial kernel of the 8×8 gluing map**: `LinearMap.ker (ratchetBoundaryMap D L a h k kt) = ⊥`.
-/
theorem ker_ratchetBoundaryMap_eq_bot {D r L a h : ℝ} {k kt : Fin 3 → ℝ}
    (hD : 0 < D) (hr : 0 < r) (ha : a ∈ Ioo (-L / 2) (L / 2)) (hh : h ≠ 0)
    (hk_inj : Function.Injective k) (hk_nz : ∀ i, k i ≠ 0)
    (hk_root : ∀ i, ratchetCharPoly1 D r (h / (L / 2 + a)) (k i) = 0)
    (hkt_inj : Function.Injective kt) (hkt_nz : ∀ i, kt i ≠ 0)
    (hkt_root : ∀ i, ratchetCharPoly2 D r (h / (L / 2 - a)) (kt i) = 0) :
    LinearMap.ker (ratchetBoundaryMap D L a h k kt) = ⊥ := by
  rw [LinearMap.ker_eq_bot']; intro v hv
  have ha0 : h / (L / 2 + a) ≠ 0 := div_ne_zero hh (by linarith [ha.1])
  have hb0 : h / (L / 2 - a) ≠ 0 := div_ne_zero hh (by linarith [ha.2])
  have hcomp : ∀ i : Fin 8, ratchetBoundaryMap D L a h k kt v i = 0 := fun i ↦ by rw [hv]; rfl
  obtain ⟨hu₁_zero, hu₂_zero⟩ := eq_zero_of_ratchet_piecewise_dirichlet hD hr.le ha
    (fun y₀ ↦ contDiff_ratchetPi1 D _ k (ratchetCoeffC0 v) (ratchetCoeffC v) y₀)
    (fun y₀ ↦ contDiff_ratchetPi2 D _ kt (ratchetCoeffD0 v) (ratchetCoeffD v) y₀)
    (fun x _ y₀ ↦ ratchetPi1_ode k _ _ x y₀ hD.ne' ha0 hk_root)
    (fun x _ y₀ ↦ ratchetPi2_ode kt _ _ x y₀ hD.ne' hb0 hkt_root)
    (fun y₀ ↦ Bool.rec (sub_eq_zero.mp (hcomp 5)) (sub_eq_zero.mp (hcomp 4)) y₀)
    (fun y₀ ↦ Bool.rec (sub_eq_zero.mp (hcomp 7)) (sub_eq_zero.mp (hcomp 6)) y₀)
    (fun y₀ ↦ Bool.rec (hcomp 1) (hcomp 0) y₀) (fun y₀ ↦ Bool.rec (hcomp 3) (hcomp 2) y₀)
  obtain ⟨hc0, hc⟩ := eq_zero_of_const_add_sum_exp_eq_zero_on_Ioo ha.1 hk_inj hk_nz fun x hx ↦ by
    rw [← ratchetRho1_apply, ← ratchetPi1_true_add_false D (h / (L / 2 + a)) k,
      hu₁_zero x ⟨hx.1.le, hx.2.le⟩ true, hu₁_zero x ⟨hx.1.le, hx.2.le⟩ false, add_zero]
  obtain ⟨hd0, hd⟩ := eq_zero_of_const_add_sum_exp_eq_zero_on_Ioo ha.2 hkt_inj hkt_nz fun x hx ↦ by
    rw [← ratchetRho2_apply, ← ratchetPi2_true_add_false D (h / (L / 2 - a)) kt,
      hu₂_zero x ⟨hx.1.le, hx.2.le⟩ true, hu₂_zero x ⟨hx.1.le, hx.2.le⟩ false, add_zero]
  ext i
  exact match i with
    | 0 => hc0 | 1 => hc 0 | 2 => hc 1 | 3 => hc 2
    | 4 => hd0 | 5 => hd 0 | 6 => hd 1 | 7 => hd 2

/-- Bijectivity of `ratchetBoundaryMap` via `LinearMap.injective_iff_surjective`. -/
theorem bijective_ratchetBoundaryMap {D r L a h : ℝ} {k kt : Fin 3 → ℝ}
    (hD : 0 < D) (hr : 0 < r) (ha : a ∈ Ioo (-L / 2) (L / 2)) (hh : h ≠ 0)
    (hk_inj : Function.Injective k) (hk_nz : ∀ i, k i ≠ 0)
    (hk_root : ∀ i, ratchetCharPoly1 D r (h / (L / 2 + a)) (k i) = 0)
    (hkt_inj : Function.Injective kt) (hkt_nz : ∀ i, kt i ≠ 0)
    (hkt_root : ∀ i, ratchetCharPoly2 D r (h / (L / 2 - a)) (kt i) = 0) :
    Function.Bijective (ratchetBoundaryMap D L a h k kt) := by
  have hinj : Function.Injective (ratchetBoundaryMap D L a h k kt) :=
    LinearMap.ker_eq_bot.mp (ker_ratchetBoundaryMap_eq_bot hD hr ha hh
      hk_inj hk_nz hk_root hkt_inj hkt_nz hkt_root)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Exact existence and uniqueness (`∃!`)** of the 8 gluing coefficients solving
`\eqref{eq:bcforpi_also}` and `\eqref{eq:bcforpi}` for `0 < D, 0 < r, a ∈ (-L/2, L/2), h ≠ 0`. -/
theorem existsUnique_ratchetGluing {D r L a h : ℝ} {k kt : Fin 3 → ℝ}
    (hD : 0 < D) (hr : 0 < r) (ha : a ∈ Ioo (-L / 2) (L / 2)) (hh : h ≠ 0)
    (hk_inj : Function.Injective k) (hk_nz : ∀ i, k i ≠ 0)
    (hk_root : ∀ i, ratchetCharPoly1 D r (h / (L / 2 + a)) (k i) = 0)
    (hkt_inj : Function.Injective kt) (hkt_nz : ∀ i, kt i ≠ 0)
    (hkt_root : ∀ i, ratchetCharPoly2 D r (h / (L / 2 - a)) (kt i) = 0) (y₁ : Bool) :
    ∃! v : Fin 8 → ℝ,
      let u₁ := ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 v) (ratchetCoeffC v)
      let u₂ := ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 v) (ratchetCoeffD v)
      (∀ y₀, u₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0) ∧ (∀ y₀, u₂ (L / 2) y₀ = 0) ∧
        (∀ y₀, u₁ a y₀ = u₂ a y₀) ∧
        (∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a) := by
  let rhs : Fin 8 → ℝ :=
    ![if y₁ = true then 1 else 0, if y₁ = false then 1 else 0, 0, 0, 0, 0, 0, 0]
  have hbij := bijective_ratchetBoundaryMap hD hr ha hh hk_inj hk_nz hk_root hkt_inj hkt_nz hkt_root
  have hiff (v : Fin 8 → ℝ) : ratchetBoundaryMap D L a h k kt v = rhs ↔
      let u₁ := ratchetPi1 D (h / (L / 2 + a)) k (ratchetCoeffC0 v) (ratchetCoeffC v)
      let u₂ := ratchetPi2 D (h / (L / 2 - a)) kt (ratchetCoeffD0 v) (ratchetCoeffD v)
      (∀ y₀, u₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0) ∧ (∀ y₀, u₂ (L / 2) y₀ = 0) ∧
        (∀ y₀, u₁ a y₀ = u₂ a y₀) ∧
        (∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a) :=
    ⟨fun hm ↦
      have hc : ∀ i : Fin 8, ratchetBoundaryMap D L a h k kt v i = rhs i := fun i ↦ by rw [hm]
      ⟨fun y₀ ↦ Bool.rec (hc 1) (hc 0) y₀, fun y₀ ↦ Bool.rec (hc 3) (hc 2) y₀,
       fun y₀ ↦ Bool.rec (sub_eq_zero.mp (hc 5)) (sub_eq_zero.mp (hc 4)) y₀,
       fun y₀ ↦ Bool.rec (sub_eq_zero.mp (hc 7)) (sub_eq_zero.mp (hc 6)) y₀⟩,
    fun ⟨hL, hR, hv, hd⟩ ↦ funext fun i ↦ match i with
      | 0 => hL true | 1 => hL false | 2 => hR true | 3 => hR false
      | 4 => sub_eq_zero.mpr (hv true) | 5 => sub_eq_zero.mpr (hv false)
      | 6 => sub_eq_zero.mpr (hd true) | 7 => sub_eq_zero.mpr (hd false)⟩
  obtain ⟨v, hv, huniq⟩ := hbij.existsUnique rhs
  exact ⟨v, (hiff v).mp hv, fun w hw ↦ huniq w ((hiff w).mpr hw)⟩

/-! ### 5. Glued Solution, `h = 0` Reduction, Parity Symmetry, and Normalization -/

/-- Free-diffusion (`h = 0`) left-exit splitting probability with telegraph switching rate `r`. -/
def ratchetFreeLeft (D r L : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) : ℝ :=
  ((L / 2 - x) / L + (if y₁ = y₀ then 1 else -1) *
    (Real.sinh (Real.sqrt (2 * r / D) * (L / 2 - x)) /
      Real.sinh (Real.sqrt (2 * r / D) * L))) / 2
lemma ratchetFreeLeft_def : ratchetFreeLeft = fun D r L y₁ x y₀ ↦
    ((L / 2 - x) / L + (if y₁ = y₀ then 1 else -1) *
      (Real.sinh (Real.sqrt (2 * r / D) * (L / 2 - x)) /
        Real.sinh (Real.sqrt (2 * r / D) * L))) / 2 := rfl
@[simp, grind =] lemma ratchetFreeLeft_apply (D r L : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) :
    ratchetFreeLeft D r L y₁ x y₀ = ((L / 2 - x) / L + (if y₁ = y₀ then 1 else -1) *
      (Real.sinh (Real.sqrt (2 * r / D) * (L / 2 - x)) /
        Real.sinh (Real.sqrt (2 * r / D) * L))) / 2 := rfl
private lemma contDiff_ratchetFreeLeft (D r L : ℝ) (y₁ y₀ : Bool) :
    ContDiff ℝ 2 (fun x ↦ ratchetFreeLeft D r L y₁ x y₀) := by
  rw [show (fun x ↦ ratchetFreeLeft D r L y₁ x y₀) = fun x ↦ ((L / 2 - x) / L +
      (if y₁ = y₀ then 1 else -1) * (Real.sinh (Real.sqrt (2 * r / D) * (L / 2 - x)) /
        Real.sinh (Real.sqrt (2 * r / D) * L))) / 2 from
    funext fun x ↦ ratchetFreeLeft_apply D r L y₁ x y₀]
  exact (((contDiff_const.sub contDiff_id).div_const L).add (contDiff_const.mul
    ((Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const
      _))).div_const 2
private lemma ratchetFreeLeft_ode {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (y₁ : Bool) (x : ℝ) (y₀ : Bool) :
    D * deriv (deriv (fun z ↦ ratchetFreeLeft D r L y₁ z y₀)) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetFreeLeft D r L y₁ x y' = 0 := by
  set q : ℝ := Real.sqrt (2 * r / D)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq_sq : q ^ 2 = 2 * r / D := Real.sq_sqrt (by positivity)
  have hS_ne : Real.sinh (q * L) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hq_pos hL)).ne'
  let sg : Bool → ℝ := fun y ↦ if y₁ = y then 1 else -1
  have hlin : ∀ z, HasDerivAt (fun w ↦ q * (L / 2 - w)) (-q) z := fun z ↦ by
    simpa using ((hasDerivAt_const z (L / 2)).sub (hasDerivAt_id z)).const_mul q
  have hd1 : ∀ y, deriv (fun z ↦ ratchetFreeLeft D r L y₁ z y) = fun z ↦
      (-(1 / L) - sg y * (q * Real.cosh (q * (L / 2 - z)) / Real.sinh (q * L))) / 2 := fun y ↦
    funext fun z ↦ by
      have ha : HasDerivAt (fun w ↦ (L / 2 - w) / L) (-(1 / L)) z := by
        simpa [neg_div] using ((hasDerivAt_const z (L / 2)).sub (hasDerivAt_id z)).div_const L
      have hb : HasDerivAt (fun w ↦ sg y * (Real.sinh (q * (L / 2 - w)) / Real.sinh (q * L)))
          (sg y * (-(q * Real.cosh (q * (L / 2 - z)) / Real.sinh (q * L)))) z :=
        ((((Real.hasDerivAt_sinh _).comp z (hlin z)).div_const (Real.sinh (q * L))).const_mul
          (sg y)).congr_deriv (by ring)
      exact ((ha.add hb).div_const 2).congr_deriv (by ring) |>.deriv
  have hd2 : deriv (deriv (fun z ↦ ratchetFreeLeft D r L y₁ z y₀)) x =
      sg y₀ * (q ^ 2 * Real.sinh (q * (L / 2 - x)) / Real.sinh (q * L)) / 2 := by
    rw [hd1 y₀]
    exact (((((Real.hasDerivAt_cosh _).comp x (hlin x)).const_mul q).div_const
      (Real.sinh (q * L)) |>.const_mul (sg y₀)).const_sub (-(1 / L))).div_const 2
      |>.congr_deriv (by ring) |>.deriv
  rw [hd2, hq_sq, sum_bool, ratchetFreeLeft_apply, ratchetFreeLeft_apply]
  change D * (sg y₀ * (2 * r / D * Real.sinh (q * (L / 2 - x)) / Real.sinh (q * L)) / 2) +
    (ratchetGenerator r y₀ true *
      (((L / 2 - x) / L + sg true * (Real.sinh (q * (L / 2 - x)) / Real.sinh (q * L))) / 2) +
     ratchetGenerator r y₀ false *
      (((L / 2 - x) / L + sg false * (Real.sinh (q * (L / 2 - x)) / Real.sinh (q * L))) / 2)) = 0
  have hD0 : D ≠ 0 := hD.ne'
  cases y₁ <;> cases y₀ <;>
    simp only [sg, ratchetGenerator_apply, reduceCtorEq, ↓reduceIte] <;> field_simp <;> ring
private lemma ratchetFreeLeft_left_boundary {D r L : ℝ} (hD : 0 < D) (hr : 0 < r) (hL : 0 < L)
    (y₁ y₀ : Bool) : ratchetFreeLeft D r L y₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0 := by
  have hS : Real.sinh (Real.sqrt (2 * r / D) * L) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hL)).ne'
  rw [ratchetFreeLeft_apply, show L / 2 - -L / 2 = L by ring, div_self hL.ne', div_self hS]
  by_cases hy : y₁ = y₀ <;> simp [hy]
private lemma injective_of_ordered_three {k : Fin 3 → ℝ} {q : ℝ}
    (h0 : k 0 < -q) (h1 : -q < k 1) (h2 : k 1 < q) (h3 : q < k 2) : Function.Injective k :=
  (show StrictMono k from fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith).injective
/-- Canonical selector of the three strictly ordered roots of `ratchetCharPoly1 D r alpha`. -/
def ratchetRoots1 {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (alpha : ℝ) : Fin 3 → ℝ :=
  (exists_three_roots_ratchetCharPoly1 hD hr alpha).choose
/-- Specification of `ratchetRoots1`. -/
lemma ratchetRoots1_spec {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (alpha : ℝ) :
    let k := ratchetRoots1 hD hr alpha
    Function.Injective k ∧ (∀ i, ratchetCharPoly1 D r alpha (k i) = 0) ∧
      (alpha ≠ 0 → ∀ i, k i ≠ 0) := by
  have hs := (exists_three_roots_ratchetCharPoly1 hD hr alpha).choose_spec
  exact ⟨injective_of_ordered_three hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1,
    hs.2.2.2.2.1, hs.2.2.2.2.2⟩
/-- Specification of `ratchetRoots1 hD hr (-beta)` as roots of `ratchetCharPoly2 D r beta`. -/
lemma ratchetRoots2_spec {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (beta : ℝ) :
    let kt := ratchetRoots1 hD hr (-beta)
    Function.Injective kt ∧ (∀ i, ratchetCharPoly2 D r beta (kt i) = 0) ∧
      (beta ≠ 0 → ∀ i, kt i ≠ 0) := by
  have hs := ratchetRoots1_spec hD hr (-beta)
  exact ⟨hs.1, fun i ↦ by rw [ratchetCharPoly2_eq_ratchetCharPoly1]; exact hs.2.1 i,
    fun hb ↦ hs.2.2 (neg_ne_zero.mpr hb)⟩
/-- Unique 8-component gluing coefficients solving `\eqref{eq:bcforpi_also}` and
`\eqref{eq:bcforpi}` for `h ≠ 0`. -/
def ratchetGluingCoeffs {D r L a h : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (hh : h ≠ 0) (y₁ : Bool) : Fin 8 → ℝ :=
  let s₁ := ratchetRoots1_spec hD hr (h / (L / 2 + a))
  let s₂ := ratchetRoots2_spec hD hr (h / (L / 2 - a))
  (existsUnique_ratchetGluing hD hr ha hh s₁.1 (s₁.2.2 (div_ne_zero hh (by linarith [ha.1])))
    s₁.2.1 s₂.1 (s₂.2.2 (div_ne_zero hh (by linarith [ha.2]))) s₂.2.1 y₁).exists.choose
private lemma ratchetGluingCoeffs_spec {D r L a h : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (hh : h ≠ 0) (y₁ : Bool) :
    let v := ratchetGluingCoeffs hD hr ha hh y₁
    let u₁ := ratchetPi1 D (h / (L / 2 + a)) (ratchetRoots1 hD hr (h / (L / 2 + a)))
      (ratchetCoeffC0 v) (ratchetCoeffC v)
    let u₂ := ratchetPi2 D (h / (L / 2 - a)) (ratchetRoots1 hD hr (-(h / (L / 2 - a))))
      (ratchetCoeffD0 v) (ratchetCoeffD v)
    (∀ y₀, u₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0) ∧
      (∀ y₀, u₂ (L / 2) y₀ = 0) ∧ (∀ y₀, u₁ a y₀ = u₂ a y₀) ∧
      (∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a) :=
  let s₁ := ratchetRoots1_spec hD hr (h / (L / 2 + a))
  let s₂ := ratchetRoots2_spec hD hr (h / (L / 2 - a))
  (existsUnique_ratchetGluing hD hr ha hh s₁.1 (s₁.2.2 (div_ne_zero hh (by linarith [ha.1])))
    s₁.2.1 s₂.1 (s₂.2.2 (div_ne_zero hh (by linarith [ha.2]))) s₂.2.1 y₁).exists.choose_spec
/-- Left-region $C^2$ branch of the glued joint left-exit splitting probability. -/
def ratchetLeftBranch1 (D r L a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) : ℝ :=
  if hp : 0 < D ∧ 0 < r ∧ a ∈ Ioo (-L / 2) (L / 2) then
    if hh : h = 0 then ratchetFreeLeft D r L y₁ x y₀
    else let v := ratchetGluingCoeffs hp.1 hp.2.1 hp.2.2 hh y₁
      ratchetPi1 D (h / (L / 2 + a)) (ratchetRoots1 hp.1 hp.2.1 (h / (L / 2 + a)))
        (ratchetCoeffC0 v) (ratchetCoeffC v) x y₀
  else 0
/-- Right-region $C^2$ branch of the glued joint left-exit splitting probability. -/
def ratchetLeftBranch2 (D r L a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) : ℝ :=
  if hp : 0 < D ∧ 0 < r ∧ a ∈ Ioo (-L / 2) (L / 2) then
    if hh : h = 0 then ratchetFreeLeft D r L y₁ x y₀
    else let v := ratchetGluingCoeffs hp.1 hp.2.1 hp.2.2 hh y₁
      ratchetPi2 D (h / (L / 2 - a)) (ratchetRoots1 hp.1 hp.2.1 (-(h / (L / 2 - a))))
        (ratchetCoeffD0 v) (ratchetCoeffD v) x y₀
  else 0
/-- Unique glued joint left-exit splitting probability
`\pi_{y_1}(x, y_0) = \Pi(-L / 2, y_1 \mid x, y_0)` (`\label{ss:intermittent}`). -/
def ratchetJointLeft (D r L a h : ℝ) (y₁ : Bool) (x : ℝ) (y₀ : Bool) : ℝ :=
  if x ≤ a then ratchetLeftBranch1 D r L a h y₁ x y₀ else ratchetLeftBranch2 D r L a h y₁ x y₀
lemma ratchetJointLeft_def : ratchetJointLeft = fun D r L a h y₁ x y₀ ↦
    if x ≤ a then ratchetLeftBranch1 D r L a h y₁ x y₀
    else ratchetLeftBranch2 D r L a h y₁ x y₀ := rfl
@[simp, grind =] lemma ratchetJointLeft_apply (D r L a h : ℝ) (y₁ : Bool) (x : ℝ)
    (y₀ : Bool) : ratchetJointLeft D r L a h y₁ x y₀ =
      if x ≤ a then ratchetLeftBranch1 D r L a h y₁ x y₀
      else ratchetLeftBranch2 D r L a h y₁ x y₀ := rfl

/-- Regularity, coupled backward ODEs, $C^1$ apex gluing, and boundary values of the two
piecewise branches `ratchetLeftBranch1` and `ratchetLeftBranch2`. -/
theorem ratchetLeftBranch_props {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) :
    (∀ y₀, ContDiff ℝ 2 (fun x ↦ ratchetLeftBranch1 D r L a h y₁ x y₀)) ∧
    (∀ y₀, ContDiff ℝ 2 (fun x ↦ ratchetLeftBranch2 D r L a h y₁ x y₀)) ∧
    (∀ x y₀, D * deriv (deriv (fun z ↦ ratchetLeftBranch1 D r L a h y₁ z y₀)) x +
      (if y₀ then -(h / (L / 2 + a)) else 0) *
        deriv (fun z ↦ ratchetLeftBranch1 D r L a h y₁ z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch1 D r L a h y₁ x y' = 0) ∧
    (∀ x y₀, D * deriv (deriv (fun z ↦ ratchetLeftBranch2 D r L a h y₁ z y₀)) x +
      (if y₀ then h / (L / 2 - a) else 0) *
        deriv (fun z ↦ ratchetLeftBranch2 D r L a h y₁ z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch2 D r L a h y₁ x y' = 0) ∧
    (∀ y₀, ratchetLeftBranch1 D r L a h y₁ a y₀ = ratchetLeftBranch2 D r L a h y₁ a y₀) ∧
    (∀ y₀, deriv (fun z ↦ ratchetLeftBranch1 D r L a h y₁ z y₀) a =
      deriv (fun z ↦ ratchetLeftBranch2 D r L a h y₁ z y₀) a) ∧
    (∀ y₀, ratchetLeftBranch1 D r L a h y₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0) ∧
    (∀ y₀, ratchetLeftBranch2 D r L a h y₁ (L / 2) y₀ = 0) := by
  have hp : 0 < D ∧ 0 < r ∧ a ∈ Ioo (-L / 2) (L / 2) := ⟨hD, hr, ha⟩
  have hL : 0 < L := by linarith [ha.1, ha.2]
  by_cases hh : h = 0
  · subst hh
    have hb1 : ∀ x y, ratchetLeftBranch1 D r L a 0 y₁ x y = ratchetFreeLeft D r L y₁ x y :=
      fun _ _ ↦ by simp [ratchetLeftBranch1, hp]
    have hb2 : ∀ x y, ratchetLeftBranch2 D r L a 0 y₁ x y = ratchetFreeLeft D r L y₁ x y :=
      fun _ _ ↦ by simp [ratchetLeftBranch2, hp]
    refine ⟨fun y₀ ↦ by simp_rw [hb1]; exact contDiff_ratchetFreeLeft D r L y₁ y₀,
      fun y₀ ↦ by simp_rw [hb2]; exact contDiff_ratchetFreeLeft D r L y₁ y₀,
      fun x y₀ ↦ ?_, fun x y₀ ↦ ?_,
      fun y₀ ↦ by simp_rw [hb1, hb2], fun y₀ ↦ by simp_rw [hb1, hb2],
      fun y₀ ↦ by rw [hb1]; exact ratchetFreeLeft_left_boundary hD hr hL y₁ y₀,
      fun y₀ ↦ by rw [hb2]; simp [ratchetFreeLeft_apply]⟩
    · simp_rw [hb1]; simp only [zero_div, neg_zero, ite_self, zero_mul, add_zero]
      exact ratchetFreeLeft_ode hD hr hL y₁ x y₀
    · simp_rw [hb2]; simp only [zero_div, ite_self, zero_mul, add_zero]
      exact ratchetFreeLeft_ode hD hr hL y₁ x y₀
  · have hb1 : ∀ x y, ratchetLeftBranch1 D r L a h y₁ x y =
        ratchetPi1 D (h / (L / 2 + a)) (ratchetRoots1 hD hr (h / (L / 2 + a)))
          (ratchetCoeffC0 (ratchetGluingCoeffs hD hr ha hh y₁))
          (ratchetCoeffC (ratchetGluingCoeffs hD hr ha hh y₁)) x y :=
      fun _ _ ↦ by simp [ratchetLeftBranch1, hp, hh]
    have hb2 : ∀ x y, ratchetLeftBranch2 D r L a h y₁ x y =
        ratchetPi2 D (h / (L / 2 - a)) (ratchetRoots1 hD hr (-(h / (L / 2 - a))))
          (ratchetCoeffD0 (ratchetGluingCoeffs hD hr ha hh y₁))
          (ratchetCoeffD (ratchetGluingCoeffs hD hr ha hh y₁)) x y :=
      fun _ _ ↦ by simp [ratchetLeftBranch2, hp, hh]
    have hs := ratchetGluingCoeffs_spec hD hr ha hh y₁
    have hha : h / (L / 2 + a) ≠ 0 := div_ne_zero hh (by linarith [ha.1])
    have hhb : h / (L / 2 - a) ≠ 0 := div_ne_zero hh (by linarith [ha.2])
    refine ⟨fun y₀ ↦ by simp_rw [hb1]; exact contDiff_ratchetPi1 _ _ _ _ _ y₀,
      fun y₀ ↦ by simp_rw [hb2]; exact contDiff_ratchetPi2 _ _ _ _ _ y₀,
      fun x y₀ ↦ ?_, fun x y₀ ↦ ?_,
      fun y₀ ↦ by rw [hb1, hb2]; exact hs.2.2.1 y₀,
      fun y₀ ↦ by simp_rw [hb1, hb2]; exact hs.2.2.2 y₀,
      fun y₀ ↦ by rw [hb1]; exact hs.1 y₀, fun y₀ ↦ by rw [hb2]; exact hs.2.1 y₀⟩
    · simp_rw [hb1]; exact ratchetPi1_ode _ _ _ x y₀ hD.ne' hha (ratchetRoots1_spec hD hr _).2.1
    · simp_rw [hb2]; exact ratchetPi2_ode _ _ _ x y₀ hD.ne' hhb (ratchetRoots2_spec hD hr _).2.1

/-- Global continuity of `ratchetJointLeft D r L a h y₁ · y₀` on `ℝ`. -/
theorem continuous_ratchetJointLeft {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ y₀ : Bool) :
    Continuous (fun x ↦ ratchetJointLeft D r L a h y₁ x y₀) := by
  have hp := ratchetLeftBranch_props h hD hr ha y₁
  rw [ratchetJointLeft_def]
  exact Continuous.if_le (hp.1 y₀).continuous (hp.2.1 y₀).continuous continuous_id continuous_const
    fun x hx ↦ by subst hx; exact hp.2.2.2.2.1 y₀
private lemma deriv2_congr_nhds {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[𝓝 x] g) :
    deriv f x = deriv g x ∧ deriv (deriv f) x = deriv (deriv g) x := ⟨h.deriv_eq, h.deriv.deriv_eq⟩
/-- Region-1 coupled ODE on `(-L / 2, a)` for `ratchetJointLeft`. -/
theorem ratchetJointLeft_branch1_ode {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {x : ℝ} (hx : x ∈ Ioo (-L / 2) a) (y₀ : Bool) :
    D * deriv (deriv (fun z ↦ ratchetJointLeft D r L a h y₁ z y₀)) x +
      (if y₀ then -(h / (L / 2 + a)) else 0) *
        deriv (fun z ↦ ratchetJointLeft D r L a h y₁ z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetJointLeft D r L a h y₁ x y' = 0 := by
  have hd := deriv2_congr_nhds (Filter.eventually_of_mem (Iio_mem_nhds hx.2) fun z hz ↦ by
    simp [ratchetJointLeft_apply, (mem_Iio.mp hz).le] :
      (fun z ↦ ratchetJointLeft D r L a h y₁ z y₀) =ᶠ[𝓝 x]
        fun z ↦ ratchetLeftBranch1 D r L a h y₁ z y₀)
  rw [hd.1, hd.2]; simp only [ratchetJointLeft_apply, hx.2.le, ↓reduceIte]
  exact (ratchetLeftBranch_props h hD hr ha y₁).2.2.1 x y₀
/-- Region-2 coupled ODE on `(a, L / 2)` for `ratchetJointLeft`. -/
theorem ratchetJointLeft_branch2_ode {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {x : ℝ} (hx : x ∈ Ioo a (L / 2)) (y₀ : Bool) :
    D * deriv (deriv (fun z ↦ ratchetJointLeft D r L a h y₁ z y₀)) x +
      (if y₀ then h / (L / 2 - a) else 0) *
        deriv (fun z ↦ ratchetJointLeft D r L a h y₁ z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetJointLeft D r L a h y₁ x y' = 0 := by
  have hd := deriv2_congr_nhds (Filter.eventually_of_mem (Ioi_mem_nhds hx.1) fun z hz ↦ by
    simp [ratchetJointLeft_apply, not_le.mpr (mem_Ioi.mp hz)] :
      (fun z ↦ ratchetJointLeft D r L a h y₁ z y₀) =ᶠ[𝓝 x]
        fun z ↦ ratchetLeftBranch2 D r L a h y₁ z y₀)
  rw [hd.1, hd.2]; simp only [ratchetJointLeft_apply, not_le.mpr hx.1, ↓reduceIte]
  exact (ratchetLeftBranch_props h hD hr ha y₁).2.2.2.1 x y₀
/-- Evaluation of `ratchetJointLeft` at `h = 0` as `ratchetFreeLeft`. -/
theorem ratchetJointLeft_zero_h_eq {D r L a : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) (x : ℝ) (y₀ : Bool) :
    ratchetJointLeft D r L a 0 y₁ x y₀ = ratchetFreeLeft D r L y₁ x y₀ := by
  have hp : 0 < D ∧ 0 < r ∧ a ∈ Ioo (-L / 2) (L / 2) := ⟨hD, hr, ha⟩
  rw [ratchetJointLeft_apply]; split_ifs <;> simp [ratchetLeftBranch1, ratchetLeftBranch2, hp]
/-- Left boundary condition `\pi_{y_1}(-L / 2, y_0) = \delta_{y_1, y_0}`. -/
theorem ratchetJointLeft_left_boundary {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ y₀ : Bool) :
    ratchetJointLeft D r L a h y₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0 := by
  simp only [ratchetJointLeft_apply, ha.1.le, ↓reduceIte]
  exact (ratchetLeftBranch_props h hD hr ha y₁).2.2.2.2.2.2.1 y₀
/-- Right boundary condition `\pi_{y_1}(L / 2, y_0) = 0`. -/
theorem ratchetJointLeft_right_boundary {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ y₀ : Bool) :
    ratchetJointLeft D r L a h y₁ (L / 2) y₀ = 0 := by
  simp only [ratchetJointLeft_apply, not_le.mpr ha.2, ↓reduceIte]
  exact (ratchetLeftBranch_props h hD hr ha y₁).2.2.2.2.2.2.2 y₀

private lemma sub_derivs {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    deriv (fun z ↦ f z - g z) x = deriv f x - deriv g x ∧
      deriv (deriv (fun z ↦ f z - g z)) x = deriv (deriv f) x - deriv (deriv g) x := by
  have hd1 : ∀ z, deriv (fun t ↦ f t - g t) z = deriv f z - deriv g z := fun z ↦
    ((hf.differentiable (by decide) z).hasDerivAt.sub
      (hg.differentiable (by decide) z).hasDerivAt).deriv
  refine ⟨hd1 x, ?_⟩
  rw [show deriv (fun t ↦ f t - g t) = fun t ↦ deriv f t - deriv g t from funext hd1]
  exact ((hf.differentiable_deriv_two x).hasDerivAt.sub
    (hg.differentiable_deriv_two x).hasDerivAt).deriv
/-- **Uniqueness characterization of `ratchetJointLeft`** on `[-L / 2, L / 2]`. -/
theorem eq_ratchetJointLeft_of_piecewiseODE {D r L a h : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {u₁ u₂ : ℝ → Bool → ℝ}
    (hu₁ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₁ x y₀)) (hu₂ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₂ x y₀))
    (hODE₁ : ∀ x ∈ Ioo (-L / 2) a, ∀ y₀,
      D * deriv (deriv (fun z ↦ u₁ z y₀)) x +
        (if y₀ then -(h / (L / 2 + a)) else 0) * deriv (fun z ↦ u₁ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₁ x y' = 0)
    (hODE₂ : ∀ x ∈ Icc a (L / 2), ∀ y₀,
      D * deriv (deriv (fun z ↦ u₂ z y₀)) x +
        (if y₀ then h / (L / 2 - a) else 0) * deriv (fun z ↦ u₂ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₂ x y' = 0)
    (hglue_val : ∀ y₀, u₁ a y₀ = u₂ a y₀)
    (hglue_deriv : ∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a)
    (hbc_left : ∀ y₀, u₁ (-L / 2) y₀ = if y₁ = y₀ then 1 else 0)
    (hbc_right : ∀ y₀, u₂ (L / 2) y₀ = 0) :
    (∀ x ∈ Icc (-L / 2) a, ∀ y₀, u₁ x y₀ = ratchetJointLeft D r L a h y₁ x y₀) ∧
      (∀ x ∈ Icc a (L / 2), ∀ y₀, u₂ x y₀ = ratchetJointLeft D r L a h y₁ x y₀) := by
  have hp := ratchetLeftBranch_props h hD hr ha y₁
  let w₁ : ℝ → Bool → ℝ := fun x y₀ ↦ u₁ x y₀ - ratchetLeftBranch1 D r L a h y₁ x y₀
  let w₂ : ℝ → Bool → ℝ := fun x y₀ ↦ u₂ x y₀ - ratchetLeftBranch2 D r L a h y₁ x y₀
  have hw_zero := eq_zero_of_ratchet_piecewise_dirichlet (u₁ := w₁) (u₂ := w₂) hD hr.le ha
    (fun y₀ ↦ (hu₁ y₀).sub (hp.1 y₀)) (fun y₀ ↦ (hu₂ y₀).sub (hp.2.1 y₀))
    (fun x hx y₀ ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hu₁ y₀) (hp.1 y₀) x
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * w₁ x y' =
        ∑ y', ratchetGenerator r y₀ y' * u₁ x y' -
          ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch1 D r L a h y₁ x y' by
        simp only [w₁, mul_sub, Finset.sum_sub_distrib]]
      linear_combination hODE₁ x hx y₀ - hp.2.2.1 x y₀)
    (fun x hx y₀ ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hu₂ y₀) (hp.2.1 y₀) x
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * w₂ x y' =
        ∑ y', ratchetGenerator r y₀ y' * u₂ x y' -
          ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch2 D r L a h y₁ x y' by
        simp only [w₂, mul_sub, Finset.sum_sub_distrib]]
      linear_combination hODE₂ x hx y₀ - hp.2.2.2.1 x y₀)
    (fun y₀ ↦ by dsimp [w₁, w₂]; linarith [hglue_val y₀, hp.2.2.2.2.1 y₀])
    (fun y₀ ↦ by
      dsimp [w₁, w₂]
      rw [(sub_derivs (hu₁ y₀) (hp.1 y₀) a).1, (sub_derivs (hu₂ y₀) (hp.2.1 y₀) a).1]
      linarith [hglue_deriv y₀, hp.2.2.2.2.2.1 y₀])
    (fun y₀ ↦ by dsimp [w₁]; linarith [hbc_left y₀, hp.2.2.2.2.2.2.1 y₀])
    (fun y₀ ↦ by dsimp [w₂]; linarith [hbc_right y₀, hp.2.2.2.2.2.2.2 y₀])
  refine ⟨fun x hx y₀ ↦ ?_, fun x hx y₀ ↦ ?_⟩
  · simpa only [ratchetJointLeft_apply, hx.2, ↓reduceIte] using sub_eq_zero.mp (hw_zero.1 x hx y₀)
  · have h0 := sub_eq_zero.mp (hw_zero.2 x hx y₀)
    rcases eq_or_lt_of_le hx.1 with hax | hlt
    · subst hax; simpa only [ratchetJointLeft_apply, le_refl, ↓reduceIte, hp.2.2.2.2.1 y₀] using h0
    · simpa only [ratchetJointLeft_apply, not_le.mpr hlt, ↓reduceIte] using h0
/-- Full joint splitting probability `\Pi(s L / 2, y_1 \mid x, y_0; a)` on `[-L / 2, L / 2]`. -/
def ratchetJoint (D r L a h : ℝ) (s : SplitSide) (y₁ : Bool) (x : ℝ) (y₀ : Bool) : ℝ :=
  match s with
  | .left => ratchetJointLeft D r L a h y₁ x y₀
  | .right => ratchetJointLeft D r L (-a) h y₁ (-x) y₀
lemma ratchetJoint_def : ratchetJoint = fun D r L a h s y₁ x y₀ ↦ match s with
    | .left => ratchetJointLeft D r L a h y₁ x y₀
    | .right => ratchetJointLeft D r L (-a) h y₁ (-x) y₀ := rfl
@[simp, grind =] lemma ratchetJoint_apply (D r L a h : ℝ) (s : SplitSide) (y₁ : Bool) (x : ℝ)
    (y₀ : Bool) : ratchetJoint D r L a h s y₁ x y₀ = match s with
      | .left => ratchetJointLeft D r L a h y₁ x y₀
      | .right => ratchetJointLeft D r L (-a) h y₁ (-x) y₀ := rfl
/-- Parity inversion symmetry (`main.tex:506`). -/
theorem ratchetJoint_symm (D r L a h : ℝ) (s : SplitSide) (y₁ : Bool) (x : ℝ) (y₀ : Bool) :
    ratchetJoint D r L a h s.other y₁ (-x) y₀ = ratchetJoint D r L (-a) h s y₁ x y₀ := by
  cases s <;> simp [ratchetJoint_apply]
private lemma ode_Icc_of_Ioo_contDiff {D r p q : ℝ} (hpq : p < q) {b : Bool → ℝ}
    {f : ℝ → Bool → ℝ} (hf : ∀ y₀, ContDiff ℝ 2 (fun x ↦ f x y₀))
    (hODE : ∀ x ∈ Ioo p q, ∀ y₀,
      D * deriv (deriv (fun z ↦ f z y₀)) x + b y₀ * deriv (fun z ↦ f z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * f x y' = 0) :
    ∀ x ∈ Icc p q, ∀ y₀,
      D * deriv (deriv (fun z ↦ f z y₀)) x + b y₀ * deriv (fun z ↦ f z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * f x y' = 0 := fun x hx y₀ ↦ by
  let L : ℝ → ℝ := fun z ↦
    D * deriv (deriv (fun t ↦ f t y₀)) z + b y₀ * deriv (fun t ↦ f t y₀) z +
      (ratchetGenerator r y₀ true * f z true + ratchetGenerator r y₀ false * f z false)
  have hL_cont : Continuous L := by
    have hc1 := ((contDiff_succ_iff_deriv (n := 1)).mp (hf y₀)).2.2.continuous
    have hc2 := ((contDiff_succ_iff_deriv (n := 0)).mp
      ((contDiff_succ_iff_deriv (n := 1)).mp (hf y₀)).2.2).2.2.continuous
    exact ((continuous_const.mul hc2).add (continuous_const.mul hc1)).add
      ((continuous_const.mul (hf true).continuous).add (continuous_const.mul (hf false).continuous))
  have hcl : Icc p q ⊆ L ⁻¹' {0} := closure_Ioo hpq.ne ▸
    (isClosed_singleton.preimage hL_cont).closure_subset_iff.mpr fun z hz ↦ by
      simpa [L, sum_bool] using hODE z hz y₀
  simpa [L, sum_bool] using hcl hx
/-- Uniqueness of the right-exit joint splitting probability on `[-L / 2, L / 2]`. -/
theorem eq_ratchetJoint_right_of_piecewiseODE {D r L a h : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {v₁ v₂ : ℝ → Bool → ℝ}
    (hv₁ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ v₁ x y₀)) (hv₂ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ v₂ x y₀))
    (hODE₁ : ∀ x ∈ Ioo (-L / 2) a, ∀ y₀,
      D * deriv (deriv (fun z ↦ v₁ z y₀)) x +
        (if y₀ then -(h / (L / 2 + a)) else 0) * deriv (fun z ↦ v₁ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * v₁ x y' = 0)
    (hODE₂ : ∀ x ∈ Icc a (L / 2), ∀ y₀,
      D * deriv (deriv (fun z ↦ v₂ z y₀)) x +
        (if y₀ then h / (L / 2 - a) else 0) * deriv (fun z ↦ v₂ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * v₂ x y' = 0)
    (hglue_val : ∀ y₀, v₁ a y₀ = v₂ a y₀)
    (hglue_deriv : ∀ y₀, deriv (fun z ↦ v₁ z y₀) a = deriv (fun z ↦ v₂ z y₀) a)
    (hbc_left : ∀ y₀, v₁ (-L / 2) y₀ = 0)
    (hbc_right : ∀ y₀, v₂ (L / 2) y₀ = if y₁ = y₀ then 1 else 0) :
    (∀ x ∈ Icc (-L / 2) a, ∀ y₀, v₁ x y₀ = ratchetJoint D r L a h .right y₁ x y₀) ∧
      (∀ x ∈ Icc a (L / 2), ∀ y₀, v₂ x y₀ = ratchetJoint D r L a h .right y₁ x y₀) := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hODE₁_Icc := ode_Icc_of_Ioo_contDiff ha.1 hv₁ hODE₁
  have hd_neg : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ x, deriv (fun z ↦ f (-z)) x = -deriv f (-x) ∧
      deriv (deriv (fun z ↦ f (-z))) x = deriv (deriv f) (-x) := fun f hf ↦ by
    have hd : ∀ z, deriv (fun t ↦ f (-t)) z = -deriv f (-z) := fun z ↦
      ((hf.differentiable (by decide) (-z)).hasDerivAt.comp z (hasDerivAt_neg z)).congr_deriv
        (by ring) |>.deriv
    intro x; refine ⟨hd x, ?_⟩
    rw [show deriv (fun t ↦ f (-t)) = fun t ↦ -deriv f (-t) from funext hd]
    exact (((hf.differentiable_deriv_two (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg)
      |>.congr_deriv (by ring) |>.deriv
  have hu := eq_ratchetJointLeft_of_piecewiseODE (h := h) (u₁ := fun x y₀ ↦ v₂ (-x) y₀)
    (u₂ := fun x y₀ ↦ v₁ (-x) y₀) hD hr ha' y₁
    (fun y₀ ↦ (hv₂ y₀).comp contDiff_neg) (fun y₀ ↦ (hv₁ y₀).comp contDiff_neg)
    (fun x hx y₀ ↦ by
      rw [(hd_neg _ (hv₂ y₀) x).1, (hd_neg _ (hv₂ y₀) x).2, show L / 2 + -a = L / 2 - a by ring]
      have h0 := hODE₂ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y₀
      cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at h0 ⊢ <;> linear_combination h0)
    (fun x hx y₀ ↦ by
      rw [(hd_neg _ (hv₁ y₀) x).1, (hd_neg _ (hv₁ y₀) x).2, show L / 2 - -a = L / 2 + a by ring]
      have h0 := hODE₁_Icc (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y₀
      cases y₀ <;> simp only [↓reduceIte, Bool.false_eq_true] at h0 ⊢ <;> linear_combination h0)
    (fun y₀ ↦ by simp [hglue_val y₀])
    (fun y₀ ↦ by rw [(hd_neg _ (hv₂ y₀) (-a)).1, (hd_neg _ (hv₁ y₀) (-a)).1]; simp [hglue_deriv y₀])
    (fun y₀ ↦ by rw [show -(-L / 2) = L / 2 by ring, hbc_right y₀])
    (fun y₀ ↦ by rw [show -(L / 2) = -L / 2 by ring, hbc_left y₀])
  exact ⟨fun x hx y₀ ↦ by
      simpa only [neg_neg, ratchetJoint_apply] using
        hu.2 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y₀,
    fun x hx y₀ ↦ by
      simpa only [neg_neg, ratchetJoint_apply] using
        hu.1 (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ y₀⟩

/-- Absorbing Dirichlet boundary conditions (`IsDirichletSplitBC`) for `ratchetJoint`. -/
theorem isDirichletSplitBC_ratchetJoint {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ y₀ : Bool) :
    IsDirichletSplitBC (-L / 2) (L / 2) (if y₁ = y₀ then 1 else 0)
      (fun s x ↦ ratchetJoint D r L a h s y₁ x y₀) := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  rw [isDirichletSplitBC_iff]; intro s; cases s
  · simp only [SplitSide.coord_left, SplitSide.other_left, SplitSide.coord_right,
      ratchetJoint_apply]
    exact ⟨ratchetJointLeft_left_boundary h hD hr ha y₁ y₀,
      ratchetJointLeft_right_boundary h hD hr ha y₁ y₀⟩
  · simp only [SplitSide.coord_right, SplitSide.other_right, SplitSide.coord_left,
      ratchetJoint_apply, show -(L / 2) = -L / 2 by ring, show -(-L / 2) = L / 2 by ring]
    exact ⟨ratchetJointLeft_left_boundary h hD hr ha' y₁ y₀,
      ratchetJointLeft_right_boundary h hD hr ha' y₁ y₀⟩

private lemma sum_comb_derivs {f g : Bool → ℝ → ℝ}
    (hf : ∀ y₁, ContDiff ℝ 2 (f y₁)) (hg : ∀ y₁, ContDiff ℝ 2 (g y₁)) :
    ContDiff ℝ 2 (fun t ↦ (∑ y₁ : Bool, (f y₁ t + g y₁ (-t))) - 1) ∧
    (∀ z, deriv (fun t ↦ (∑ y₁ : Bool, (f y₁ t + g y₁ (-t))) - 1) z =
      ∑ y₁ : Bool, (deriv (f y₁) z - deriv (g y₁) (-z))) ∧
    (∀ z, deriv (deriv (fun t ↦ (∑ y₁ : Bool, (f y₁ t + g y₁ (-t))) - 1)) z =
      ∑ y₁ : Bool, (deriv (deriv (f y₁)) z + deriv (deriv (g y₁)) (-z))) := by
  have hcd : ContDiff ℝ 2 (fun t ↦ (∑ y₁ ∈ (Finset.univ : Finset Bool),
      (f y₁ t + g y₁ (-t))) - 1) :=
    (ContDiff.sum (s := Finset.univ) fun y₁ _ ↦ (hf y₁).add ((hg y₁).comp contDiff_neg)).sub
      contDiff_const
  have hd1 : ∀ z, deriv (fun t ↦ (∑ y₁ : Bool, (f y₁ t + g y₁ (-t))) - 1) z =
      ∑ y₁ : Bool, (deriv (f y₁) z - deriv (g y₁) (-z)) := fun z ↦ by
    have hs : HasDerivAt (fun t ↦ ∑ y₁ : Bool, (f y₁ t + g y₁ (-t)))
        (∑ y₁ : Bool, (deriv (f y₁) z - deriv (g y₁) (-z))) z :=
      HasDerivAt.fun_sum fun y₁ _ ↦ by
        have h1 := ((hf y₁).differentiable (by decide) z).hasDerivAt
        have h2 := ((hg y₁).differentiable (by decide) (-z)).hasDerivAt.comp z (hasDerivAt_neg z)
        exact (h1.add h2).congr_deriv (by ring)
    exact (hs.sub_const 1).deriv
  refine ⟨hcd, hd1, fun z ↦ ?_⟩
  rw [show deriv (fun t ↦ (∑ y₁ : Bool, (f y₁ t + g y₁ (-t))) - 1) =
    fun z ↦ ∑ y₁ : Bool, (deriv (f y₁) z - deriv (g y₁) (-z)) from funext hd1]
  refine (HasDerivAt.fun_sum fun y₁ _ ↦ ?_).deriv
  exact (((hf y₁).differentiable_deriv_two z).hasDerivAt.sub
    (((hg y₁).differentiable_deriv_two (-z)).hasDerivAt.comp z (hasDerivAt_neg z))).congr_deriv
      (by ring)

private lemma sum_branch_ode {D r b : ℝ} {f g : Bool → ℝ → Bool → ℝ} {z : ℝ} {y : Bool}
    (hf_cd : ∀ y₁ y₀, ContDiff ℝ 2 (fun t ↦ f y₁ t y₀))
    (hg_cd : ∀ y₁ y₀, ContDiff ℝ 2 (fun t ↦ g y₁ t y₀))
    (hf_ode : ∀ y₁, D * deriv (deriv (fun t ↦ f y₁ t y)) z +
      (if y then b else 0) * deriv (fun t ↦ f y₁ t y) z +
      ∑ y', ratchetGenerator r y y' * f y₁ z y' = 0)
    (hg_ode : ∀ y₁, D * deriv (deriv (fun t ↦ g y₁ t y)) (-z) +
      (if y then -b else 0) * deriv (fun t ↦ g y₁ t y) (-z) +
      ∑ y', ratchetGenerator r y y' * g y₁ (-z) y' = 0) :
    let u := fun t y₀ ↦ (∑ y₁ : Bool, (f y₁ t y₀ + g y₁ (-t) y₀)) - 1
    D * deriv (deriv (fun t ↦ u t y)) z + (if y then b else 0) * deriv (fun t ↦ u t y) z +
      ∑ y', ratchetGenerator r y y' * u z y' = 0 := by
  intro u
  have hc := sum_comb_derivs (fun y₁ ↦ hf_cd y₁ y) (fun y₁ ↦ hg_cd y₁ y)
  rw [hc.2.2 z, hc.2.1 z]; simp only [u, sum_bool, ratchetGenerator_apply]
  have hLT := hf_ode true; have hLF := hf_ode false
  have hRT := hg_ode true; have hRF := hg_ode false
  simp only [sum_bool, ratchetGenerator_apply] at hLT hLF hRT hRF
  cases y <;> simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] at hLT hLF hRT hRF ⊢
  · linarith
  · linarith

/-- **Full exit normalization**: `\sum_{s, y_1} \Pi(s, y_1 \mid x, y_0) = 1` on `[-L / 2, L / 2]`,
proved uniformly for all `h : ℝ` via `eq_zero_of_ratchet_piecewise_dirichlet`. -/
theorem sum_ratchetJoint_eq_one {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) (y₀ : Bool) :
    ∑ s : SplitSide, ∑ y₁ : Bool, ratchetJoint D r L a h s y₁ x y₀ = 1 := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hpL := fun y₁ ↦ ratchetLeftBranch_props h hD hr ha y₁
  have hpR := fun y₁ ↦ ratchetLeftBranch_props h hD hr ha' y₁
  let u₁ : ℝ → Bool → ℝ := fun z y ↦ (∑ y₁ : Bool, (ratchetLeftBranch1 D r L a h y₁ z y +
    ratchetLeftBranch2 D r L (-a) h y₁ (-z) y)) - 1
  let u₂ : ℝ → Bool → ℝ := fun z y ↦ (∑ y₁ : Bool, (ratchetLeftBranch2 D r L a h y₁ z y +
    ratchetLeftBranch1 D r L (-a) h y₁ (-z) y)) - 1
  have hc1 := fun y ↦ sum_comb_derivs (fun y₁ ↦ (hpL y₁).1 y) (fun y₁ ↦ (hpR y₁).2.1 y)
  have hc2 := fun y ↦ sum_comb_derivs (fun y₁ ↦ (hpL y₁).2.1 y) (fun y₁ ↦ (hpR y₁).1 y)
  have hw := eq_zero_of_ratchet_piecewise_dirichlet hD hr.le ha (fun y ↦ (hc1 y).1)
    (fun y ↦ (hc2 y).1)
    (fun z _ y ↦ sum_branch_ode (fun y₁ y' ↦ (hpL y₁).1 y') (fun y₁ y' ↦ (hpR y₁).2.1 y')
      (fun y₁ ↦ (hpL y₁).2.2.1 z y) (fun y₁ ↦ by
        have h0 := (hpR y₁).2.2.2.1 (-z) y
        rwa [show L / 2 - -a = L / 2 + a by ring,
          show h / (L / 2 + a) = -(-(h / (L / 2 + a))) by ring] at h0))
    (fun z _ y ↦ sum_branch_ode (fun y₁ y' ↦ (hpL y₁).2.1 y') (fun y₁ y' ↦ (hpR y₁).1 y')
      (fun y₁ ↦ (hpL y₁).2.2.2.1 z y) (fun y₁ ↦ by
        have h0 := (hpR y₁).2.2.1 (-z) y; rwa [show L / 2 + -a = L / 2 - a by ring] at h0))
    (fun y ↦ by
      dsimp [u₁, u₂]; congr 1
      exact Finset.sum_congr rfl fun y₁ _ ↦ by rw [(hpL y₁).2.2.2.2.1 y, (hpR y₁).2.2.2.2.1 y])
    (fun y ↦ by
      rw [(hc1 y).2.1 a, (hc2 y).2.1 a]
      exact Finset.sum_congr rfl fun y₁ _ ↦ by rw [(hpL y₁).2.2.2.2.2.1 y, (hpR y₁).2.2.2.2.2.1 y])
    (fun y ↦ by
      dsimp [u₁]; rw [show -(-L / 2) = L / 2 by ring]
      simp_rw [(hpL _).2.2.2.2.2.2.1 y, (hpR _).2.2.2.2.2.2.2 y, add_zero]; cases y <;> simp)
    (fun y ↦ by
      dsimp [u₂]; rw [show -(L / 2) = -L / 2 by ring]
      simp_rw [(hpL _).2.2.2.2.2.2.2 y, (hpR _).2.2.2.2.2.2.1 y, zero_add]; cases y <;> simp)
  rw [sum_splitSide]
  have hL_br : ∀ y₁, ratchetJoint D r L a h .left y₁ x y₀ = if x ≤ a then
      ratchetLeftBranch1 D r L a h y₁ x y₀ else ratchetLeftBranch2 D r L a h y₁ x y₀ := fun _ ↦ rfl
  have hR_br : ∀ y₁, ratchetJoint D r L a h .right y₁ x y₀ = if x ≤ a then
      ratchetLeftBranch2 D r L (-a) h y₁ (-x) y₀
      else ratchetLeftBranch1 D r L (-a) h y₁ (-x) y₀ := fun y₁ ↦ by
    simp only [ratchetJoint_apply, ratchetJointLeft_apply]
    rcases lt_trichotomy x a with hlt | rfl | hgt
    · simp [hlt.le, not_le.mpr (neg_lt_neg hlt)]
    · simp only [le_refl, ↓reduceIte, (hpR y₁).2.2.2.2.1 y₀]
    · simp [not_le.mpr hgt, neg_le_neg hgt.le]
  simp_rw [hL_br, hR_br]
  rcases le_or_gt x a with hle | hgt
  · simpa [u₁, hle, Finset.sum_add_distrib] using sub_eq_zero.mp (hw.1 x ⟨hx.1, hle⟩ y₀)
  · simpa [u₂, not_le.mpr hgt, Finset.sum_add_distrib] using
      sub_eq_zero.mp (hw.2 x ⟨hgt.le, hx.2⟩ y₀)
/-- Marginal splitting normalization `\sum_s \mathrm{marginalSplit}(\Pi, s, x, y_0) = 1`. -/
theorem sum_marginalSplit_ratchetJoint_eq_one {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2)) (y₀ : Bool) :
    ∑ s : SplitSide, marginalSplit Measure.count (ratchetJoint D r L a h) s x y₀ = 1 := by
  simp only [marginalSplit_apply, integral_count]; exact sum_ratchetJoint_eq_one h hD hr ha hx y₀
/-- Symmetric uniform initial state prior `P_{\mathrm{init}}(0) = P_{\mathrm{init}}(1) = 1 / 2`
on `Bool`. -/
def rntUniformBoolPrior : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
lemma rntUniformBoolPrior_def :
    rntUniformBoolPrior = (1 / 2 : ℝ≥0∞) • (Measure.count : Measure Bool) := rfl
@[simp, grind =] lemma rntUniformBoolPrior_apply (A : Set Bool) :
    rntUniformBoolPrior A = (1 / 2 : ℝ≥0∞) * Measure.count A := rfl
instance isProbabilityMeasure_rntUniformBoolPrior : IsProbabilityMeasure rntUniformBoolPrior := by
  constructor; rw [rntUniformBoolPrior_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_bool]; norm_num [one_div, ENNReal.inv_mul_cancel]
/-- Each singleton has probability `1 / 2` under `rntUniformBoolPrior`. -/
theorem rntUniformBoolPrior_real_singleton (y : Bool) : rntUniformBoolPrior.real {y} = 1 / 2 := by
  rw [measureReal_def, rntUniformBoolPrior_apply,
    Measure.count_singleton' (measurableSet_singleton y), mul_one]; norm_num
private lemma integral_dirac_prod_bool (μY : Measure Bool) [IsFiniteMeasure μY]
    (x₀ : ℝ) (f : ℝ → Bool → ℝ) :
    ∫ p : ℝ × Bool, f p.1 p.2 ∂((Measure.dirac x₀).prod μY) =
      μY.real {true} * f x₀ true + μY.real {false} * f x₀ false := by
  let g : ℝ × Bool → ℝ := fun p ↦ if p.2 then f x₀ true else f x₀ false
  have hmk : Measurable (Prod.mk x₀ : Bool → ℝ × Bool) := measurable_const.prodMk measurable_id
  have hmeas_fst : MeasurableSet {p : ℝ × Bool | p.1 = x₀} :=
    measurable_fst (measurableSet_singleton x₀)
  have h_ae : ∀ᵐ p ∂((Measure.dirac x₀).prod μY), p.1 = x₀ := by
    rw [Measure.dirac_prod, ae_map_iff hmk.aemeasurable hmeas_fst]
    exact Eventually.of_forall fun _ ↦ rfl
  have hcongr : (fun p : ℝ × Bool ↦ f p.1 p.2) =ᵐ[(Measure.dirac x₀).prod μY] g := by
    filter_upwards [h_ae] with p hp; cases hp2 : p.2 <;> simp [g, hp, hp2]
  rw [integral_congr_ae hcongr, Measure.dirac_prod]
  have hg_meas : Measurable g :=
    (measurable_of_finite (fun y : Bool ↦ if y then f x₀ true else f x₀ false)).comp measurable_snd
  rw [integral_map hmk.aemeasurable hg_meas.aestronglyMeasurable,
    integral_fintype Integrable.of_finite, sum_bool]
  simp [g, smul_eq_mul, mul_comm]
/-- General Bayes update formula (`condSplitPrior`) for `ratchetJoint` at `(x₀, μY_init)`. -/
theorem condSplitPrior_ratchetJoint_dirac (μY_init : Measure Bool) [IsFiniteMeasure μY_init]
    (D r L a h x₀ : ℝ) (s : SplitSide) (y₁ : Bool) :
    condSplitPrior Measure.count ((Measure.dirac x₀).prod μY_init) (ratchetJoint D r L a h) s y₁ =
      (ratchetJoint D r L a h s y₁ x₀ true * μY_init.real {true} +
          ratchetJoint D r L a h s y₁ x₀ false * μY_init.real {false}) /
        (marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ true * μY_init.real {true} +
          marginalSplit Measure.count (ratchetJoint D r L a h) s x₀ false *
            μY_init.real {false}) := by
  rw [condSplitPrior_apply,
    integral_dirac_prod_bool μY_init x₀ (fun x y₀ ↦ ratchetJoint D r L a h s y₁ x y₀),
    integral_dirac_prod_bool μY_init x₀
      (fun x y₀ ↦ marginalSplit Measure.count (ratchetJoint D r L a h) s x y₀)]; ring

/-- Uniform-prior specialization at `x₀ = 0` with `rntUniformBoolPrior`. -/
theorem condSplitPrior_ratchetJoint_uniform_center (D r L a h : ℝ) (s : SplitSide) (y₁ : Bool) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L a h) s y₁ =
      (ratchetJoint D r L a h s y₁ 0 true + ratchetJoint D r L a h s y₁ 0 false) /
        (marginalSplit Measure.count (ratchetJoint D r L a h) s 0 true +
          marginalSplit Measure.count (ratchetJoint D r L a h) s 0 false) := by
  rw [condSplitPrior_ratchetJoint_dirac, rntUniformBoolPrior_real_singleton,
    rntUniformBoolPrior_real_singleton, ← add_mul, ← add_mul, mul_div_mul_right _ _ (by norm_num)]
/-- Free-diffusion (`h = 0`) marginal splitting probability `(L / 2 ∓ x) / L`. -/
theorem marginalSplit_ratchetJoint_zero_h {D r L a : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) (x : ℝ) (y₀ : Bool) :
    marginalSplit Measure.count (ratchetJoint D r L a 0) s x y₀ =
      match s with | .left => (L / 2 - x) / L | .right => (L / 2 + x) / L := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  simp only [marginalSplit_apply, integral_count, sum_bool]
  cases s <;> simp only [ratchetJoint_apply]
  · rw [ratchetJointLeft_zero_h_eq hD hr ha, ratchetJointLeft_zero_h_eq hD hr ha]
    cases y₀ <;> simp [ratchetFreeLeft_apply] <;> ring
  · rw [ratchetJointLeft_zero_h_eq hD hr ha', ratchetJointLeft_zero_h_eq hD hr ha']
    cases y₀ <;> simp [ratchetFreeLeft_apply] <;> ring
/-- **Zero-barrier trivialization** (`main.tex:621`): when `h = 0`, the conditional splitting
probability at `x₀ = 0` under `rntUniformBoolPrior` reduces identically to the prior `1 / 2`. -/
theorem condSplitPrior_ratchetJoint_zero_h {D r L a : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) (y₁ : Bool) :
    condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L a 0) s y₁ = 1 / 2 := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hL : 0 < L := by linarith [ha.1, ha.2]
  rw [condSplitPrior_ratchetJoint_uniform_center,
    marginalSplit_ratchetJoint_zero_h hD hr ha, marginalSplit_ratchetJoint_zero_h hD hr ha]
  cases s <;> simp only [ratchetJoint_apply]
  · rw [ratchetJointLeft_zero_h_eq hD hr ha, ratchetJointLeft_zero_h_eq hD hr ha]
    have hnum : ratchetFreeLeft D r L y₁ 0 true + ratchetFreeLeft D r L y₁ 0 false = 1 / 2 := by
      cases y₁ <;> simp [ratchetFreeLeft_apply] <;> field_simp <;> ring
    have hden : (L / 2 - 0) / L + (L / 2 - 0) / L = 1 := by field_simp; ring
    rw [hnum, hden, div_one]
  · rw [ratchetJointLeft_zero_h_eq hD hr ha', ratchetJointLeft_zero_h_eq hD hr ha']
    have hnum : ratchetFreeLeft D r L y₁ (-0) true +
        ratchetFreeLeft D r L y₁ (-0) false = 1 / 2 := by
      cases y₁ <;> simp [ratchetFreeLeft_apply] <;> field_simp <;> ring
    have hden : (L / 2 + 0) / L + (L / 2 + 0) / L = 1 := by field_simp; ring
    rw [hnum, hden, div_one]

/-! ### 6. Comparison Principles and `[0, 1]` Bounds -/

/-- **Piecewise subsolution lower bound** for `ratchetJointLeft` via
`nonneg_of_cooperative_elliptic_piecewise_dirichlet`. -/
theorem le_ratchetJointLeft_of_piecewise_subsolution {D r L a h : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {u₁ u₂ : ℝ → Bool → ℝ}
    (hu₁ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₁ x y₀)) (hu₂ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₂ x y₀))
    (hODE₁ : ∀ x ∈ Ioo (-L / 2) a, ∀ y₀,
      0 ≤ D * deriv (deriv (fun z ↦ u₁ z y₀)) x +
        (if y₀ then -(h / (L / 2 + a)) else 0) * deriv (fun z ↦ u₁ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₁ x y')
    (hODE₂ : ∀ x ∈ Icc a (L / 2), ∀ y₀,
      0 ≤ D * deriv (deriv (fun z ↦ u₂ z y₀)) x +
        (if y₀ then h / (L / 2 - a) else 0) * deriv (fun z ↦ u₂ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₂ x y')
    (hglue_val : ∀ y₀, u₁ a y₀ = u₂ a y₀)
    (hglue_deriv : ∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a)
    (hbc_left : ∀ y₀, u₁ (-L / 2) y₀ ≤ if y₁ = y₀ then 1 else 0)
    (hbc_right : ∀ y₀, u₂ (L / 2) y₀ ≤ 0) :
    (∀ x ∈ Icc (-L / 2) a, ∀ y₀, u₁ x y₀ ≤ ratchetJointLeft D r L a h y₁ x y₀) ∧
      (∀ x ∈ Icc a (L / 2), ∀ y₀, u₂ x y₀ ≤ ratchetJointLeft D r L a h y₁ x y₀) := by
  have hp := ratchetLeftBranch_props h hD hr ha y₁
  have hgen := isMarkovGenerator_ratchetGenerator hr.le
  let w₁ : ℝ → Bool → ℝ := fun x y₀ ↦ ratchetLeftBranch1 D r L a h y₁ x y₀ - u₁ x y₀
  let w₂ : ℝ → Bool → ℝ := fun x y₀ ↦ ratchetLeftBranch2 D r L a h y₁ x y₀ - u₂ x y₀
  have hw := nonneg_of_cooperative_elliptic_piecewise_dirichlet (u₁ := w₁) (u₂ := w₂)
    (b₁ := fun y₀ ↦ if y₀ then -(h / (L / 2 + a)) else 0)
    (b₂ := fun y₀ ↦ if y₀ then h / (L / 2 - a) else 0)
    ha.1 ha.2 hD (fun y₀ ↦ (hp.1 y₀).sub (hu₁ y₀)) (fun y₀ ↦ (hp.2.1 y₀).sub (hu₂ y₀))
    (fun _ _ hij ↦ hgen.offDiag hij) (fun y ↦ (hgen.row_sum y).le)
    (fun x hx y₀ ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hp.1 y₀) (hu₁ y₀) x
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * w₁ x y' =
        ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch1 D r L a h y₁ x y' -
          ∑ y', ratchetGenerator r y₀ y' * u₁ x y' by
        simp only [w₁, mul_sub, Finset.sum_sub_distrib]]
      linarith [hp.2.2.1 x y₀, hODE₁ x hx y₀])
    (fun x hx y₀ ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hp.2.1 y₀) (hu₂ y₀) x
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * w₂ x y' =
        ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch2 D r L a h y₁ x y' -
          ∑ y', ratchetGenerator r y₀ y' * u₂ x y' by
        simp only [w₂, mul_sub, Finset.sum_sub_distrib]]
      linarith [hp.2.2.2.1 x y₀, hODE₂ x hx y₀])
    (fun y₀ ↦ by dsimp [w₁, w₂]; linarith [hp.2.2.2.2.1 y₀, hglue_val y₀])
    (fun y₀ ↦ by
      dsimp [w₁, w₂]
      rw [(sub_derivs (hp.1 y₀) (hu₁ y₀) a).1, (sub_derivs (hp.2.1 y₀) (hu₂ y₀) a).1]
      linarith [hp.2.2.2.2.2.1 y₀, hglue_deriv y₀])
    (fun y₀ ↦ by dsimp [w₁]; linarith [hp.2.2.2.2.2.2.1 y₀, hbc_left y₀])
    (fun y₀ ↦ by dsimp [w₂]; linarith [hp.2.2.2.2.2.2.2 y₀, hbc_right y₀])
  refine ⟨fun x hx y₀ ↦ ?_, fun x hx y₀ ↦ ?_⟩
  · simpa only [ratchetJointLeft_apply, hx.2, ↓reduceIte] using sub_nonneg.mp (hw.1 x hx y₀)
  · have h0 := sub_nonneg.mp (hw.2 x hx y₀)
    rcases eq_or_lt_of_le hx.1 with hax | hlt
    · subst hax; simpa only [ratchetJointLeft_apply, le_refl, ↓reduceIte, hp.2.2.2.2.1 y₀] using h0
    · simpa only [ratchetJointLeft_apply, not_le.mpr hlt, ↓reduceIte] using h0

/-- **Piecewise supersolution upper bound** for `ratchetJointLeft` via
`nonneg_of_cooperative_elliptic_piecewise_dirichlet`. -/
theorem ratchetJointLeft_le_of_piecewise_supersolution {D r L a h : ℝ} (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {u₁ u₂ : ℝ → Bool → ℝ}
    (hu₁ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₁ x y₀)) (hu₂ : ∀ y₀, ContDiff ℝ 2 (fun x ↦ u₂ x y₀))
    (hODE₁ : ∀ x ∈ Ioo (-L / 2) a, ∀ y₀,
      D * deriv (deriv (fun z ↦ u₁ z y₀)) x +
        (if y₀ then -(h / (L / 2 + a)) else 0) * deriv (fun z ↦ u₁ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₁ x y' ≤ 0)
    (hODE₂ : ∀ x ∈ Icc a (L / 2), ∀ y₀,
      D * deriv (deriv (fun z ↦ u₂ z y₀)) x +
        (if y₀ then h / (L / 2 - a) else 0) * deriv (fun z ↦ u₂ z y₀) x +
        ∑ y', ratchetGenerator r y₀ y' * u₂ x y' ≤ 0)
    (hglue_val : ∀ y₀, u₁ a y₀ = u₂ a y₀)
    (hglue_deriv : ∀ y₀, deriv (fun z ↦ u₁ z y₀) a = deriv (fun z ↦ u₂ z y₀) a)
    (hbc_left : ∀ y₀, (if y₁ = y₀ then 1 else 0) ≤ u₁ (-L / 2) y₀)
    (hbc_right : ∀ y₀, 0 ≤ u₂ (L / 2) y₀) :
    (∀ x ∈ Icc (-L / 2) a, ∀ y₀, ratchetJointLeft D r L a h y₁ x y₀ ≤ u₁ x y₀) ∧
      (∀ x ∈ Icc a (L / 2), ∀ y₀, ratchetJointLeft D r L a h y₁ x y₀ ≤ u₂ x y₀) := by
  have hp := ratchetLeftBranch_props h hD hr ha y₁
  have hgen := isMarkovGenerator_ratchetGenerator hr.le
  let w₁ : ℝ → Bool → ℝ := fun x y₀ ↦ u₁ x y₀ - ratchetLeftBranch1 D r L a h y₁ x y₀
  let w₂ : ℝ → Bool → ℝ := fun x y₀ ↦ u₂ x y₀ - ratchetLeftBranch2 D r L a h y₁ x y₀
  have hw := nonneg_of_cooperative_elliptic_piecewise_dirichlet (u₁ := w₁) (u₂ := w₂)
    (b₁ := fun y₀ ↦ if y₀ then -(h / (L / 2 + a)) else 0)
    (b₂ := fun y₀ ↦ if y₀ then h / (L / 2 - a) else 0)
    ha.1 ha.2 hD (fun y₀ ↦ (hu₁ y₀).sub (hp.1 y₀)) (fun y₀ ↦ (hu₂ y₀).sub (hp.2.1 y₀))
    (fun _ _ hij ↦ hgen.offDiag hij) (fun y ↦ (hgen.row_sum y).le)
    (fun x hx y₀ ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hu₁ y₀) (hp.1 y₀) x
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * w₁ x y' =
        ∑ y', ratchetGenerator r y₀ y' * u₁ x y' -
          ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch1 D r L a h y₁ x y' by
        simp only [w₁, mul_sub, Finset.sum_sub_distrib]]
      linarith [hODE₁ x hx y₀, hp.2.2.1 x y₀])
    (fun x hx y₀ ↦ by
      obtain ⟨hd1, hd2⟩ := sub_derivs (hu₂ y₀) (hp.2.1 y₀) x
      rw [hd1, hd2, show ∑ y', ratchetGenerator r y₀ y' * w₂ x y' =
        ∑ y', ratchetGenerator r y₀ y' * u₂ x y' -
          ∑ y', ratchetGenerator r y₀ y' * ratchetLeftBranch2 D r L a h y₁ x y' by
        simp only [w₂, mul_sub, Finset.sum_sub_distrib]]
      linarith [hODE₂ x hx y₀, hp.2.2.2.1 x y₀])
    (fun y₀ ↦ by dsimp [w₁, w₂]; linarith [hglue_val y₀, hp.2.2.2.2.1 y₀])
    (fun y₀ ↦ by
      dsimp [w₁, w₂]
      rw [(sub_derivs (hu₁ y₀) (hp.1 y₀) a).1, (sub_derivs (hu₂ y₀) (hp.2.1 y₀) a).1]
      linarith [hglue_deriv y₀, hp.2.2.2.2.2.1 y₀])
    (fun y₀ ↦ by dsimp [w₁]; linarith [hbc_left y₀, hp.2.2.2.2.2.2.1 y₀])
    (fun y₀ ↦ by dsimp [w₂]; linarith [hbc_right y₀, hp.2.2.2.2.2.2.2 y₀])
  refine ⟨fun x hx y₀ ↦ ?_, fun x hx y₀ ↦ ?_⟩
  · simpa only [ratchetJointLeft_apply, hx.2, ↓reduceIte] using sub_nonneg.mp (hw.1 x hx y₀)
  · have h0 := sub_nonneg.mp (hw.2 x hx y₀)
    rcases eq_or_lt_of_le hx.1 with hax | hlt
    · subst hax; simpa only [ratchetJointLeft_apply, le_refl, ↓reduceIte, hp.2.2.2.2.1 y₀] using h0
    · simpa only [ratchetJointLeft_apply, not_le.mpr hlt, ↓reduceIte] using h0

/-- Nonnegativity `0 ≤ ratchetJointLeft` on `[-L / 2, L / 2]`. -/
theorem ratchetJointLeft_nonneg {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (y₁ : Bool) {x : ℝ} (hx : x ∈ Icc (-L / 2) (L / 2))
    (y₀ : Bool) : 0 ≤ ratchetJointLeft D r L a h y₁ x y₀ := by
  have hz := le_ratchetJointLeft_of_piecewise_subsolution (h := h) hD hr ha y₁ (u₁ := fun _ _ ↦ 0)
    (u₂ := fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ ↦ contDiff_const)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ ↦ rfl) (fun _ ↦ by simp)
    (fun y₀ ↦ by split_ifs <;> norm_num) (fun _ ↦ le_rfl)
  rcases le_or_gt x a with hle | hgt
  · exact hz.1 x ⟨hx.1, hle⟩ y₀
  · exact hz.2 x ⟨hgt.le, hx.2⟩ y₀

/-- Nonnegativity `0 ≤ ratchetJoint` on `[-L / 2, L / 2]`. -/
theorem ratchetJoint_nonneg {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) (y₁ : Bool) {x : ℝ}
    (hx : x ∈ Icc (-L / 2) (L / 2)) (y₀ : Bool) : 0 ≤ ratchetJoint D r L a h s y₁ x y₀ := by
  have ha' : -a ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hx' : -x ∈ Icc (-L / 2) (L / 2) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  cases s <;> simp only [ratchetJoint_apply]
  · exact ratchetJointLeft_nonneg h hD hr ha y₁ hx y₀
  · exact ratchetJointLeft_nonneg h hD hr ha' y₁ hx' y₀

/-- Upper bound `ratchetJoint ≤ 1` on `[-L / 2, L / 2]`. -/
theorem ratchetJoint_le_one {D r L a : ℝ} (h : ℝ) (hD : 0 < D) (hr : 0 < r)
    (ha : a ∈ Ioo (-L / 2) (L / 2)) (s : SplitSide) (y₁ : Bool) {x : ℝ}
    (hx : x ∈ Icc (-L / 2) (L / 2)) (y₀ : Bool) : ratchetJoint D r L a h s y₁ x y₀ ≤ 1 := by
  have hsum := sum_ratchetJoint_eq_one h hD hr ha hx y₀
  have hnn : ∀ s' y', 0 ≤ ratchetJoint D r L a h s' y' x y₀ :=
    fun s' y' ↦ ratchetJoint_nonneg h hD hr ha s' y' hx y₀
  rw [sum_splitSide, sum_bool, sum_bool] at hsum
  cases s <;> cases y₁ <;> linarith [hnn .left true, hnn .left false, hnn .right true,
    hnn .right false]

/-! ### 7. Concrete Non-Vacuity Witness (Fig. 5 / Fig. 6 Parameter Regime) -/

/-- Concrete non-vacuity witness on `(D = 1, r = 1, L = 4, a = 1, h = 2)`. -/
theorem exists_intermittentRatchet_witness :
    let D : ℝ := 1; let r : ℝ := 1; let L : ℝ := 4; let a : ℝ := 1; let h : ℝ := 2
    Continuous (ratchetPotential L a h) ∧
      ratchetPotential L a h (-L / 2) = 0 ∧ ratchetPotential L a h a = h ∧
      ratchetPotential L a h (L / 2) = 0 ∧ (ratchetGenerator r).IsMarkovGenerator ∧
      (∃ k kt : Fin 3 → ℝ, k 0 < -1 ∧ -1 < k 1 ∧ k 1 < 1 ∧ 1 < k 2 ∧
        kt 0 < -1 ∧ -1 < kt 1 ∧ kt 1 < 1 ∧ 1 < kt 2 ∧
        (∀ i, ratchetCharPoly1 D r (2 / 3) (k i) = 0) ∧
        (∀ i, ratchetCharPoly2 D r 2 (kt i) = 0) ∧ (∀ i, k i ≠ 0) ∧ (∀ i, kt i ≠ 0)) ∧
      (∀ y₁ y₀, IsDirichletSplitBC (-L / 2) (L / 2) (if y₁ = y₀ then 1 else 0)
        (fun s x ↦ ratchetJoint D r L a h s y₁ x y₀)) ∧
      (∀ x ∈ Icc (-L / 2) (L / 2), ∀ y₀,
        ∑ s : SplitSide, marginalSplit Measure.count (ratchetJoint D r L a h) s x y₀ = 1) ∧
      (∀ s y₁ x y₀, ratchetJoint D r L a h s.other y₁ (-x) y₀ =
        ratchetJoint D r L (-a) h s y₁ x y₀) ∧
      condSplitPrior Measure.count ((Measure.dirac 0).prod rntUniformBoolPrior)
        (ratchetJoint D r L a 0) .left true = 1 / 2 := by
  intro D r L a h
  have hD : 0 < D := by norm_num
  have hr : 0 < r := by norm_num
  have ha : a ∈ Ioo (-L / 2) (L / 2) := by constructor <;> norm_num
  obtain ⟨k, hk0, hk1, hk2, hk3, hk_root, hk_nz⟩ :=
    exists_three_roots_ratchetCharPoly1 hD hr (2 / 3)
  obtain ⟨kt, hkt0, hkt1, hkt2, hkt3, hkt_root, hkt_nz⟩ :=
    exists_three_roots_ratchetCharPoly2 hD hr 2
  have hsq : Real.sqrt (r / D) = 1 := by norm_num [D, r]
  rw [hsq] at hk0 hk1 hk2 hk3 hkt0 hkt1 hkt2 hkt3
  refine ⟨continuous_ratchetPotential h ha, ratchetPotential_left_endpoint h ha,
    ratchetPotential_apex h ha, ratchetPotential_right_endpoint h ha,
    isMarkovGenerator_ratchetGenerator hr.le,
    ⟨k, kt, hk0, hk1, hk2, hk3, hkt0, hkt1, hkt2, hkt3, hk_root, hkt_root,
      hk_nz (by norm_num), hkt_nz (by norm_num)⟩,
    fun y₁ y₀ ↦ isDirichletSplitBC_ratchetJoint h hD hr ha y₁ y₀,
    fun x hx y₀ ↦ sum_marginalSplit_ratchetJoint_eq_one h hD hr ha hx y₀,
    fun s y₁ x y₀ ↦ ratchetJoint_symm D r L a h s y₁ x y₀,
    condSplitPrior_ratchetJoint_zero_h hD hr ha .left true⟩


end Papers.arxiv_2508_07386

end
