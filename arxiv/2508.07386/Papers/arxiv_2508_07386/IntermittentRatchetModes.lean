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

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Intermittent Piecewise-Linear Potential: Cubic Characteristic Roots and Mode Solutions

This module formalizes the potential, telegraph Markov generator, characteristic cubic equations,
and exponential mode solutions of Section 4.2 (`\label{ss:intermittent}`, lines 480--605) of
Sezik, Knight, Alston, Roberts, Bertrand, Pruessner, and Cocconi,
*Conditional splitting probabilities for hidden-state inference in drift-diffusive processes*
(arXiv:2508.07386).

## Main declarations

* `Papers.«arxiv-2508.07386».ratchetPotential`,
  `Papers.«arxiv-2508.07386».continuous_ratchetPotential`,
  `Papers.«arxiv-2508.07386».ratchetGenerator`,
  `Papers.«arxiv-2508.07386».isMarkovGenerator_ratchetGenerator`.
* `Papers.«arxiv-2508.07386».ratchetCharPoly1`, `Papers.«arxiv-2508.07386».ratchetCharPoly2`,
  `Papers.«arxiv-2508.07386».exists_three_roots_ratchetCharPoly1`,
  `Papers.«arxiv-2508.07386».exists_three_roots_ratchetCharPoly2`.
* `Papers.«arxiv-2508.07386».ratchetRho1`, `Papers.«arxiv-2508.07386».ratchetSigma1`,
  `Papers.«arxiv-2508.07386».ratchetPi1`, `Papers.«arxiv-2508.07386».ratchetRho2`,
  `Papers.«arxiv-2508.07386».ratchetSigma2`, `Papers.«arxiv-2508.07386».ratchetPi2`,
  `Papers.«arxiv-2508.07386».ratchetRho1_third_ode`,
  `Papers.«arxiv-2508.07386».ratchetRho2_third_ode`,
  `Papers.«arxiv-2508.07386».ratchetPi1_ode`, `Papers.«arxiv-2508.07386».ratchetPi2_ode`.

## Source correspondence

* `main.tex` (`\label{ss:intermittent}`, lines 480--605):
  `\label{eq:FluctuatingPot}`, `\label{eq:piecewise_pot}`, `\label{eq:couped_pm_ratchet}`,
  `\label{eq:rhoandsigmaa}`--`\label{eq:solutionpi}`.

## Formalization notes

Three typographical discrepancies in `main.tex` (arXiv:2508.07386)
are documented with counterexamples in `Papers/arxiv-2508.07386/RatchetErrataCounterexamples.lean`
and `README.md#formalization-notes`: (1) line 565 (`\label{eq:solS}`) prints `- 2 r / D^2`
instead of `- 2 r / D`; (2) lines 586--587 (`\label{eq:solutionsigmarho}`) print `e^{k_i x}`
in `\rho^{(2)}_{y_1}` and `\alpha` in the third term of `\sigma^{(2)}_{y_1}`; (3) line
602 (`\label{eq:solutionpi}`) prints `\alpha` in the third term of `\pi^{(2)}_{y_1}(x, 0)`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2508_07386

private lemma sum_bool (f : Bool → ℝ) : ∑ b : Bool, f b = f true + f false := by simp


/-! ### 1. Piecewise-Linear Ratchet Potential and Markov Generator -/

/-- Piecewise-linear ratchet potential `V(x)` on `[-L / 2, L / 2]` (`\label{eq:piecewise_pot}`). -/
def ratchetPotential (L a h x : ℝ) : ℝ :=
  if x ≤ a then (h / (L / 2 + a)) * (x + L / 2) else -(h / (L / 2 - a)) * (x - L / 2)
lemma ratchetPotential_def : ratchetPotential = fun L a h x ↦
    if x ≤ a then (h / (L / 2 + a)) * (x + L / 2) else -(h / (L / 2 - a)) * (x - L / 2) := rfl
@[simp, grind =] lemma ratchetPotential_apply (L a h x : ℝ) : ratchetPotential L a h x =
    if x ≤ a then (h / (L / 2 + a)) * (x + L / 2) else -(h / (L / 2 - a)) * (x - L / 2) := rfl

/-- Boundary vanishing `V(-L / 2) = 0` when `a ∈ (-L / 2, L / 2)`. -/
theorem ratchetPotential_left_endpoint {L a : ℝ} (h : ℝ) (ha : a ∈ Ioo (-L / 2) (L / 2)) :
    ratchetPotential L a h (-L / 2) = 0 := by
  simp only [ratchetPotential_apply, ha.1.le, ↓reduceIte]; ring
/-- Boundary vanishing `V(L / 2) = 0` when `a ∈ (-L / 2, L / 2)`. -/
theorem ratchetPotential_right_endpoint {L a : ℝ} (h : ℝ) (ha : a ∈ Ioo (-L / 2) (L / 2)) :
    ratchetPotential L a h (L / 2) = 0 := by
  simp only [ratchetPotential_apply, not_le.mpr ha.2, ↓reduceIte]; ring
/-- Apex value `V(a) = h` when `a ∈ (-L / 2, L / 2)`. -/
theorem ratchetPotential_apex {L a : ℝ} (h : ℝ) (ha : a ∈ Ioo (-L / 2) (L / 2)) :
    ratchetPotential L a h a = h := by
  simp only [ratchetPotential_apply, le_refl, ↓reduceIte]
  rw [add_comm a (L / 2), div_mul_cancel₀ _ (by linarith [ha.1])]
/-- Inversion symmetry `V(-x; -a) = V(x; a)` (`main.tex:506`). -/
theorem ratchetPotential_symm {L a : ℝ} (h x : ℝ) (ha : a ∈ Ioo (-L / 2) (L / 2)) :
    ratchetPotential L (-a) h (-x) = ratchetPotential L a h x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · simp only [ratchetPotential_apply, hlt.le, ↓reduceIte, not_le.mpr (neg_lt_neg hlt)]; ring
  · have ha' : -x ∈ Ioo (-L / 2) (L / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    linarith [ratchetPotential_apex h ha', ratchetPotential_apex h ha]
  · simp only [ratchetPotential_apply, not_le.mpr hgt, ↓reduceIte, neg_le_neg hgt.le]; ring

/-- Global continuity of `ratchetPotential L a h` on `ℝ` when `a ∈ (-L / 2, L / 2)`. -/
theorem continuous_ratchetPotential {L a : ℝ} (h : ℝ) (ha : a ∈ Ioo (-L / 2) (L / 2)) :
    Continuous (ratchetPotential L a h) := by
  rw [ratchetPotential_def]
  refine Continuous.if_le (continuous_const.mul (continuous_id.add continuous_const))
    (continuous_const.mul (continuous_id.sub continuous_const)) continuous_id continuous_const
    fun x hx ↦ ?_
  subst hx
  have h1 : (h / (L / 2 + x)) * (x + L / 2) = h := by
    rw [add_comm x (L / 2), div_mul_cancel₀ _ (by linarith [ha.1])]
  have h2 : -(h / (L / 2 - x)) * (x - L / 2) = h := by
    rw [show x - L / 2 = -(L / 2 - x) by ring, mul_neg, neg_mul, neg_neg,
      div_mul_cancel₀ _ (by linarith [ha.2])]
  linarith

/-- Left-branch derivative `V'(x) = α = h / (L / 2 + a)` for `x < a`. -/
theorem hasDerivAt_ratchetPotential_left {L a : ℝ} (h : ℝ) {x : ℝ} (hx : x < a) :
    HasDerivAt (ratchetPotential L a h) (h / (L / 2 + a)) x :=
  (by simpa using ((hasDerivAt_id x).add_const (L / 2)).const_mul (h / (L / 2 + a)) :
      HasDerivAt (fun z ↦ (h / (L / 2 + a)) * (z + L / 2)) _ x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Iio_mem_nhds hx) fun z hz ↦ by
      simp [ratchetPotential_apply, (mem_Iio.mp hz).le])
/-- Left-branch derivative `deriv (ratchetPotential L a h) x = h / (L / 2 + a)` on `(-L / 2, a)`. -/
theorem deriv_ratchetPotential_left {L a : ℝ} (h : ℝ) {x : ℝ} (hx : x ∈ Ioo (-L / 2) a) :
    deriv (ratchetPotential L a h) x = h / (L / 2 + a) :=
  (hasDerivAt_ratchetPotential_left h hx.2).deriv
/-- Right-branch derivative `V'(x) = -β = -(h / (L / 2 - a))` for `a < x`. -/
theorem hasDerivAt_ratchetPotential_right {L a : ℝ} (h : ℝ) {x : ℝ} (hx : a < x) :
    HasDerivAt (ratchetPotential L a h) (-(h / (L / 2 - a))) x :=
  (by simpa using ((hasDerivAt_id x).sub_const (L / 2)).const_mul (-(h / (L / 2 - a))) :
      HasDerivAt (fun z ↦ -(h / (L / 2 - a)) * (z - L / 2)) _ x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz ↦ by
      simp [ratchetPotential_apply, not_le.mpr (mem_Ioi.mp hz)])
/-- Right-branch derivative `deriv (ratchetPotential L a h) x = -(h / (L / 2 - a))` on `(a, L / 2)`.
-/
theorem deriv_ratchetPotential_right {L a : ℝ} (h : ℝ) {x : ℝ} (hx : x ∈ Ioo a (L / 2)) :
    deriv (ratchetPotential L a h) x = -(h / (L / 2 - a)) :=
  (hasDerivAt_ratchetPotential_right h hx.1).deriv

/-- Symmetric two-state telegraph Markov generator `[[-r, r], [r, -r]]` on `Bool`. -/
def ratchetGenerator (r : ℝ) : Matrix Bool Bool ℝ := Matrix.of fun i j ↦ if i = j then -r else r
lemma ratchetGenerator_def :
    ratchetGenerator = fun r ↦ Matrix.of fun i j : Bool ↦ if i = j then -r else r := rfl
@[simp, grind =] lemma ratchetGenerator_apply (r : ℝ) (i j : Bool) :
    ratchetGenerator r i j = if i = j then -r else r := rfl
/-- For `0 ≤ r`, `ratchetGenerator r` is a Markov generator (`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_ratchetGenerator {r : ℝ} (hr : 0 ≤ r) :
    (ratchetGenerator r).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun i j hij ↦ by simp [ratchetGenerator_apply, hij, hr],
    fun i ↦ by cases i <;> simp [ratchetGenerator_apply]⟩
/-- For `r < 0`, `ratchetGenerator r` fails `Matrix.IsMarkovGenerator`. -/
theorem not_isMarkovGenerator_ratchetGenerator_of_neg {r : ℝ} (hr : r < 0) :
    ¬ (ratchetGenerator r).IsMarkovGenerator := fun h ↦ by
  have hoff := h.offDiag (show true ≠ false by decide)
  simp [ratchetGenerator_apply] at hoff; linarith

/-! ### 2. Characteristic Cubic Polynomials and Three Distinct Real Roots -/

/-- Characteristic cubic polynomial `P₁(k) = k³ - (α/D) k² - (2r/D) k + αr/D²` (`main.tex:572`). -/
def ratchetCharPoly1 (D r alpha k : ℝ) : ℝ :=
  k ^ 3 - (alpha / D) * k ^ 2 - (2 * r / D) * k + alpha * r / D ^ 2
lemma ratchetCharPoly1_def : ratchetCharPoly1 = fun D r alpha k ↦
    k ^ 3 - (alpha / D) * k ^ 2 - (2 * r / D) * k + alpha * r / D ^ 2 := rfl
@[simp, grind =] lemma ratchetCharPoly1_apply (D r alpha k : ℝ) : ratchetCharPoly1 D r alpha k =
    k ^ 3 - (alpha / D) * k ^ 2 - (2 * r / D) * k + alpha * r / D ^ 2 := rfl
/-- Characteristic cubic polynomial `P₂(k) = k³ + (β/D) k² - (2r/D) k - βr/D²` (`\label{eq:solE}`).
-/
def ratchetCharPoly2 (D r beta k : ℝ) : ℝ :=
  k ^ 3 + (beta / D) * k ^ 2 - (2 * r / D) * k - beta * r / D ^ 2
lemma ratchetCharPoly2_def : ratchetCharPoly2 = fun D r beta k ↦
    k ^ 3 + (beta / D) * k ^ 2 - (2 * r / D) * k - beta * r / D ^ 2 := rfl
@[simp, grind =] lemma ratchetCharPoly2_apply (D r beta k : ℝ) : ratchetCharPoly2 D r beta k =
    k ^ 3 + (beta / D) * k ^ 2 - (2 * r / D) * k - beta * r / D ^ 2 := rfl
/-- Symmetry relation `P₂(D, r, β, k) = P₁(D, r, -β, k)`. -/
theorem ratchetCharPoly2_eq_ratchetCharPoly1 (D r beta k : ℝ) :
    ratchetCharPoly2 D r beta k = ratchetCharPoly1 D r (-beta) k := by
  simp only [ratchetCharPoly1_apply, ratchetCharPoly2_apply]; ring
/-- Continuity of `ratchetCharPoly1 D r alpha`. -/
theorem continuous_ratchetCharPoly1 (D r alpha : ℝ) : Continuous (ratchetCharPoly1 D r alpha) := by
  rw [ratchetCharPoly1_def]
  exact (((continuous_pow 3).sub (continuous_const.mul (continuous_pow 2))).sub
    (continuous_const.mul continuous_id)).add continuous_const

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
/-- Exact evaluation and positivity `P₁(-√(r/D)) = (r/D)^(3/2) > 0` for `0 < D, 0 < r`. -/
theorem ratchetCharPoly1_neg_sqrt_pos {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (alpha : ℝ) :
    ratchetCharPoly1 D r alpha (-Real.sqrt (r / D)) = (r / D) ^ (3 / 2 : ℝ) ∧
      0 < ratchetCharPoly1 D r alpha (-Real.sqrt (r / D)) := by
  have hsq : Real.sqrt (r / D) ^ 2 = r / D := Real.sq_sqrt (div_nonneg hr.le hD.le)
  have hD0 : D ≠ 0 := hD.ne'
  have heq : ratchetCharPoly1 D r alpha (-Real.sqrt (r / D)) = (r / D) ^ (3 / 2 : ℝ) := by
    rw [ratchetCharPoly1_apply, rpow_three_halves_eq_mul_sqrt (div_pos hr hD),
      show (-Real.sqrt (r / D)) ^ 3 = -(Real.sqrt (r / D) ^ 2 * Real.sqrt (r / D)) by ring,
      show (-Real.sqrt (r / D)) ^ 2 = Real.sqrt (r / D) ^ 2 by ring, hsq]; field_simp; ring
  exact ⟨heq, heq ▸ by positivity⟩
/-- Exact evaluation and negativity `P₁(+√(r/D)) = -(r/D)^(3/2) < 0` for `0 < D, 0 < r`. -/
theorem ratchetCharPoly1_pos_sqrt_neg {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (alpha : ℝ) :
    ratchetCharPoly1 D r alpha (Real.sqrt (r / D)) = -((r / D) ^ (3 / 2 : ℝ)) ∧
      ratchetCharPoly1 D r alpha (Real.sqrt (r / D)) < 0 := by
  have hsq : Real.sqrt (r / D) ^ 2 = r / D := Real.sq_sqrt (div_nonneg hr.le hD.le)
  have hD0 : D ≠ 0 := hD.ne'
  have heq : ratchetCharPoly1 D r alpha (Real.sqrt (r / D)) = -((r / D) ^ (3 / 2 : ℝ)) := by
    rw [ratchetCharPoly1_apply, rpow_three_halves_eq_mul_sqrt (div_pos hr hD),
      show Real.sqrt (r / D) ^ 3 = Real.sqrt (r / D) ^ 2 * Real.sqrt (r / D) by ring, hsq]
    field_simp; ring
  exact ⟨heq, heq ▸ neg_neg_of_pos (by positivity)⟩
/-- Exact evaluation and positivity `P₂(-√(r/D)) = (r/D)^(3/2) > 0` for `0 < D, 0 < r`. -/
theorem ratchetCharPoly2_neg_sqrt_pos {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (beta : ℝ) :
    ratchetCharPoly2 D r beta (-Real.sqrt (r / D)) = (r / D) ^ (3 / 2 : ℝ) ∧
      0 < ratchetCharPoly2 D r beta (-Real.sqrt (r / D)) := by
  rw [ratchetCharPoly2_eq_ratchetCharPoly1]; exact ratchetCharPoly1_neg_sqrt_pos hD hr (-beta)
/-- Exact evaluation and negativity `P₂(+√(r/D)) = -(r/D)^(3/2) < 0` for `0 < D, 0 < r`. -/
theorem ratchetCharPoly2_pos_sqrt_neg {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (beta : ℝ) :
    ratchetCharPoly2 D r beta (Real.sqrt (r / D)) = -((r / D) ^ (3 / 2 : ℝ)) ∧
      ratchetCharPoly2 D r beta (Real.sqrt (r / D)) < 0 := by
  rw [ratchetCharPoly2_eq_ratchetCharPoly1]; exact ratchetCharPoly1_pos_sqrt_neg hD hr (-beta)

private lemma cubic_endpoint_signs (a₂ a₁ a₀ q : ℝ) (hq : 0 ≤ q) :
    let M : ℝ := |a₂| + |a₁| + |a₀| + q + 1
    q < M ∧ (-M) ^ 3 + a₂ * (-M) ^ 2 + a₁ * (-M) + a₀ < 0 ∧
      0 < M ^ 3 + a₂ * M ^ 2 + a₁ * M + a₀ := by
  intro M
  have hM_ge1 : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg a₂, abs_nonneg a₁, abs_nonneg a₀]
  have hM_pos : 0 < M := by positivity
  have hM_le_sq : M ≤ M ^ 2 := by nlinarith
  have h1_le_sq : 1 ≤ M ^ 2 := by nlinarith
  have hbound : |a₂| * M ^ 2 + |a₁| * M + |a₀| < M ^ 3 :=
    calc |a₂| * M ^ 2 + |a₁| * M + |a₀| ≤ (|a₂| + |a₁| + |a₀|) * M ^ 2 := by
            nlinarith [abs_nonneg a₁, abs_nonneg a₀]
      _ < M * M ^ 2 := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) (sq_pos_of_pos hM_pos)
      _ = M ^ 3 := by ring
  have htail (x : ℝ) (hx : |x| = M) : |a₂ * x ^ 2 + a₁ * x + a₀| < M ^ 3 := by
    have h1 : |a₂ * x ^ 2 + a₁ * x + a₀| ≤ |a₂ * x ^ 2| + |a₁ * x| + |a₀| :=
      (abs_add_le _ _).trans (by linarith [abs_add_le (a₂ * x ^ 2) (a₁ * x)])
    have h2 : |a₂ * x ^ 2| + |a₁ * x| + |a₀| = |a₂| * M ^ 2 + |a₁| * M + |a₀| := by
      rw [abs_mul, abs_mul, abs_pow, hx]
    linarith
  exact ⟨by dsimp [M]; linarith [abs_nonneg a₂, abs_nonneg a₁, abs_nonneg a₀],
    by linarith [(abs_lt.mp (htail (-M) (by rw [abs_neg, abs_of_pos hM_pos]))).2,
      show (-M) ^ 3 = -M ^ 3 by ring],
    by linarith [(abs_lt.mp (htail M (abs_of_pos hM_pos))).1]⟩

/-- Existence of three strictly ordered real roots `k₁ < -√(r/D) < k₂ < √(r/D) < k₃` of
`ratchetCharPoly1 D r alpha` (`main.tex:572`), all nonzero when `alpha ≠ 0`. -/
theorem exists_three_roots_ratchetCharPoly1 {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (alpha : ℝ) :
    ∃ k : Fin 3 → ℝ,
      k 0 < -Real.sqrt (r / D) ∧ -Real.sqrt (r / D) < k 1 ∧
        k 1 < Real.sqrt (r / D) ∧ Real.sqrt (r / D) < k 2 ∧
        (∀ i, ratchetCharPoly1 D r alpha (k i) = 0) ∧ (alpha ≠ 0 → ∀ i, k i ≠ 0) := by
  let q : ℝ := Real.sqrt (r / D)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (div_pos hr hD)
  obtain ⟨_, hnegM, hposM⟩ :=
    cubic_endpoint_signs (-(alpha / D)) (-(2 * r / D)) (alpha * r / D ^ 2) q hq_pos.le
  let M : ℝ := |-(alpha / D)| + |-(2 * r / D)| + |alpha * r / D ^ 2| + q + 1
  have hP_negM : ratchetCharPoly1 D r alpha (-M) < 0 := by rw [ratchetCharPoly1_apply]; linarith
  have hP_posM : 0 < ratchetCharPoly1 D r alpha M := by rw [ratchetCharPoly1_apply]; linarith
  have hP_negq := (ratchetCharPoly1_neg_sqrt_pos hD hr alpha).2
  have hP_posq := (ratchetCharPoly1_pos_sqrt_neg hD hr alpha).2
  have hcont : Continuous (ratchetCharPoly1 D r alpha) := continuous_ratchetCharPoly1 D r alpha
  obtain ⟨k₀, hk₀_m, hk₀_r⟩ := intermediate_value_Icc (by linarith : -M ≤ -q) hcont.continuousOn
    ⟨hP_negM.le, hP_negq.le⟩
  obtain ⟨k₁, hk₁_m, hk₁_r⟩ := intermediate_value_Icc' (by linarith : -q ≤ q) hcont.continuousOn
    ⟨hP_posq.le, hP_negq.le⟩
  obtain ⟨k₂, hk₂_m, hk₂_r⟩ := intermediate_value_Icc (by linarith : q ≤ M) hcont.continuousOn
    ⟨hP_posq.le, hP_posM.le⟩
  have hk₀_lt : k₀ < -q := lt_of_le_of_ne hk₀_m.2 fun h ↦ by rw [h] at hk₀_r; linarith
  have hk₁_gt : -q < k₁ := lt_of_le_of_ne hk₁_m.1 fun h ↦ by rw [← h] at hk₁_r; linarith
  have hk₁_lt : k₁ < q := lt_of_le_of_ne hk₁_m.2 fun h ↦ by rw [h] at hk₁_r; linarith
  have hk₂_gt : q < k₂ := lt_of_le_of_ne hk₂_m.1 fun h ↦ by rw [← h] at hk₂_r; linarith
  refine ⟨![k₀, k₁, k₂], hk₀_lt, hk₁_gt, hk₁_lt, hk₂_gt,
    fun i ↦ by fin_cases i <;> assumption, fun ha0 i ↦ ?_⟩
  fin_cases i <;> dsimp
  · linarith
  · intro hk10; have h0 : ratchetCharPoly1 D r alpha 0 = alpha * r / D ^ 2 := by
      simp [ratchetCharPoly1_apply]
    rw [hk10, h0] at hk₁_r
    exact absurd hk₁_r (div_ne_zero (mul_ne_zero ha0 hr.ne') (pow_ne_zero 2 hD.ne'))
  · linarith

/-- Existence of three strictly ordered real roots of `ratchetCharPoly2 D r beta`
(`\label{eq:solE}`), all nonzero when `beta ≠ 0`. -/
theorem exists_three_roots_ratchetCharPoly2 {D r : ℝ} (hD : 0 < D) (hr : 0 < r) (beta : ℝ) :
    ∃ kt : Fin 3 → ℝ,
      kt 0 < -Real.sqrt (r / D) ∧ -Real.sqrt (r / D) < kt 1 ∧
        kt 1 < Real.sqrt (r / D) ∧ Real.sqrt (r / D) < kt 2 ∧
        (∀ i, ratchetCharPoly2 D r beta (kt i) = 0) ∧ (beta ≠ 0 → ∀ i, kt i ≠ 0) := by
  obtain ⟨k, h0, h1, h2, h3, hroot, hnz⟩ := exists_three_roots_ratchetCharPoly1 hD hr (-beta)
  exact ⟨k, h0, h1, h2, h3, fun i ↦ by rw [ratchetCharPoly2_eq_ratchetCharPoly1]; exact hroot i,
    fun hb ↦ hnz (neg_ne_zero.mpr hb)⟩

/-! ### 3. General Mode Solutions and Coupled Backward Kolmogorov ODEs -/

/-- Left-region sum mode `\rho^{(1)}_{y_1}(x)` (`\label{eq:ratchet_rho_1}`). -/
def ratchetRho1 (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  c0 + ∑ i : Fin 3, c i * Real.exp (k i * x)
lemma ratchetRho1_def :
    ratchetRho1 = fun k c0 c x ↦ c0 + ∑ i : Fin 3, c i * Real.exp (k i * x) := rfl
@[simp, grind =] lemma ratchetRho1_apply (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ) (x : ℝ) :
    ratchetRho1 k c0 c x = c0 + ∑ i : Fin 3, c i * Real.exp (k i * x) := rfl
/-- Left-region difference mode `\sigma^{(1)}_{y_1}(x)` (`\label{eq:ratchet_sigma_1}`). -/
def ratchetSigma1 (D alpha : ℝ) (k : Fin 3 → ℝ) (c : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 3, c i * (2 * D * k i / alpha - 1) * Real.exp (k i * x)
lemma ratchetSigma1_def : ratchetSigma1 =
    fun D alpha k c x ↦ ∑ i : Fin 3, c i * (2 * D * k i / alpha - 1) * Real.exp (k i * x) := rfl
@[simp, grind =] lemma ratchetSigma1_apply (D alpha : ℝ) (k : Fin 3 → ℝ) (c : Fin 3 → ℝ) (x : ℝ) :
    ratchetSigma1 D alpha k c x =
      ∑ i : Fin 3, c i * (2 * D * k i / alpha - 1) * Real.exp (k i * x) := rfl
/-- Left-region joint splitting mode `\pi^{(1)}_{y_1}(x, y_0)` (`\label{eq:solutionpi}`). -/
def ratchetPi1 (D alpha : ℝ) (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ) (x : ℝ) (y₀ : Bool) : ℝ :=
  match y₀ with
  | true => c0 / 2 + ∑ i : Fin 3, (D * k i * c i / alpha) * Real.exp (k i * x)
  | false => c0 / 2 + ∑ i : Fin 3, c i * (1 - D * k i / alpha) * Real.exp (k i * x)
lemma ratchetPi1_def : ratchetPi1 = fun D alpha k c0 c x y₀ ↦ match y₀ with
    | true => c0 / 2 + ∑ i : Fin 3, (D * k i * c i / alpha) * Real.exp (k i * x)
    | false => c0 / 2 + ∑ i : Fin 3, c i * (1 - D * k i / alpha) * Real.exp (k i * x) := rfl
@[simp, grind =] lemma ratchetPi1_apply (D alpha : ℝ) (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ)
    (x : ℝ) (y₀ : Bool) : ratchetPi1 D alpha k c0 c x y₀ = match y₀ with
      | true => c0 / 2 + ∑ i : Fin 3, (D * k i * c i / alpha) * Real.exp (k i * x)
      | false => c0 / 2 + ∑ i : Fin 3, c i * (1 - D * k i / alpha) * Real.exp (k i * x) := rfl
/-- Right-region sum mode `\rho^{(2)}_{y_1}(x)` (repaired `\label{eq:solutionsigmarho}`). -/
def ratchetRho2 (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  d0 + ∑ i : Fin 3, d i * Real.exp (kt i * x)
lemma ratchetRho2_def :
    ratchetRho2 = fun kt d0 d x ↦ d0 + ∑ i : Fin 3, d i * Real.exp (kt i * x) := rfl
@[simp, grind =] lemma ratchetRho2_apply (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ) (x : ℝ) :
    ratchetRho2 kt d0 d x = d0 + ∑ i : Fin 3, d i * Real.exp (kt i * x) := rfl
/-- Right-region difference mode `\sigma^{(2)}_{y_1}(x)` (repaired
`\label{eq:solutionsigmarho}`). -/
def ratchetSigma2 (D beta : ℝ) (kt : Fin 3 → ℝ) (d : Fin 3 → ℝ) (x : ℝ) : ℝ :=
  -∑ i : Fin 3, d i * (2 * D * kt i / beta + 1) * Real.exp (kt i * x)
lemma ratchetSigma2_def : ratchetSigma2 =
    fun D beta kt d x ↦ -∑ i : Fin 3, d i * (2 * D * kt i / beta + 1) * Real.exp (kt i * x) := rfl
@[simp, grind =] lemma ratchetSigma2_apply (D beta : ℝ) (kt : Fin 3 → ℝ) (d : Fin 3 → ℝ) (x : ℝ) :
    ratchetSigma2 D beta kt d x =
      -∑ i : Fin 3, d i * (2 * D * kt i / beta + 1) * Real.exp (kt i * x) := rfl
/-- Right-region joint splitting mode `\pi^{(2)}_{y_1}(x, y_0)` (repaired `\label{eq:solutionpi}`).
-/
def ratchetPi2 (D beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ) (x : ℝ) (y₀ : Bool) : ℝ :=
  match y₀ with
  | true => d0 / 2 - ∑ i : Fin 3, (D * kt i * d i / beta) * Real.exp (kt i * x)
  | false => d0 / 2 + ∑ i : Fin 3, d i * (D * kt i / beta + 1) * Real.exp (kt i * x)
lemma ratchetPi2_def : ratchetPi2 = fun D beta kt d0 d x y₀ ↦ match y₀ with
    | true => d0 / 2 - ∑ i : Fin 3, (D * kt i * d i / beta) * Real.exp (kt i * x)
    | false => d0 / 2 + ∑ i : Fin 3, d i * (D * kt i / beta + 1) * Real.exp (kt i * x) := rfl
@[simp, grind =] lemma ratchetPi2_apply (D beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ)
    (x : ℝ) (y₀ : Bool) : ratchetPi2 D beta kt d0 d x y₀ = match y₀ with
      | true => d0 / 2 - ∑ i : Fin 3, (D * kt i * d i / beta) * Real.exp (kt i * x)
      | false => d0 / 2 + ∑ i : Fin 3, d i * (D * kt i / beta + 1) * Real.exp (kt i * x) := rfl

lemma ratchetSigma2_eq_ratchetSigma1 (D beta : ℝ) (kt d : Fin 3 → ℝ) (x : ℝ) :
    ratchetSigma2 D beta kt d x = ratchetSigma1 D (-beta) kt d x := by
  simp only [ratchetSigma2_apply, ratchetSigma1_apply, Fin.sum_univ_three]; ring
lemma ratchetPi2_eq_ratchetPi1 (D beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ)
    (x : ℝ) (y₀ : Bool) : ratchetPi2 D beta kt d0 d x y₀ = ratchetPi1 D (-beta) kt d0 d x y₀ := by
  cases y₀ <;> simp only [ratchetPi2_apply, ratchetPi1_apply, Fin.sum_univ_three] <;> ring
/-- Sum recovery `\pi^{(1)}_{y_1}(x, 1) + \pi^{(1)}_{y_1}(x, 0) = \rho^{(1)}_{y_1}(x)`. -/
theorem ratchetPi1_true_add_false (D alpha : ℝ) (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ)
    (x : ℝ) : ratchetPi1 D alpha k c0 c x true + ratchetPi1 D alpha k c0 c x false =
      ratchetRho1 k c0 c x := by
  simp only [ratchetPi1_apply, ratchetRho1_apply, Fin.sum_univ_three]; ring
/-- Sum recovery `\pi^{(2)}_{y_1}(x, 1) + \pi^{(2)}_{y_1}(x, 0) = \rho^{(2)}_{y_1}(x)`. -/
theorem ratchetPi2_true_add_false (D beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ)
    (x : ℝ) : ratchetPi2 D beta kt d0 d x true + ratchetPi2 D beta kt d0 d x false =
      ratchetRho2 kt d0 d x := by
  rw [ratchetPi2_eq_ratchetPi1, ratchetPi2_eq_ratchetPi1, ratchetPi1_true_add_false]
  simp only [ratchetRho2_apply, ratchetRho1_apply]

private lemma hasDerivAt_exp_mul (c x : ℝ) :
    HasDerivAt (fun z ↦ Real.exp (c * z)) (c * Real.exp (c * x)) x :=
  (((hasDerivAt_id x).const_mul c).congr_deriv (mul_one c)).exp.congr_deriv (by dsimp [id]; ring)
private lemma sum_exp_derivs (a0 : ℝ) (a k : Fin 3 → ℝ) :
    ContDiff ℝ 2 (fun x ↦ a0 + ∑ i : Fin 3, a i * Real.exp (k i * x)) ∧
    (∀ x, deriv (fun z ↦ a0 + ∑ i : Fin 3, a i * Real.exp (k i * z)) x =
      ∑ i : Fin 3, (a i * k i) * Real.exp (k i * x)) ∧
    (∀ x, deriv (deriv (fun z ↦ a0 + ∑ i : Fin 3, a i * Real.exp (k i * z))) x =
      ∑ i : Fin 3, (a i * k i ^ 2) * Real.exp (k i * x)) ∧
    (∀ x, deriv (deriv (deriv (fun z ↦ a0 + ∑ i : Fin 3, a i * Real.exp (k i * z)))) x =
      ∑ i : Fin 3, (a i * k i ^ 3) * Real.exp (k i * x)) := by
  have hd : ∀ (b : ℝ) (c : Fin 3 → ℝ) (x : ℝ),
      HasDerivAt (fun z ↦ b + ∑ i : Fin 3, c i * Real.exp (k i * z))
        (∑ i : Fin 3, (c i * k i) * Real.exp (k i * x)) x := fun b c x ↦ by
    have hs0 : HasDerivAt (fun z ↦ ∑ i : Fin 3, c i * Real.exp (k i * z))
        (∑ i : Fin 3, c i * (k i * Real.exp (k i * x))) x :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_exp_mul (k i) x).const_mul (c i)
    have hs : HasDerivAt (fun z ↦ ∑ i : Fin 3, c i * Real.exp (k i * z))
        (∑ i : Fin 3, (c i * k i) * Real.exp (k i * x)) x :=
      hs0.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by ring)
    simpa using hs.const_add b
  have hd1 : deriv (fun z ↦ a0 + ∑ i : Fin 3, a i * Real.exp (k i * z)) =
      fun x ↦ ∑ i : Fin 3, (a i * k i) * Real.exp (k i * x) := funext fun x ↦ (hd a0 a x).deriv
  have hd2 : deriv (deriv (fun z ↦ a0 + ∑ i : Fin 3, a i * Real.exp (k i * z))) =
      fun x ↦ ∑ i : Fin 3, (a i * k i ^ 2) * Real.exp (k i * x) := funext fun x ↦ by
    rw [hd1]; simpa using (hd 0 (fun i ↦ a i * k i) x).deriv.trans
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  refine ⟨contDiff_const.add (ContDiff.sum fun _ _ ↦
      contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)),
    fun x ↦ congrFun hd1 x, fun x ↦ congrFun hd2 x, fun x ↦ ?_⟩
  rw [hd2]; simpa using (hd 0 (fun i ↦ a i * k i ^ 2) x).deriv.trans
    (Finset.sum_congr rfl fun i _ ↦ by ring)
/-- Smoothness (`C^2`) of `ratchetPi1` on `ℝ`. -/
theorem contDiff_ratchetPi1 (D alpha : ℝ) (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ) (y₀ : Bool) :
    ContDiff ℝ 2 (fun x ↦ ratchetPi1 D alpha k c0 c x y₀) := by
  cases y₀
  · simpa [ratchetPi1_apply] using
      (sum_exp_derivs (c0 / 2) (fun i ↦ c i * (1 - D * k i / alpha)) k).1
  · simpa [ratchetPi1_apply] using (sum_exp_derivs (c0 / 2) (fun i ↦ D * k i * c i / alpha) k).1
/-- Smoothness (`C^2`) of `ratchetPi2` on `ℝ`. -/
theorem contDiff_ratchetPi2 (D beta : ℝ) (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ) (y₀ : Bool) :
    ContDiff ℝ 2 (fun x ↦ ratchetPi2 D beta kt d0 d x y₀) := by
  simpa only [ratchetPi2_eq_ratchetPi1] using contDiff_ratchetPi1 D (-beta) kt d0 d y₀
private lemma ratchetSigma1_eq (D alpha : ℝ) (k c : Fin 3 → ℝ) :
    ratchetSigma1 D alpha k c =
      fun z ↦ 0 + ∑ i : Fin 3, (c i * (2 * D * k i / alpha - 1)) * Real.exp (k i * z) :=
  funext fun z ↦ by simp [ratchetSigma1_apply]

/-- Integrated relation `\eqref{eq:fixingsigma}`. -/
theorem ratchetRho1_ode_fixingsigma {D alpha : ℝ} (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ)
    (x : ℝ) (hD : D ≠ 0) (ha : alpha ≠ 0) :
    deriv (ratchetRho1 k c0 c) x =
      (alpha / (2 * D)) * (ratchetRho1 k c0 c x + ratchetSigma1 D alpha k c x - c0) := by
  rw [ratchetRho1_def, (sum_exp_derivs c0 c k).2.1 x, ratchetSigma1_apply]
  simp only [Fin.sum_univ_three]; field_simp; ring
/-- Sum ODE `\eqref{eq:rhoandsigmaa}`: `\rho'' - (\alpha/(2D))\rho' - (\alpha/(2D))\sigma' = 0`. -/
theorem ratchetRho1_sigma1_ode_a {D alpha : ℝ} (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ)
    (x : ℝ) (hD : D ≠ 0) (ha : alpha ≠ 0) :
    deriv (deriv (ratchetRho1 k c0 c)) x - (alpha / (2 * D)) * deriv (ratchetRho1 k c0 c) x -
      (alpha / (2 * D)) * deriv (ratchetSigma1 D alpha k c) x = 0 := by
  rw [ratchetRho1_def, (sum_exp_derivs c0 c k).2.2.1 x, (sum_exp_derivs c0 c k).2.1 x,
    ratchetSigma1_eq D alpha k c, (sum_exp_derivs 0 _ k).2.1 x]
  simp only [Fin.sum_univ_three]; field_simp; ring
/-- Difference ODE `\eqref{eq:rhoandsigmab}` for `(\rho^{(1)}, \sigma^{(1)})`. -/
theorem ratchetRho1_sigma1_ode_b {D r alpha : ℝ} (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ)
    (x : ℝ) (hD : D ≠ 0) (ha : alpha ≠ 0) (hk : ∀ i, ratchetCharPoly1 D r alpha (k i) = 0) :
    deriv (deriv (ratchetSigma1 D alpha k c)) x -
      (alpha / (2 * D)) * deriv (ratchetRho1 k c0 c) x -
      (alpha / (2 * D)) * deriv (ratchetSigma1 D alpha k c) x -
      (2 * r / D) * ratchetSigma1 D alpha k c x = 0 := by
  let a := fun i ↦ c i * (2 * D * k i / alpha - 1)
  have hd2 : deriv (deriv (ratchetSigma1 D alpha k c)) x =
      ∑ i : Fin 3, (a i * k i ^ 2) * Real.exp (k i * x) := by
    rw [ratchetSigma1_eq D alpha k c]; exact (sum_exp_derivs 0 a k).2.2.1 x
  have hd1 : deriv (ratchetSigma1 D alpha k c) x =
      ∑ i : Fin 3, (a i * k i) * Real.exp (k i * x) := by
    rw [ratchetSigma1_eq D alpha k c]; exact (sum_exp_derivs 0 a k).2.1 x
  rw [hd2, hd1, ratchetRho1_def, (sum_exp_derivs c0 c k).2.1 x, ratchetSigma1_apply,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc := hk i; simp only [ratchetCharPoly1_apply] at hc
  rw [show a i * k i ^ 2 * Real.exp (k i * x) - alpha / (2 * D) * (c i * k i * Real.exp (k i * x)) -
      alpha / (2 * D) * (a i * k i * Real.exp (k i * x)) - 2 * r / D * (a i * Real.exp (k i * x)) =
      (2 * D / alpha) * c i * Real.exp (k i * x) *
        (k i ^ 3 - (alpha / D) * k i ^ 2 - (2 * r / D) * k i + alpha * r / D ^ 2) by
    dsimp [a]; field_simp; ring, hc, mul_zero]
/-- Repaired third-order ODE `\eqref{eq:solS}` (noting `main.tex:565` prints `2 r / D^2` whereas
the derivation and characteristic equation use `2 r / D`). -/
theorem ratchetRho1_third_ode {D r alpha : ℝ} (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ) (x : ℝ)
    (hk : ∀ i, ratchetCharPoly1 D r alpha (k i) = 0) :
    deriv (deriv (deriv (ratchetRho1 k c0 c))) x -
      (alpha / D) * deriv (deriv (ratchetRho1 k c0 c)) x -
      (2 * r / D) * deriv (ratchetRho1 k c0 c) x +
      (alpha * r / D ^ 2) * ratchetRho1 k c0 c x = (alpha * r / D ^ 2) * c0 := by
  rw [ratchetRho1_def, (sum_exp_derivs c0 c k).2.2.2 x, (sum_exp_derivs c0 c k).2.2.1 x,
    (sum_exp_derivs c0 c k).2.1 x, mul_add]
  have hid : ∀ i : Fin 3, (c i * k i ^ 3) * Real.exp (k i * x) -
      (alpha / D) * ((c i * k i ^ 2) * Real.exp (k i * x)) -
      (2 * r / D) * ((c i * k i) * Real.exp (k i * x)) +
      (alpha * r / D ^ 2) * (c i * Real.exp (k i * x)) =
      c i * Real.exp (k i * x) * ratchetCharPoly1 D r alpha (k i) := fun i ↦ by
    simp only [ratchetCharPoly1_apply]; ring
  rw [show ∑ i, (c i * k i ^ 3) * Real.exp (k i * x) -
      (alpha / D) * ∑ i, (c i * k i ^ 2) * Real.exp (k i * x) -
      (2 * r / D) * ∑ i, (c i * k i) * Real.exp (k i * x) +
      ((alpha * r / D ^ 2) * c0 + (alpha * r / D ^ 2) * ∑ i, c i * Real.exp (k i * x)) =
      (alpha * r / D ^ 2) * c0 + ∑ i : Fin 3, (c i * Real.exp (k i * x)) *
        ratchetCharPoly1 D r alpha (k i) by
    simp_rw [← hid, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring]
  simp only [hk, mul_zero, Finset.sum_const_zero, add_zero]
/-- Repaired third-order ODE `\eqref{eq:solS}` for the right-region branch `\rho^{(2)}_{y_1}`. -/
theorem ratchetRho2_third_ode {D r beta : ℝ} (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ) (x : ℝ)
    (hkt : ∀ i, ratchetCharPoly2 D r beta (kt i) = 0) :
    deriv (deriv (deriv (ratchetRho2 kt d0 d))) x +
      (beta / D) * deriv (deriv (ratchetRho2 kt d0 d)) x -
      (2 * r / D) * deriv (ratchetRho2 kt d0 d) x -
      (beta * r / D ^ 2) * ratchetRho2 kt d0 d x = -(beta * r / D ^ 2) * d0 := by
  have h1 := ratchetRho1_third_ode (D := D) (r := r) (alpha := -beta) kt d0 d x
    (fun i ↦ by rw [← ratchetCharPoly2_eq_ratchetCharPoly1]; exact hkt i)
  rw [show ratchetRho2 kt d0 d = ratchetRho1 kt d0 d from rfl]; linear_combination h1
/-- Left-region coupled backward Kolmogorov ODEs (`\eqref{eq:couped_pm_ratchet}`, region 1). -/
theorem ratchetPi1_ode {D r alpha : ℝ} (k : Fin 3 → ℝ) (c0 : ℝ) (c : Fin 3 → ℝ) (x : ℝ)
    (y₀ : Bool) (hD : D ≠ 0) (ha : alpha ≠ 0) (hk : ∀ i, ratchetCharPoly1 D r alpha (k i) = 0) :
    D * deriv (deriv (fun z ↦ ratchetPi1 D alpha k c0 c z y₀)) x +
      (if y₀ then -alpha else 0) * deriv (fun z ↦ ratchetPi1 D alpha k c0 c z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetPi1 D alpha k c0 c x y' = 0 := by
  have hfnT : (fun z ↦ ratchetPi1 D alpha k c0 c z true) =
      fun z ↦ c0 / 2 + ∑ i : Fin 3, (D * k i * c i / alpha) * Real.exp (k i * z) := rfl
  have hfnF : (fun z ↦ ratchetPi1 D alpha k c0 c z false) =
      fun z ↦ c0 / 2 + ∑ i : Fin 3, c i * (1 - D * k i / alpha) * Real.exp (k i * z) := rfl
  cases y₀
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero, sum_bool, ratchetGenerator_apply]
    rw [hfnF, (sum_exp_derivs _ _ k).2.2.1 x]; simp only [ratchetPi1_apply]
    rw [show r * (c0 / 2 + ∑ i, (D * k i * c i / alpha) * Real.exp (k i * x)) +
        -r * (c0 / 2 + ∑ i, c i * (1 - D * k i / alpha) * Real.exp (k i * x)) =
        ∑ i : Fin 3, (r * (D * k i * c i / alpha) - r * (c i * (1 - D * k i / alpha))) *
          Real.exp (k i * x) by
      simp_rw [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc := hk i; simp only [ratchetCharPoly1_apply] at hc
    rw [show D * (c i * (1 - D * k i / alpha) * k i ^ 2 * Real.exp (k i * x)) +
        (r * (D * k i * c i / alpha) - r * (c i * (1 - D * k i / alpha))) * Real.exp (k i * x) =
        -(D ^ 2 / alpha) * c i * Real.exp (k i * x) *
          (k i ^ 3 - alpha / D * k i ^ 2 - 2 * r / D * k i + alpha * r / D ^ 2) by
      field_simp; ring, hc, mul_zero]
  · simp only [↓reduceIte, sum_bool, ratchetGenerator_apply, reduceCtorEq]
    rw [hfnT, (sum_exp_derivs _ _ k).2.1 x, (sum_exp_derivs _ _ k).2.2.1 x]
    simp only [ratchetPi1_apply]
    rw [show -r * (c0 / 2 + ∑ i, (D * k i * c i / alpha) * Real.exp (k i * x)) +
        r * (c0 / 2 + ∑ i, c i * (1 - D * k i / alpha) * Real.exp (k i * x)) =
        ∑ i : Fin 3, (-r * (D * k i * c i / alpha) + r * (c i * (1 - D * k i / alpha))) *
          Real.exp (k i * x) by
      simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]; ring,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hc := hk i; simp only [ratchetCharPoly1_apply] at hc
    rw [show D * ((D * k i * c i / alpha) * k i ^ 2 * Real.exp (k i * x)) +
        -alpha * ((D * k i * c i / alpha) * k i * Real.exp (k i * x)) +
        (-r * (D * k i * c i / alpha) + r * (c i * (1 - D * k i / alpha))) * Real.exp (k i * x) =
        (D ^ 2 / alpha) * c i * Real.exp (k i * x) *
          (k i ^ 3 - alpha / D * k i ^ 2 - 2 * r / D * k i + alpha * r / D ^ 2) by
      field_simp; ring, hc, mul_zero]
/-- Right-region coupled backward Kolmogorov ODEs (`\eqref{eq:couped_pm_ratchet}`, region 2). -/
theorem ratchetPi2_ode {D r beta : ℝ} (kt : Fin 3 → ℝ) (d0 : ℝ) (d : Fin 3 → ℝ) (x : ℝ)
    (y₀ : Bool) (hD : D ≠ 0) (hb : beta ≠ 0) (hkt : ∀ i, ratchetCharPoly2 D r beta (kt i) = 0) :
    D * deriv (deriv (fun z ↦ ratchetPi2 D beta kt d0 d z y₀)) x +
      (if y₀ then beta else 0) * deriv (fun z ↦ ratchetPi2 D beta kt d0 d z y₀) x +
      ∑ y', ratchetGenerator r y₀ y' * ratchetPi2 D beta kt d0 d x y' = 0 := by
  have h1 := ratchetPi1_ode (D := D) (r := r) (alpha := -beta) kt d0 d x y₀ hD
    (neg_ne_zero.mpr hb) (fun i ↦ by rw [← ratchetCharPoly2_eq_ratchetCharPoly1]; exact hkt i)
  simpa only [ratchetPi2_eq_ratchetPi1, neg_neg] using h1


end Papers.arxiv_2508_07386

end
