module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mao Shi, "Counterexamples to a Conjecture
   on First Derivative Bounds of Rational Bézier Curves", arXiv:2510.17300,
   https://arxiv.org/abs/2510.17300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17300.Defs
public import PaperLib.NumericalAnalysis.Approximation.ControlPolygon
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Explicit First-Derivative Representation and Degree-Elevation Convergence Bounds

Formalizes Section 3.1 and Section 3.2 (through Theorem 3) of Mao Shi, *"Counterexamples to a
Conjecture on First Derivative Bounds of Rational Bézier Curves"* (`arXiv:2510.17300v1`):

1. **Theorem 1 (`thm:derivative_explicit`, eq. `eq:derivative_rep`)**: Expresses the first
   derivative `r'(t)` of a positive-weight degree-`n` rational Bézier curve in `ℝ^d` (`0 < n`) as
   a degree-`2n` rational Bézier curve with denominator weights `ω^{[1]}_{i,2n}` and tangent
   control vectors `Q^{[1]}_{i,2n} = (n / ω^{[1]}_{i,2n}) R̂^{[1]}_{i,2n}`.
2. **Lemma 1 (`lem:elevation`, eq. `eq:elevated`)**: Extends the explicit representation to
   arbitrary degree elevation order `e ≥ 0` in degree `2n + e`.
3. **Lemma 2 (`eq:fundamental`)**: Proves the weighted vector ratio norm inequality
   `‖(∑ b_k c_k)⁻¹ • ∑ c_k • a_k‖ ≤ max_k ‖a_k‖ / b_k` for `b_k > 0`, `c_k > 0`.
4. **Theorem 2 (`thm:bound`, eq. `eq:bound`)**: Establishes the computable degree-elevation upper
   bound `‖r'(t)‖ ≤ degreeElevationUpperBound e w r` for every `e ≥ 0` and `t ∈ [0, 1]`, bounds
   `sup_{t ∈ [0, 1]} ‖r'(t)‖`, and proves convergence as `e → ∞`.
5. **Theorem 3**: Proves the quantitative `O(1 / (2n + e))` convergence rate of
   `degreeElevationUpperBound e w r - sup_{t ∈ [0, 1]} ‖r'(t)‖` as `e → ∞` via the
   Nairn--Peters--Lutterkort rational control-polygon approximation bound.

## Main declarations

* `Papers.«arxiv-2510.17300».rationalBezierDenom_sq_eq`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierNumer_mul_denom_sub`,
  `Papers.«arxiv-2510.17300».bezierEval_derivElevCtrl_eq`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_elev_ratio`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_final_ratio`: Theorem 1 explicit
  degree-`2n` rational Bézier representation of `r'(t)`.
* `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_elevated`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_elevated_final`: Lemma 1 degree-elevated
  representation of `r'(t)` in degree `2n + e`.
* `Papers.«arxiv-2510.17300».norm_weighted_sum_div_le_max`: Lemma 2 weighted vector ratio bound.
* `Papers.«arxiv-2510.17300».norm_deriv_le_degreeElevationUpperBound`,
  `Papers.«arxiv-2510.17300».sSup_norm_deriv_le_degreeElevationUpperBound`,
  `Papers.«arxiv-2510.17300».exists_degreeElevationUpperBound_sub_sSup_le`,
  `Papers.«arxiv-2510.17300».tendsto_degreeElevationUpperBound`: Theorem 2 pointwise and supremum
  upper bounds and convergence as `e → ∞`.
* `Papers.«arxiv-2510.17300».degreeElevationUpperBound_rate_isBigO`: Theorem 3 `O(1 / (2n + e))`
  convergence rate.

## Source correspondence

`Zhengshigao.tex` (`arXiv:2510.17300v1`):
* Theorem 1 (`\label{thm:derivative_explicit}`, `\label{eq:derivative_rep}`, lines 196--240):
  `Papers.«arxiv-2510.17300».rationalBezierDenom_sq_eq`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierNumer_mul_denom_sub`,
  `Papers.«arxiv-2510.17300».bezierEval_derivElevCtrl_eq`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_elev_ratio`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_final_ratio`.
* Lemma 1 (`\label{lem:elevation}`, `\label{eq:elevated}`, lines 250--271):
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_elevated`,
  `Papers.«arxiv-2510.17300».deriv_rationalBezierEval_eq_elevated_final`.
* Lemma 2 (`\label{eq:fundamental}`, lines 273--285):
  `Papers.«arxiv-2510.17300».norm_weighted_sum_div_le_max`.
* Theorem 2 (`\label{thm:bound}`, `\label{eq:bound}`, lines 288--312):
  `Papers.«arxiv-2510.17300».norm_deriv_le_degreeElevationUpperBound`,
  `Papers.«arxiv-2510.17300».sSup_norm_deriv_le_degreeElevationUpperBound`,
  `Papers.«arxiv-2510.17300».exists_degreeElevationUpperBound_sub_sSup_le`,
  `Papers.«arxiv-2510.17300».tendsto_degreeElevationUpperBound`.
* Theorem 3 (lines 325--330):
  `Papers.«arxiv-2510.17300».degreeElevationUpperBound_rate_isBigO`.
-/

public section

namespace Papers.arxiv_2510_17300

/-! ### Combinatorial Summation and Differentiation Helpers -/

private lemma sum_range_add_diag {M : Type*} [AddCommMonoid M]
    (m n : ℕ) (f : ℕ → ℕ → M) :
    (∑ h ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1), f h k) =
      ∑ j ∈ Finset.range (m + n + 1),
        ∑ h ∈ Finset.Icc (j - n) (min m j), f h (j - h) := by
  rw [← Finset.sum_sigma (Finset.range (m + 1)) (fun _ ↦ Finset.range (n + 1))
      (fun p : Σ _ : ℕ, ℕ ↦ f p.1 p.2),
    ← Finset.sum_sigma (Finset.range (m + n + 1))
      (fun j ↦ Finset.Icc (j - n) (min m j)) (fun q : Σ _ : ℕ, ℕ ↦ f q.2 (q.1 - q.2))]
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.2, q.1 - q.2⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hp1 hp2
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
    dsimp only
    exact ⟨by omega, by omega, by omega⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    rw [Finset.mem_range, Nat.lt_succ_iff] at hq1
    rcases Finset.mem_Icc.mp hq2 with ⟨hq2a, hq2b⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
    dsimp only
    exact ⟨by omega, by omega⟩
  · rintro ⟨a, b⟩ _
    simp
  · rintro ⟨s, h⟩ hq
    rcases Finset.mem_sigma.mp hq with ⟨_, hq2⟩
    simp only [Finset.mem_Icc] at hq2
    dsimp only
    simp
    omega
  · intro p _
    dsimp only
    rw [Nat.add_sub_cancel_left]

private lemma sum_deriv_bezierBasis_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 0 < n) (a : Fin (n + 1) → E) (t : ℝ) :
    (∑ i : Fin (n + 1),
      ((n : ℝ) * ((if 0 < (i : ℕ) then
          NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
        NumericalAnalysis.bezierBasis (n - 1) i t)) • a i) =
      (n : ℝ) • ∑ h : Fin n,
        NumericalAnalysis.bezierBasis (n - 1) h t • (a h.succ - a h.castSucc) := by
  have h1 :
      (∑ i : Fin (n + 1),
        ((n : ℝ) * ((if 0 < (i : ℕ) then
            NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
          NumericalAnalysis.bezierBasis (n - 1) i t)) • a i) =
      (n : ℝ) •
        ((∑ i : Fin (n + 1),
            (if 0 < (i : ℕ) then
              NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) • a i) -
          (∑ i : Fin (n + 1),
            NumericalAnalysis.bezierBasis (n - 1) i t • a i)) := by
    symm
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul, sub_smul]
  have hleft :
      (∑ i : Fin (n + 1),
        (if 0 < (i : ℕ) then
          NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) • a i) =
      ∑ h : Fin n, NumericalAnalysis.bezierBasis (n - 1) h t • a h.succ := by
    rw [Fin.sum_univ_succ]
    simp
  have hright :
      (∑ i : Fin (n + 1), NumericalAnalysis.bezierBasis (n - 1) i t • a i) =
      ∑ h : Fin n, NumericalAnalysis.bezierBasis (n - 1) h t • a h.castSucc := by
    rw [Fin.sum_univ_castSucc, Fin.val_last,
      NumericalAnalysis.bezierBasis_eq_zero_of_lt (by omega : n - 1 < n) t,
      zero_smul, add_zero]
    rfl
  rw [h1, hleft, hright, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← smul_sub]

private lemma bezierEval_congr_deg {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (b₁ : Fin (m₁ + 1) → E) (b₂ : Fin (m₂ + 1) → E)
    (hb : ∀ i : Fin (m₁ + 1), b₁ i = b₂ ⟨(i : ℕ), by omega⟩) (t : ℝ) :
    NumericalAnalysis.bezierEval m₁ b₁ t = NumericalAnalysis.bezierEval m₂ b₂ t := by
  subst hm
  congr 1
  ext i
  exact hb i

/-! ### Theorem 1: Explicit Degree-`2n` Derivative Representation -/

/-- Expansion of the squared denominator polynomial `ω(t)^2` in the degree-`2n` Bernstein basis
with weights `ω^{[1]}_{i,2n}` (`Zhengshigao.tex`, proof of Theorem 1). -/
theorem rationalBezierDenom_sq_eq (n : ℕ) (w : Fin (n + 1) → ℝ) (t : ℝ) :
    NumericalAnalysis.rationalBezierDenom (2 * n) (derivWeightCoeff n w) t =
      (NumericalAnalysis.rationalBezierDenom n w t) ^ 2 := by
  have h1 : NumericalAnalysis.rationalBezierDenom n w t =
      ∑ j ∈ Finset.range (n + 1),
        (if hj : j < n + 1 then w ⟨j, hj⟩ else 0) * NumericalAnalysis.bezierBasis n j t := by
    rw [NumericalAnalysis.rationalBezierDenom_apply]
    have hc : (∑ i : Fin (n + 1), w i * NumericalAnalysis.bezierBasis n i t) =
        ∑ i : Fin (n + 1),
          (if hj : (i : ℕ) < n + 1 then w ⟨i, hj⟩ else 0) *
            NumericalAnalysis.bezierBasis n i t :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hc]
    exact Fin.sum_univ_eq_sum_range (fun j ↦
      (if hj : j < n + 1 then w ⟨j, hj⟩ else 0) * NumericalAnalysis.bezierBasis n j t) (n + 1)
  have hsq : (NumericalAnalysis.rationalBezierDenom n w t) ^ 2 =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
        (if hj : j < n + 1 then w ⟨j, hj⟩ else 0) *
          (if hk : k < n + 1 then w ⟨k, hk⟩ else 0) *
          (NumericalAnalysis.bezierBasis n j t * NumericalAnalysis.bezierBasis n k t) := by
    rw [sq, h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hlhs : NumericalAnalysis.rationalBezierDenom (2 * n) (derivWeightCoeff n w) t =
      ∑ i ∈ Finset.range (2 * n + 1),
        (if hi : i < 2 * n + 1 then derivWeightCoeff n w ⟨i, hi⟩ else 0) *
          NumericalAnalysis.bezierBasis (2 * n) i t := by
    rw [NumericalAnalysis.rationalBezierDenom_apply]
    have hc : (∑ i : Fin (2 * n + 1),
        derivWeightCoeff n w i * NumericalAnalysis.bezierBasis (2 * n) i t) =
        ∑ i : Fin (2 * n + 1),
          (if hi : (i : ℕ) < 2 * n + 1 then derivWeightCoeff n w ⟨i, hi⟩ else 0) *
            NumericalAnalysis.bezierBasis (2 * n) i t :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [hc]
    exact Fin.sum_univ_eq_sum_range (fun i ↦
      (if hi : i < 2 * n + 1 then derivWeightCoeff n w ⟨i, hi⟩ else 0) *
        NumericalAnalysis.bezierBasis (2 * n) i t) (2 * n + 1)
  have h2n : n + n + 1 = 2 * n + 1 := by omega
  rw [hsq, sum_range_add_diag n n, hlhs, h2n]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hilt2 : i < 2 * n + 1 := Finset.mem_range.mp hi
  simp only [hilt2, ↓reduceDIte, derivWeightCoeff_apply, Nat.min_comm i n]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
  have hjle : j ≤ n := by omega
  have hijle : i - j ≤ n := by omega
  have hprod := NumericalAnalysis.bezierBasis_mul_bezierBasis n n j (i - j) hjle hijle t
  have hadd1 : n + n = 2 * n := (Nat.two_mul n).symm
  have hadd2 : j + (i - j) = i := Nat.add_sub_of_le (by omega)
  rw [hadd1, hadd2] at hprod
  rw [hprod]
  push_cast
  ring

/-- Expansion of the quotient-rule numerator `ω(t) • p'(t) - ω'(t) • p(t)` as `n` times the
degree-`(2n - 1)` Bézier curve with intermediate control vectors `R^{[1]}_{j,2n}`
(`Zhengshigao.tex`, proof of Theorem 1). -/
theorem deriv_rationalBezierNumer_mul_denom_sub {n d : ℕ} (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    NumericalAnalysis.rationalBezierDenom n w t •
        deriv (NumericalAnalysis.rationalBezierNumer n w r) t -
      deriv (NumericalAnalysis.rationalBezierDenom n w) t •
        NumericalAnalysis.rationalBezierNumer n w r t =
      (n : ℝ) • NumericalAnalysis.bezierEval (2 * n - 1)
        (fun j : Fin (2 * n - 1 + 1) ↦ derivIntermCtrl w r ⟨(j : ℕ), by omega⟩) t := by
  have hnum_d : deriv (NumericalAnalysis.rationalBezierNumer n w r) t =
      (n : ℝ) • ∑ h : Fin n,
        NumericalAnalysis.bezierBasis (n - 1) h t •
          (w h.succ • r h.succ - w h.castSucc • r h.castSucc) := by
    rw [(NumericalAnalysis.hasDerivAt_rationalBezierNumer n w r t).deriv]
    have hc : (∑ i : Fin (n + 1),
        (w i * ((n : ℝ) * ((if 0 < (i : ℕ) then
          NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
          NumericalAnalysis.bezierBasis (n - 1) i t))) • r i) =
        ∑ i : Fin (n + 1),
          ((n : ℝ) * ((if 0 < (i : ℕ) then
            NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
            NumericalAnalysis.bezierBasis (n - 1) i t)) • (w i • r i) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_comm (w i) _]
    rw [hc]
    exact sum_deriv_bezierBasis_smul hn (fun i ↦ w i • r i) t
  have hden_d : deriv (NumericalAnalysis.rationalBezierDenom n w) t =
      (n : ℝ) * ∑ h : Fin n,
        NumericalAnalysis.bezierBasis (n - 1) h t * (w h.succ - w h.castSucc) := by
    rw [(NumericalAnalysis.hasDerivAt_rationalBezierDenom n w t).deriv]
    have hc : (∑ i : Fin (n + 1),
        w i * ((n : ℝ) * ((if 0 < (i : ℕ) then
          NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
          NumericalAnalysis.bezierBasis (n - 1) i t))) =
        ∑ i : Fin (n + 1),
          ((n : ℝ) * ((if 0 < (i : ℕ) then
            NumericalAnalysis.bezierBasis (n - 1) (i - 1) t else 0) -
            NumericalAnalysis.bezierBasis (n - 1) i t)) • w i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm (w i) _]
    rw [hc]
    simpa [smul_eq_mul] using sum_deriv_bezierBasis_smul hn w t
  have hcross :
      NumericalAnalysis.rationalBezierDenom n w t •
          deriv (NumericalAnalysis.rationalBezierNumer n w r) t -
        deriv (NumericalAnalysis.rationalBezierDenom n w) t •
          NumericalAnalysis.rationalBezierNumer n w r t =
      (n : ℝ) • ∑ h : Fin n, ∑ k : Fin (n + 1),
        (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) •
          ((w h.succ * w k) • (r h.succ - r k) +
            (w h.castSucc * w k) • (r k - r h.castSucc)) := by
    rw [hnum_d, hden_d, smul_comm _ (n : ℝ), mul_smul, ← smul_sub]
    congr 1
    rw [NumericalAnalysis.rationalBezierDenom_apply, NumericalAnalysis.rationalBezierNumer_apply,
      Finset.sum_smul]
    simp_rw [Finset.smul_sum, Finset.sum_smul]
    have hsum2 :
        (∑ x : Fin (n + 1), ∑ x_1 : Fin n,
          (NumericalAnalysis.bezierBasis (n - 1) x_1 t * (w x_1.succ - w x_1.castSucc)) •
            (w x * NumericalAnalysis.bezierBasis n x t) • r x) =
        ∑ x_1 : Fin n, ∑ x : Fin (n + 1),
          (NumericalAnalysis.bezierBasis (n - 1) x_1 t * (w x_1.succ - w x_1.castSucc)) •
            (w x * NumericalAnalysis.bezierBasis n x t) • r x :=
      Finset.sum_comm
    rw [Finset.sum_comm, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul]
    have hscal : (w k * NumericalAnalysis.bezierBasis n k t) *
        NumericalAnalysis.bezierBasis (n - 1) h t =
        (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) *
          w k := by ring
    have hscal2 : (NumericalAnalysis.bezierBasis (n - 1) h t * (w h.succ - w h.castSucc)) *
        (w k * NumericalAnalysis.bezierBasis n k t) =
        (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) *
          ((w h.succ - w h.castSucc) * w k) := by ring
    rw [hscal, hscal2,
      mul_smul (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t),
      mul_smul (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t),
      ← smul_sub]
    congr 1
    rw [smul_sub, ← mul_smul, ← mul_smul, sub_mul, sub_smul]
    module
  rw [hcross]
  congr 1
  have hn1 : (n - 1) + 1 = n := by omega
  let g (h k : ℕ) : EuclideanSpace ℝ (Fin d) :=
    (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) •
      if hh : h + 1 < n + 1 ∧ k < n + 1 then
        (w ⟨h + 1, hh.1⟩ * w ⟨k, hh.2⟩) • (r ⟨h + 1, hh.1⟩ - r ⟨k, hh.2⟩) +
          (w ⟨h, by omega⟩ * w ⟨k, hh.2⟩) • (r ⟨k, hh.2⟩ - r ⟨h, by omega⟩)
      else 0
  have hdbl :
      (∑ h : Fin n, ∑ k : Fin (n + 1),
        (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) •
          ((w h.succ * w k) • (r h.succ - r k) +
            (w h.castSucc * w k) • (r k - r h.castSucc))) =
      ∑ h ∈ Finset.range ((n - 1) + 1), ∑ k ∈ Finset.range (n + 1), g h k := by
    have hinner :
        (∑ h : Fin n, ∑ k : Fin (n + 1),
          (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) •
            ((w h.succ * w k) • (r h.succ - r k) +
              (w h.castSucc * w k) • (r k - r h.castSucc))) =
        ∑ h : Fin n, ∑ k ∈ Finset.range (n + 1), g h k := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hc : (∑ k : Fin (n + 1),
          (NumericalAnalysis.bezierBasis (n - 1) h t * NumericalAnalysis.bezierBasis n k t) •
            ((w h.succ * w k) • (r h.succ - r k) +
              (w h.castSucc * w k) • (r k - r h.castSucc))) =
          ∑ k : Fin (n + 1), g (h : ℕ) (k : ℕ) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcond : (h : ℕ) + 1 < n + 1 ∧ (k : ℕ) < n + 1 := ⟨by omega, k.isLt⟩
        simp only [g, hcond, and_self, ↓reduceDIte]
        rfl
      rw [hc]
      exact Fin.sum_univ_eq_sum_range (fun k ↦ g (h : ℕ) k) (n + 1)
    rw [hinner, hn1]
    exact Fin.sum_univ_eq_sum_range (fun h ↦ ∑ k ∈ Finset.range (n + 1), g h k) n
  have hrhs :
      NumericalAnalysis.bezierEval (2 * n - 1)
        (fun j : Fin (2 * n - 1 + 1) ↦ derivIntermCtrl w r ⟨(j : ℕ), by omega⟩) t =
      ∑ j ∈ Finset.range (2 * n - 1 + 1),
        NumericalAnalysis.bezierBasis (2 * n - 1) j t •
          if hj : j < 2 * n - 1 + 1 then derivIntermCtrl w r ⟨j, by omega⟩ else 0 := by
    rw [NumericalAnalysis.bezierEval_apply]
    have hc : (∑ j : Fin (2 * n - 1 + 1),
        NumericalAnalysis.bezierBasis (2 * n - 1) j t •
          derivIntermCtrl w r ⟨(j : ℕ), by omega⟩) =
        ∑ j : Fin (2 * n - 1 + 1),
          NumericalAnalysis.bezierBasis (2 * n - 1) j t •
            if hj : (j : ℕ) < 2 * n - 1 + 1 then derivIntermCtrl w r ⟨j, by omega⟩ else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
    rw [hc]
    exact Fin.sum_univ_eq_sum_range (fun j ↦
      NumericalAnalysis.bezierBasis (2 * n - 1) j t •
        if hj : j < 2 * n - 1 + 1 then derivIntermCtrl w r ⟨j, by omega⟩ else 0) (2 * n - 1 + 1)
  rw [hdbl, sum_range_add_diag (n - 1) n g, hrhs,
    show (n - 1) + n + 1 = 2 * n - 1 + 1 by omega]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjlt : j < 2 * n - 1 + 1 := Finset.mem_range.mp hj
  simp only [hjlt, ↓reduceDIte, derivIntermCtrl_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rcases Finset.mem_Icc.mp hh with ⟨hh1, hh2⟩
  have hhle : h ≤ n - 1 := by omega
  have hjhle : j - h ≤ n := by omega
  have hprod := NumericalAnalysis.bezierBasis_mul_bezierBasis (n - 1) n h (j - h) hhle hjhle t
  have hdeg : (n - 1) + n = 2 * n - 1 := by omega
  have hidx : h + (j - h) = j := Nat.add_sub_of_le (by omega)
  rw [hdeg, hidx] at hprod
  dsimp [g]
  rw [hprod, smul_smul]
  congr 1
  push_cast
  ring

/-- Single-step degree elevation from `2n - 1` to `2n` preserves the derivative numerator curve
(`Zhengshigao.tex`, eq. `eq:Rhat`). -/
theorem bezierEval_derivElevCtrl_eq {n d : ℕ} (hn : 0 < n)
    (w : Fin (n + 1) → ℝ) (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    NumericalAnalysis.bezierEval (2 * n) (derivElevCtrl w r) t =
      NumericalAnalysis.bezierEval (2 * n - 1)
        (fun j : Fin (2 * n - 1 + 1) ↦ derivIntermCtrl w r ⟨(j : ℕ), by omega⟩) t := by
  have hm : 2 * n = (2 * n - 1) + 1 := by omega
  let bInterm : Fin (2 * n - 1 + 1) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ derivIntermCtrl w r ⟨(j : ℕ), by omega⟩
  have hctrl : ∀ i : Fin (2 * n + 1),
      derivElevCtrl w r i =
        NumericalAnalysis.degreeElevate (2 * n - 1) 1 bInterm ⟨(i : ℕ), by omega⟩ := by
    intro i
    rw [derivElevCtrl_apply, NumericalAnalysis.degreeElevate_def]
    dsimp only [bInterm]
    have hdeg : 2 * n - 1 + 1 = 2 * n := by omega
    simp only [hdeg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2⟩
    have hc1 : (1 : ℕ).choose ((i : ℕ) - j) = 1 := by
      rcases le_or_gt ((i : ℕ) - j) 0 with h0 | h1
      · have heq : (i : ℕ) - j = 0 := by omega
        simp [heq]
      · have heq : (i : ℕ) - j = 1 := by omega
        simp [heq]
    rw [hc1, Nat.cast_one, mul_one, smul_smul, div_eq_mul_inv, mul_comm]
  rw [bezierEval_congr_deg hm (derivElevCtrl w r)
      (NumericalAnalysis.degreeElevate (2 * n - 1) 1 bInterm) hctrl t,
    NumericalAnalysis.bezierEval_degreeElevate]

/-- **Theorem 1 (`thm:derivative_explicit`, first equality in `eq:derivative_rep`)**:
explicit representation of `r'(t)` as `n` times the ratio of degree-`2n` Bézier curves with
numerator control points `R̂^{[1]}_{i,2n}` and weights `ω^{[1]}_{i,2n}`. -/
theorem deriv_rationalBezierEval_eq_elev_ratio {n d : ℕ} (hn : 0 < n)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deriv (NumericalAnalysis.rationalBezierEval n w r) t =
      ((NumericalAnalysis.rationalBezierDenom (2 * n) (derivWeightCoeff n w) t)⁻¹ *
        (n : ℝ)) •
        NumericalAnalysis.bezierEval (2 * n) (derivElevCtrl w r) t := by
  have hden : NumericalAnalysis.rationalBezierDenom n w t ≠ 0 :=
    (NumericalAnalysis.rationalBezierDenom_pos n hw ht0 ht1).ne'
  rw [NumericalAnalysis.deriv_rationalBezierEval n w r hden,
    ← rationalBezierDenom_sq_eq n w t,
    deriv_rationalBezierNumer_mul_denom_sub hn w r t,
    ← bezierEval_derivElevCtrl_eq hn w r t,
    smul_smul]

/-- **Theorem 1 (`thm:derivative_explicit`, second equality in `eq:derivative_rep`)**:
canonical degree-`2n` rational Bézier representation of `r'(t)` with control points
`Q^{[1]}_{i,2n}` and weights `ω^{[1]}_{i,2n}`. -/
theorem deriv_rationalBezierEval_eq_final_ratio {n d : ℕ} (hn : 0 < n)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deriv (NumericalAnalysis.rationalBezierEval n w r) t =
      NumericalAnalysis.rationalBezierEval (2 * n)
        (derivWeightCoeff n w) (derivFinalCtrl w r) t := by
  rw [deriv_rationalBezierEval_eq_elev_ratio hn hw r ht0 ht1,
    NumericalAnalysis.rationalBezierEval_apply,
    NumericalAnalysis.rationalBezierNumer_apply,
    NumericalAnalysis.bezierEval_apply,
    mul_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwpos : 0 < derivWeightCoeff n w i := derivWeightCoeff_pos n hw i
  rw [derivFinalCtrl_apply, smul_smul, smul_smul]
  congr 1
  field_simp [hwpos.ne']

/-! ### Lemma 1: Degree-Elevated Derivative Representation -/

/-- **Lemma 1 (`lem:elevation`, eq. `eq:elevated`)**: elevated ratio representation of `r'(t)`
for any elevation order `e : ℕ` in degree `2n + e`. -/
theorem deriv_rationalBezierEval_eq_elevated {n d : ℕ} (hn : 0 < n) (e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deriv (NumericalAnalysis.rationalBezierEval n w r) t =
      ((NumericalAnalysis.rationalBezierDenom (2 * n + e) (elevDerivWeight n e w) t)⁻¹ *
        (n : ℝ)) •
        NumericalAnalysis.bezierEval (2 * n + e) (elevDerivCtrl e w r) t := by
  have hnum : NumericalAnalysis.bezierEval (2 * n + e) (elevDerivCtrl e w r) t =
      NumericalAnalysis.bezierEval (2 * n) (derivElevCtrl w r) t := by
    rw [elevDerivCtrl_def, NumericalAnalysis.bezierEval_degreeElevate]
  have hden_eq : ∀ (m : ℕ) (u : Fin (m + 1) → ℝ),
      NumericalAnalysis.rationalBezierDenom m u t = NumericalAnalysis.bezierEval m u t := by
    intro m u
    rw [NumericalAnalysis.rationalBezierDenom_apply, NumericalAnalysis.bezierEval_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  have hden : NumericalAnalysis.rationalBezierDenom (2 * n + e) (elevDerivWeight n e w) t =
      NumericalAnalysis.rationalBezierDenom (2 * n) (derivWeightCoeff n w) t := by
    rw [hden_eq, hden_eq, elevDerivWeight_def, NumericalAnalysis.bezierEval_degreeElevate]
  rw [hnum, hden]
  exact deriv_rationalBezierEval_eq_elev_ratio hn hw r ht0 ht1

/-- **Lemma 1 (`lem:elevation`, final control-point form)**: canonical degree-`(2n + e)` rational
Bézier representation of `r'(t)` with elevated tangent control points `Q^{[1]}_{i,2n+e}`. -/
theorem deriv_rationalBezierEval_eq_elevated_final {n d : ℕ} (hn : 0 < n) (e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    deriv (NumericalAnalysis.rationalBezierEval n w r) t =
      NumericalAnalysis.rationalBezierEval (2 * n + e)
        (elevDerivWeight n e w) (elevDerivFinalCtrl e w r) t := by
  rw [deriv_rationalBezierEval_eq_elevated hn e hw r ht0 ht1,
    NumericalAnalysis.rationalBezierEval_apply,
    NumericalAnalysis.rationalBezierNumer_apply,
    NumericalAnalysis.bezierEval_apply,
    mul_smul, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hwpos : 0 < elevDerivWeight n e w i := elevDerivWeight_pos n e hw i
  rw [elevDerivFinalCtrl_apply, smul_smul, smul_smul]
  congr 1
  field_simp [hwpos.ne']

/-! ### Lemma 2: Weighted Vector Ratio Inequality -/

/-- **Lemma 2 (`eq:fundamental`, `Zhengshigao.tex` lines 273--278)**:
for vectors `a_k ∈ ℝ^d` and strictly positive scalars `b_k > 0`, `c_k > 0`,
`‖(∑ b_k c_k)⁻¹ • ∑ c_k • a_k‖ ≤ max_k ‖a_k‖ / b_k`. -/
theorem norm_weighted_sum_div_le_max {N d : ℕ} (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (b c : Fin N → ℝ)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, 0 < c k) :
    ‖(∑ k : Fin N, b k * c k)⁻¹ • ∑ k : Fin N, c k • a k‖ ≤
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun k ↦ ‖a k‖ / b k) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  exact NumericalAnalysis.norm_sum_smul_div_sum_le_max Finset.univ hne a b c
    (fun k _ ↦ hb k) (fun k _ ↦ (hc k).le)
    (Finset.sum_pos (fun k _ ↦ mul_pos (hb k) (hc k)) hne)

/-! ### Theorems 2 and 3: Degree-Elevation Upper Bound and `O(1 / (2n + e))` Convergence -/

private lemma norm_elevDerivFinalCtrl_eq_div {n d : ℕ} (e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    ‖(n : ℝ) • elevDerivCtrl e w r i‖ / elevDerivWeight n e w i =
      ‖elevDerivFinalCtrl e w r i‖ := by
  have hwpos : 0 < elevDerivWeight n e w i := elevDerivWeight_pos n e hw i
  have hscal : 0 ≤ (n : ℝ) / elevDerivWeight n e w i :=
    div_nonneg (Nat.cast_nonneg n) hwpos.le
  rw [elevDerivFinalCtrl_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg n),
    Real.norm_of_nonneg hscal, div_eq_mul_inv]
  ring

/-- **Theorem 2 (`thm:bound`, eq. `eq:bound`, pointwise bound)**:
for every elevation order `e ≥ 0` and every `t ∈ [0, 1]`,
`‖r'(t)‖ ≤ degreeElevationUpperBound e w r`. -/
theorem norm_deriv_le_degreeElevationUpperBound {n d : ℕ} (hn : 0 < n) (e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖ ≤
      degreeElevationUpperBound e w r := by
  rw [deriv_rationalBezierEval_eq_elevated hn e hw r ht0 ht1]
  have hrewrite :
      ((NumericalAnalysis.rationalBezierDenom (2 * n + e) (elevDerivWeight n e w) t)⁻¹ *
        (n : ℝ)) •
        NumericalAnalysis.bezierEval (2 * n + e) (elevDerivCtrl e w r) t =
      (∑ i : Fin (2 * n + e + 1),
        elevDerivWeight n e w i * NumericalAnalysis.bezierBasis (2 * n + e) i t)⁻¹ •
        ∑ i : Fin (2 * n + e + 1),
          NumericalAnalysis.bezierBasis (2 * n + e) i t •
            ((n : ℝ) • elevDerivCtrl e w r i) := by
    rw [NumericalAnalysis.rationalBezierDenom_apply, NumericalAnalysis.bezierEval_apply,
      mul_smul, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, mul_comm]
  rw [hrewrite]
  have hbound := NumericalAnalysis.norm_sum_smul_div_sum_le_max
    Finset.univ Finset.univ_nonempty
    (fun i : Fin (2 * n + e + 1) ↦ (n : ℝ) • elevDerivCtrl e w r i)
    (elevDerivWeight n e w)
    (fun i : Fin (2 * n + e + 1) ↦ NumericalAnalysis.bezierBasis (2 * n + e) i t)
    (fun i _ ↦ elevDerivWeight_pos n e hw i)
    (fun i _ ↦ NumericalAnalysis.bezierBasis_nonneg ht0 ht1)
    (by
      rw [← NumericalAnalysis.rationalBezierDenom_apply]
      exact NumericalAnalysis.rationalBezierDenom_pos (2 * n + e)
        (elevDerivWeight_pos n e hw) ht0 ht1)
  refine hbound.trans_eq ?_
  rw [degreeElevationUpperBound_eq_sup_norm_elevDerivFinalCtrl e hw r]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦
    norm_elevDerivFinalCtrl_eq_div e hw r i

/-- **Theorem 2 (`thm:bound`, supremum bound)**:
`sup_{t ∈ [0, 1]} ‖r'(t)‖ ≤ degreeElevationUpperBound e w r` for every elevation order `e ≥ 0`. -/
theorem sSup_norm_deriv_le_degreeElevationUpperBound {n d : ℕ} (hn : 0 < n) (e : ℕ)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
      Set.Icc (0 : ℝ) 1) ≤ degreeElevationUpperBound e w r := by
  have hne : ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
      Set.Icc (0 : ℝ) 1).Nonempty :=
    ⟨‖deriv (NumericalAnalysis.rationalBezierEval n w r) 0‖,
      ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  exact norm_deriv_le_degreeElevationUpperBound hn e hw r ht0 ht1

private lemma degreeElevate_cast_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) {e₁ e₂ : ℕ} (he : e₁ = e₂) (b : Fin (n + 1) → E)
    (i : Fin (n + e₁ + 1)) :
    NumericalAnalysis.degreeElevate n e₁ b i =
      NumericalAnalysis.degreeElevate n e₂ b ⟨(i : ℕ), by omega⟩ := by
  subst he; rfl

private lemma rationalControlPolygon_node_eq_elevDerivFinalCtrl {n d : ℕ} (e : ℕ)
    (he : 1 ≤ e) {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (2 * n + e + 1)) :
    NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ 2 * n + e)
        (derivWeightCoeff n w) (derivFinalCtrl w r)
        ((i : ℝ) / ((2 * n + e : ℕ) : ℝ)) =
      elevDerivFinalCtrl e w r i := by
  have hm : 0 < 2 * n + e := by omega
  rw [NumericalAnalysis.rationalControlPolygon_node (by omega : 2 * n ≤ 2 * n + e) hm]
  have hsub : (2 * n + e) - 2 * n = e := Nat.add_sub_cancel_left (2 * n) e
  have hden : NumericalAnalysis.degreeElevateTo (by omega : 2 * n ≤ 2 * n + e)
      (derivWeightCoeff n w) i = elevDerivWeight n e w i := by
    rw [NumericalAnalysis.degreeElevateTo_def, elevDerivWeight_def]
    dsimp only
    exact degreeElevate_cast_eq (2 * n) hsub (derivWeightCoeff n w) _
  have hhom : ∀ j : Fin (2 * n + 1),
      derivWeightCoeff n w j • derivFinalCtrl w r j = (n : ℝ) • derivElevCtrl w r j := by
    intro j
    have hwpos : 0 < derivWeightCoeff n w j := derivWeightCoeff_pos n hw j
    rw [derivFinalCtrl_apply, smul_smul]
    congr 1
    field_simp [hwpos.ne']
  have hnum : NumericalAnalysis.degreeElevateTo (by omega : 2 * n ≤ 2 * n + e)
      (fun j ↦ derivWeightCoeff n w j • derivFinalCtrl w r j) i =
      (n : ℝ) • elevDerivCtrl e w r i := by
    rw [NumericalAnalysis.degreeElevateTo_def, elevDerivCtrl_def]
    dsimp only
    have hcast :
        NumericalAnalysis.degreeElevate (2 * n) ((2 * n + e) - 2 * n)
          (fun j ↦ derivWeightCoeff n w j • derivFinalCtrl w r j) ⟨(i : ℕ), by omega⟩ =
        NumericalAnalysis.degreeElevate (2 * n) e
          (fun j ↦ derivWeightCoeff n w j • derivFinalCtrl w r j) i :=
      degreeElevate_cast_eq (2 * n) hsub _ _
    rw [hcast]
    simp only [NumericalAnalysis.degreeElevate_def, Finset.smul_sum]
    congr 1
    funext j
    by_cases hjlt : j < 2 * n + 1
    · simp only [hjlt, ↓reduceDIte, hhom ⟨j, hjlt⟩, smul_smul]
      congr 1
      ring
    · simp [hjlt]
  rw [hden, hnum, elevDerivFinalCtrl_apply, smul_smul, div_eq_inv_mul]

/-- Explicit `O(1 / (2n + e))` error bound between `degreeElevationUpperBound e w r` and
`sup_{t ∈ [0, 1]} ‖r'(t)‖` for all `e ≥ 1` (`Zhengshigao.tex`, Theorems 2 and 3). -/
theorem exists_degreeElevationUpperBound_sub_sSup_le {n d : ℕ} (hn : 0 < n)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ e : ℕ, 1 ≤ e →
      0 ≤ degreeElevationUpperBound e w r -
          sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
            Set.Icc (0 : ℝ) 1) ∧
        degreeElevationUpperBound e w r -
          sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
            Set.Icc (0 : ℝ) 1) ≤ K / ((2 * n + e : ℕ) : ℝ) := by
  let S := (fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) '' Set.Icc (0 : ℝ) 1
  have hSbdd : BddAbove S := by
    refine ⟨degreeElevationUpperBound 0 w r, ?_⟩
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact norm_deriv_le_degreeElevationUpperBound hn 0 hw r ht0 ht1
  let W₀ := derivWeightCoeff n w
  let Q₀ := derivFinalCtrl w r
  have hW₀ : ∀ j, 0 < W₀ j := derivWeightCoeff_pos n hw
  let C₀ :=
    (NumericalAnalysis.maxSecondDiff (2 * n) (fun j ↦ W₀ j • Q₀ j) +
      NumericalAnalysis.maxSecondDiff (2 * n) W₀ *
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖Q₀ j‖)) /
    Finset.univ.inf' Finset.univ_nonempty W₀
  have hW₀_inf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty W₀ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hW₀ j
  have hC₀_nonneg : 0 ≤ C₀ := by
    have hQ₀_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖Q₀ j‖) :=
      (norm_nonneg (Q₀ 0)).trans (Finset.le_sup' (fun j ↦ ‖Q₀ j‖) (Finset.mem_univ 0))
    exact div_nonneg
      (add_nonneg (NumericalAnalysis.maxSecondDiff_nonneg _ _)
        (mul_nonneg (NumericalAnalysis.maxSecondDiff_nonneg _ _) hQ₀_nonneg))
      hW₀_inf_pos.le
  let K : ℝ := ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / 4) * C₀
  have hK_nonneg : 0 ≤ K := mul_nonneg (by positivity) hC₀_nonneg
  refine ⟨K, hK_nonneg, fun e he ↦ ?_⟩
  have hlower : 0 ≤ degreeElevationUpperBound e w r - sSup S :=
    sub_nonneg.mpr (sSup_norm_deriv_le_degreeElevationUpperBound hn e hw r)
  refine ⟨hlower, ?_⟩
  rw [sub_le_iff_le_add', degreeElevationUpperBound_eq_sup_norm_elevDerivFinalCtrl e hw r]
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  let m : ℕ := 2 * n + e
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let ti : ℝ := (i : ℝ) / (m : ℝ)
  have hti0 : 0 ≤ ti := div_nonneg (Nat.cast_nonneg _) hm_pos.le
  have hti1 : ti ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
  have hnode :
      NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ m) W₀ Q₀ ti =
        elevDerivFinalCtrl e w r i :=
    rationalControlPolygon_node_eq_elevDerivFinalCtrl e he hw r i
  have htri : ‖elevDerivFinalCtrl e w r i‖ ≤
      ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti‖ +
        ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti -
          NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ m) W₀ Q₀ ti‖ := by
    rw [← hnode]
    calc
      ‖NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ m) W₀ Q₀ ti‖
        = ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti -
            (NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti -
              NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ m) W₀ Q₀ ti)‖ := by
          abel_nf
      _ ≤ ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti‖ +
            ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti -
              NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ m) W₀ Q₀ ti‖ :=
          norm_sub_le _ _
  have hterm1 : ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti‖ ≤ sSup S := by
    rw [← deriv_rationalBezierEval_eq_final_ratio hn hw r hti0 hti1]
    exact le_csSup hSbdd ⟨ti, ⟨hti0, hti1⟩, rfl⟩
  have hpoly :
      ‖NumericalAnalysis.rationalBezierEval (2 * n) W₀ Q₀ ti -
        NumericalAnalysis.rationalControlPolygon (by omega : 2 * n ≤ m) W₀ Q₀ ti‖ ≤
      ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
        NumericalAnalysis.nairnConstant m * C₀ :=
    NumericalAnalysis.norm_rationalBezierEval_sub_rationalControlPolygon_le
      (by omega : 2 * n < m) hW₀ Q₀ hti0 hti1
  have hnairn := NumericalAnalysis.nairnConstant_le_div_eight m
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm_le_two_m1 : (m : ℝ) ≤ 2 * ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 2 * (m - 1) by omega)
  have hpref :
      ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
        NumericalAnalysis.nairnConstant m * C₀ ≤ K / (m : ℝ) := by
    have hstep1 :
        ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
          NumericalAnalysis.nairnConstant m ≤
        ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) * ((m : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hnairn (by positivity)
    have hstep2 :
        ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) * ((m : ℝ) / 8) =
        (((2 * n) * (2 * n - 1) : ℕ) : ℝ) / (8 * ((m - 1 : ℕ) : ℝ)) := by
      rw [Nat.cast_mul (m := m)]
      field_simp [hm_pos.ne', hm1_pos.ne']
    have hstep3 :
        (((2 * n) * (2 * n - 1) : ℕ) : ℝ) / (8 * ((m - 1 : ℕ) : ℝ)) ≤
        (((2 * n) * (2 * n - 1) : ℕ) : ℝ) / (4 * (m : ℝ)) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      linarith
    calc
      ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / ((m * (m - 1) : ℕ) : ℝ)) *
          NumericalAnalysis.nairnConstant m * C₀
        ≤ ((((2 * n) * (2 * n - 1) : ℕ) : ℝ) / (4 * (m : ℝ))) * C₀ :=
          mul_le_mul_of_nonneg_right (hstep1.trans (hstep2.trans_le hstep3)) hC₀_nonneg
      _ = K / (m : ℝ) := by
          dsimp [K]
          ring
  exact htri.trans (add_le_add hterm1 (hpoly.trans hpref))

/-- **Theorem 2 (`thm:bound`, convergence as `e → ∞`)**:
the degree-elevation upper bound `degreeElevationUpperBound e w r` converges to
`sup_{t ∈ [0, 1]} ‖r'(t)‖` as `e → ∞`. -/
theorem tendsto_degreeElevationUpperBound {n d : ℕ} (hn : 0 < n)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Filter.Tendsto (fun e ↦ degreeElevationUpperBound e w r) Filter.atTop
      (nhds (sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
        Set.Icc (0 : ℝ) 1))) := by
  obtain ⟨K, _, hK⟩ := exists_degreeElevationUpperBound_sub_sSup_le hn hw r
  let L := sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
    Set.Icc (0 : ℝ) 1)
  have ht_add : Filter.Tendsto (fun e : ℕ ↦ 2 * n + e) Filter.atTop Filter.atTop := by
    simpa [Nat.add_comm] using Filter.tendsto_add_atTop_nat (2 * n)
  have ht_nat : Filter.Tendsto (fun e : ℕ ↦ ((2 * n + e : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp ht_add
  have ht_rhs : Filter.Tendsto (fun e : ℕ ↦ K / ((2 * n + e : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ht_nat
  have ht_diff :
      Filter.Tendsto (fun e : ℕ ↦ degreeElevationUpperBound e w r - L) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht_rhs ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with e he
      exact (hK e he).1
    · filter_upwards [Filter.eventually_ge_atTop 1] with e he
      exact (hK e he).2
  simpa [L] using ht_diff.add_const L

/-- **Theorem 3 (`Zhengshigao.tex`, lines 325--330)**:
the degree-elevation upper bound converges to `sup_{t ∈ [0, 1]} ‖r'(t)‖` at rate
`O(1 / (2n + e))` as `e → ∞`. -/
theorem degreeElevationUpperBound_rate_isBigO {n d : ℕ} (hn : 0 < n)
    {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    (r : Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :
    Asymptotics.IsBigO Filter.atTop
      (fun e ↦ degreeElevationUpperBound e w r -
        sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
          Set.Icc (0 : ℝ) 1))
      (fun e ↦ (1 : ℝ) / ((2 * n + e : ℕ) : ℝ)) := by
  obtain ⟨K, _, hK⟩ := exists_degreeElevationUpperBound_sub_sSup_le hn hw r
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with e he
  rcases hK e he with ⟨h0, hle⟩
  have hpos : 0 ≤ (1 : ℝ) / ((2 * n + e : ℕ) : ℝ) := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg hpos]
  calc
    degreeElevationUpperBound e w r -
        sSup ((fun t ↦ ‖deriv (NumericalAnalysis.rationalBezierEval n w r) t‖) ''
          Set.Icc (0 : ℝ) 1)
      ≤ K / ((2 * n + e : ℕ) : ℝ) := hle
    _ = K * ((1 : ℝ) / ((2 * n + e : ℕ) : ℝ)) := by rw [mul_one_div]

end Papers.arxiv_2510_17300
