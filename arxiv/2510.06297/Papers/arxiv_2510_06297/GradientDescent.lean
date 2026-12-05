module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Papers.arxiv_2510_06297.Distributions
public import Papers.arxiv_2510_06297.Modification

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Entropic Gradient Descent and Finite-Step Simplex Termination

Coordinate partial derivatives of weighted general entropy, two-state normalized Shannon
gradients, concave tangent upper bounds, one-step discrete descent inequalities, and finite-step
termination of subconscious-to-conscious (S2C) gradient descent at determined distributions for
the CER model of Yifeng Chen and J. W. Sanders (`arXiv:2510.06297v1`, Subsections 2.5–2.6,
`main.tex:176-218`).

## Main declarations

- `Papers.arxiv_2510_06297.hasDerivAt_weightedEntropy_coord`: coordinate partial derivative of
  weighted general entropy on active scenarios.
- `Papers.arxiv_2510_06297.weightedEntropyGrad_shannonWeights`,
  `Papers.arxiv_2510_06297.normalizeOn_shannonWeights_fin2_zero`,
  `Papers.arxiv_2510_06297.normalizeOn_shannonWeights_fin2_one`: Shannon-entropy gradient formula
  and two-state normalized Shannon gradient formulas.
- `Papers.arxiv_2510_06297.refusalEntropy_le_add_deriv`,
  `Papers.arxiv_2510_06297.s2cEntropy_le_add_grad`,
  `Papers.arxiv_2510_06297.s2cEntropy_modifyDist_le`,
  `Papers.arxiv_2510_06297.s2cEntropy_modifyDist_le_add_sq`: tangent upper bounds and one-step
  concave entropy descent for arbitrary negative step speed `ρ < 0`.
- `Papers.arxiv_2510_06297.exists_card_activeSupport_lt`,
  `Papers.arxiv_2510_06297.s2cIter_terminates_of_nonstationary`,
  `Papers.arxiv_2510_06297.s2cIter_eventually_eq_s2cChoice`,
  `Papers.arxiv_2510_06297.s2cTiebreakIter_terminates`,
  `Papers.arxiv_2510_06297.s2cTiebreakIter_eventually_eq_s2cTiebreakChoice`: finite-step
  face-shrinking and termination of discrete S2C gradient descent at a determined distribution.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Coordinate partial derivatives and Shannon gradient formulas -/

private lemma refusalEntropy_eq_of_pos {a : ℝ} (ha : 0 < a) :
    refusalEntropy a = (a - a * Real.log a) / Real.log 2 := by
  rw [refusalEntropy_def, ← Real.log_div_log, Real.log_div (Real.exp_pos 1).ne' ha.ne',
    Real.log_exp]
  ring

/-- Every subset `S` containing an active coordinate `r ∈ activeSupport x` has strictly positive
subset probability `0 < subsetProb x S`. -/
theorem subsetProb_pos_of_mem_activeSupport {Ω : Type*} {x : StdSimplex ℝ Ω} {S : Finset Ω}
    {r : Ω} (hrx : r ∈ activeSupport x) (hrS : r ∈ S) : 0 < subsetProb x S :=
  lt_of_lt_of_le (mem_activeSupport.mp hrx)
    (Finset.single_le_sum (fun s _ ↦ x.weights_nonneg s) hrS)

/-- Coordinate partial derivative of weighted general entropy with respect to an active
coordinate `r ∈ activeSupport x`. -/
theorem hasDerivAt_weightedEntropy_coord {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (w : Finset Ω → ℝ) (x : StdSimplex ℝ Ω) {r : Ω} (hr : r ∈ activeSupport x) :
    HasDerivAt
      (fun t : ℝ ↦
        ∑ S : Finset Ω, w S * refusalEntropy (∑ s ∈ S, Function.update (x.weights : Ω → ℝ) r t s))
      (weightedEntropyGrad w x r) (x.weights r) := by
  have hxr : 0 < x.weights r := mem_activeSupport.mp hr
  let d : Finset Ω → ℝ := fun S ↦ if r ∈ S then w S * Real.logb 2 (1 / subsetProb x S) else 0
  have hterm : ∀ S : Finset Ω, HasDerivAt
      (fun t : ℝ ↦ w S * refusalEntropy (∑ s ∈ S, Function.update (x.weights : Ω → ℝ) r t s))
      (d S) (x.weights r) := by
    intro S
    by_cases hrS : r ∈ S
    · have hsum_eq : ∀ t : ℝ, ∑ s ∈ S, Function.update (x.weights : Ω → ℝ) r t s =
          t + ∑ s ∈ S.erase r, x.weights s := fun t ↦ by
        rw [← Finset.add_sum_erase _ _ hrS, Function.update_self]
        refine congrArg (t + ·) (Finset.sum_congr rfl fun s hs ↦ ?_)
        simp [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      let c : ℝ := ∑ s ∈ S.erase r, x.weights s
      have hbase : x.weights r + c = subsetProb x S := by
        dsimp [c]; rw [subsetProb_def, ← Finset.add_sum_erase _ _ hrS]
      have hpos : 0 < subsetProb x S := by
        rw [← hbase]
        exact add_pos_of_pos_of_nonneg hxr (Finset.sum_nonneg fun s _ ↦ x.weights_nonneg s)
      have hpos' : 0 < x.weights r + c := hbase.symm ▸ hpos
      have hg : HasDerivAt (fun t : ℝ ↦ t + c) 1 (x.weights r) := by
        simpa using (hasDerivAt_id (x.weights r)).add_const c
      have heq_loc : (fun t : ℝ ↦ refusalEntropy (t + c)) =ᶠ[nhds (x.weights r)]
          fun t : ℝ ↦ ((t + c) - (t + c) * Real.log (t + c)) / Real.log 2 := by
        filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hpos')] with t ht
        exact refusalEntropy_eq_of_pos ht
      have hmul : HasDerivAt (fun t : ℝ ↦ (t + c) * Real.log (t + c))
          (1 * Real.log (x.weights r + c) + (x.weights r + c) * (1 / (x.weights r + c)))
          (x.weights r) := hg.mul (hg.log hpos'.ne')
      have hsub_div : HasDerivAt
          (fun t : ℝ ↦ ((t + c) - (t + c) * Real.log (t + c)) / Real.log 2)
          ((1 - (1 * Real.log (x.weights r + c) +
            (x.weights r + c) * (1 / (x.weights r + c)))) / Real.log 2)
          (x.weights r) := (hg.sub hmul).div_const (Real.log 2)
      have hval : (1 - (1 * Real.log (x.weights r + c) +
            (x.weights r + c) * (1 / (x.weights r + c)))) / Real.log 2 =
          Real.logb 2 (1 / subsetProb x S) := by
        rw [hbase, mul_one_div_cancel hpos.ne', ← Real.log_div_log, one_div, Real.log_inv]; ring
      have hwR := ((hval ▸ hsub_div).congr_of_eventuallyEq heq_loc).const_mul (w S)
      simp only [d, hrS, ↓reduceIte, hsum_eq, c] at hwR ⊢
      exact hwR
    · have hconst : ∀ t : ℝ, ∑ s ∈ S, Function.update (x.weights : Ω → ℝ) r t s =
          subsetProb x S := fun t ↦ by
        rw [subsetProb_def]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp [Function.update_of_ne (fun hsr : s = r ↦ hrS (hsr ▸ hs))]
      simp only [d, hrS, ↓reduceIte, hconst]
      exact hasDerivAt_const (x.weights r) (w S * refusalEntropy (subsetProb x S))
  have hsum := HasDerivAt.fun_sum fun S (_ : S ∈ (Finset.univ : Finset (Finset Ω))) ↦ hterm S
  have hd_sum : (∑ S : Finset Ω, d S) = weightedEntropyGrad w x r := by
    rw [weightedEntropyGrad_apply]
    simp only [d, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  simpa only [hd_sum] using hsum

/-- For singleton `shannonWeights`, the weighted entropy gradient at scenario `r` simplifies to
`log₂(1 / x_r)`. -/
theorem weightedEntropyGrad_shannonWeights {Ω : Type*} [Fintype Ω]
    (x : StdSimplex ℝ Ω) (r : Ω) :
    weightedEntropyGrad shannonWeights x r = Real.logb 2 (1 / x.weights r) := by
  classical
  rw [weightedEntropyGrad_apply, Finset.sum_eq_single ({r} : Finset Ω)]
  · simp
  · intro S hS hne
    have hrS : r ∈ S := (Finset.mem_filter.mp hS).2
    have hcard : S.card ≠ 1 := fun hc1 ↦ by
      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hc1
      exact hne (by simpa [eq_comm] using hrS)
    rw [shannonWeights_of_card_ne_one hcard, zero_mul]
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self r⟩)).elim

/-- First coordinate of the normalized Shannon-entropy gradient on a strictly positive two-state
distribution. -/
theorem normalizeOn_shannonWeights_fin2_zero (x : StdSimplex ℝ (Fin 2))
    (h0 : 0 < x.weights 0) (h1 : 0 < x.weights 1) :
    normalizeOn (weightedEntropyGrad shannonWeights x) Finset.univ 0 =
      (1 / 2 : ℝ) * Real.logb 2 (x.weights 1 / x.weights 0) := by
  rw [normalizeOn_of_mem _ (Finset.mem_univ 0), Fin.sum_univ_two]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    weightedEntropyGrad_shannonWeights]
  rw [Real.logb_div one_ne_zero h0.ne', Real.logb_div one_ne_zero h1.ne',
    Real.logb_div h1.ne' h0.ne', Real.logb_one]
  ring

/-- Second coordinate of the normalized Shannon-entropy gradient on a strictly positive two-state
distribution. -/
theorem normalizeOn_shannonWeights_fin2_one (x : StdSimplex ℝ (Fin 2))
    (h0 : 0 < x.weights 0) (h1 : 0 < x.weights 1) :
    normalizeOn (weightedEntropyGrad shannonWeights x) Finset.univ 1 =
      (1 / 2 : ℝ) * Real.logb 2 (x.weights 0 / x.weights 1) := by
  rw [normalizeOn_of_mem _ (Finset.mem_univ 1), Fin.sum_univ_two]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    weightedEntropyGrad_shannonWeights]
  rw [Real.logb_div one_ne_zero h0.ne', Real.logb_div one_ne_zero h1.ne',
    Real.logb_div h0.ne' h1.ne', Real.logb_one]
  ring

/-! ### 2. Concave tangent bounds, one-step descent, and finite-step S2C termination -/

private lemma weights_eq_zero_of_notMem_activeSupport {Ω : Type*}
    {x : StdSimplex ℝ Ω} {r : Ω} (hr : r ∉ activeSupport x) : x.weights r = 0 :=
  le_antisymm (not_lt.mp (mt mem_activeSupport.mpr hr)) (x.weights_nonneg r)

/-- Tangent-line upper bound for the concave refusal entropy `R(b) ≤ R(a) + log₂(1/a) (b - a)`
at any base point `a > 0` and target `b ≥ 0`. -/
theorem refusalEntropy_le_add_deriv {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    refusalEntropy b ≤ refusalEntropy a + Real.logb 2 (1 / a) * (b - a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [refusalEntropy_zero, refusalEntropy_eq_of_pos ha, ← Real.log_div_log, one_div,
      Real.log_inv]
    have hsimp : (a - a * Real.log a) / Real.log 2 + -Real.log a / Real.log 2 * (0 - a) =
        a / Real.log 2 := by ring
    exact hsimp ▸ div_nonneg ha.le hlog2.le
  · have hmul := mul_le_mul_of_nonneg_left
      (Real.self_sub_one_le_mul_log (div_nonneg hb_pos.le ha.le)) ha.le
    have hlhs : a * (b / a - 1) = b - a := by
      have := mul_div_cancel₀ b ha.ne'; linarith
    have hrhs : a * (b / a * Real.log (b / a)) = b * (Real.log b - Real.log a) := by
      rw [← mul_assoc, mul_div_cancel₀ b ha.ne', Real.log_div hb_pos.ne' ha.ne']
    rw [hlhs, hrhs] at hmul
    have hdiv := div_le_div_of_nonneg_right
      (show b - b * Real.log b ≤ a - a * Real.log a + (-Real.log a) * (b - a) by linarith) hlog2.le
    rw [refusalEntropy_eq_of_pos hb_pos, refusalEntropy_eq_of_pos ha, ← Real.log_div_log,
      one_div, Real.log_inv]
    exact hdiv.trans_eq (by ring)

/-- First-order concave upper bound for `s2cEntropy`: whenever `activeSupport z ⊆ activeSupport x`
and `w ≥ 0`, `s2cEntropy w ε z` is bounded above by its linear Taylor approximation at `x`. -/
theorem s2cEntropy_le_add_grad {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) (ε : Ω → ℝ) {x z : StdSimplex ℝ Ω}
    (hsupp : activeSupport z ⊆ activeSupport x) :
    s2cEntropy w ε z ≤
      s2cEntropy w ε x + ∑ r : Ω, s2cGrad w ε x r * (z.weights r - x.weights r) := by
  classical
  have hterm : ∀ S : Finset Ω,
      w S * refusalEntropy (subsetProb z S) ≤
        w S * refusalEntropy (subsetProb x S) +
          ∑ r ∈ S, w S * Real.logb 2 (1 / subsetProb x S) * (z.weights r - x.weights r) := by
    intro S
    by_cases hS0 : subsetProb x S = 0
    · have hx0 : ∀ r ∈ S, x.weights r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ x.weights_nonneg r).mp hS0
      have hz0 : ∀ r ∈ S, z.weights r = 0 := fun r hrS ↦ by
        by_contra hzne
        have hzpos : 0 < z.weights r := lt_of_le_of_ne (z.weights_nonneg r) (Ne.symm hzne)
        linarith [hx0 r hrS, mem_activeSupport.mp (hsupp (mem_activeSupport.mpr hzpos))]
      rw [hS0, subsetProb_def, Finset.sum_eq_zero hz0, refusalEntropy_zero, mul_zero, zero_add,
        Finset.sum_eq_zero fun r hrS ↦ by rw [hx0 r hrS, hz0 r hrS, sub_self, mul_zero]]
    · have hSpos : 0 < subsetProb x S := lt_of_le_of_ne (subsetProb_nonneg x S) (Ne.symm hS0)
      have hw_tan := mul_le_mul_of_nonneg_left
        (refusalEntropy_le_add_deriv hSpos (subsetProb_nonneg z S)) (hw S)
      have hsub_sum : subsetProb z S - subsetProb x S = ∑ r ∈ S, (z.weights r - x.weights r) := by
        rw [subsetProb_def, subsetProb_def, ← Finset.sum_sub_distrib]
      exact hw_tan.trans_eq (by rw [mul_add, hsub_sum, ← mul_assoc, Finset.mul_sum])
  have hsum_S := Finset.sum_le_sum fun S (_ : S ∈ (Finset.univ : Finset (Finset Ω))) ↦ hterm S
  rw [Finset.sum_add_distrib] at hsum_S
  have hswap : (∑ S : Finset Ω, ∑ r ∈ S,
        w S * Real.logb 2 (1 / subsetProb x S) * (z.weights r - x.weights r)) =
      ∑ r : Ω, weightedEntropyGrad w x r * (z.weights r - x.weights r) := by
    calc
      (∑ S : Finset Ω, ∑ r ∈ S,
          w S * Real.logb 2 (1 / subsetProb x S) * (z.weights r - x.weights r))
        = ∑ S : Finset Ω, ∑ r : Ω,
            if r ∈ S then w S * Real.logb 2 (1 / subsetProb x S) *
              (z.weights r - x.weights r) else 0 :=
          Finset.sum_congr rfl fun S _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ r : Ω, ∑ S : Finset Ω,
            if r ∈ S then w S * Real.logb 2 (1 / subsetProb x S) *
              (z.weights r - x.weights r) else 0 := Finset.sum_comm
      _ = ∑ r : Ω, weightedEntropyGrad w x r * (z.weights r - x.weights r) :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [weightedEntropyGrad_apply, Finset.sum_mul]; simp only [Finset.sum_filter]
  rw [hswap, ← weightedEntropy_def, ← weightedEntropy_def] at hsum_S
  have hlin : (∑ r : Ω, ε r * z.weights r) =
      (∑ r : Ω, ε r * x.weights r) + ∑ r : Ω, ε r * (z.weights r - x.weights r) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hgrad_split : ∑ r : Ω, s2cGrad w ε x r * (z.weights r - x.weights r) =
      (∑ r : Ω, weightedEntropyGrad w x r * (z.weights r - x.weights r)) +
        ∑ r : Ω, ε r * (z.weights r - x.weights r) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [s2cGrad_apply, add_mul]
  rw [s2cEntropy_def, s2cEntropy_def, hlin, hgrad_split]
  linarith

private lemma sum_mul_of_support_subset_sum_zero {Ω : Type*} [Fintype Ω]
    (y d : Ω → ℝ) (S : Finset Ω)
    (hsupp : ∀ r, r ∉ S → d r = 0) (hsum : ∑ r ∈ S, d r = 0) :
    ∑ r : Ω, y r * d r = ∑ r ∈ S, normalizeOn y S r * d r := by
  classical
  have huniv : ∑ r : Ω, y r * d r = ∑ r ∈ S, y r * d r :=
    (Finset.sum_subset (Finset.subset_univ S) fun r _ hr ↦ by rw [hsupp r hr, mul_zero]).symm
  let c : ℝ := (∑ s ∈ S, y s) / (S.card : ℝ)
  have hdecomp : ∑ r ∈ S, y r * d r = ∑ r ∈ S, (normalizeOn y S r + c) * d r :=
    Finset.sum_congr rfl fun r hr ↦ by rw [normalizeOn_of_mem y hr]; ring
  rw [huniv, hdecomp]
  simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero]

private lemma sum_mul_diff_weights_eq {Ω : Type*} [Fintype Ω] (y : Ω → ℝ)
    {x z : StdSimplex ℝ Ω} {S : Finset Ω} (hx : activeSupport x ⊆ S) (hz : activeSupport z ⊆ S) :
    ∑ r : Ω, y r * (z.weights r - x.weights r) =
      ∑ r ∈ S, normalizeOn y S r * (z.weights r - x.weights r) := by
  classical
  have hout : ∀ r, r ∉ S → z.weights r - x.weights r = 0 := fun r hr ↦ by
    rw [weights_eq_zero_of_notMem_activeSupport (fun h ↦ hr (hz h)),
      weights_eq_zero_of_notMem_activeSupport (fun h ↦ hr (hx h)), sub_self]
  have hsum : ∑ r ∈ S, (z.weights r - x.weights r) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ S) fun r _ hr ↦ hout r hr,
      Finset.sum_sub_distrib, z.total_of_fintype, x.total_of_fintype, sub_self]
  exact sum_mul_of_support_subset_sum_zero y _ S hout hsum

private lemma sum_mul_modifyDist_sub_nonneg_aux {Ω : Type*} [Fintype Ω] :
    ∀ n : ℕ, ∀ (x : StdSimplex ℝ Ω) (y : Ω → ℝ), (activeSupport x).card = n →
      0 ≤ ∑ r : Ω, y r * ((modifyDist x y).weights r - x.weights r) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hcard
    by_cases h0 : normalizeOn y (activeSupport x) = 0
    · rw [modifyDist_of_normalizeOn_eq_zero h0]; simp
    · rcases lt_or_eq_of_le (maxStepFraction_le_one x y) with hlt | heq
      · rw [modifyDist_of_maxStepFraction_lt_one hlt]
        let a := maxStepFraction x y
        let x' := stepSimplex x y a (maxStepFraction_pos x y).le
          (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩)
        let y' := (1 - a) • normalizeOn y (activeSupport x)
        change 0 ≤ ∑ r : Ω, y r * ((modifyDist x' y').weights r - x.weights r)
        have hsplit : (∑ r : Ω, y r * ((modifyDist x' y').weights r - x.weights r)) =
            (∑ r : Ω, y r * ((modifyDist x' y').weights r - x'.weights r)) +
              ∑ r : Ω, y r * (x'.weights r - x.weights r) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        have hsecond : 0 ≤ ∑ r : Ω, y r * (x'.weights r - x.weights r) := by
          have heq_step : ∑ r : Ω, y r * (x'.weights r - x.weights r) =
              a * ∑ r : Ω, y r * normalizeOn y (activeSupport x) r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            dsimp [x']; rw [stepSimplex_weights_apply]; ring
          rw [heq_step, sum_mul_normalizeOn_self]
          exact mul_nonneg (maxStepFraction_pos x y).le (Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
        have hsub_x' : activeSupport x' ⊆ activeSupport x := fun r hr ↦ by
          rw [mem_activeSupport] at hr; dsimp [x'] at hr; rw [stepSimplex_weights_apply] at hr
          by_contra hnot
          rw [weights_eq_zero_of_notMem_activeSupport hnot, normalizeOn_of_notMem y hnot,
            mul_zero, add_zero] at hr
          exact lt_irrefl 0 hr
        obtain ⟨r₀, hr₀S, hr₀0⟩ := exists_mem_activeSupport_step_eq_zero_of_lt_one hlt
        have hlt_card : (activeSupport x').card < n := by
          rw [← hcard]
          refine Finset.card_lt_card ⟨hsub_x', fun hall ↦ ?_⟩
          have hr_in := hall hr₀S
          rw [mem_activeSupport] at hr_in; dsimp [x'] at hr_in
          rw [stepSimplex_weights_apply, hr₀0] at hr_in
          exact lt_irrefl 0 hr_in
        have hih := ih _ hlt_card x' y' rfl
        have hfirst_eq := sum_mul_diff_weights_eq y hsub_x'
          ((activeSupport_modifyDist_subset x' y').trans hsub_x')
        have hy'_eq : ∑ r : Ω, y' r * ((modifyDist x' y').weights r - x'.weights r) =
            (1 - a) * ∑ r ∈ activeSupport x, normalizeOn y (activeSupport x) r *
              ((modifyDist x' y').weights r - x'.weights r) := by
          classical
          rw [← Finset.sum_subset (Finset.subset_univ (activeSupport x)), Finset.mul_sum]
          · exact Finset.sum_congr rfl fun r _ ↦ by
              simp only [y', Pi.smul_apply, smul_eq_mul, mul_assoc]
          · intro r _ hr
            rw [weights_eq_zero_of_notMem_activeSupport
                (fun h ↦ hr (hsub_x' (activeSupport_modifyDist_subset x' y' h))),
              weights_eq_zero_of_notMem_activeSupport (fun h ↦ hr (hsub_x' h)),
              sub_self, mul_zero]
        rw [hsplit]
        refine add_nonneg ?_ hsecond
        rw [hfirst_eq]
        exact nonneg_of_mul_nonneg_right (by linarith [hih, hy'_eq]) (sub_pos.mpr hlt)
      · rw [modifyDist_of_maxStepFraction_eq_one h0 heq]
        have hstep : (∑ r : Ω, y r * ((stepSimplex x y 1 zero_le_one
            (step_nonneg_of_le_maxStepFraction ⟨zero_le_one, heq.symm.le⟩)).weights r -
            x.weights r)) = ∑ r : Ω, y r * normalizeOn y (activeSupport x) r :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [stepSimplex_weights_apply, one_mul, add_sub_cancel_left]
        rw [hstep, sum_mul_normalizeOn_self]
        exact Finset.sum_nonneg fun r _ ↦ sq_nonneg _

/-- One discrete S2C modification step with any negative descent speed `ρ < 0` never increases
`s2cEntropy w ε`. -/
theorem s2cEntropy_modifyDist_le {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) (ε : Ω → ℝ) {ρ : ℝ} (hρ : ρ < 0) (x : StdSimplex ℝ Ω) :
    s2cEntropy w ε (modifyDist x (ρ • s2cGrad w ε x)) ≤ s2cEntropy w ε x := by
  let y := ρ • s2cGrad w ε x
  have htan := s2cEntropy_le_add_grad hw ε (activeSupport_modifyDist_subset x y)
  have hinner := sum_mul_modifyDist_sub_nonneg_aux (activeSupport x).card x y rfl
  have hscale : (∑ r : Ω, y r * ((modifyDist x y).weights r - x.weights r)) =
      ρ * ∑ r : Ω, s2cGrad w ε x r * ((modifyDist x y).weights r - x.weights r) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by simp only [y, Pi.smul_apply, smul_eq_mul, mul_assoc]
  linarith [nonpos_of_mul_nonneg_right (hscale ▸ hinner) hρ]

private lemma modifyDist_weights_eq_add_of_activeSupport_eq {Ω : Type*} [Fintype Ω]
    {x : StdSimplex ℝ Ω} {y : Ω → ℝ}
    (hsupp : activeSupport (modifyDist x y) = activeSupport x) (r : Ω) :
    (modifyDist x y).weights r = x.weights r + normalizeOn y (activeSupport x) r := by
  by_cases h0 : normalizeOn y (activeSupport x) = 0
  · rw [modifyDist_of_normalizeOn_eq_zero h0, h0]; simp
  · rcases lt_or_eq_of_le (maxStepFraction_le_one x y) with hlt | heq
    · exfalso
      rw [modifyDist_of_maxStepFraction_lt_one hlt] at hsupp
      let x' := stepSimplex x y (maxStepFraction x y) (maxStepFraction_pos x y).le
        (step_nonneg_of_le_maxStepFraction ⟨(maxStepFraction_pos x y).le, le_rfl⟩)
      let y' := (1 - maxStepFraction x y) • normalizeOn y (activeSupport x)
      obtain ⟨s, hsS, hs0⟩ := exists_mem_activeSupport_step_eq_zero_of_lt_one hlt
      have hs_in : s ∈ activeSupport x' :=
        activeSupport_modifyDist_subset x' y' (hsupp.symm ▸ hsS)
      rw [mem_activeSupport] at hs_in; dsimp [x'] at hs_in
      rw [stepSimplex_weights_apply, hs0] at hs_in
      exact lt_irrefl 0 hs_in
    · rw [modifyDist_of_maxStepFraction_eq_one h0 heq, stepSimplex_weights_apply, one_mul]

/-- When a discrete S2C step does not shrink `activeSupport x`, the change in `s2cEntropy w ε` is
bounded above by `ρ` times the squared active-face norm of the normalized gradient. -/
theorem s2cEntropy_modifyDist_le_add_sq {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω)
    (hsupp : activeSupport (modifyDist x (ρ • s2cGrad w ε x)) = activeSupport x) :
    s2cEntropy w ε (modifyDist x (ρ • s2cGrad w ε x)) ≤
      s2cEntropy w ε x +
        ρ * ∑ r ∈ activeSupport x, (normalizeOn (s2cGrad w ε x) (activeSupport x) r) ^ 2 := by
  let y := ρ • s2cGrad w ε x
  have htan := s2cEntropy_le_add_grad hw ε (activeSupport_modifyDist_subset x y)
  have hdiff : ∀ r : Ω, (modifyDist x y).weights r - x.weights r =
      ρ * normalizeOn (s2cGrad w ε x) (activeSupport x) r := fun r ↦ by
    rw [modifyDist_weights_eq_add_of_activeSupport_eq hsupp r, add_sub_cancel_left]
    simp only [normalizeOn_smul, Pi.smul_apply, smul_eq_mul]
  have hinner : ∑ r : Ω, s2cGrad w ε x r * ((modifyDist x y).weights r - x.weights r) =
      ρ * ∑ r ∈ activeSupport x, (normalizeOn (s2cGrad w ε x) (activeSupport x) r) ^ 2 := by
    simp_rw [hdiff]
    calc
      ∑ r : Ω, s2cGrad w ε x r * (ρ * normalizeOn (s2cGrad w ε x) (activeSupport x) r)
        = ρ * ∑ r : Ω, s2cGrad w ε x r * normalizeOn (s2cGrad w ε x) (activeSupport x) r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ρ * ∑ r ∈ activeSupport x,
            (normalizeOn (s2cGrad w ε x) (activeSupport x) r) ^ 2 := by
          rw [sum_mul_normalizeOn_self]
  linarith

private lemma refusalEntropy_nonneg_of_mem_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    0 ≤ refusalEntropy a := by
  rcases eq_or_lt_of_le ha0 with rfl | hpos
  · simp
  · rw [refusalEntropy_def]
    have hexp : 1 ≤ Real.exp 1 / a := by
      rw [le_div_iff₀ hpos, one_mul]
      have h1e : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact ha1.trans h1e
    exact mul_nonneg ha0 (Real.logb_nonneg one_lt_two hexp)

private lemma s2cEntropy_lower_bound {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) (ε : Ω → ℝ) (z : StdSimplex ℝ Ω) :
    -(∑ r : Ω, |ε r|) ≤ s2cEntropy w ε z := by
  rw [s2cEntropy_def]
  have hwE : 0 ≤ weightedEntropy w z := by
    rw [weightedEntropy_def]
    refine Finset.sum_nonneg fun S _ ↦ mul_nonneg (hw S) ?_
    exact refusalEntropy_nonneg_of_mem_Icc (subsetProb_nonneg z S) (subsetProb_le_one z S)
  have hlin : -(∑ r : Ω, |ε r|) ≤ ∑ r : Ω, ε r * z.weights r := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have h1 : -(|ε r| * z.weights r) ≤ ε r * z.weights r := by
      have := neg_abs_le (ε r); nlinarith [z.weights_nonneg r]
    have h2 : -|ε r| ≤ -(|ε r| * z.weights r) := by
      nlinarith [abs_nonneg (ε r), z.weights_apply_le_one r]
    exact h2.trans h1
  linarith

/-- Finite-step face-shrinking lemma: along any discrete S2C trajectory with `w ≥ 0` and `ρ < 0`,
if the normalized gradient at step `0` is nonzero on `activeSupport (seq 0)`, the active support
strictly decreases in cardinality after finitely many iterations. -/
theorem exists_card_activeSupport_lt {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} {ρ : ℝ} (hρ : ρ < 0)
    {seq : ℕ → StdSimplex ℝ Ω}
    (hstep : ∀ k, seq (k + 1) = modifyDist (seq k) (ρ • s2cGrad w ε (seq k)))
    (hne0 : normalizeOn (s2cGrad w ε (seq 0)) (activeSupport (seq 0)) ≠ 0) :
    ∃ k : ℕ, (activeSupport (seq k)).card < (activeSupport (seq 0)).card := by
  by_contra hnot
  push Not at hnot
  let S := activeSupport (seq 0)
  have hsub_all : ∀ k : ℕ, activeSupport (seq k) ⊆ S := by
    intro k; induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih => rw [hstep k]; exact (activeSupport_modifyDist_subset _ _).trans ih
  have hsupp_eq : ∀ k : ℕ, activeSupport (seq k) = S := fun k ↦
    Finset.eq_of_subset_of_card_le (hsub_all k) (hnot k)
  let u : ℕ → Ω → ℝ := fun k ↦ normalizeOn (s2cGrad w ε (seq k)) S
  have hweights_step : ∀ k r, (seq (k + 1)).weights r - (seq k).weights r = ρ * u k r := by
    intro k r
    have hsupp_k : activeSupport (modifyDist (seq k) (ρ • s2cGrad w ε (seq k))) =
        activeSupport (seq k) := by rw [← hstep k, hsupp_eq (k + 1), hsupp_eq k]
    rw [hstep k, modifyDist_weights_eq_add_of_activeSupport_eq hsupp_k r, add_sub_cancel_left]
    simp only [u, hsupp_eq k, normalizeOn_smul, Pi.smul_apply, smul_eq_mul]
  have hnorm_mono : ∀ k : ℕ, ∑ r ∈ S, (u k r) ^ 2 ≤ ∑ r ∈ S, (u (k + 1) r) ^ 2 := by
    intro k
    have h1 := s2cEntropy_le_add_grad hw ε
      (show activeSupport (seq (k + 1)) ⊆ activeSupport (seq k) by rw [hsupp_eq, hsupp_eq])
    have h2 := s2cEntropy_le_add_grad hw ε
      (show activeSupport (seq k) ⊆ activeSupport (seq (k + 1)) by rw [hsupp_eq, hsupp_eq])
    have hsum_pos : 0 ≤ ∑ r : Ω,
        (s2cGrad w ε (seq k) r - s2cGrad w ε (seq (k + 1)) r) *
          ((seq (k + 1)).weights r - (seq k).weights r) := by
      have hcomb : (∑ r : Ω, (s2cGrad w ε (seq k) r - s2cGrad w ε (seq (k + 1)) r) *
            ((seq (k + 1)).weights r - (seq k).weights r)) =
          (∑ r : Ω, s2cGrad w ε (seq k) r * ((seq (k + 1)).weights r - (seq k).weights r)) +
            ∑ r : Ω, s2cGrad w ε (seq (k + 1)) r *
              ((seq k).weights r - (seq (k + 1)).weights r) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      linarith
    have hproj : ∑ r : Ω, (s2cGrad w ε (seq k) r - s2cGrad w ε (seq (k + 1)) r) *
          ((seq (k + 1)).weights r - (seq k).weights r) =
        ρ * ∑ r ∈ S, (u k r - u (k + 1) r) * u k r := by
      simp_rw [hweights_step k]
      have hpull : (∑ r : Ω, (s2cGrad w ε (seq k) r - s2cGrad w ε (seq (k + 1)) r) *
            (ρ * u k r)) =
          ρ * ∑ r : Ω, (s2cGrad w ε (seq k) r - s2cGrad w ε (seq (k + 1)) r) * u k r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      rw [hpull, sum_mul_of_support_subset_sum_zero _ _ S
        (fun r hr ↦ normalizeOn_of_notMem _ hr) (sum_normalizeOn_eq_zero _ S)]
      refine congrArg (ρ * ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
      simp only [u, normalizeOn_of_mem _ hr, Finset.sum_sub_distrib, sub_div]; ring
    have hdot_le : ∑ r ∈ S, (u k r - u (k + 1) r) * u k r ≤ 0 :=
      nonpos_of_mul_nonneg_right (hproj ▸ hsum_pos) hρ
    have hsq_diff : 0 ≤ ∑ r ∈ S, (u (k + 1) r - u k r) ^ 2 :=
      Finset.sum_nonneg fun r _ ↦ sq_nonneg _
    have hid : (∑ r ∈ S, (u (k + 1) r) ^ 2) - ∑ r ∈ S, (u k r) ^ 2 =
        (∑ r ∈ S, (u (k + 1) r - u k r) ^ 2) - 2 * ∑ r ∈ S, (u k r - u (k + 1) r) * u k r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    linarith
  let c := ∑ r ∈ S, (u 0 r) ^ 2
  have hc_pos : 0 < c := sum_sq_normalizeOn_pos_iff.mpr hne0
  have hc_le : ∀ k : ℕ, c ≤ ∑ r ∈ S, (u k r) ^ 2 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hnorm_mono k)
  have hent_dec : ∀ k : ℕ, s2cEntropy w ε (seq k) ≤ s2cEntropy w ε (seq 0) + (k : ℝ) * (ρ * c) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hsupp_k : activeSupport (modifyDist (seq k) (ρ • s2cGrad w ε (seq k))) =
          activeSupport (seq k) := by rw [← hstep k, hsupp_eq (k + 1), hsupp_eq k]
      have hstep_dec := s2cEntropy_modifyDist_le_add_sq hw ε ρ (seq k) hsupp_k
      rw [← hstep k, hsupp_eq k] at hstep_dec
      have hρc : ρ * ∑ r ∈ S, (u k r) ^ 2 ≤ ρ * c :=
        mul_le_mul_of_nonpos_left (hc_le k) hρ.le
      push_cast; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((s2cEntropy w ε (seq 0) + ∑ r : Ω, |ε r|) / (-(ρ * c)))
  have hmul_K := (div_lt_iff₀ (neg_pos.mpr (mul_neg_of_neg_of_pos hρ hc_pos))).mp hK
  have hlb := s2cEntropy_lower_bound hw ε (seq K)
  have hub := hent_dec K
  linarith

/-- Discrete S2C gradient descent terminates in finitely many steps at a determined point-mass
distribution whenever no non-determined iterate is active-face stationary. -/
theorem s2cIter_terminates_of_nonstationary {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} {ρ : ℝ} (hρ : ρ < 0) (x : StdSimplex ℝ Ω)
    (hnonstat : ∀ k, ¬ IsDetermined (s2cIter w ε ρ x k) →
      normalizeOn (s2cGrad w ε (s2cIter w ε ρ x k))
        (activeSupport (s2cIter w ε ρ x k)) ≠ 0) :
    ∃ K : ℕ, ∃ r : Ω, ∀ k ≥ K, s2cIter w ε ρ x k = StdSimplex.single r := by
  suffices ∀ n : ℕ, ∀ K₀ : ℕ, (activeSupport (s2cIter w ε ρ x K₀)).card = n →
      ∃ K : ℕ, ∃ r : Ω, ∀ k ≥ K, s2cIter w ε ρ x k = StdSimplex.single r from this _ 0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K₀ hcard
    by_cases hdet : IsDetermined (s2cIter w ε ρ x K₀)
    · obtain ⟨r, hr⟩ := isDetermined_iff_exists_single (s2cIter w ε ρ x K₀) |>.mp hdet
      refine ⟨K₀, r, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction m with
      | zero => simpa using hr
      | succ m ihm => rw [Nat.add_succ, s2cIter_succ, ihm, modifyDist_single]
    · have hne0 := hnonstat K₀ hdet
      let seq : ℕ → StdSimplex ℝ Ω := fun m ↦ s2cIter w ε ρ x (K₀ + m)
      have hstep : ∀ m, seq (m + 1) = modifyDist (seq m) (ρ • s2cGrad w ε (seq m)) := fun m ↦ by
        dsimp [seq]; rw [Nat.add_succ, s2cIter_succ]
      obtain ⟨m, hm⟩ := exists_card_activeSupport_lt hw hρ hstep (by simpa [seq] using hne0)
      exact ih _ (by simpa [seq, hcard] using hm) (K₀ + m) rfl

/-- Under nonstationarity of non-determined iterates, `s2cIter w ε ρ x` eventually stabilizes at
the conscious choice `StdSimplex.single (s2cChoice w ε ρ x)`. -/
theorem s2cIter_eventually_eq_s2cChoice {Ω : Type*} [Fintype Ω] [Nonempty Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} {ρ : ℝ} (hρ : ρ < 0) (x : StdSimplex ℝ Ω)
    (hnonstat : ∀ k, ¬ IsDetermined (s2cIter w ε ρ x k) →
      normalizeOn (s2cGrad w ε (s2cIter w ε ρ x k))
        (activeSupport (s2cIter w ε ρ x k)) ≠ 0) :
    ∃ K : ℕ, ∀ k ≥ K, s2cIter w ε ρ x k = StdSimplex.single (s2cChoice w ε ρ x) := by
  obtain ⟨K, r, hK⟩ := s2cIter_terminates_of_nonstationary hw hρ x hnonstat
  have hchoice : s2cChoice w ε ρ x = r := by
    rw [s2cChoice_def]
    exact limitScenario_eq_of_eventually_single ⟨K, hK⟩
  exact ⟨K, fun k hk ↦ hchoice ▸ hK k hk⟩

private lemma weightedEntropy_le_of_normalizeOn_grad_eq_zero {Ω : Type*} [Fintype Ω]
    {w : Finset Ω → ℝ} (hw : ∀ S, 0 ≤ w S) {x z : StdSimplex ℝ Ω}
    (hsupp : activeSupport z ⊆ activeSupport x)
    (hstat : normalizeOn (weightedEntropyGrad w x) (activeSupport x) = 0) :
    weightedEntropy w z ≤ weightedEntropy w x := by
  have htan := s2cEntropy_le_add_grad hw 0 hsupp
  simp only [s2cEntropy_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    s2cGrad_apply] at htan
  let d : Ω → ℝ := fun r ↦ z.weights r - x.weights r
  have hd_out : ∀ r, r ∉ activeSupport x → d r = 0 := fun r hr ↦ by
    dsimp [d]
    rw [weights_eq_zero_of_notMem_activeSupport (fun hz ↦ hr (hsupp hz)),
      weights_eq_zero_of_notMem_activeSupport hr, sub_self]
  have hd_sum : ∑ r ∈ activeSupport x, d r = 0 := by
    classical
    rw [Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ hd_out r hr]
    simp [d, Finset.sum_sub_distrib, z.total_of_fintype, x.total_of_fintype]
  have hinner : ∑ r : Ω, weightedEntropyGrad w x r * (z.weights r - x.weights r) = 0 := by
    change ∑ r : Ω, weightedEntropyGrad w x r * d r = 0
    rw [sum_mul_of_support_subset_sum_zero _ _ (activeSupport x) hd_out hd_sum, hstat]
    simp
  linarith

private lemma activeSupport_s2cTiebreakStep_subset {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ) (x : StdSimplex ℝ Ω) :
    activeSupport (s2cTiebreakStep w ε ρ x) ⊆ activeSupport x := by
  by_cases h : normalizeOn (weightedEntropyGrad w x) (activeSupport x) = 0
  · rw [s2cTiebreakStep_of_eq_zero h]; exact activeSupport_modifyDist_subset x (ρ • ε)
  · rw [s2cTiebreakStep_of_ne_zero h]
    exact activeSupport_modifyDist_subset x (ρ • weightedEntropyGrad w x)

private lemma s2cTiebreakIter_exists_card_lt {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} (hε : Function.Injective ε) {ρ : ℝ} (hρ : ρ < 0)
    (x : StdSimplex ℝ Ω) (K₀ : ℕ) (hndet : ¬ IsDetermined (s2cTiebreakIter w ε ρ x K₀)) :
    ∃ m : ℕ, (activeSupport (s2cTiebreakIter w ε ρ x (K₀ + m))).card <
      (activeSupport (s2cTiebreakIter w ε ρ x K₀)).card := by
  by_contra hstay
  push Not at hstay
  let z : ℕ → StdSimplex ℝ Ω := fun m ↦ s2cTiebreakIter w ε ρ x (K₀ + m)
  let S := activeSupport (z 0)
  have hz_step : ∀ m : ℕ, z (m + 1) = s2cTiebreakStep w ε ρ (z m) := fun m ↦ by
    dsimp [z]; rw [Nat.add_succ, s2cTiebreakIter_succ]
  have hsub_all : ∀ m : ℕ, activeSupport (z m) ⊆ S := fun m ↦ by
    induction m with
    | zero => exact Finset.Subset.rfl
    | succ m ihm =>
      rw [hz_step m]
      exact (activeSupport_s2cTiebreakStep_subset w ε ρ (z m)).trans ihm
  have hsupp_eq : ∀ m : ℕ, activeSupport (z m) = S := fun m ↦
    Finset.eq_of_subset_of_card_le (hsub_all m) (hstay m)
  have hg0 : ∀ y : StdSimplex ℝ Ω, s2cGrad w 0 y = weightedEntropyGrad w y := fun y ↦ by
    ext r; simp
  have hE_mono : ∀ m : ℕ, weightedEntropy w (z (m + 1)) ≤ weightedEntropy w (z m) := by
    intro m; rw [hz_step m]
    by_cases hu : normalizeOn (weightedEntropyGrad w (z m)) (activeSupport (z m)) = 0
    · rw [s2cTiebreakStep_of_eq_zero hu]
      exact weightedEntropy_le_of_normalizeOn_grad_eq_zero hw
        (activeSupport_modifyDist_subset _ _) hu
    · rw [s2cTiebreakStep_of_ne_zero hu]
      simpa [s2cEntropy_def, hg0] using s2cEntropy_modifyDist_le hw 0 hρ (z m)
  have hE_le : ∀ {a b : ℕ}, a ≤ b → weightedEntropy w (z b) ≤ weightedEntropy w (z a) := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ihd => exact (hE_mono (a + d)).trans ihd
  by_cases hall_ne : ∃ M : ℕ, ∀ m ≥ M, normalizeOn (weightedEntropyGrad w (z m)) S ≠ 0
  · obtain ⟨M, hM⟩ := hall_ne
    let seq1 : ℕ → StdSimplex ℝ Ω := fun j ↦ z (M + j)
    have hstep1 : ∀ j, seq1 (j + 1) = modifyDist (seq1 j) (ρ • s2cGrad w 0 (seq1 j)) := fun j ↦ by
      dsimp [seq1]
      rw [Nat.add_succ, hz_step (M + j), s2cTiebreakStep_of_ne_zero, hg0]
      rw [hsupp_eq (M + j)]
      exact hM (M + j) (Nat.le_add_right M j)
    have hne1 : normalizeOn (s2cGrad w 0 (seq1 0)) (activeSupport (seq1 0)) ≠ 0 := by
      rw [hg0]; change normalizeOn (weightedEntropyGrad w (z M)) (activeSupport (z M)) ≠ 0
      rw [hsupp_eq M]; exact hM M le_rfl
    obtain ⟨j, hj⟩ := exists_card_activeSupport_lt hw hρ hstep1 hne1
    have hj' : (activeSupport (z (M + j))).card < (activeSupport (z M)).card := hj
    rw [hsupp_eq (M + j), hsupp_eq M] at hj'
    exact lt_irrefl S.card hj'
  · push Not at hall_ne
    obtain ⟨k0, -, hk0⟩ := hall_ne 0
    have hall_eq_zero : ∀ j ≥ k0, normalizeOn (weightedEntropyGrad w (z j)) S = 0 := by
      intro j hj; by_contra hj_ne
      obtain ⟨m, hm_ge, hm_zero⟩ := hall_ne (j + 1)
      have hj_ne' : normalizeOn (weightedEntropyGrad w (z j)) (activeSupport (z j)) ≠ 0 := by
        rwa [hsupp_eq j]
      have hsupp_j : activeSupport (modifyDist (z j) (ρ • s2cGrad w 0 (z j))) =
          activeSupport (z j) := by
        rw [hg0, ← s2cTiebreakStep_of_ne_zero hj_ne', ← hz_step j, hsupp_eq (j + 1), hsupp_eq j]
      have hstrict_sq := s2cEntropy_modifyDist_le_add_sq hw 0 ρ (z j) hsupp_j
      simp only [s2cEntropy_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
        add_zero] at hstrict_sq
      rw [hg0, ← s2cTiebreakStep_of_ne_zero hj_ne', ← hz_step j, hsupp_eq j] at hstrict_sq
      have hsq_pos : 0 < ∑ r ∈ S, (normalizeOn (weightedEntropyGrad w (z j)) S r) ^ 2 :=
        sum_sq_normalizeOn_pos_iff.mpr hj_ne
      have hstrict : weightedEntropy w (z (j + 1)) < weightedEntropy w (z j) := by
        linarith [mul_neg_of_neg_of_pos hρ hsq_pos]
      have hchain1 := hE_le hj
      have hchain2 := hE_le hm_ge
      have hrev : weightedEntropy w (z k0) ≤ weightedEntropy w (z m) :=
        weightedEntropy_le_of_normalizeOn_grad_eq_zero hw
          (by rw [hsupp_eq k0, hsupp_eq m]) (by rwa [hsupp_eq m])
      linarith
    let seq2 : ℕ → StdSimplex ℝ Ω := fun j ↦ z (k0 + j)
    have hg_lin : ∀ y : StdSimplex ℝ Ω, s2cGrad 0 ε y = ε := by
      classical
      intro y; ext r; rw [s2cGrad_apply, weightedEntropyGrad_apply]; simp
    have hstep2 : ∀ j, seq2 (j + 1) = modifyDist (seq2 j) (ρ • s2cGrad 0 ε (seq2 j)) := fun j ↦ by
      dsimp [seq2]
      rw [Nat.add_succ, hz_step (k0 + j), s2cTiebreakStep_of_eq_zero, hg_lin]
      rw [hsupp_eq (k0 + j)]
      exact hall_eq_zero (k0 + j) (Nat.le_add_right k0 j)
    have hcard_gt_one : 1 < S.card := by
      have hpos : 0 < S.card := (activeSupport_nonempty (z 0)).card_pos
      have hne1 : S.card ≠ 1 :=
        mt (isDetermined_iff_card_activeSupport_eq_one (s2cTiebreakIter w ε ρ x K₀)).mpr hndet
      omega
    obtain ⟨r1, hr1, r2, hr2, hr12⟩ := Finset.one_lt_card.mp hcard_gt_one
    have hne_eps : normalizeOn (s2cGrad 0 ε (seq2 0)) (activeSupport (seq2 0)) ≠ 0 := by
      rw [hg_lin]; change normalizeOn ε (activeSupport (z k0)) ≠ 0; rw [hsupp_eq k0]
      intro hzero
      have h1 : normalizeOn ε S r1 = 0 := congr_fun hzero r1
      have h2 : normalizeOn ε S r2 = 0 := congr_fun hzero r2
      rw [normalizeOn_of_mem ε hr1] at h1
      rw [normalizeOn_of_mem ε hr2] at h2
      exact hr12 (hε (by linarith))
    obtain ⟨j, hj⟩ := exists_card_activeSupport_lt (fun _ ↦ le_rfl) hρ hstep2 hne_eps
    have hj' : (activeSupport (z (k0 + j))).card < (activeSupport (z k0)).card := hj
    rw [hsupp_eq (k0 + j), hsupp_eq k0] at hj'
    exact lt_irrefl S.card hj'

/-- Unconditional finite-step termination of symmetry-breaking S2C gradient descent: for any
nonnegative subset weights `w ≥ 0`, negative descent speed `ρ < 0`, injective tie-breaking vector
`ε`, and arbitrary initial distribution `x`, `s2cTiebreakIter w ε ρ x` terminates in finitely
many steps at a determined point-mass distribution. -/
theorem s2cTiebreakIter_terminates {Ω : Type*} [Fintype Ω] {w : Finset Ω → ℝ}
    (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} (hε : Function.Injective ε) {ρ : ℝ} (hρ : ρ < 0)
    (x : StdSimplex ℝ Ω) :
    ∃ K : ℕ, ∃ r : Ω, ∀ k ≥ K, s2cTiebreakIter w ε ρ x k = StdSimplex.single r := by
  suffices ∀ n : ℕ, ∀ K₀ : ℕ, (activeSupport (s2cTiebreakIter w ε ρ x K₀)).card = n →
      ∃ K : ℕ, ∃ r : Ω, ∀ k ≥ K, s2cTiebreakIter w ε ρ x k = StdSimplex.single r from this _ 0 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K₀ hcard
    by_cases hdet : IsDetermined (s2cTiebreakIter w ε ρ x K₀)
    · obtain ⟨r, hr⟩ := isDetermined_iff_exists_single (s2cTiebreakIter w ε ρ x K₀) |>.mp hdet
      refine ⟨K₀, r, fun k hk ↦ ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      clear hk
      induction m with
      | zero => simpa using hr
      | succ m ihm => rw [Nat.add_succ, s2cTiebreakIter_succ, ihm, s2cTiebreakStep_single]
    · obtain ⟨m, hm⟩ := s2cTiebreakIter_exists_card_lt hw hε hρ x K₀ hdet
      exact ih _ (hcard ▸ hm) (K₀ + m) rfl

/-- For any injective tie-breaking vector `ε` and negative speed `ρ < 0`, `s2cTiebreakIter`
eventually equals `StdSimplex.single (s2cTiebreakChoice w ε ρ x)`. -/
theorem s2cTiebreakIter_eventually_eq_s2cTiebreakChoice {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {w : Finset Ω → ℝ} (hw : ∀ S, 0 ≤ w S) {ε : Ω → ℝ} (hε : Function.Injective ε)
    {ρ : ℝ} (hρ : ρ < 0) (x : StdSimplex ℝ Ω) :
    ∃ K : ℕ, ∀ k ≥ K,
      s2cTiebreakIter w ε ρ x k = StdSimplex.single (s2cTiebreakChoice w ε ρ x) := by
  obtain ⟨K, r, hK⟩ := s2cTiebreakIter_terminates hw hε hρ x
  have hchoice : s2cTiebreakChoice w ε ρ x = r := by
    rw [s2cTiebreakChoice_def]
    exact limitScenario_eq_of_eventually_single ⟨K, hK⟩
  exact ⟨K, fun k hk ↦ hchoice ▸ hK k hk⟩

end Papers.arxiv_2510_06297
