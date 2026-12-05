module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, "A $\sqrt{2}$-accelerated
   FISTA for composite strongly convex problems", arXiv:2509.09295,
   https://arxiv.org/abs/2509.09295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09295.ConvergenceAnalysis
public import Papers.arxiv_2509_09295.WeaklyConvexPenalties

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Section 6 Benchmark Convergence and Theorem 6 Negative-Modulus Counterexample

This module formalizes the Section 6 $d = 10000$ synthetic MCP benchmark convergence guarantee
and the objective-level counterexample refuting Equation `(4)` when `μ_g < 0`,
for Kansei Ushiyama, *A $\sqrt{2}$-accelerated FISTA for composite strongly convex problems*
(`arXiv:2509.09295`), proved under standard Lean axioms.

## Main declarations

* **Objective-level counterexample to Theorem 6, Equation `(4)`, for `μ_g < 0`**:
  `not_cord21_of_neg_mu_g`.
* **Section 6 $d = 10000$ synthetic MCP benchmark convergence (Equation `(26)`)**:
  `ushiyamaBenchmarkInitX`, `ushiyamaBenchmark_prox_reformulation`,
  `ushiyamaBenchmark_sr2Fista_convergence`.

## Source correspondence

Anchored to `main.tex`:

* Theorem 6, Equation `(4)`: `not_cord21_of_neg_mu_g`.
* Section 6, Equation `(26)`:
  `ushiyamaBenchmarkInitX`, `ushiyamaBenchmark_prox_reformulation`,
  `ushiyamaBenchmark_sr2Fista_convergence`.

## Formalization notes

See `README.md#formalization-notes` Item 2: `not_cord21_of_neg_mu_g` exhibits a concrete
composite objective on `H = ℝ` with `L_g = 1`, `μ_g = -1 < 0`, and `μ_h = 1` violating the
`2 * L_g / k ^ 2` bound of Equation `(4)` at `k = 8`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Set Topology
open scoped NNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2509_09295

section Cord21Counterexample

private lemma sr2WeightSeq_one_neg_one_step (k : ℕ) :
    sr2WeightSeq 1 (-1) 1 (k + 1) =
      sr2WeightSeq 1 (-1) 1 k + (1 + Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 k + 1)) / 2 := by
  rw [sr2WeightSeq_succ, sr2StepNext_def]
  ring_nf

private lemma sr2WeightSeq_one_neg_one_diff_sq (k : ℕ) :
    (sr2WeightSeq 1 (-1) 1 (k + 1) - sr2WeightSeq 1 (-1) 1 k) ^ 2 =
      sr2WeightSeq 1 (-1) 1 (k + 1) := by
  have hquad := @sr2StepNext_quad_eq (1 : ℝ) (-1 : ℝ) (1 : ℝ) (sr2WeightSeq 1 (-1) 1 k)
    (by norm_num) (by norm_num) (sr2WeightSeq_nonneg (by norm_num) (by norm_num) k)
  rw [← sr2WeightSeq_succ] at hquad
  norm_num only [sub_neg_eq_add, neg_add_cancel, zero_mul, add_zero, mul_one] at hquad
  linarith

private lemma sr2WeightSeq_one_neg_one_bounds :
    sr2WeightSeq 1 (-1) 1 0 = 0 ∧ sr2WeightSeq 1 (-1) 1 1 = 1 ∧
    sr2WeightSeq 1 (-1) 1 2 < 21 / 8 ∧ sr2WeightSeq 1 (-1) 1 3 < 193 / 40 ∧
    sr2WeightSeq 1 (-1) 1 4 < 38 / 5 ∧ sr2WeightSeq 1 (-1) 1 5 < 11 ∧
    sr2WeightSeq 1 (-1) 1 6 < 15 ∧ sr2WeightSeq 1 (-1) 1 7 < 39 / 2 ∧
    sr2WeightSeq 1 (-1) 1 8 < 49 / 2 ∧ 16 ≤ sr2WeightSeq 1 (-1) 1 8 := by
  have h0 : sr2WeightSeq 1 (-1) 1 0 = 0 := sr2WeightSeq_zero 1 (-1) 1
  have h1 : sr2WeightSeq 1 (-1) 1 1 = 1 := by rw [sr2WeightSeq_one]; norm_num
  have hs5 : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h2 : sr2WeightSeq 1 (-1) 1 2 < 21 / 8 := by
    rw [sr2WeightSeq_one_neg_one_step, h1]; norm_num at *; linarith
  have hs2 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 2 + 1) < 17 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h3 : sr2WeightSeq 1 (-1) 1 3 < 193 / 40 := by
    rw [sr2WeightSeq_one_neg_one_step]; linarith
  have hs3 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 3 + 1) < 91 / 20 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h4 : sr2WeightSeq 1 (-1) 1 4 < 38 / 5 := by
    rw [sr2WeightSeq_one_neg_one_step]; linarith
  have hs4 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 4 + 1) < 29 / 5 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h5 : sr2WeightSeq 1 (-1) 1 5 < 11 := by
    rw [sr2WeightSeq_one_neg_one_step]; linarith
  have hs5' : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 5 + 1) < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h6 : sr2WeightSeq 1 (-1) 1 6 < 15 := by
    rw [sr2WeightSeq_one_neg_one_step]; linarith
  have hs6 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 6 + 1) < 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h7 : sr2WeightSeq 1 (-1) 1 7 < 39 / 2 := by
    rw [sr2WeightSeq_one_neg_one_step]; linarith
  have hs7 : Real.sqrt (4 * sr2WeightSeq 1 (-1) 1 7 + 1) < 9 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have h8 : sr2WeightSeq 1 (-1) 1 8 < 49 / 2 := by
    rw [sr2WeightSeq_one_neg_one_step]; linarith
  have h8_lb : 16 ≤ sr2WeightSeq 1 (-1) 1 8 := by
    have hq := quad_growth_sub_le_sr2WeightSeq (L_g := (1 : ℝ)) (μ_g := (-1 : ℝ)) (μ_h := (1 : ℝ))
      (by norm_num) (by norm_num) 8
    linarith [show ((8 : ℕ) : ℝ) ^ 2 / (2 * (1 - (-1 : ℝ))) = 16 by norm_num]
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h8_lb⟩

/-- **Objective-level counterexample refuting the `L_g` sublinear constant in Theorem 6
(`\label{cord21}`, Equation `(4)`) when `μ_g < 0`.** On `H = ℝ` with `L_g = 1`, `μ_g = -1`,
`μ_h = 1` (`μ_g + μ_h = 0`), `g(x) = -1/2 * x^2`, `h(x) = 1/2 * x^2 + 7/100 * |x|`, initial point
`x₀ = 1`, and unique minimizer `xStar = 0`, all standing composite hypotheses hold yet at `k = 8`
`compositeObj g h (sr2FistaX g h 1 (-1) 1 1 8) - compositeObj g h 0 > 2 * 1 / 8 ^ 2 * ‖1 - 0‖ ^ 2`.
-/
theorem not_cord21_of_neg_mu_g :
    let g : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x ^ 2
    let h : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 + (7 / 100 : ℝ) * |x| : ℝ) : EReal)
    Differentiable ℝ g ∧
      StrongConvexOn Set.univ (-1) g ∧
      (∀ x y : ℝ, ‖∇ g x - ∇ g y‖ ≤ 1 * ‖x - y‖) ∧
      TauCeti.IsProper h ∧
      LowerSemicontinuous h ∧
      TauCeti.GeodesicallyConvex 1 h ∧
      IsMinOn (TauCeti.erealCompositeObj g h) Set.univ (0 : ℝ) ∧
      (2 * (1 : ℝ) / (8 : ℝ) ^ 2 * ‖(1 : ℝ) - 0‖ ^ 2 <
        TauCeti.compositeObj g h (sr2FistaX g h 1 (-1) 1 1 8) - TauCeti.compositeObj g h 0) := by
  dsimp only
  set g : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * x ^ 2
  set h : ℝ → EReal := fun x ↦ (((1 / 2 : ℝ) * x ^ 2 + (7 / 100 : ℝ) * |x| : ℝ) : EReal)
  have hg_hasDeriv : ∀ x : ℝ, HasDerivAt g (-x) x := fun x ↦ by
    have hp : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    convert hp.const_mul (-(1 / 2 : ℝ)) using 1; ring
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_hasDeriv x).differentiableAt
  have hg_grad : ∀ x : ℝ, ∇ g x = -x := fun x ↦ (hg_hasDeriv x).hasGradientAt.gradient
  have hg_conv : StrongConvexOn Set.univ (-1 : ℝ) g := by
    rw [strongConvexOn_iff_convex]
    refine (convexOn_const (0 : ℝ) convex_univ).congr fun x _ ↦ ?_
    simp [g, Real.norm_eq_abs, sq_abs]; ring
  have hg_lip : ∀ x y : ℝ, ‖∇ g x - ∇ g y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [hg_grad x, hg_grad y, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      show -x - -y = -(x - y) by ring, abs_neg]
  have hh_prop : TauCeti.IsProper h := TauCeti.isProper_coe _
  have hh_lsc : LowerSemicontinuous h :=
    (EReal.continuous_coe_iff.2 (by fun_prop :
      Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + (7 / 100 : ℝ) * |x|)).lowerSemicontinuous
  have hh_gc : TauCeti.GeodesicallyConvex 1 h := by
    have hsc : StrongConvexOn Set.univ 1
        (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + (7 / 100 : ℝ) * |x|) := by
      rw [strongConvexOn_iff_convex]
      have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (7 / 100 : ℝ) * |x|) :=
        ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
          have hab : |a * x + b * y| ≤ a * |x| + b * |y| := by
            simpa [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)
          simp only [smul_eq_mul]
          nlinarith⟩
      refine hconv.congr fun x _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs]
    exact hsc.geodesicallyConvex
  have hmin : IsMinOn (TauCeti.erealCompositeObj g h) Set.univ (0 : ℝ) := by
    rw [isMinOn_univ_iff]; intro x
    change (((g 0 + ((1 / 2 : ℝ) * 0 ^ 2 + (7 / 100 : ℝ) * |0|) : ℝ) : EReal)) ≤
      ((g x + ((1 / 2 : ℝ) * x ^ 2 + (7 / 100 : ℝ) * |x|) : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]; simp only [g, abs_zero]
    have habs : 0 ≤ (7 / 100 : ℝ) * |x| := by positivity
    linarith
  refine ⟨hg_diff, hg_conv, hg_lip, hh_prop, hh_lsc, hh_gc, hmin, ?_⟩
  set A := sr2WeightSeq 1 (-1) 1
  set x := sr2FistaX g h 1 (-1) 1 1
  set v := sr2FistaV g h 1 (-1) 1 1
  have hA_strict : StrictMono A := sr2WeightSeq_strictMono (by norm_num) (by norm_num)
  have hA_nonneg : ∀ k : ℕ, 0 ≤ A k := sr2WeightSeq_nonneg (by norm_num) (by norm_num)
  have hA_pos : ∀ k : ℕ, 0 < A (k + 1) :=
    fun k ↦ sr2WeightSeq_pos_succ (by norm_num) (by norm_num) k
  have hprox_formula : ∀ y : ℝ, (7 / 100 : ℝ) ≤ y →
      TauCeti.proximalMap h (Real.toNNReal 1) y = (y - (7 / 100 : ℝ)) / 2 := by
    intro y hy; symm
    refine (smul_sub_mem_innerFrechetSubdiff_iff_eq_proximalMap hh_prop hh_lsc hh_gc
      (by norm_num) (by norm_num)).1 ?_
    rw [innerFrechetSubdiff_eq_strongSubdifferential hh_prop.ne_bot hh_gc,
      TauCeti.mem_strongSubdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun z ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    change (1 / 2 : ℝ) * ((y - 7 / 100) / 2) ^ 2 + (7 / 100 : ℝ) * |(y - 7 / 100) / 2| +
        (⟪(1 : ℝ)⁻¹ • (y - (y - 7 / 100) / 2), z - (y - 7 / 100) / 2⟫_ℝ +
          (1 / 2 : ℝ) * ‖z - (y - 7 / 100) / 2‖ ^ 2) ≤
      (1 / 2 : ℝ) * z ^ 2 + (7 / 100 : ℝ) * |z|
    have hinner : ⟪(1 : ℝ)⁻¹ • (y - (y - 7 / 100) / 2), z - (y - 7 / 100) / 2⟫_ℝ =
        (y - (y - 7 / 100) / 2) * (z - (y - 7 / 100) / 2) := by
      rw [inv_one, one_smul, RCLike.inner_apply, conj_trivial]; ring
    rw [hinner, Real.norm_eq_abs, sq_abs, abs_of_nonneg (by linarith : 0 ≤ (y - 7 / 100) / 2)]
    have hz_abs : z ≤ |z| := le_abs_self z
    have hsq : 0 ≤ (z - (y - 7 / 100) / 2) ^ 2 := sq_nonneg _
    nlinarith
  have hstep_B_eta : ∀ j : ℕ,
      sr2CoeffB (-1) 1 A j = (A (j + 1) - A j) / 2 ∧ sr2ProxStep (-1) 1 A j = 1 := by
    intro j
    have hd_pos : 0 < A (j + 1) - A j := sub_pos.2 (hA_strict (Nat.lt_succ_self j))
    have hdsq : (A (j + 1) - A j) ^ 2 = A (j + 1) := sr2WeightSeq_one_neg_one_diff_sq j
    have hdiv : A (j + 1) / (A (j + 1) - A j) = A (j + 1) - A j := by
      rw [div_eq_iff hd_pos.ne', ← pow_two, hdsq]
    have hB : sr2CoeffB (-1) 1 A j = (A (j + 1) - A j) / 2 := by
      rw [sr2CoeffB_def, hdiv]; ring
    have heta : sr2ProxStep (-1) 1 A j = 1 := by
      rw [sr2ProxStep_def, hB]; field_simp [hd_pos.ne']; ring
    exact ⟨hB, heta⟩
  have hstate_recur : ∀ j : ℕ,
      (7 / 100 : ℝ) ≤ 2 * (A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) →
      x (j + 1) = (A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) - (7 / 200 : ℝ) ∧
        v (j + 1) = v j - (7 / 200 : ℝ) * (A (j + 1) - A j) := by
    intro j hy_ge
    have hAj1_pos : 0 < A (j + 1) := hA_pos j
    have hd_pos : 0 < A (j + 1) - A j := sub_pos.2 (hA_strict (Nat.lt_succ_self j))
    have hdsq : (A (j + 1) - A j) ^ 2 = A (j + 1) := sr2WeightSeq_one_neg_one_diff_sq j
    obtain ⟨hB, heta⟩ := hstep_B_eta j
    set z := sr2ExtrapolateZ A j (x j) (v j)
    have hy_eq : sr2ProxCenterY g (-1) 1 A j (x j) (v j) z =
        2 * (A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) := by
      rw [sr2ProxCenterY_def, hB, hg_grad z, show (-1 : ℝ) • z - -z = 0 by ring, smul_zero,
        add_zero, neg_add_cancel, zero_mul, zero_div, add_zero, smul_eq_mul, inv_div]
      simp only [smul_eq_mul]
      rw [eq_div_iff hAj1_pos.ne']
      calc 2 / (A (j + 1) - A j) * (A j / (A (j + 1) - A j) * x j + v j) * A (j + 1)
          = 2 / (A (j + 1) - A j) * (A j / (A (j + 1) - A j) * x j + v j) *
              (A (j + 1) - A j) ^ 2 := by conv_lhs => rhs; rw [← hdsq]
        _ = 2 * (A j * x j + (A (j + 1) - A j) * v j) := by field_simp [hd_pos.ne']
    have hx_eq : x (j + 1) =
        (A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) - (7 / 200 : ℝ) := by
      have hst : x (j + 1) = (sr2StepWithSeq g h (-1) 1 A j (x j, v j)).1 := rfl
      rw [hst, sr2StepWithSeq_def]
      dsimp only
      change TauCeti.proximalMap h (Real.toNNReal (sr2ProxStep (-1) 1 A j))
        (sr2ProxCenterY g (-1) 1 A j (x j) (v j) z) = _
      rw [heta, hy_eq, hprox_formula _ hy_ge]; ring
    have hv_eq : v (j + 1) = v j - (7 / 200 : ℝ) * (A (j + 1) - A j) := by
      have hst : v (j + 1) = (sr2StepWithSeq g h (-1) 1 A j (x j, v j)).2 := rfl
      rw [hst, sr2StepWithSeq_def]
      dsimp only
      change (sr2StepWithSeq g h (-1) 1 A j (x j, v j)).1 +
        (A j / (A (j + 1) - A j)) • ((sr2StepWithSeq g h (-1) 1 A j (x j, v j)).1 - x j) = _
      change x (j + 1) + (A j / (A (j + 1) - A j)) • (x (j + 1) - x j) = _
      rw [hx_eq, smul_eq_mul]
      have hsplit : (A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) - (7 / 200 : ℝ) +
          (A j / (A (j + 1) - A j)) *
            (((A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) - (7 / 200 : ℝ)) - x j) =
          v j - (7 / 200 : ℝ) * (A (j + 1) / (A (j + 1) - A j)) := by
        field_simp [hAj1_pos.ne', hd_pos.ne']; ring
      have hdiv_d : A (j + 1) / (A (j + 1) - A j) = A (j + 1) - A j := by
        rw [div_eq_iff hd_pos.ne', ← pow_two, hdsq]
      rw [hsplit, hdiv_d]
    exact ⟨hx_eq, hv_eq⟩
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA8_lb⟩ := sr2WeightSeq_one_neg_one_bounds
  have hsum_le_four : ∀ j : ℕ, j ≤ 7 → ∑ i ∈ Finset.range j, A (i + 1) ≤ 4 * A (j + 1) := by
    intro j hj
    have hq : ((j + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ A (j + 1) := by
      have h := quad_growth_sub_le_sr2WeightSeq (L_g := (1 : ℝ)) (μ_g := (-1 : ℝ)) (μ_h := (1 : ℝ))
        (by norm_num) (by norm_num) (j + 1)
      linarith [show ((j + 1 : ℕ) : ℝ) ^ 2 / 4 = ((j + 1 : ℕ) : ℝ) ^ 2 / (2 * (1 - (-1 : ℝ))) by
        ring]
    interval_cases j <;> simp only [Finset.sum_range_zero, Finset.sum_range_succ, zero_add] <;>
      norm_num at hq <;> linarith
  have hrec : ∀ j : ℕ, j ≤ 8 →
      A j * x j = A j - (7 / 400 : ℝ) * A j ^ 2 - (7 / 400 : ℝ) * ∑ i ∈ Finset.range j, A (i + 1) ∧
      v j = 1 - (7 / 200 : ℝ) * A j := by
    intro j hj
    induction j with
    | zero =>
      have hx0 : x 0 = 1 := sr2FistaX_zero g h 1 (-1) 1 1
      have hv0 : v 0 = 1 := sr2FistaV_zero g h 1 (-1) 1 1
      rw [hx0, hv0]; simp [A, hA0]
    | succ j ih =>
      obtain ⟨hx_j, hv_j⟩ := ih (Nat.le_of_succ_le hj)
      have hAj1_pos := hA_pos j
      have hAj_le : A j ≤ 39 / 2 := by
        have hlt : j ≤ 7 := by omega
        interval_cases j <;> linarith
      have hsum_j := hsum_le_four j (by omega)
      have hlin : A j * x j + (A (j + 1) - A j) * v j =
          A (j + 1) - (7 / 400 : ℝ) *
            (2 * A (j + 1) * A j - A j ^ 2 + ∑ i ∈ Finset.range j, A (i + 1)) := by
        rw [hx_j, hv_j]; ring
      have hy_ge : (7 / 100 : ℝ) ≤ 2 * (A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) := by
        rw [le_div_iff₀ hAj1_pos, hlin]
        have hAj_sq : 0 ≤ A j ^ 2 := sq_nonneg _
        nlinarith [hAj_le, hsum_j, hAj1_pos]
      obtain ⟨hx_next, hv_next⟩ := hstate_recur j hy_ge
      have hdsq : (A (j + 1) - A j) ^ 2 = A (j + 1) := sr2WeightSeq_one_neg_one_diff_sq j
      have hx_sum_next : A (j + 1) * x (j + 1) =
          A (j + 1) - (7 / 400 : ℝ) * A (j + 1) ^ 2 -
            (7 / 400 : ℝ) * ∑ i ∈ Finset.range (j + 1), A (i + 1) := by
        rw [hx_next, Finset.sum_range_succ]
        have hcancel : A (j + 1) *
            ((A j * x j + (A (j + 1) - A j) * v j) / A (j + 1) - (7 / 200 : ℝ)) =
            A j * x j + (A (j + 1) - A j) * v j - (7 / 200 : ℝ) * A (j + 1) := by
          field_simp [hAj1_pos.ne']
        rw [hcancel, hx_j, hv_j]; nlinarith [hdsq]
      exact ⟨hx_sum_next, by rw [hv_next, hv_j]; ring⟩
  have h8_eq := (hrec 8 le_rfl).1
  have hsum8_ub : ∑ i ∈ Finset.range 8, A (i + 1) ≤ 87 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; linarith
  have hA8_pos : 0 < A 8 := by linarith
  have hx8_eq : x 8 = 1 - (7 / 400 : ℝ) * A 8 -
      (7 / 400 : ℝ) * ((∑ i ∈ Finset.range 8, A (i + 1)) / A 8) := by
    have hmul : A 8 * x 8 = A 8 * (1 - (7 / 400 : ℝ) * A 8 -
        (7 / 400 : ℝ) * ((∑ i ∈ Finset.range 8, A (i + 1)) / A 8)) := by
      rw [h8_eq]; field_simp [hA8_pos.ne']
    exact mul_left_cancel₀ hA8_pos.ne' hmul
  have hdiv_ub : (∑ i ∈ Finset.range 8, A (i + 1)) / A 8 ≤ 87 / 16 :=
    div_le_div₀ (by norm_num) hsum8_ub (by norm_num) hA8_lb
  have hx8_lb : (47 / 100 : ℝ) ≤ x 8 := by nlinarith
  have hcomp8 : TauCeti.compositeObj g h (x 8) = (7 / 100 : ℝ) * x 8 := by
    rw [TauCeti.compositeObj_def, EReal.toReal_coe, abs_of_nonneg (by linarith)]
    simp only [g]; ring
  have hcomp0 : TauCeti.compositeObj g h (0 : ℝ) = 0 := by
    rw [TauCeti.compositeObj_def, EReal.toReal_coe]; simp [g]
  rw [hcomp8, hcomp0, sub_zero, Real.norm_eq_abs, abs_one]
  nlinarith

end Cord21Counterexample

section SectionSixBenchmark

/-- Initial point `x₀ = (1, …, 1)ᵀ ∈ ℝ^10000` for the synthetic `d = 10000` benchmark. -/
def ushiyamaBenchmarkInitX : EuclideanSpace ℝ (Fin 10000) :=
  WithLp.toLp 2 fun _ : Fin 10000 ↦ (1 : ℝ)

theorem ushiyamaBenchmarkInitX_def :
    ushiyamaBenchmarkInitX = WithLp.toLp 2 fun _ : Fin 10000 ↦ (1 : ℝ) := rfl

@[simp, grind =]
theorem ushiyamaBenchmarkInitX_apply (i : Fin 10000) : ushiyamaBenchmarkInitX i = 1 := rfl

/-- Proximal reformulation identity for `ushiyamaBenchmarkH` with `μ_h = -1/3`: for any `η > 0` and
`y ∈ ℝ^10000`,
`proximalMap (fun z ↦ ushiyamaBenchmarkH z - ((-1/3) / 2 * ‖z‖ ^ 2 : EReal)) η y =
  proximalMap ushiyamaBenchmarkH (η / (1 + η / 3)) ((1 + η / 3)⁻¹ • y)`. -/
theorem ushiyamaBenchmark_prox_reformulation {η : ℝ} (hη : 0 < η)
    (y : EuclideanSpace ℝ (Fin 10000)) :
    TauCeti.proximalMap
        (fun z ↦ ushiyamaBenchmarkH z - (((-(1 / 3 : ℝ)) / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal η) y =
      TauCeti.proximalMap ushiyamaBenchmarkH (Real.toNNReal (η / (1 + η / 3)))
        ((1 + η / 3)⁻¹ • y) := by
  have hden : 0 < 1 - (-(1 / 3 : ℝ)) * η := by linarith
  have h1 : 1 - (-(1 / 3 : ℝ)) * η = 1 + η / 3 := by ring
  have hsub := proximalMap_sub_quad_eq isProper_ushiyamaBenchmarkH
    lowerSemicontinuous_ushiyamaBenchmarkH geodesicallyConvex_ushiyamaBenchmarkH hη hden y
  rwa [h1] at hsub

/-- Complete convergence guarantee of SR2 Strongly Convex FISTA on the `d = 10000` synthetic MCP
benchmark (`L_g = 5000`, `μ_g = 1`, `μ_h = -1/3`, `μ = 2/3 > 0`). -/
theorem ushiyamaBenchmark_sr2Fista_convergence (x₀ : EuclideanSpace ℝ (Fin 10000))
    {k : ℕ} (hk : 1 ≤ k) :
    1 < sr2GrowthFactor 5000 1 (-(1 / 3 : ℝ)) ∧
      TauCeti.compositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH
          (sr2FistaX ushiyamaBenchmarkG ushiyamaBenchmarkH 5000 1 (-(1 / 3 : ℝ)) x₀ k) -
        TauCeti.compositeObj ushiyamaBenchmarkG ushiyamaBenchmarkH ushiyamaBenchmarkMinimizer ≤
      min ((4999 / 2 : ℝ) * (sr2GrowthFactor 5000 1 (-(1 / 3 : ℝ)) ^ (k - 1))⁻¹)
        (30000 / (k : ℝ) ^ 2) * ‖x₀ - ushiyamaBenchmarkMinimizer‖ ^ 2 := by
  have hμ : 0 < (1 : ℝ) + (-(1 / 3 : ℝ)) := by norm_num
  have hrate := compositeObj_sr2FistaX_sub_le_of_nonneg differentiable_ushiyamaBenchmarkG
    strongConvexOn_ushiyamaBenchmarkG (by norm_num) (by norm_num) (by norm_num)
    lipschitz_gradient_ushiyamaBenchmarkG isProper_ushiyamaBenchmarkH
    lowerSemicontinuous_ushiyamaBenchmarkH geodesicallyConvex_ushiyamaBenchmarkH hμ.le
    isMinOn_ushiyamaBenchmarkMinimizer x₀ hk
  simp only [hμ, ↓reduceIte] at hrate
  norm_num only [sub_neg_eq_add] at hrate
  refine ⟨one_lt_sr2GrowthFactor (by norm_num) (by norm_num) hμ, ?_⟩
  convert hrate using 2

end SectionSixBenchmark

end Papers.arxiv_2509_09295

end
