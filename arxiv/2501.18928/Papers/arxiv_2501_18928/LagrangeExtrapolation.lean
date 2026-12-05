module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18928.Defs
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Lagrange Extrapolation Bounds and Rational Structure of Cayley Circuits (`arXiv:2501.18928`)

This module formalizes Section 2.2 of `arXiv:2501.18928`:

* **Proposition 1 counterexample (`prop1_literal_counterexample`)**: the literal statement of
  Proposition 1 (`thm:general-bw`, `main.tex:350-353`) fails for degree-1 polynomial
  `e(θ) = 4 θ - 3` on `[1/2, 1]` (`Δ = 1/2`, `ε = 1`), where `|e(θ)| ≤ 1` for every `θ ∈ [1/2, 1]`
  yet `|e(0)| = 3 > exp(1 + log 2) / √(2π)`.
* **Proposition 1 sharp repairs (`lagrange_extrapolation_step_grid`, `prop1_general_bw_step_grid`,
  `prop1_general_bw_interval`)**: proved unconditionally via `Lagrange.interpolate` and Mathlib's
  `Stirling.le_factorial_stirling`. On the step-`Δ` grid `θ_i = 1 - (i + 1) Δ` of Algorithms 1 & 3,
  the exact Proposition 1 bound holds for all `d ≥ 2`; on `d + 1` equally spaced points in
  `[1 - Δ, 1]`, the bound holds with the sharp factor `2^d` (`1 + log 2 + log Δ⁻¹`).
* **Rational structure of Cayley circuit output probabilities (`cayley_outputProb_is_rational`,
  `cayley_densityOutputProb_is_rational`)**: proves unconditionally that
  `Q_H(θ) · ‖P C(θ) |ψ⟩‖²` (and the density-matrix generalization `Q_H(θ) · Tr(C(θ) Ψ C(θ)† P)` of
  Remark 1, `main.tex:235-237`) is a polynomial in `θ` of degree at most `polyDegree A`, with
  `1 ≤ Q_H(θ) ≤ Q_H(1)` for all `θ ∈ [-1, 1]`.
-/

public section

open scoped BigOperators Matrix
open Polynomial

namespace Papers.arxiv_2501_18928

/-! ### Proposition 1: Counterexample to the Literal Statement (`thm:general-bw`) -/

/-- Counterexample to the literal statement of Proposition 1 (`thm:general-bw`, `main.tex:350-353`):
the degree-`1` polynomial `e(θ) = 4 θ - 3` satisfies `|e(θ)| ≤ 1` on the entire interval
`[1/2, 1]` (every point of which satisfies `|1 - θ| ∈ [0, 1/2]`), yet
`|e(0)| = 3 > exp(1 * (1 + log (1/2)⁻¹)) / √(2 π · 1)`. -/
theorem prop1_literal_counterexample :
    ∃ e : Polynomial ℝ,
      e.natDegree = 1 ∧
      (∀ θ : ℝ, θ ∈ Set.Icc (1 / 2 : ℝ) 1 →
        |1 - θ| ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ |e.eval θ| ≤ 1) ∧
      (1 : ℝ) * (Real.exp ((1 : ℕ) * (1 + Real.log ((1 / 2 : ℝ)⁻¹))) /
        Real.sqrt (2 * Real.pi * (1 : ℕ))) < |e.eval 0| := by
  refine ⟨C 4 * X - C 3, ?_, ?_, ?_⟩
  · compute_degree!
  · intro θ hθ
    have h1 : 1 / 2 ≤ θ := hθ.1
    have h2 : θ ≤ 1 := hθ.2
    refine ⟨⟨abs_nonneg _, ?_⟩, ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [abs_le]; constructor <;> linarith
  · have h_eval0 : |(C (4 : ℝ) * X - C 3).eval 0| = 3 := by
      simp [abs_neg]
    rw [h_eval0, one_mul, Nat.cast_one, one_mul, mul_one, inv_div, div_one]
    have h_exp : Real.exp (1 + Real.log 2) = 2 * Real.exp 1 := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h_exp]
    have h_e : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h_pi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    have h_sqrt : (2.5 : ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-! ### Proposition 1: Sharp Lagrange Extrapolation Bounds -/

/-- General Lagrange error bound at `0` for any degree-`≤ d` real polynomial bounded by `ε` on
`d + 1` distinct nodes `v : Fin (d + 1) → ℝ`. -/
theorem abs_eval_zero_le_of_abs_eval_nodes_le {d : ℕ} (e : Polynomial ℝ) (he : e.natDegree ≤ d)
    (v : Fin (d + 1) → ℝ) (hv : Function.Injective v) {ε : ℝ} (hε : ∀ i, |e.eval (v i)| ≤ ε) :
    |e.eval 0| ≤ ε * ∑ i : Fin (d + 1), |(Lagrange.basis Finset.univ v i).eval 0| := by
  have hdeg : e.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le he)
  have h_eq : e = Lagrange.interpolate Finset.univ v (fun i ↦ e.eval (v i)) :=
    Lagrange.eq_interpolate hv.injOn hdeg
  rw [h_eq, Lagrange.interpolate_apply]
  have heval_sum : (∑ i : Fin (d + 1),
      C (e.eval (v i)) * Lagrange.basis Finset.univ v i).eval 0 =
      ∑ i : Fin (d + 1), (C (e.eval (v i)) * Lagrange.basis Finset.univ v i).eval 0 := by
    change Polynomial.evalRingHom (0 : ℝ) _ = _
    exact map_sum (Polynomial.evalRingHom (0 : ℝ)) _ _
  rw [heval_sum]
  calc |∑ i : Fin (d + 1), (C (e.eval (v i)) * Lagrange.basis Finset.univ v i).eval 0|
      ≤ ∑ i : Fin (d + 1), |(C (e.eval (v i)) * Lagrange.basis Finset.univ v i).eval 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (d + 1), |e.eval (v i)| * |(Lagrange.basis Finset.univ v i).eval 0| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [eval_mul, eval_C, abs_mul]
    _ ≤ ∑ i : Fin (d + 1), ε * |(Lagrange.basis Finset.univ v i).eval 0| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hε i) (abs_nonneg _)
    _ = ε * ∑ i : Fin (d + 1), |(Lagrange.basis Finset.univ v i).eval 0| := by
        rw [Finset.mul_sum]

/-- Product of integer distances `∏_{j ≠ i} |i - j| = i! * (d - i)!` on `Fin (d + 1)`. -/
private theorem prod_abs_sub_fin_eq_factorial {d : ℕ} (i : Fin (d + 1)) :
    (∏ j ∈ Finset.univ.erase i, |((i.1 : ℝ) - (j.1 : ℝ))|) =
      (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) := by
  have hi_lt : i.1 < d + 1 := i.2
  let s_lt : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ j.1 < i.1
  let s_gt : Finset (Fin (d + 1)) := Finset.univ.filter fun j ↦ i.1 < j.1
  have hdisj : Disjoint s_lt s_gt := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [s_lt, s_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : Finset.univ.erase i = s_lt ∪ s_gt := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, s_lt, s_gt,
      Finset.mem_filter, true_and, ne_eq, Fin.ext_iff]
    omega
  have hfac : ∀ n : ℕ, (∏ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)) = (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · have h1 : ∏ j ∈ s_lt, |((i.1 : ℝ) - (j.1 : ℝ))| =
        ∏ k ∈ Finset.range i.1, ((k + 1 : ℕ) : ℝ) := by
      refine Finset.prod_nbij (fun j ↦ i.1 - 1 - j.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [s_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_coe, s_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨⟨i.1 - 1 - k, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_coe, s_lt, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [s_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hpos : (0 : ℝ) ≤ (i.1 : ℝ) - (j.1 : ℝ) := by
          have : (j.1 : ℝ) ≤ (i.1 : ℝ) := by exact_mod_cast hj.le
          linarith
        rw [abs_of_nonneg hpos]
        have hnat : i.1 - 1 - j.1 + 1 = i.1 - j.1 := by omega
        rw [hnat, Nat.cast_sub hj.le]
    rw [h1, hfac i.1]
  · have h2 : ∏ j ∈ s_gt, |((i.1 : ℝ) - (j.1 : ℝ))| =
        ∏ k ∈ Finset.range (d - i.1), ((k + 1 : ℕ) : ℝ) := by
      refine Finset.prod_nbij (fun j ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj_lt : j.1 < d + 1 := j.2
        simp only [s_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_range]
        omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_coe, s_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega)
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        refine ⟨⟨i.1 + k + 1, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_coe, s_gt, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro j hj
        simp only [s_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hneg : (i.1 : ℝ) - (j.1 : ℝ) ≤ 0 := by
          have : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj.le
          linarith
        rw [abs_of_nonpos hneg, neg_sub]
        have hnat : j.1 - i.1 - 1 + 1 = j.1 - i.1 := by omega
        rw [hnat, Nat.cast_sub hj.le]
    rw [h2, hfac (d - i.1)]

/-- Sum of absolute Lagrange basis weights at `0` for any arithmetic progression
`v i = a - i * h` (`h > 0`) lying in `[-1, 1]`. -/
theorem sum_abs_lagrange_basis_zero_le {d : ℕ} (a h : ℝ) (hh : 0 < h)
    (hbdd : ∀ i : Fin (d + 1), |a - (i.1 : ℝ) * h| ≤ 1) :
    ∑ i : Fin (d + 1),
      |(Lagrange.basis Finset.univ (fun j : Fin (d + 1) ↦ a - (j.1 : ℝ) * h) i).eval 0| ≤
      (2 : ℝ) ^ d / ((d.factorial : ℝ) * h ^ d) := by
  let v : Fin (d + 1) → ℝ := fun j ↦ a - (j.1 : ℝ) * h
  have hterm : ∀ i : Fin (d + 1),
      |(Lagrange.basis Finset.univ v i).eval 0| ≤
        (d.choose i.1 : ℝ) / ((d.factorial : ℝ) * h ^ d) := by
    intro i
    rw [Lagrange.basis, eval_prod, Finset.abs_prod]
    have hprod_eq : ∏ j ∈ Finset.univ.erase i, |(Lagrange.basisDivisor (v i) (v j)).eval 0| =
        (∏ j ∈ Finset.univ.erase i, |v j|) /
          (∏ j ∈ Finset.univ.erase i, |v i - v j|) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [Lagrange.basisDivisor, abs_mul, abs_inv, abs_neg, div_eq_mul_inv, mul_comm]
    rw [hprod_eq]
    have hnum : ∏ j ∈ Finset.univ.erase i, |v j| ≤ 1 := by
      calc ∏ j ∈ Finset.univ.erase i, |v j|
          ≤ ∏ _j ∈ Finset.univ.erase i, (1 : ℝ) := by
            gcongr with j _
            exact hbdd j
        _ = 1 := by simp
    have hden : ∏ j ∈ Finset.univ.erase i, |v i - v j| =
        h ^ d * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) := by
      have hfactor : ∏ j ∈ Finset.univ.erase i, |v i - v j| =
          ∏ j ∈ Finset.univ.erase i, (h * |((i.1 : ℝ) - (j.1 : ℝ))|) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hsub : v i - v j = -h * ((i.1 : ℝ) - (j.1 : ℝ)) := by simp only [v]; ring
        rw [hsub, abs_mul, abs_neg, abs_of_pos hh]
      rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, prod_abs_sub_fin_eq_factorial i, mul_assoc]
    rw [hden]
    have hden_pos : 0 < h ^ d * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) := by positivity
    have hchoose : (d.choose i.1 : ℝ) * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) =
        (d.factorial : ℝ) := by
      have hi : i.1 ≤ d := Nat.lt_succ_iff.mp i.2
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    have hle1 : (∏ j ∈ Finset.univ.erase i, |v j|) /
        (h ^ d * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)) ≤
        1 / (h ^ d * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    refine hle1.trans_eq ?_
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul]
    calc (d.factorial : ℝ) * h ^ d
        = (d.choose i.1 : ℝ) * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ) * h ^ d := by
          rw [hchoose]
      _ = (d.choose i.1 : ℝ) * (h ^ d * (i.1.factorial : ℝ) * ((d - i.1).factorial : ℝ)) := by
          ring
  calc ∑ i : Fin (d + 1), |(Lagrange.basis Finset.univ v i).eval 0|
      ≤ ∑ i : Fin (d + 1), (d.choose i.1 : ℝ) / ((d.factorial : ℝ) * h ^ d) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (∑ i : Fin (d + 1), (d.choose i.1 : ℝ)) / ((d.factorial : ℝ) * h ^ d) := by
        rw [Finset.sum_div]
    _ = (2 : ℝ) ^ d / ((d.factorial : ℝ) * h ^ d) := by
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (d.choose k : ℝ))]
        exact_mod_cast Nat.sum_range_choose d

/-- Sharp Lagrange extrapolation error bound on the step-`Δ` grid `θ_i = 1 - (i + 1) Δ`
(`i = 0, …, d`, used in Algorithms 1 & 3): for all `d`, `0 < Δ` with `(d + 1) Δ ≤ 1`,
`|e(0)| ≤ ε · 2^d / (d! · Δ^d)`. -/
theorem lagrange_extrapolation_step_grid {d : ℕ} (e : Polynomial ℝ) (he : e.natDegree ≤ d)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hΔ_ub : ((d + 1 : ℕ) : ℝ) * Δ ≤ 1)
    (hε : ∀ i : Fin (d + 1), |e.eval (cayleyNode Δ i.1)| ≤ ε) :
    |e.eval 0| ≤ ε * ((2 : ℝ) ^ d / ((d.factorial : ℝ) * Δ ^ d)) := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε ⟨0, Nat.succ_pos d⟩)
  let v : Fin (d + 1) → ℝ := fun j ↦ (1 - Δ) - (j.1 : ℝ) * Δ
  have hv_eq : v = fun j : Fin (d + 1) ↦ cayleyNode Δ j.1 := by
    funext j
    rw [cayleyNode_eq]
    simp only [v, Nat.cast_add, Nat.cast_one]
    ring
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hEq : ((i.1 : ℝ) - (j.1 : ℝ)) * Δ = 0 := by
      simp only [v] at hij; linarith
    have hij' : (i.1 : ℝ) = (j.1 : ℝ) := sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hΔ.ne')
    exact Fin.ext (by exact_mod_cast hij')
  have hbdd : ∀ i : Fin (d + 1), |(1 - Δ) - (i.1 : ℝ) * Δ| ≤ 1 := by
    intro i
    have h1 : (1 - Δ) - (i.1 : ℝ) * Δ = 1 - ((i.1 + 1 : ℕ) : ℝ) * Δ := by
      push_cast; ring
    rw [h1, abs_le]
    have hi_le : ((i.1 + 1 : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast i.2
    have hprod_le : ((i.1 + 1 : ℕ) : ℝ) * Δ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_right hi_le hΔ.le) hΔ_ub
    have hprod_nonneg : 0 ≤ ((i.1 + 1 : ℕ) : ℝ) * Δ := by positivity
    constructor <;> linarith
  have h1 := abs_eval_zero_le_of_abs_eval_nodes_le e he v hv_inj (by rw [hv_eq]; exact hε)
  have h2 := sum_abs_lagrange_basis_zero_le (d := d) (1 - Δ) Δ hΔ hbdd
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hε0)

/-- Stirling-form sharp repair of Proposition 1 (`thm:general-bw`, `main.tex:350-353`) on the
step-`Δ` grid `θ_i = 1 - (i + 1) Δ` of Algorithms 1 & 3: for every `d ≥ 2`, `0 < Δ` with
`(d + 1) Δ ≤ 1`, the exact bound `|e(0)| ≤ ε · exp(d (1 + log Δ⁻¹)) / √(2 π d)` holds
unconditionally. -/
theorem prop1_general_bw_step_grid {d : ℕ} (hd : 2 ≤ d) (e : Polynomial ℝ) (he : e.natDegree ≤ d)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hΔ_ub : ((d + 1 : ℕ) : ℝ) * Δ ≤ 1)
    (hε : ∀ i : Fin (d + 1), |e.eval (cayleyNode Δ i.1)| ≤ ε) :
    |e.eval 0| ≤
      ε * (Real.exp ((d : ℝ) * (1 + Real.log Δ⁻¹)) / Real.sqrt (2 * Real.pi * d)) := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε ⟨0, Nat.succ_pos d⟩)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hbase := lagrange_extrapolation_step_grid e he hΔ hΔ_ub hε
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hε0)
  have hstirl : Real.sqrt (2 * Real.pi * d) * ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) :=
    Stirling.le_factorial_stirling d
  have h2le : (2 : ℝ) ^ d ≤ (d : ℝ) ^ d := by
    gcongr; exact_mod_cast hd
  have hexp_eq : Real.exp ((d : ℝ) * (1 + Real.log Δ⁻¹)) = (Real.exp 1 / Δ) ^ d := by
    rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (inv_pos.mpr hΔ), ← mul_pow, ← div_eq_mul_inv]
  rw [hexp_eq]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * d) := by positivity
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
  calc (2 : ℝ) ^ d * Real.sqrt (2 * Real.pi * d)
      ≤ (d : ℝ) ^ d * Real.sqrt (2 * Real.pi * d) :=
        mul_le_mul_of_nonneg_right h2le hsqrt_pos.le
    _ = (Real.exp 1 / Δ) ^ d *
          (Real.sqrt (2 * Real.pi * d) * ((d : ℝ) / Real.exp 1) ^ d * Δ ^ d) := by
        rw [div_pow, div_pow]
        field_simp [Real.exp_ne_zero, hΔ.ne']
    _ ≤ (Real.exp 1 / Δ) ^ d * ((d.factorial : ℝ) * Δ ^ d) := by
        gcongr

/-- Sharp repair of Proposition 1 (`thm:general-bw`, `main.tex:350-353`) for `d + 1` equally spaced
nodes `θ_i = 1 - (i / d) Δ` inside `[1 - Δ, 1]`: for all `d ≥ 1` and `0 < Δ ≤ 1`,
`|e(0)| ≤ ε · exp(d (1 + log 2 + log Δ⁻¹)) / √(2 π d)`. -/
theorem prop1_general_bw_interval {d : ℕ} (hd : 1 ≤ d) (e : Polynomial ℝ) (he : e.natDegree ≤ d)
    {Δ ε : ℝ} (hΔ : 0 < Δ) (hΔ_le : Δ ≤ 1)
    (hε : ∀ i : Fin (d + 1), |e.eval (1 - (i.1 : ℝ) * (Δ / d))| ≤ ε) :
    |e.eval 0| ≤
      ε * (Real.exp ((d : ℝ) * (1 + Real.log 2 + Real.log Δ⁻¹)) /
        Real.sqrt (2 * Real.pi * d)) := by
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (hε ⟨0, Nat.succ_pos d⟩)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hh_pos : 0 < Δ / d := div_pos hΔ hd_pos
  let v : Fin (d + 1) → ℝ := fun j ↦ 1 - (j.1 : ℝ) * (Δ / d)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have hEq : ((i.1 : ℝ) - (j.1 : ℝ)) * (Δ / d) = 0 := by simp only [v] at hij; linarith
    have hij' : (i.1 : ℝ) = (j.1 : ℝ) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right hh_pos.ne')
    exact Fin.ext (by exact_mod_cast hij')
  have hbdd : ∀ i : Fin (d + 1), |1 - (i.1 : ℝ) * (Δ / d)| ≤ 1 := by
    intro i
    have hi_le : (i.1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.2
    have hmul_le : (i.1 : ℝ) * (Δ / d) ≤ 1 := by
      calc (i.1 : ℝ) * (Δ / d) ≤ (d : ℝ) * (Δ / d) := by gcongr
        _ = Δ := mul_div_cancel₀ Δ hd_pos.ne'
        _ ≤ 1 := hΔ_le
    rw [abs_le]
    constructor <;> linarith [mul_nonneg (Nat.cast_nonneg i.1) hh_pos.le]
  have h1 := abs_eval_zero_le_of_abs_eval_nodes_le e he v hv_inj hε
  have h2 := sum_abs_lagrange_basis_zero_le (d := d) 1 (Δ / d) hh_pos hbdd
  refine (h1.trans (mul_le_mul_of_nonneg_left h2 hε0)).trans (mul_le_mul_of_nonneg_left ?_ hε0)
  have hstirl : Real.sqrt (2 * Real.pi * d) * ((d : ℝ) / Real.exp 1) ^ d ≤ (d.factorial : ℝ) :=
    Stirling.le_factorial_stirling d
  have hexp_eq : Real.exp ((d : ℝ) * (1 + Real.log 2 + Real.log Δ⁻¹)) =
      (2 * Real.exp 1 / Δ) ^ d := by
    rw [mul_add, mul_add, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (inv_pos.mpr hΔ),
      ← mul_pow, ← mul_pow, ← div_eq_mul_inv, mul_comm (Real.exp 1) 2]
  rw [hexp_eq]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * d) := by positivity
  rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
  calc (2 : ℝ) ^ d * Real.sqrt (2 * Real.pi * d)
      = (2 * Real.exp 1 / Δ) ^ d *
          (Real.sqrt (2 * Real.pi * d) * ((d : ℝ) / Real.exp 1) ^ d * (Δ / d) ^ d) := by
        rw [div_pow, div_pow, div_pow, mul_pow]
        field_simp [Real.exp_ne_zero, hΔ.ne', hd_pos.ne']
    _ ≤ (2 * Real.exp 1 / Δ) ^ d * ((d.factorial : ℝ) * (Δ / d) ^ d) := by
        gcongr

/-! ### Properties of the Cayley Denominator `Q_H(θ)` -/

section CayleyDenom

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian matrix `h` and real `θ`, `det (1 + θ² h²) = ∏ j, (1 + θ² λ_j²)` as a real
number equal to `‖det (1 - i θ h)‖²`. -/
theorem norm_sq_det_one_sub_I_smul_eq_det_one_add_sq {h : Matrix ι ι ℂ} (hh : h.IsHermitian)
    (θ : ℝ) :
    ‖(1 - Complex.I • ((θ : ℂ) • h)).det‖ ^ 2 =
      ((1 + ((θ ^ 2 : ℝ) : ℂ) • h ^ 2).det).re := by
  have hθh : ((θ : ℂ) • h).IsHermitian := isHermitian_smul_real hh θ
  have hprod : (1 - Complex.I • ((θ : ℂ) • h)) * (1 + Complex.I • ((θ : ℂ) • h)) =
      1 + ((θ ^ 2 : ℝ) : ℂ) • h ^ 2 := by
    have hcoeff : (Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ)) = -(((θ ^ 2 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_pow]
      calc (Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ))
          = (Complex.I * Complex.I) * (θ : ℂ) ^ 2 := by ring
        _ = -((θ : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
    calc (1 - Complex.I • ((θ : ℂ) • h)) * (1 + Complex.I • ((θ : ℂ) • h))
        = (1 - (Complex.I * (θ : ℂ)) • h) * (1 + (Complex.I * (θ : ℂ)) • h) := by
          rw [smul_smul]
      _ = 1 - ((Complex.I * (θ : ℂ)) * (Complex.I * (θ : ℂ))) • (h * h) := by
          rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
          abel
      _ = 1 + ((θ ^ 2 : ℝ) : ℂ) • h ^ 2 := by
          rw [hcoeff, neg_smul, sub_neg_eq_add, ← sq]
  have hdet_mul : (1 + ((θ ^ 2 : ℝ) : ℂ) • h ^ 2).det =
      (1 - Complex.I • ((θ : ℂ) • h)).det * (1 + Complex.I • ((θ : ℂ) • h)).det := by
    rw [← Matrix.det_mul, hprod]
  rw [hdet_mul, hθh.det_one_sub_I_smul, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.norm_conj]

/-- For Hermitian `h`, `((1 + θ² h²).det).re` equals `∏ j, (1 + θ² (eigenvalues h j)²)`. -/
theorem det_one_add_sq_eq_prod_eigenvalues {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (θ : ℝ) :
    ((1 + ((θ ^ 2 : ℝ) : ℂ) • h ^ 2).det).re =
      ∏ j : ι, (1 + θ ^ 2 * (hh.eigenvalues j) ^ 2) := by
  rw [← norm_sq_det_one_sub_I_smul_eq_det_one_add_sq hh θ]
  have hdet : (1 - Complex.I • ((θ : ℂ) • h)).det =
      ∏ j : ι, (1 - Complex.I * (θ : ℂ) * (hh.eigenvalues j : ℂ)) := by
    have hsmul : Complex.I • ((θ : ℂ) • h) = (Complex.I * (θ : ℂ)) • h := by rw [smul_smul]
    rw [hsmul, hh.det_one_sub_smul]
    rfl
  rw [hdet, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
  ring

/-- For `H ∈ U(ι)` with `det (1 + H) ≠ 0`, `1 ≤ gateCayleyDenom H θ` for all `θ : ℝ`. -/
theorem one_le_gateCayleyDenom (H : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det) (θ : ℝ) :
    1 ≤ gateCayleyDenom H θ := by
  rw [gateCayleyDenom_eq_re_det]
  have hh := isHermitian_invCayley H hdet
  rw [det_one_add_sq_eq_prod_eigenvalues hh θ]
  calc (1 : ℝ) = ∏ _j : ι, (1 : ℝ) := by simp
    _ ≤ ∏ j : ι, (1 + θ ^ 2 * hh.eigenvalues j ^ 2) := by
        gcongr with j _
        linarith [mul_nonneg (sq_nonneg θ) (sq_nonneg (hh.eigenvalues j))]

/-- For `H ∈ U(ι)` with `det (1 + H) ≠ 0` and `|θ| ≤ 1`,
`gateCayleyDenom H θ ≤ gateCayleyDenom H 1`. -/
theorem gateCayleyDenom_le_one_eval (H : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det) {θ : ℝ} (hθ : |θ| ≤ 1) :
    gateCayleyDenom H θ ≤ gateCayleyDenom H 1 := by
  rw [gateCayleyDenom_eq_re_det, gateCayleyDenom_eq_re_det]
  have hh := isHermitian_invCayley H hdet
  rw [det_one_add_sq_eq_prod_eigenvalues hh θ, det_one_add_sq_eq_prod_eigenvalues hh 1]
  have hθ2 : θ ^ 2 ≤ 1 := by
    have h1 := (abs_le.mp hθ).1
    have h2 := (abs_le.mp hθ).2
    nlinarith
  refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
  nlinarith [sq_nonneg (hh.eigenvalues j)]

/-- For any circuit `H` with `∀ k, IsUnit (1 + (H k).val).det`, `1 ≤ H.cayleyDenom θ`. -/
theorem one_le_cayleyDenom {n m : ℕ} {A : CircuitArchitecture n m} (H : ArchCircuit A)
    (hdet : ∀ k, IsUnit (1 + (H k).val).det) (θ : ℝ) :
    1 ≤ H.cayleyDenom θ := by
  rw [ArchCircuit.cayleyDenom_eq_prod]
  calc (1 : ℝ) = ∏ _k : Fin m, (1 : ℝ) := by simp
    _ ≤ ∏ k : Fin m, gateCayleyDenom (H k) θ := by
        gcongr with k _
        exact one_le_gateCayleyDenom (H k) (hdet k) θ

/-- For any circuit `H` with `∀ k, IsUnit (1 + (H k).val).det` and `|θ| ≤ 1`,
`H.cayleyDenom θ ≤ H.cayleyDenom 1`. -/
theorem cayleyDenom_le_one_eval {n m : ℕ} {A : CircuitArchitecture n m} (H : ArchCircuit A)
    (hdet : ∀ k, IsUnit (1 + (H k).val).det) {θ : ℝ} (hθ : |θ| ≤ 1) :
    H.cayleyDenom θ ≤ H.cayleyDenom 1 := by
  rw [ArchCircuit.cayleyDenom_eq_prod, ArchCircuit.cayleyDenom_eq_prod]
  have haux : ∀ s : Finset (Fin m),
      ∏ k ∈ s, gateCayleyDenom (H k) θ ≤ ∏ k ∈ s, gateCayleyDenom (H k) 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s _ ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact mul_le_mul (gateCayleyDenom_le_one_eval (H k) (hdet k) hθ) ih
        (Finset.prod_nonneg fun j _ ↦
          le_trans zero_le_one (one_le_gateCayleyDenom (H j) (hdet j) θ))
        (le_trans zero_le_one (one_le_gateCayleyDenom (H k) (hdet k) 1))
  exact haux Finset.univ

end CayleyDenom

/-! ### Rational Structure of Cayley-Deformed Circuit Probabilities (`main.tex:349`, Remark 1) -/

section RationalStructure

/-- Bound on the degree of entries of the adjugate of a polynomial matrix with entry degree
`≤ 1`. -/
private theorem natDegree_adjugate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial ℂ)) (hdeg : ∀ a b, (M a b).natDegree ≤ 1) (a b : ι) :
    (M.adjugate a b).natDegree ≤ Fintype.card ι - 1 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  have h1 : (Equiv.Perm.sign σ • ∏ i : ι, (M.updateRow b (Pi.single a 1)) (σ i) i).natDegree ≤
      (∏ i : ι, (M.updateRow b (Pi.single a 1)) (σ i) i).natDegree := by
    rw [Units.smul_def, zsmul_eq_mul]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  refine h1.trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have hterm : ∀ i : ι, ((M.updateRow b (Pi.single a 1)) (σ i) i).natDegree ≤
      if σ i = b then 0 else 1 := by
    intro i
    split_ifs with h
    · rw [h, Matrix.updateRow_self]
      by_cases hi : i = a <;> simp [hi]
    · rw [Matrix.updateRow_ne h]
      exact hdeg (σ i) i
  refine (Finset.sum_le_sum fun i _ ↦ hterm i).trans ?_
  have hsum : ∑ i : ι, (if σ i = b then 0 else 1) = Fintype.card ι - 1 := by
    have hfilter : (Finset.univ.filter fun i : ι ↦ σ i ≠ b) = Finset.univ.erase (σ⁻¹ b) := by
      ext i; simp [Equiv.eq_symm_apply]
    simp only [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul,
      mul_one]
    have hpred : (Finset.univ.filter fun i : ι ↦ ¬σ i = b) = Finset.univ.erase (σ⁻¹ b) := hfilter
    rw [hpred, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  exact hsum.le

/-- Single-gate polynomial numerator and denominator representation for `C₀ * cayley (θ • h)`. -/
private theorem single_gate_poly_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C₀ : Matrix.unitaryGroup ι ℂ) (H : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det) :
    ∃ (P : Matrix ι ι (Polynomial ℂ)) (q : Polynomial ℂ),
      (∀ a b, (P a b).natDegree ≤ Fintype.card ι) ∧
      (∀ θ : ℝ, ‖q.eval (θ : ℂ)‖ ^ 2 = gateCayleyDenom H θ) ∧
      (∀ θ : ℝ, P.map (Polynomial.evalRingHom (θ : ℂ)) =
        q.eval (θ : ℂ) • ((cayleyGatePath C₀ H θ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) := by
  let h : Matrix ι ι ℂ := invCayley (H : Matrix ι ι ℂ)
  have hh : h.IsHermitian := isHermitian_invCayley H hdet
  let A_plus : Matrix ι ι (Polynomial ℂ) := 1 + (C Complex.I * X) • h.map C
  let A_minus : Matrix ι ι (Polynomial ℂ) := 1 - (C Complex.I * X) • h.map C
  let q : Polynomial ℂ := A_minus.det
  let P : Matrix ι ι (Polynomial ℂ) := (C₀ : Matrix ι ι ℂ).map C * (A_plus * A_minus.adjugate)
  have hdeg_IX : (C Complex.I * X : Polynomial ℂ).natDegree ≤ 1 :=
    Polynomial.natDegree_mul_le.trans (by simp)
  have hdeg_plus : ∀ a b, (A_plus a b).natDegree ≤ 1 := by
    intro a b
    simp only [A_plus, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, add_zero]; exact hdeg_IX)
  have hdeg_minus : ∀ a b, (A_minus a b).natDegree ≤ 1 := by
    intro a b
    simp only [A_minus, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · split_ifs <;> simp
    · exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, add_zero]; exact hdeg_IX)
  have hA_plus_eval : ∀ θ : ℝ,
      A_plus.map (Polynomial.evalRingHom (θ : ℂ)) = 1 + Complex.I • ((θ : ℂ) • h) := by
    intro θ
    ext a b
    simp only [Matrix.map_apply, A_plus, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp <;> ring
  have hA_minus_eval : ∀ θ : ℝ,
      A_minus.map (Polynomial.evalRingHom (θ : ℂ)) = 1 - Complex.I • ((θ : ℂ) • h) := by
    intro θ
    ext a b
    simp only [Matrix.map_apply, A_minus, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul]
    split_ifs <;> simp <;> ring
  have hq_eval : ∀ θ : ℝ, q.eval (θ : ℂ) = (1 - Complex.I • ((θ : ℂ) • h)).det := by
    intro θ
    change Polynomial.evalRingHom (θ : ℂ) A_minus.det = _
    rw [RingHom.map_det]
    change (A_minus.map (Polynomial.evalRingHom (θ : ℂ))).det = _
    rw [hA_minus_eval θ]
  refine ⟨P, q, ?_, ?_, ?_⟩
  · intro a b
    rcases isEmpty_or_nonempty ι with hE | hNE
    · exact (hE.false a).elim
    have hcard_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hPA : ∀ r c, ((A_plus * A_minus.adjugate) r c).natDegree ≤ Fintype.card ι := by
      intro r c
      rw [Matrix.mul_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := hdeg_plus r k
      have h2 := natDegree_adjugate_le A_minus hdeg_minus k c
      omega
    simp only [P, Matrix.mul_apply, Matrix.map_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k _ ↦ ?_⟩
    exact Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact hPA k b)
  · intro θ
    rw [hq_eval θ, norm_sq_det_one_sub_I_smul_eq_det_one_add_sq hh θ, gateCayleyDenom_eq_re_det]
  · intro θ
    have hθh : ((θ : ℂ) • h).IsHermitian := isHermitian_smul_real hh θ
    have hdet_ne : (1 - Complex.I • ((θ : ℂ) • h)).det ≠ 0 :=
      isUnit_iff_ne_zero.mp hθh.isUnit_det_one_sub_I_smul
    have hC0 : ((C₀ : Matrix ι ι ℂ).map C).map (Polynomial.evalRingHom (θ : ℂ)) =
        (C₀ : Matrix ι ι ℂ) := by
      ext a b; simp
    have hadj : A_minus.adjugate.map (Polynomial.evalRingHom (θ : ℂ)) =
        (1 - Complex.I • ((θ : ℂ) • h)).adjugate := by
      rw [← hA_minus_eval θ]
      exact RingHom.map_adjugate (Polynomial.evalRingHom (θ : ℂ)) A_minus
    have hmap_P : P.map (Polynomial.evalRingHom (θ : ℂ)) =
        (C₀ : Matrix ι ι ℂ) * ((1 + Complex.I • ((θ : ℂ) • h)) *
          (1 - Complex.I • ((θ : ℂ) • h)).adjugate) := by
      simp only [P, Matrix.map_mul, hC0, hA_plus_eval θ, hadj]
    rw [hmap_P, hq_eval θ]
    have hgate : ((cayleyGatePath C₀ H θ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        (C₀ : Matrix ι ι ℂ) * Matrix.cayley ((θ : ℂ) • h) := by
      rw [cayleyGatePath_eq, Matrix.UnitaryGroup.mul_val, cayleyPullback_of_isUnit θ H hdet]
    rw [hgate, Matrix.cayley_def, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.mul_smul,
      Matrix.mul_smul, smul_smul (1 - Complex.I • ((θ : ℂ) • h)).det,
      mul_inv_cancel₀ hdet_ne, one_smul]

/-- Lifting a polynomial matrix along `Cslib.Quantum.place`. -/
private noncomputable def placePoly {n k : ℕ} (wires : Fin k ↪ Fin n)
    (P : Matrix (Fin k → Bool) (Fin k → Bool) (Polynomial ℂ)) :
    Matrix (Fin n → Bool) (Fin n → Bool) (Polynomial ℂ) :=
  Matrix.of fun y x ↦
    if ∀ j, (¬∃ i, wires i = j) → y j = x j then P (y ∘ wires) (x ∘ wires) else 0

private theorem placePoly_map_eval {n k : ℕ} (wires : Fin k ↪ Fin n)
    (P : Matrix (Fin k → Bool) (Fin k → Bool) (Polynomial ℂ)) (q : Polynomial ℂ)
    (U : Cslib.Quantum.Gate k) (θ : ℝ)
    (hP : P.map (Polynomial.evalRingHom (θ : ℂ)) = q.eval (θ : ℂ) • (U : Matrix _ _ ℂ)) :
    (placePoly wires P).map (Polynomial.evalRingHom (θ : ℂ)) =
      q.eval (θ : ℂ) •
        ((Cslib.Quantum.place wires U : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ) := by
  ext y x
  simp only [placePoly, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
    Cslib.Quantum.place_apply, smul_eq_mul]
  split_ifs with h
  · have hxy := congrFun (congrFun hP (y ∘ wires)) (x ∘ wires)
    simpa [Matrix.map_apply, Matrix.smul_apply] using hxy
  · simp

/-- Full circuit polynomial representation: there exist a complex polynomial matrix `M` of entrywise
degree `≤ ∑ k, 2^(A k).arity` and scalar polynomial `q` with `‖q(θ)‖² = Q_H(θ)` such that
`M(θ) = q(θ) • C(θ).unitary` for all `θ : ℝ`. -/
theorem circuit_unitary_poly_repr {n m : ℕ} {A : CircuitArchitecture n m}
    (C H : ArchCircuit A) (hdet : ∀ k, IsUnit (1 + (H k).val).det) :
    ∃ (M : Matrix (Fin n → Bool) (Fin n → Bool) (Polynomial ℂ)) (q : Polynomial ℂ),
      (∀ y x, (M y x).natDegree ≤ ∑ k : Fin m, 2 ^ (A k).arity) ∧
      (∀ θ : ℝ, ‖q.eval (θ : ℂ)‖ ^ 2 = H.cayleyDenom θ) ∧
      (∀ θ : ℝ, M.map (Polynomial.evalRingHom (θ : ℂ)) =
        q.eval (θ : ℂ) • ((C.cayleyPath H θ).unitary : Matrix _ _ ℂ)) := by
  have hsingle : ∀ k : Fin m,
      ∃ (P : Matrix (Fin (A k).arity → Bool) (Fin (A k).arity → Bool) (Polynomial ℂ))
        (q : Polynomial ℂ),
        (∀ a b, (P a b).natDegree ≤ 2 ^ (A k).arity) ∧
        (∀ θ : ℝ, ‖q.eval (θ : ℂ)‖ ^ 2 = gateCayleyDenom (H k) θ) ∧
        (∀ θ : ℝ, P.map (Polynomial.evalRingHom (θ : ℂ)) =
          q.eval (θ : ℂ) • ((cayleyGatePath (C k) (H k) θ : Cslib.Quantum.Gate _) :
            Matrix _ _ ℂ)) := by
    intro k
    obtain ⟨P, q, hdeg, hq, hmap⟩ := single_gate_poly_repr (C k) (H k) (hdet k)
    refine ⟨P, q, fun a b ↦ (hdeg a b).trans_eq ?_, hq, hmap⟩
    simp [Fintype.card_bool, Fintype.card_fin]
  choose P q hdegP hqnorm hPmap using hsingle
  have hprefix : ∀ (r : ℕ) (hr : r ≤ m),
      ∃ (M : Matrix (Fin n → Bool) (Fin n → Bool) (Polynomial ℂ)) (Q : Polynomial ℂ),
        (∀ y x, (M y x).natDegree ≤ ∑ k : Fin r, 2 ^ (A ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩).arity) ∧
        (∀ θ : ℝ, ‖Q.eval (θ : ℂ)‖ ^ 2 =
          ∏ k : Fin r, gateCayleyDenom (H ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩) θ) ∧
        (∀ θ : ℝ, M.map (Polynomial.evalRingHom (θ : ℂ)) =
          Q.eval (θ : ℂ) •
            ((Cslib.Quantum.Circuit.matrix (List.ofFn fun k : Fin r ↦
              ({ arity := (A ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩).arity
                 gate := cayleyGatePath (C ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩)
                   (H ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩) θ
                 wires := (A ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩).wires } :
                Cslib.Quantum.PlacedGate n)) :
              Matrix.unitaryGroup (Fin n → Bool) ℂ) : Matrix _ _ ℂ)) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨1, 1, ?_, ?_, ?_⟩
      · intro y x
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [Matrix.one_apply_ne hyx]
      · intro θ; simp
      · intro θ
        ext y x
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [Matrix.one_apply_ne hyx]
    | succ r ih =>
      intro hr
      obtain ⟨M₀, Q₀, hdeg₀, hQ₀, hM₀⟩ := ih (Nat.le_of_succ_le hr)
      let k_last : Fin m := ⟨r, hr⟩
      let Pl := placePoly (A k_last).wires (P k_last)
      refine ⟨Pl * M₀, q k_last * Q₀, ?_, ?_, ?_⟩
      · intro y x
        rw [Matrix.mul_apply]
        refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨Nat.zero_le _, fun z _ ↦ ?_⟩
        refine Polynomial.natDegree_mul_le.trans ?_
        have hPl : (Pl y z).natDegree ≤ 2 ^ (A k_last).arity := by
          simp only [Pl, placePoly, Matrix.of_apply]
          split_ifs
          · exact hdegP k_last _ _
          · simp
        have hsum : ∑ k : Fin (r + 1), 2 ^ (A ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩).arity =
            (∑ k : Fin r, 2 ^ (A ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hr)⟩).arity) +
              2 ^ (A k_last).arity := by
          rw [Fin.sum_univ_castSucc]
          rfl
        rw [hsum]
        have := hdeg₀ z x
        omega
      · intro θ
        rw [eval_mul, norm_mul, mul_pow, hqnorm k_last θ, hQ₀ θ, Fin.prod_univ_castSucc, mul_comm]
        rfl
      · intro θ
        rw [Matrix.map_mul, eval_mul,
          placePoly_map_eval (A k_last).wires (P k_last) (q k_last)
            (cayleyGatePath (C k_last) (H k_last) θ) θ (hPmap k_last θ),
          hM₀ θ, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1
        have hlist :
            (List.ofFn fun k : Fin (r + 1) ↦
              ({ arity := (A ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩).arity
                 gate := cayleyGatePath (C ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩)
                   (H ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩) θ
                 wires := (A ⟨k.1, Nat.lt_of_lt_of_le k.2 hr⟩).wires } :
                Cslib.Quantum.PlacedGate n)) =
            (List.ofFn fun k : Fin r ↦
              ({ arity := (A ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hr)⟩).arity
                 gate := cayleyGatePath (C ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hr)⟩)
                   (H ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hr)⟩) θ
                 wires := (A ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.le_of_succ_le hr)⟩).wires } :
                Cslib.Quantum.PlacedGate n)) ++
              [{ arity := (A k_last).arity
                 gate := cayleyGatePath (C k_last) (H k_last) θ
                 wires := (A k_last).wires }] := by
          refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
          simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
          split_ifs with hlt
          · simp
          · have hi_eq : i = r := by
              simp only [List.length_ofFn] at hi₁
              omega
            subst hi_eq
            simp [k_last]
        rw [hlist, Cslib.Quantum.Circuit.matrix_append, Cslib.Quantum.Circuit.matrix_cons,
          Cslib.Quantum.Circuit.matrix_nil, one_mul]
        rfl
  obtain ⟨M, Q, hdegM, hQnorm, hMmap⟩ := hprefix m le_rfl
  refine ⟨M, Q, hdegM, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · rw [hQnorm θ, ArchCircuit.cayleyDenom_eq_prod]
  · rw [hMmap θ, ArchCircuit.unitary_eq_matrix, ArchCircuit.toCircuit_eq_ofFn]
    congr 4
    funext k
    simp [ArchCircuit.cayleyPath_apply]

/-- **Rational structure of Cayley circuit output probabilities (`main.tex:349`)**:
for any fixed-architecture circuit `C`, Haar seed `H` with `∀ k, det (1 + H k) ≠ 0`, pure input
state `ψ`, and projector `proj`, there exists a real polynomial `P` of degree at most
`ArchCircuit.polyDegree A` such that
`H.cayleyDenom θ * outputProb (C.cayleyPath H θ).toCircuit ψ proj = P.eval θ` for all `θ : ℝ`. -/
theorem cayley_outputProb_is_rational {n m : ℕ} {A : CircuitArchitecture n m}
    (C H : ArchCircuit A) (hdet : ∀ k, IsUnit (1 + (H k).val).det)
    (ψ : Cslib.Quantum.Qubits n) (proj : Submodule ℂ (Cslib.Quantum.Qubits n)) :
    ∃ P : Polynomial ℝ,
      P.natDegree ≤ ArchCircuit.polyDegree A ∧
      ∀ θ : ℝ, H.cayleyDenom θ * outputProb (C.cayleyPath H θ).toCircuit ψ proj = P.eval θ := by
  obtain ⟨M, q, hdegM, hqnorm, hMmap⟩ := circuit_unitary_poly_repr C H hdet
  let projMat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis proj.starProjection.toLinearMap
  let v : (Fin n → Bool) → Polynomial ℂ := fun y ↦
    ∑ z : Fin n → Bool, Polynomial.C (projMat y z) *
      ∑ x : Fin n → Bool, M z x * Polynomial.C (ψ.ofLp x)
  let conjPoly (p : Polynomial ℂ) : Polynomial ℂ := p.map (starRingEnd ℂ)
  let realNormSqPoly (p : Polynomial ℂ) : Polynomial ℝ :=
    ∑ k ∈ (p * conjPoly p).support,
      Polynomial.monomial k (((p * conjPoly p).coeff k).re)
  have hrealNormSq_eval : ∀ (p : Polynomial ℂ) (θ : ℝ),
      (realNormSqPoly p).eval θ = ‖p.eval (θ : ℂ)‖ ^ 2 := by
    intro p θ
    have hconj_eval : (conjPoly p).eval (θ : ℂ) = starRingEnd ℂ (p.eval (θ : ℂ)) := by
      simp only [conjPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rw [Polynomial.eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [map_mul, map_pow, Complex.conj_ofReal]
    have hmul_eval : ((p * conjPoly p).eval (θ : ℂ)).re = ‖p.eval (θ : ℂ)‖ ^ 2 := by
      rw [eval_mul, hconj_eval, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← hmul_eval]
    have hsum_eval : (realNormSqPoly p).eval θ =
        ∑ k ∈ (p * conjPoly p).support,
          (Polynomial.monomial k (((p * conjPoly p).coeff k).re)).eval θ := by
      change Polynomial.evalRingHom θ _ = _
      exact map_sum (Polynomial.evalRingHom θ) _ _
    rw [hsum_eval]
    simp only [eval_monomial]
    rw [Polynomial.eval_eq_sum]
    simp only [Polynomial.sum_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
  have hrealNormSq_deg : ∀ p : Polynomial ℂ,
      (realNormSqPoly p).natDegree ≤ 2 * p.natDegree := by
    intro p
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    have hk_le : k ≤ (p * conjPoly p).natDegree := Polynomial.le_natDegree_of_mem_supp k hk
    refine hk_le.trans (Polynomial.natDegree_mul_le.trans ?_)
    have hconj_deg : (conjPoly p).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
    omega
  let P : Polynomial ℝ := ∑ y : Fin n → Bool, realNormSqPoly (v y)
  have hv_deg : ∀ y, (v y).natDegree ≤ ∑ k : Fin m, 2 ^ (A k).arity := by
    intro y
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun z _ ↦ ?_⟩
    refine Polynomial.natDegree_mul_le.trans ?_
    simp only [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun x _ ↦ ?_⟩
    exact Polynomial.natDegree_mul_le.trans (by simp [hdegM z x])
  refine ⟨P, ?_, ?_⟩
  · rw [ArchCircuit.polyDegree_eq_two_mul_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun y _ ↦ ?_⟩
    exact (hrealNormSq_deg (v y)).trans (Nat.mul_le_mul_left 2 (hv_deg y))
  · intro θ
    have hv_eval : ∀ y : Fin n → Bool,
        (v y).eval (θ : ℂ) =
          q.eval (θ : ℂ) * (proj.starProjection ((C.cayleyPath H θ).toCircuit.eval ψ)).ofLp y := by
      intro y
      have hproj_apply : ∀ w : Cslib.Quantum.Qubits n,
          (proj.starProjection w).ofLp y = ∑ z : Fin n → Bool, projMat y z * w.ofLp z := by
        intro w
        have hlin := Matrix.toLin_toMatrix
          (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
          proj.starProjection.toLinearMap
        have hw := congrFun (congrArg WithLp.ofLp (LinearMap.congr_fun hlin w)) y
        change (Matrix.toLin (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin n → Bool) ℂ).toBasis projMat w).ofLp y =
          (proj.starProjection w).ofLp y at hw
        rw [← hw]
        simp only [Matrix.toLin_apply, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
          EuclideanSpace.basisFun_repr, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
      rw [hproj_apply]
      have heval_apply : ∀ z : Fin n → Bool,
          ((C.cayleyPath H θ).toCircuit.eval ψ).ofLp z =
            ∑ x : Fin n → Bool, ((C.cayleyPath H θ).unitary : Matrix _ _ ℂ) z x * ψ.ofLp x := by
        intro z
        rw [ArchCircuit.unitary_eq_matrix]
        simp [Cslib.Quantum.Circuit.eval, Matrix.mulVec, dotProduct]
      have hv_sum : (v y).eval (θ : ℂ) =
          ∑ z : Fin n → Bool, projMat y z *
            ∑ x : Fin n → Bool, (M z x).eval (θ : ℂ) * ψ.ofLp x := by
        change Polynomial.evalRingHom (θ : ℂ) (v y) = _
        simp only [v, map_sum, map_mul, Polynomial.coe_evalRingHom, eval_C]
      rw [hv_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [heval_apply z, mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hzx := congrFun (congrFun (hMmap θ) z) x
      simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.smul_apply,
        smul_eq_mul] at hzx
      rw [hzx]
      ring
    have hP_eval : P.eval θ = ∑ y : Fin n → Bool, (realNormSqPoly (v y)).eval θ := by
      change Polynomial.evalRingHom θ _ = _
      exact map_sum (Polynomial.evalRingHom θ) _ _
    rw [hP_eval]
    simp only [hrealNormSq_eval, hv_eval, norm_mul, mul_pow, ← Finset.mul_sum, hqnorm θ]
    rw [outputProb_eq_norm_sq, EuclideanSpace.norm_sq_eq]

/-- **Remark 1 (`main.tex:235-237`)**: for any density matrix `Ψ` and observable/projector matrix
`projMat`, `Q_H(θ) · Tr(C(θ) Ψ C(θ)† projMat)` is a complex polynomial in `θ` of degree at most
`ArchCircuit.polyDegree A`. -/
theorem cayley_densityOutputProb_is_rational {n m : ℕ} {A : CircuitArchitecture n m}
    (C H : ArchCircuit A) (hdet : ∀ k, IsUnit (1 + (H k).val).det)
    (Ψ projMat : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∃ P : Polynomial ℂ,
      P.natDegree ≤ ArchCircuit.polyDegree A ∧
      ∀ θ : ℝ,
        (H.cayleyDenom θ : ℂ) * densityOutputProb (C.cayleyPath H θ).toCircuit Ψ projMat =
          P.eval (θ : ℂ) := by
  obtain ⟨M, q, hdegM, hqnorm, hMmap⟩ := circuit_unitary_poly_repr C H hdet
  let Mstar : Matrix (Fin n → Bool) (Fin n → Bool) (Polynomial ℂ) :=
    Matrix.of fun y x ↦ (M x y).map (starRingEnd ℂ)
  let P : Polynomial ℂ := (M * Ψ.map Polynomial.C * Mstar * projMat.map Polynomial.C).trace
  have hMstar_deg : ∀ y x, (Mstar y x).natDegree ≤ ∑ k : Fin m, 2 ^ (A k).arity := by
    intro y x
    exact Polynomial.natDegree_map_le.trans (hdegM x y)
  have hMstar_eval : ∀ θ : ℝ, Mstar.map (Polynomial.evalRingHom (θ : ℂ)) =
      starRingEnd ℂ (q.eval (θ : ℂ)) • star ((C.cayleyPath H θ).unitary : Matrix _ _ ℂ) := by
    intro θ
    ext y x
    simp only [Mstar, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.star_apply,
      Polynomial.coe_evalRingHom, smul_eq_mul]
    have hconj : ((M x y).map (starRingEnd ℂ)).eval (θ : ℂ) =
        starRingEnd ℂ ((M x y).eval (θ : ℂ)) := by
      simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      rw [Polynomial.eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [map_mul, map_pow, Complex.conj_ofReal]
    have hxy := congrFun (congrFun (hMmap θ) x) y
    simp only [Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.smul_apply,
      smul_eq_mul] at hxy
    rw [hconj, hxy, map_mul]
    rfl
  refine ⟨P, ?_, ?_⟩
  · have hdeg_mulC : ∀ (X : Matrix (Fin n → Bool) (Fin n → Bool) (Polynomial ℂ))
        (B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (D : ℕ),
        (∀ y x, (X y x).natDegree ≤ D) →
        ∀ y x, ((X * B.map Polynomial.C) y x).natDegree ≤ D := by
      intro X B D hX y x
      rw [Matrix.mul_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun z _ ↦ ?_⟩
      exact Polynomial.natDegree_mul_le.trans (by simp [hX y z])
    have hdeg1 := hdeg_mulC M Ψ _ hdegM
    have hdeg2 : ∀ y x, ((M * Ψ.map Polynomial.C * Mstar) y x).natDegree ≤
        ArchCircuit.polyDegree A := by
      intro y x
      rw [Matrix.mul_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun z _ ↦ ?_⟩
      refine Polynomial.natDegree_mul_le.trans ?_
      have h1 := hdeg1 y z
      have h2 := hMstar_deg z x
      rw [ArchCircuit.polyDegree_eq_two_mul_sum]
      omega
    have hdeg3 := hdeg_mulC (M * Ψ.map Polynomial.C * Mstar) projMat _ hdeg2
    simp only [P, Matrix.trace, Matrix.diag_apply]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun y _ ↦ hdeg3 y y⟩
  · intro θ
    have hmap : P.eval (θ : ℂ) =
        ((M.map (Polynomial.evalRingHom (θ : ℂ)) * Ψ *
          Mstar.map (Polynomial.evalRingHom (θ : ℂ)) * projMat)).trace := by
      change Polynomial.evalRingHom (θ : ℂ) P = _
      simp only [P, Matrix.trace, Matrix.diag_apply, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hM : (M * Ψ.map Polynomial.C * Mstar * projMat.map Polynomial.C).map
            (Polynomial.evalRingHom (θ : ℂ)) =
          M.map (Polynomial.evalRingHom (θ : ℂ)) * Ψ *
            Mstar.map (Polynomial.evalRingHom (θ : ℂ)) * projMat := by
        simp only [Matrix.map_mul, Matrix.map_map]
        have hc : ∀ B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
            B.map (⇑(Polynomial.evalRingHom (θ : ℂ)) ∘ ⇑Polynomial.C) = B := by
          intro B; ext a b; simp
        rw [hc Ψ, hc projMat]
      simpa [Matrix.map_apply] using congrFun (congrFun hM y) y
    rw [hmap, hMmap θ, hMstar_eval θ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hnorm : starRingEnd ℂ (q.eval (θ : ℂ)) * q.eval (θ : ℂ) = (H.cayleyDenom θ : ℂ) := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, ← hqnorm θ]
    rw [hnorm, densityOutputProb_eq_trace, ArchCircuit.unitary_eq_matrix]

end RationalStructure

end Papers.arxiv_2501_18928
