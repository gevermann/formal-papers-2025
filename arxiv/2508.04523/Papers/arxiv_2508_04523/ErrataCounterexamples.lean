module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosper Rosaire Mama Assandje, Joseph
   Dongho, Thomas Bouetou Bouetou, "Completely Integrable Gradient System on the bivariate beta
   statistical manifold", arXiv:2508.04523, https://arxiv.org/abs/2508.04523v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2508_04523/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2508_04523.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Compiling Counterexamples for Source Discrepancies

This module provides self-contained Lean 4 counterexamples on genuine intended-domain carriers for
the five documented discrepancies in `arXiv:2508.04523v1`:

1. **Erratum 1 (Section 3, Proposition 2 / eq. `e6`)**: `exactFisherMatrix 1 1 1 0 0 = 5 / 4 > 0`,
   so the negated matrix `-exactFisherMatrix 1 1 1` is not positive definite, and the literal
   printed formula for the `(0, 0)` entry of eq. `e6` is strictly negative and unequal to `5 / 4`.
2. **Erratum 2 (Section 3, Theorem 1)**: `exactFisherInv` does not depend solely on `a + b + c`
   (witnessed by `(1, 1, 2)` and `(2, 1, 1)` in `paramDomain`), and the sign choice `P₁ = -1 / η₁`,
   `P'₁ = -1 / η₂` produces `-H` rather than `H` (witnessed at `(1, 1, 1)` where `H = 2 ≠ -2`).
3. **Erratum 3 (Section 4.1, Proposition 3 / eq. `e17`)**: at `(2, 2, 2) ∈ asympDomain`,
   `exactPotential 2 2 2 = -log 120 < 0` while `asympPotential 2 2 2 > 0` (sign reversal);
   moreover `![1, 2, 2] ∈ unitCubeᶜ` lies outside `asympDomain = (1, ∞)³`.
4. **Erratum 4 (Section 4.1, Proposition 4 / eqs. `e18`–`e19`)**: at `(2, 2, 2) ∈ asympDomain`,
   `∂_a asympPotential = asympDualCoord 0 + 1 / 10 ≠ asympDualCoord 0`, and the mixed partial
   derivative `∂_b ∂_a asympPotential = 9 / 50 ≠ 1 / 5 = asympMetric 0 1`.
5. **Erratum 5 (Sections 4.2, 5, 6, Proposition 6, Theorems 4–5)**: there exists
   `a₀ ∈ (11 / 10, 2)` with `![a₀, 2, 2] ∈ asympRegDomain` and `asympDualCoord a₀ 2 2 0 = 0`, and
   at `![11 / 10, 2, 2] ∈ asympRegDomain` the Lax matrix radicand `η₃ / η₁` is strictly negative.
-/

public section

namespace Papers.arxiv_2508_04523

open Real

/-! ### Helper Recurrences for Polygamma and Digamma at Small Positive Integers -/

private theorem polygamma_one_two : polygamma 1 2 = polygamma 1 1 - 1 := by
  have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl (x := 1) zero_lt_one
  rw [Real.polygamma_one_one]
  norm_num at h
  linarith

private theorem polygamma_one_three : polygamma 1 3 = polygamma 1 1 - 5 / 4 := by
  have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl (x := 2) (by norm_num)
  have h2 := polygamma_one_two
  norm_num at h
  linarith

private theorem polygamma_one_four : polygamma 1 4 = polygamma 1 1 - 49 / 36 := by
  have h := Real.polygamma_add_one_of_pos (m := 1) le_rfl (x := 3) (by norm_num)
  have h3 := polygamma_one_three
  norm_num at h
  linarith

private theorem digamma_three_eq : digamma 3 = digamma 1 + 3 / 2 := by
  have h1 : digamma (1 + 1) = digamma 1 + 1 / 1 :=
    Real.digamma_apply_add_one (x := 1) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : digamma (2 + 1) = digamma 2 + 1 / 2 :=
    Real.digamma_apply_add_one (x := 2) fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  norm_num at h1 h2
  linarith

private theorem polygamma_one_one_gt : (3 / 2 : ℝ) < polygamma 1 1 := by
  rw [Real.polygamma_one_one]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private theorem polygamma_one_one_lt : polygamma 1 1 < 83 / 50 := by
  rw [Real.polygamma_one_one]
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith

/-! ### Erratum 1: Sign and Formula Discrepancies in the Exact Fisher Matrix -/

/-- At `(1, 1, 1) ∈ paramDomain`, the `(0, 0)` entry of `exactFisherMatrix` is `5 / 4`. -/
theorem exactFisherMatrix_one_one_one_zero_zero :
    exactFisherMatrix 1 1 1 0 0 = 5 / 4 := by
  rw [exactFisherMatrix_def]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
  have h3 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
  rw [h3, polygamma_one_three]
  ring

/-- Negating `exactFisherMatrix 1 1 1` (as in the sign convention `G = -Hess Φ` with `ϕ_xx = ψ'`)
yields a matrix with negative `(0, 0)` entry, which is therefore not positive definite. -/
theorem erratum1_negated_matrix_not_posDef :
    ¬ (-exactFisherMatrix 1 1 1).PosDef := by
  intro hpd
  have hpos : 0 < (-exactFisherMatrix 1 1 1) 0 0 := hpd.diag_pos
  simp only [Matrix.neg_apply, exactFisherMatrix_one_one_one_zero_zero] at hpos
  linarith

/-- At `(1, 1, 1) ∈ paramDomain`, the literal printed `(0, 0)` entry of the Fisher matrix formula
evaluates to `-ψ'(1) - ψ'(3) - 2 ψ(3)² < 0`, which differs from the true value `5 / 4`. -/
theorem erratum1_literal_e6_ne_true :
    -(polygamma 1 1) - polygamma 1 3 - 2 * (digamma 3) ^ 2 < 0 ∧
      -(polygamma 1 1) - polygamma 1 3 - 2 * (digamma 3) ^ 2 ≠
        exactFisherMatrix 1 1 1 0 0 := by
  have hp1 : 0 < polygamma 1 1 := by
    rw [Real.polygamma_one_one]
    positivity
  have hp3 : 0 < polygamma 1 3 := by
    have h := Real.neg_one_pow_mul_polygamma_pos (m := 1) le_rfl (x := 3) (by norm_num)
    norm_num at h
    exact h
  have hsq : 0 ≤ (digamma 3) ^ 2 := sq_nonneg _
  have hneg : -(polygamma 1 1) - polygamma 1 3 - 2 * (digamma 3) ^ 2 < 0 := by linarith
  refine ⟨hneg, ?_⟩
  rw [exactFisherMatrix_one_one_one_zero_zero]
  linarith

/-! ### Erratum 2: Non-Sum-Only Inverse Metric and Sign of the Canonical Momentum Lift -/

private theorem exactFisherDet_one_one_two_pos : 0 < exactFisherDet 1 1 2 := by
  rw [exactFisherDet_def]
  have h4 : (1 : ℝ) + 1 + 2 = 4 := by norm_num
  rw [h4, polygamma_one_two, polygamma_one_four]
  set p := polygamma 1 1
  have hp1 : (3 / 2 : ℝ) < p := polygamma_one_one_gt
  have hp2 : p < 83 / 50 := polygamma_one_one_lt
  have hq : 0 < (p - 3 / 2) * (83 / 50 - p) := mul_pos (by linarith) (by linarith)
  have hfac : 0 < -2 * p ^ 2 + (61 / 12) * p - 49 / 18 := by nlinarith
  have heq :
      p * p * (p - 1) - (p - 49 / 36) * (p * p + p * (p - 1) + p * (p - 1)) =
        p * (-2 * p ^ 2 + (61 / 12) * p - 49 / 18) := by
    ring
  rw [heq]
  exact mul_pos (by linarith) hfac

/-- The points `(1, 1, 2)` and `(2, 1, 1)` both lie in `paramDomain` and share the same coordinate
sum `4`, yet their inverse Fisher matrices have distinct `(0, 0)` entries. -/
theorem erratum2_inv_depends_beyond_sum :
    ![(1 : ℝ), 1, 2] ∈ paramDomain ∧
      ![(2 : ℝ), 1, 1] ∈ paramDomain ∧
      (1 : ℝ) + 1 + 2 = 2 + 1 + 1 ∧
      exactFisherInv 1 1 2 0 0 ≠ exactFisherInv 2 1 1 0 0 := by
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · rw [mem_paramDomain_iff]; norm_num
  · rw [mem_paramDomain_iff]; norm_num
  · have hd_pos : 0 < exactFisherDet 1 1 2 := exactFisherDet_one_one_two_pos
    have hd_ne : exactFisherDet 1 1 2 ≠ 0 := ne_of_gt hd_pos
    have hd_eq : exactFisherDet 2 1 1 = exactFisherDet 1 1 2 := by
      rw [exactFisherDet_def, exactFisherDet_def]
      have h4a : (2 : ℝ) + 1 + 1 = 4 := by norm_num
      have h4b : (1 : ℝ) + 1 + 2 = 4 := by norm_num
      rw [h4a, h4b]
      ring
    rw [exactFisherInv_def, exactFisherInv_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    rw [hd_eq]
    have h4a : (1 : ℝ) + 1 + 2 = 4 := by norm_num
    have h4b : (2 : ℝ) + 1 + 1 = 4 := by norm_num
    rw [h4a, h4b, polygamma_one_two, polygamma_one_four]
    intro heq
    have hnum := (div_left_inj₀ hd_ne).mp heq
    linarith

/-- Replacing `(P₁, P'₁) = (η₁⁻¹, η₂⁻¹)` by `(-η₁⁻¹, -η₂⁻¹)` negates the Hamiltonian
`η₂ / η₁ + η₃ / η₂`, which disagrees with `exactHamiltonian` at `(1, 1, 1) ∈ paramDomain` where
`exactHamiltonian 1 1 1 = 2 ≠ -2`. -/
theorem erratum2_neg_P1_gives_neg_hamiltonian :
    (∀ η₁ η₂ η₃ : ℝ, η₁ ≠ 0 → η₂ ≠ 0 →
      (-(η₁⁻¹)) * η₂ + (-(η₂⁻¹)) * η₃ = -(η₂ / η₁ + η₃ / η₂)) ∧
      ![(1 : ℝ), 1, 1] ∈ paramDomain ∧
      exactHamiltonian 1 1 1 = 2 ∧
      (-(exactDualCoord 1 1 1 0)⁻¹) * exactDualCoord 1 1 1 1 +
        (-(exactDualCoord 1 1 1 1)⁻¹) * exactDualCoord 1 1 1 2 ≠
          exactHamiltonian 1 1 1 := by
  have hgen : ∀ η₁ η₂ η₃ : ℝ, η₁ ≠ 0 → η₂ ≠ 0 →
      (-(η₁⁻¹)) * η₂ + (-(η₂⁻¹)) * η₃ = -(η₂ / η₁ + η₃ / η₂) := by
    intro η₁ η₂ η₃ _ _
    ring
  have hη0 : exactDualCoord 1 1 1 0 = -3 / 2 := by
    simp only [exactDualCoord_zero]
    have h3 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
    rw [h3, digamma_three_eq]
    ring
  have hη1 : exactDualCoord 1 1 1 1 = -3 / 2 := by
    simp only [exactDualCoord_one]
    have h3 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
    rw [h3, digamma_three_eq]
    ring
  have hη2 : exactDualCoord 1 1 1 2 = -3 / 2 := by
    simp only [exactDualCoord_two]
    have h3 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
    rw [h3, digamma_three_eq]
    ring
  have hH : exactHamiltonian 1 1 1 = 2 := by
    rw [exactHamiltonian_def, hη0, hη1, hη2]
    norm_num
  refine ⟨hgen, ?_, hH, ?_⟩
  · rw [mem_paramDomain_iff]; norm_num
  · rw [hH, hη0, hη1, hη2]
    norm_num

/-! ### Erratum 3: Sign Reversal of `asympPotential` and Complement of the Unit Cube -/

/-- Exact evaluation `exactPotential 2 2 2 = -log 120`. -/
theorem exactPotential_two_two_two : exactPotential 2 2 2 = -log 120 := by
  rw [exactPotential_def]
  have h6 : (2 : ℝ) + 2 + 2 = 6 := by norm_num
  rw [h6]
  have hG2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hG6 : Gamma 6 = 120 := by
    rw [show (6 : ℝ) = ((5 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hG2, hG6, log_one]
  ring

/-- Exact evaluation `asympPotential 2 2 2 = (11 / 2) * log 5 - log (2 * π) - 2`. -/
theorem asympPotential_two_two_two :
    asympPotential 2 2 2 = (11 / 2) * log 5 - log (2 * Real.pi) - 2 := by
  rw [asympPotential_def]
  have h5 : (2 : ℝ) + 2 + 2 - 1 = 5 := by norm_num
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h5, h1, log_one]
  ring

/-- At `(2, 2, 2) ∈ asympDomain`, the exact log-partition function `exactPotential 2 2 2` is
strictly negative while the asymptotic formula `asympPotential 2 2 2` is strictly positive. -/
theorem erratum3_sign_reversal_at_two :
    ![(2 : ℝ), 2, 2] ∈ asympDomain ∧
      exactPotential 2 2 2 < 0 ∧
      0 < asympPotential 2 2 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_asympDomain_iff]; norm_num
  · rw [exactPotential_two_two_two]
    have hlog : 0 < log 120 := Real.log_pos (by norm_num)
    linarith
  · rw [asympPotential_two_two_two]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
    have he : exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he0 : 0 < exp 1 := Real.exp_pos 1
    have hexp2 : exp 2 = exp 1 * exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hbound : 2 * Real.pi * exp 2 < 3125 := by
      rw [hexp2]
      nlinarith
    have hlog1 : log (2 * Real.pi) + 2 = log (2 * Real.pi * exp 2) := by
      rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos 2)), Real.log_exp]
    have hlog2 : log (2 * Real.pi * exp 2) < log ((5 : ℝ) ^ 5) := by
      apply Real.log_lt_log (by positivity)
      norm_num
      exact hbound
    have hlog3 : log ((5 : ℝ) ^ 5) = 5 * log 5 := by
      rw [Real.log_pow]
      norm_num
    have hlog5 : 0 < log 5 := Real.log_pos (by norm_num)
    linarith

/-- The point `![1, 2, 2]` lies in `unitCubeᶜ` yet outside `asympDomain = (1, ∞)³`, showing that
the complement of `[0, 1]³` is strictly larger than `(1, ∞)³` and meets the singular locus `a = 1`.
-/
theorem erratum3_complement_unitCube_not_subset_asympDomain :
    ![(1 : ℝ), 2, 2] ∈ unitCubeᶜ ∧ ![(1 : ℝ), 2, 2] ∉ asympDomain := by
  constructor
  · rw [Set.mem_compl_iff, mem_unitCube_iff]
    intro h
    have h1 := h 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc] at h1
    linarith
  · rw [mem_asympDomain_iff]
    norm_num

/-! ### Erratum 4: Gradient and Hessian Mismatch for `asympPotential` -/

private theorem hasDerivAt_asympPotential_first {a b c : ℝ}
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) :
    HasDerivAt (fun x ↦ asympPotential x b c)
      (asympDualCoord a b c 0 + 1 / (2 * (a + b + c - 1))) a := by
  have hs_ne : a + b + c - 1 ≠ 0 := by linarith
  have ha_ne : a - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ x + b + c - 1 / 2) 1 a := by
    simpa using (((hasDerivAt_id a).add_const b).add_const c).sub_const (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ log (x + b + c - 1)) ((a + b + c - 1)⁻¹ * 1) a := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x + b + c - 1) 1 a := by
      simpa using (((hasDerivAt_id a).add_const b).add_const c).sub_const (1 : ℝ)
    simpa [mul_comm] using hlin.log hs_ne
  have h3 : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub (1 / 2 : ℝ)
  have h4 : HasDerivAt (fun x : ℝ ↦ log (x - 1)) ((a - 1)⁻¹ * 1) a := by
    have hlin : HasDerivAt (fun x : ℝ ↦ x - 1) 1 a := by
      simpa using (hasDerivAt_id a).sub_const (1 : ℝ)
    simpa [mul_comm] using hlin.log ha_ne
  have hprod1 := h1.fun_mul h2
  have hprod2 := h3.fun_mul h4
  have hsum := (((hprod1.fun_add hprod2).add_const ((1 / 2 - b) * log (b - 1))).add_const
    ((1 / 2 - c) * log (c - 1))).sub_const (log (2 * Real.pi)) |>.sub_const 2
  have hval :
      1 * log (a + b + c - 1) + (a + b + c - 1 / 2) * ((a + b + c - 1)⁻¹ * 1) +
        (-1 * log (a - 1) + (1 / 2 - a) * ((a - 1)⁻¹ * 1)) =
          asympDualCoord a b c 0 + 1 / (2 * (a + b + c - 1)) := by
    simp only [asympDualCoord_zero]
    field_simp [hs_ne, ha_ne]
    ring
  simpa only [asympPotential_def, hval] using hsum

/-- At `(2, 2, 2) ∈ asympDomain`, the partial derivative of `asympPotential` with respect to `a`
equals `asympDualCoord 2 2 2 0 + 1 / 10`, strictly exceeding `asympDualCoord 2 2 2 0`. -/
theorem erratum4_grad_asympPotential_ne_dualCoord :
    HasDerivAt (fun a ↦ asympPotential a 2 2) (asympDualCoord 2 2 2 0 + 1 / 10) 2 ∧
      deriv (fun a ↦ asympPotential a 2 2) 2 ≠ asympDualCoord 2 2 2 0 := by
  have h := hasDerivAt_asympPotential_first (a := 2) (b := 2) (c := 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hnum : (1 : ℝ) / (2 * (2 + 2 + 2 - 1)) = 1 / 10 := by norm_num
  rw [hnum] at h
  refine ⟨h, ?_⟩
  rw [h.deriv]
  linarith

/-- At `(2, 2, 2) ∈ asympDomain`, the mixed second partial derivative `∂_b ∂_a asympPotential`
equals `9 / 50`, whereas `asympMetric 2 2 2 0 1 = 1 / 5 ≠ 9 / 50`. -/
theorem erratum4_hess_asympPotential_ne_asympMetric :
    HasDerivAt (fun b ↦ deriv (fun a ↦ asympPotential a b 2) 2) (9 / 50) 2 ∧
      asympMetric 2 2 2 0 1 = 1 / 5 ∧
      deriv (fun b ↦ deriv (fun a ↦ asympPotential a b 2) 2) 2 ≠ asympMetric 2 2 2 0 1 := by
  have heq :
      (fun b ↦ deriv (fun a ↦ asympPotential a b 2) 2) =ᶠ[nhds (2 : ℝ)]
        (fun b ↦ log (b + 3) - 1 / 2 + 1 / (2 * (b + 3))) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with b hb
    have hd := hasDerivAt_asympPotential_first (a := 2) (b := b) (c := 2)
      (by norm_num) hb (by norm_num)
    rw [hd.deriv]
    simp only [asympDualCoord_zero]
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    have h3 : (2 : ℝ) + b + 2 - 1 = b + 3 := by ring
    rw [h1, h3, log_one]
    ring
  have hlin : HasDerivAt (fun b : ℝ ↦ b + 3) 1 2 := by
    simpa using (hasDerivAt_id (2 : ℝ)).add_const 3
  have h5_ne : (2 : ℝ) + 3 ≠ 0 := by norm_num
  have hlog : HasDerivAt (fun b : ℝ ↦ log (b + 3)) (1 / (2 + 3)) 2 := by
    simpa [div_eq_mul_inv] using hlin.log h5_ne
  have hinv : HasDerivAt (fun b : ℝ ↦ 1 / (2 * (b + 3))) (-(1 / (2 * (2 + 3) ^ 2))) 2 := by
    have h2lin : HasDerivAt (fun b : ℝ ↦ 2 * (b + 3)) 2 2 := by
      simpa using hlin.const_mul 2
    have h2ne : (2 : ℝ) * (2 + 3) ≠ 0 := by norm_num
    have hi := h2lin.inv h2ne
    convert hi using 1
    · ext b; simp [one_div]
    · ring
  have hcomb :
      HasDerivAt (fun b : ℝ ↦ log (b + 3) - 1 / 2 + 1 / (2 * (b + 3))) (9 / 50) 2 := by
    have h := (hlog.sub_const (1 / 2 : ℝ)).add hinv
    convert h using 1
    norm_num
  have hderiv : HasDerivAt (fun b ↦ deriv (fun a ↦ asympPotential a b 2) 2) (9 / 50) 2 :=
    hcomb.congr_of_eventuallyEq heq
  have hmetric : asympMetric 2 2 2 0 1 = 1 / 5 := by
    rw [asympMetric_def]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  refine ⟨hderiv, hmetric, ?_⟩
  rw [hderiv.deriv, hmetric]
  norm_num

/-! ### Erratum 5: Vanishing Dual Coordinate and Negative Lax Radicand inside `asympRegDomain` -/

private theorem mem_asympRegDomain_of_gt_one {a : ℝ} (ha : 1 < a) :
    ![a, 2, 2] ∈ asympRegDomain := by
  rw [mem_asympRegDomain_iff, mem_asympDomain_iff, mem_asympSurfaceV_iff, mem_asympLineD_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨ha, by norm_num, by norm_num⟩
  · rintro ⟨_, h0⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    norm_num at h0
    linarith
  · rintro ⟨h1, _⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    norm_num at h1

private theorem asympDualCoord_eleven_tenths_zero_neg :
    asympDualCoord (11 / 10) 2 2 0 < 0 := by
  simp only [asympDualCoord_zero]
  have hsub : log ((11 / 10 : ℝ) + 2 + 2 - 1) - log ((11 / 10 : ℝ) - 1) = log 41 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  have hdiv : (1 / 2 : ℝ) / ((11 / 10 : ℝ) - 1) = 5 := by norm_num
  rw [hsub, hdiv]
  have he : (2.7 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (41 : ℝ) < (exp 1) ^ 5 := by
    have h27 : (41 : ℝ) < (2.7 : ℝ) ^ 5 := by norm_num
    have hlt : (2.7 : ℝ) ^ 5 < (exp 1) ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    linarith
  have hexp5 : (exp 1) ^ 5 = exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hlog : log 41 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), ← hexp5]
    exact hpow
  linarith

private theorem asympDualCoord_two_zero_pos :
    0 < asympDualCoord 2 2 2 0 := by
  simp only [asympDualCoord_zero]
  have h5 : (2 : ℝ) + 2 + 2 - 1 = 5 := by norm_num
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h5, h1, log_one]
  have he : exp 1 < 5 := by linarith [Real.exp_one_lt_d9]
  have hlog : (1 : ℝ) < log 5 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact he
  linarith

/-- Inside `asympRegDomain`, there exists a point `![a₀, 2, 2]` with `a₀ ∈ (11 / 10, 2)` where the
first asymptotic dual coordinate `asympDualCoord a₀ 2 2 0` vanishes, showing that `1 / η₁` is not
everywhere finite on `asympRegDomain`. -/
theorem erratum5_exists_dualCoord_zero_in_asympRegDomain :
    ∃ a₀ ∈ Set.Ioo (11 / 10 : ℝ) 2,
      ![a₀, 2, 2] ∈ asympRegDomain ∧ asympDualCoord a₀ 2 2 0 = 0 := by
  have hcont : ContinuousOn (fun a : ℝ ↦ asympDualCoord a 2 2 0) (Set.Icc (11 / 10) 2) := by
    have hfun : (fun a : ℝ ↦ asympDualCoord a 2 2 0) =
        fun a ↦ log (a + 2 + 2 - 1) - log (a - 1) - (1 / 2) / (a - 1) := by
      ext a; simp [asympDualCoord_zero]
    rw [hfun]
    refine ((ContinuousOn.log ?_ ?_).sub (ContinuousOn.log ?_ ?_)).sub ?_
    · fun_prop
    · intro a ha; linarith [ha.1]
    · fun_prop
    · intro a ha; linarith [ha.1]
    · refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro a ha; linarith [ha.1]
  have hlo : asympDualCoord (11 / 10) 2 2 0 < 0 := asympDualCoord_eleven_tenths_zero_neg
  have hhi : 0 < asympDualCoord 2 2 2 0 := asympDualCoord_two_zero_pos
  have hmem : (0 : ℝ) ∈ Set.Icc (asympDualCoord (11 / 10) 2 2 0) (asympDualCoord 2 2 2 0) :=
    ⟨le_of_lt hlo, le_of_lt hhi⟩
  obtain ⟨a₀, ha₀_Icc, ha₀_zero⟩ :=
    intermediate_value_Icc (by norm_num : (11 / 10 : ℝ) ≤ 2) hcont hmem
  have ha₀_gt : (11 / 10 : ℝ) < a₀ := by
    rcases lt_or_eq_of_le ha₀_Icc.1 with h | h
    · exact h
    · rw [← h] at ha₀_zero; linarith
  have ha₀_lt : a₀ < 2 := by
    rcases lt_or_eq_of_le ha₀_Icc.2 with h | h
    · exact h
    · rw [h] at ha₀_zero; linarith
  exact ⟨a₀, ⟨ha₀_gt, ha₀_lt⟩, mem_asympRegDomain_of_gt_one (by linarith), ha₀_zero⟩

/-- At `![11 / 10, 2, 2] ∈ asympRegDomain`, the radicand `η₃ / η₁` appearing in the off-diagonal
entries `√(η₃ / η₁)` of the Lax matrix `asympLaxL` is strictly negative. -/
theorem erratum5_neg_radicand_in_asympRegDomain :
    ![(11 / 10 : ℝ), 2, 2] ∈ asympRegDomain ∧
      asympDualCoord (11 / 10) 2 2 2 / asympDualCoord (11 / 10) 2 2 0 < 0 := by
  refine ⟨mem_asympRegDomain_of_gt_one (by norm_num), ?_⟩
  have h0 : asympDualCoord (11 / 10) 2 2 0 < 0 := asympDualCoord_eleven_tenths_zero_neg
  have h2 : 0 < asympDualCoord (11 / 10) 2 2 2 := by
    simp only [asympDualCoord_two]
    have h41 : (11 / 10 : ℝ) + 2 + 2 - 1 = 41 / 10 := by norm_num
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h41, h1, log_one]
    have he : exp 1 < 41 / 10 := by linarith [Real.exp_one_lt_d9]
    have hlog : (1 : ℝ) < log (41 / 10) := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      exact he
    linarith
  exact div_neg_of_pos_of_neg h2 h0

end Papers.arxiv_2508_04523
