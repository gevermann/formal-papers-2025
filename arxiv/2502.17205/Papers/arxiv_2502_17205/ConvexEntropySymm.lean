module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ConvexEntropyDefs

/-!
# Symmetry of the Entropy Hessian Times the Flux Jacobian

Section 4.2 (`reducedcriterion`) symmetry of $H_{\bar E}(\mathbf{U})\mathbf{DF}(\mathbf{U})$
on $\mathcal{U}$ (`arXiv:2502.17205v2`, `main.tex:1130–1140`).

## Main results

* `convexEntropyHessian_mul_fluxJacobian_isSymm`: symmetry of
  $H_{\bar E}(\mathbf{U})\mathbf{DF}(\mathbf{U})$ on $\mathcal{U}$.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

/-! ### Symmetry of $H_{\bar E}\mathbf{DF}$ -/

private lemma three_div_four_sqrt_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    3 / (4 * Real.sqrt x * Real.sqrt y) = 3 * Real.sqrt x / (4 * x * Real.sqrt y) := by
  have hx0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hy0 : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hy0)
    (mul_ne_zero (mul_ne_zero (by norm_num) hx.ne') hy0)]
  calc
    3 * (4 * x * Real.sqrt y) = 3 * (4 * (Real.sqrt x * Real.sqrt x) * Real.sqrt y) := by
      rw [Real.mul_self_sqrt hx.le]
    _ = 3 * Real.sqrt x * (4 * Real.sqrt x * Real.sqrt y) := by ring

private lemma symm_of_upper {M : Matrix (Fin 4) (Fin 4) ℝ} (h01 : M 1 0 = M 0 1)
    (h02 : M 2 0 = M 0 2) (h03 : M 3 0 = M 0 3) (h12 : M 2 1 = M 1 2)
    (h13 : M 3 1 = M 1 3) (h23 : M 3 2 = M 2 3) : M.IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> first
    | rfl | assumption | exact h01.symm | exact h02.symm | exact h03.symm
    | exact h12.symm | exact h13.symm | exact h23.symm

private lemma hmj_symm_10 {U : State} (hU : InStateSpace U) :
    (convexEntropyHessian U * fluxJacobian U) 1 0 =
      (convexEntropyHessian U * fluxJacobian U) 0 1 := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  simp only [Fin.isValue, Matrix.mul_apply, convexEntropyHessian_apply, one_div, _root_.mul_inv_rev,
    fluxJacobian_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_four, cons_val_one,
    cons_val]
  rw [three_div_four_sqrt_mul hf hb]
  field_simp [hf.ne', hb.ne', hs, (Real.sqrt_pos.mpr hb).ne']
  ring

private lemma hmj_symm_row2 {U : State} (hU : InStateSpace U) (j : Fin 4)
    (hj : j = 0 ∨ j = 1) :
    (convexEntropyHessian U * fluxJacobian U) 2 j =
      (convexEntropyHessian U * fluxJacobian U) j 2 := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  rcases hj with rfl | rfl <;>
    · simp only [Fin.isValue, Matrix.mul_apply, convexEntropyHessian_apply, one_div,
        _root_.mul_inv_rev, fluxJacobian_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Fin.sum_univ_four, cons_val_one, cons_val, mul_zero, add_zero, zero_add]
      rw [three_div_four_sqrt_mul hg hq]
      field_simp [hg.ne', hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
      ring

private lemma hmj_symm_row3 {U : State} (hU : InStateSpace U) (j : Fin 4)
    (hj : j = 0 ∨ j = 1) :
    (convexEntropyHessian U * fluxJacobian U) 3 j =
      (convexEntropyHessian U * fluxJacobian U) j 3 := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  rcases hj with rfl | rfl <;>
    · simp only [Fin.isValue, Matrix.mul_apply, convexEntropyHessian_apply, one_div,
        _root_.mul_inv_rev, fluxJacobian_apply, cons_val', cons_val_zero, cons_val_fin_one,
        Fin.sum_univ_four, cons_val_one, cons_val, mul_zero, add_zero, zero_add]
      field_simp [hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
      ring

private lemma hmj_symm_32 {U : State} (hU : InStateSpace U) :
    (convexEntropyHessian U * fluxJacobian U) 3 2 =
      (convexEntropyHessian U * fluxJacobian U) 2 3 := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  simp only [Fin.isValue, Matrix.mul_apply, convexEntropyHessian_apply, one_div, _root_.mul_inv_rev,
    fluxJacobian_apply, cons_val', cons_val_zero, cons_val_fin_one, Fin.sum_univ_four, cons_val_one,
    cons_val, mul_zero, add_zero, zero_add]
  rw [three_div_four_sqrt_mul hg hq]
  field_simp [hg.ne', hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
  ring

/-- Symmetry of $H_{\bar E}(\mathbf{U})\mathbf{DF}(\mathbf{U})$ on $\mathcal{U}$. -/
theorem convexEntropyHessian_mul_fluxJacobian_isSymm {U : State} (hU : InStateSpace U) :
    (convexEntropyHessian U * fluxJacobian U).IsSymm :=
  symm_of_upper (hmj_symm_10 hU) (hmj_symm_row2 hU 0 (Or.inl rfl))
    (hmj_symm_row3 hU 0 (Or.inl rfl)) (hmj_symm_row2 hU 1 (Or.inr rfl))
    (hmj_symm_row3 hU 1 (Or.inr rfl)) (hmj_symm_32 hU)

end Papers.arxiv_2502_17205
