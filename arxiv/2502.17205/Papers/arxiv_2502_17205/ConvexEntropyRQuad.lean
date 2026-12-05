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
# Directional Positivity of the Entropy Hessian Along Right Eigenvectors

Section 4.2 (`reducedcriterion`) directional quadratic forms
$\mathbf{r}_k^\top H_{\bar E}(\mathbf{U}) \mathbf{r}_k$ along right eigenvectors on $\mathcal{U}$
(`arXiv:2502.17205v2`, `main.tex:1130–1139`).

## Main results

* `r1_hessian_r1_pos`–`r4_hessian_r4_pos`: exact values and strict positivity of
  $\mathbf{r}_k^\top H_{\bar E} \mathbf{r}_k$ on $\mathcal{U}$.

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

private lemma rpow_three_halves_rq {x : ℝ} (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx zero_le_one
    (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]

private lemma rpow_five_halves_rq {x : ℝ} (hx : 0 ≤ x) :
    x ^ (5 / 2 : ℝ) = x ^ 2 * Real.sqrt x := by
  rw [show (5 / 2 : ℝ) = (2 : ℕ) + 1 / 2 by norm_num, Real.rpow_add_of_nonneg hx (by norm_num)
    (by norm_num), Real.rpow_natCast, Real.sqrt_eq_rpow]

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

/-! ### Directional positivity along right eigenvectors (`reducedcriterion`) -/

/-- Exact value and positivity of $\mathbf{r}_1^\top H_{\bar E} \mathbf{r}_1$ on $\mathcal{U}$. -/
theorem r1_hessian_r1_pos {U : State} (hU : InStateSpace U) :
    dotProduct (rightEigenvector1 U) (convexEntropyHessian U *ᵥ rightEigenvector1 U) =
      3 * U 0 ^ (3 / 2 : ℝ) / U 1 ^ (5 / 2 : ℝ) +
        2 * U 0 / (U 1 * (U 0 * U 1 + U 2 * U 3) ^ 2) + 2 / (U 1 ^ 3 * U 0) ∧
    0 < dotProduct (rightEigenvector1 U) (convexEntropyHessian U *ᵥ rightEigenvector1 U) := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  refine (fun h ↦ ⟨h, by rw [h]; positivity⟩) ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, rightEigenvector1_apply,
    mkState_zero, mkState_one, mkState_two, mkState_three, zero_mul, mul_zero, add_zero,
    convexEntropyHessian_apply, rpow_three_halves_rq hf.le, rpow_five_halves_rq hb.le]
  rw [three_div_four_sqrt_mul hf hb]
  field_simp [hf.ne', hb.ne', hs, (Real.sqrt_pos.mpr hb).ne']
  ring

private lemma r2_hessian_r2_eq {U : State} (hU : InStateSpace U) :
    dotProduct (rightEigenvector2 U) (convexEntropyHessian U *ᵥ rightEigenvector2 U) =
      3 * (3 * U 2 * U 3 - U 0 * U 1) *
          (3 * U 2 ^ 2 * U 3 ^ 2 + 2 * U 0 * U 1 * (U 2 * U 3 - U 0 * U 1)) /
        (8 * U 1 ^ 3 * U 0 ^ 3 * U 3 ^ 2 * (U 0 * U 1 + U 2 * U 3)) := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have h0 : (convexEntropyHessian U *ᵥ rightEigenvector2 U) 0 =
      3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3 * U 1 ^ 2 * U 0 ^ 3) +
        3 / (4 * U 3 * U 0 * (U 0 * U 1 + U 2 * U 3)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rightEigenvector2_apply,
      mkState_zero, mkState_one, mkState_two, mkState_three, convexEntropyHessian_apply]
    rw [three_div_four_sqrt_mul hf hb]
    field_simp [hf.ne', hb.ne', hq.ne', hs, (Real.sqrt_pos.mpr hb).ne']
    ring
  have h1 : (convexEntropyHessian U *ᵥ rightEigenvector2 U) 1 =
      3 * (U 0 * U 1 - 3 * U 2 * U 3) / (4 * U 3 * U 1 ^ 3 * U 0 ^ 2) +
        3 / (4 * U 3 * U 1 * (U 0 * U 1 + U 2 * U 3)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rightEigenvector2_apply,
      mkState_zero, mkState_one, mkState_two, mkState_three, convexEntropyHessian_apply]
    field_simp [hf.ne', hb.ne', hq.ne', hs, (Real.sqrt_pos.mpr hb).ne']
    ring
  have h2 : (convexEntropyHessian U *ᵥ rightEigenvector2 U) 2 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rightEigenvector2_apply,
      mkState_zero, mkState_one, mkState_two, mkState_three, convexEntropyHessian_apply]
    rw [three_div_four_sqrt_mul hg hq]
    field_simp [hf.ne', hb.ne', hg.ne', hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
    ring
  have h3 : (convexEntropyHessian U *ᵥ rightEigenvector2 U) 3 = 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, rightEigenvector2_apply,
      mkState_zero, mkState_one, mkState_two, mkState_three, convexEntropyHessian_apply]
    field_simp [hf.ne', hb.ne', hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
    ring
  simp only [dotProduct, Fin.sum_univ_four]
  simp only [h0, h1, h2, h3]
  simp only [rightEigenvector2_apply, mkState_zero, mkState_one, mkState_two, mkState_three]
  field_simp [hf.ne', hb.ne', hq.ne', hs]
  ring

/-- Exact value and positivity of $\mathbf{r}_2^\top H_{\bar E} \mathbf{r}_2$ on $\mathcal{U}$. -/
theorem r2_hessian_r2_pos {U : State} (hU : InStateSpace U) :
    dotProduct (rightEigenvector2 U) (convexEntropyHessian U *ᵥ rightEigenvector2 U) =
      3 * (3 * U 2 * U 3 - U 0 * U 1) *
          (3 * U 2 ^ 2 * U 3 ^ 2 + 2 * U 0 * U 1 * (U 2 * U 3 - U 0 * U 1)) /
        (8 * U 1 ^ 3 * U 0 ^ 3 * U 3 ^ 2 * (U 0 * U 1 + U 2 * U 3)) ∧
    0 < dotProduct (rightEigenvector2 U) (convexEntropyHessian U *ᵥ rightEigenvector2 U) := by
  have h := r2_hessian_r2_eq hU
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, hfg⟩
  refine ⟨h, ?_⟩
  rw [h]
  exact div_pos (mul_pos (by nlinarith [mul_pos hg hq])
    (by nlinarith [mul_pos hf hb, mul_pos hg hq, sq_pos_of_pos (mul_pos hg hq)]))
    (by positivity)

/-- Exact value and positivity of $\mathbf{r}_3^\top H_{\bar E} \mathbf{r}_3$ on $\mathcal{U}$. -/
theorem r3_hessian_r3_pos {U : State} (hU : InStateSpace U) :
    dotProduct (rightEigenvector3 U) (convexEntropyHessian U *ᵥ rightEigenvector3 U) =
      2 * U 2 / (U 3 * (U 0 * U 1 + U 2 * U 3) ^ 2) +
        3 * U 2 ^ (3 / 2 : ℝ) / U 3 ^ (5 / 2 : ℝ) ∧
    0 < dotProduct (rightEigenvector3 U) (convexEntropyHessian U *ᵥ rightEigenvector3 U) := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  refine (fun h ↦ ⟨h, by rw [h]; positivity⟩) ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, rightEigenvector3_apply,
    mkState_zero, mkState_one, mkState_two, mkState_three, zero_mul, mul_zero, zero_add,
    convexEntropyHessian_apply, rpow_three_halves_rq hg.le, rpow_five_halves_rq hq.le]
  rw [three_div_four_sqrt_mul hg hq]
  field_simp [hg.ne', hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
  ring

/-- Exact value and positivity of $\mathbf{r}_4^\top H_{\bar E} \mathbf{r}_4$ on $\mathcal{U}$. -/
theorem r4_hessian_r4_pos {U : State} (hU : InStateSpace U) :
    dotProduct (rightEigenvector4 U) (convexEntropyHessian U *ᵥ rightEigenvector4 U) =
      2 * U 2 * (3 * U 2 * U 3 - U 0 * U 1) / (U 3 * (U 0 * U 1 + U 2 * U 3) ^ 3) ∧
    0 < dotProduct (rightEigenvector4 U) (convexEntropyHessian U *ᵥ rightEigenvector4 U) := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, hfg⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  refine (fun h ↦ ⟨h, by rw [h]; exact div_pos (mul_pos (by positivity)
    (by nlinarith [mul_pos hg hq])) (by positivity)⟩) ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, rightEigenvector4_apply,
    mkState_zero, mkState_one, mkState_two, mkState_three, zero_mul, mul_zero, zero_add,
    convexEntropyHessian_apply]
  rw [three_div_four_sqrt_mul hg hq]
  field_simp [hg.ne', hq.ne', hs, (Real.sqrt_pos.mpr hq).ne']
  ring

end Papers.arxiv_2502_17205
