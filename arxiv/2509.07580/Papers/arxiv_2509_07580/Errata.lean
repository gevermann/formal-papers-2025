module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Sadok Jerad, Karl Welzel,
   "On Global Rates for Regularization Methods based on Secant Derivative Approximations",
   arXiv:2509.07580, https://arxiv.org/abs/2509.07580. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07580.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies (`arXiv:2509.07580`)

Constructive counterexamples on `EuclideanSpace ℝ (Fin 2)` for the literal un-repaired formulas in
`lazytensor.tex` (`arXiv:2509.07580`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2509.07580».weightedOpNorm_comparison_literal_counterexample`,
  `Papers.«arxiv-2509.07580».approxTaylor_factorial_hessian_error_counterexample`,
  `Papers.«arxiv-2509.07580».kappaD_unexponentiated_counterexample`,
  `Papers.«arxiv-2509.07580».tensorNorm_bound_two_without_three_le_counterexample`.
- `Papers.«arxiv-2509.07580».stepLength_eta_missing_factor_counterexample`,
  `Papers.«arxiv-2509.07580».finiteDiff_two_saddle_stalling_counterexample`,
  `Papers.«arxiv-2509.07580».dfpWeight_neg_curvature_no_exact_secant_counterexample`,
  `Papers.«arxiv-2509.07580».dfpWeight_kappaMax_lt_one_without_mu_le_L_counterexample`.

## Source correspondence
`lazytensor.tex` (`arXiv:2509.07580`):
`\label{weightednormcomparison}` (L210–215), `\label{approxtaylor}` (L264), `\label{boundliphess}`
(L537–548), `\label{kappaDdef}`–`\label{Tkbound}` (L448–457), `\label{skbound}`–`\label{etadef}`
(L629–636), `\label{hdef}`–`\label{ComplexARpFD}` (L899–947), `\label{constructWk}`–`\label{ARpDFP}`
(L1083–1140).
-/

public section
namespace Papers.arxiv_2509_07580

open Finset Matrix Optimization
open scoped ComplexOrder RealInnerProductSpace Matrix.Norms.L2Operator

private noncomputable def e0Vec : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def coord0CLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e0Vec
private lemma coord0CLM_apply (x : EuclideanSpace ℝ (Fin 2)) : coord0CLM x = x.ofLp 0 := by
  simp [coord0CLM, e0Vec, EuclideanSpace.inner_single_left]
private lemma norm_e0Vec : ‖e0Vec‖ = 1 := by simp [e0Vec]
@[simp] private lemma ofLp_e0Vec_zero : e0Vec.ofLp 0 = 1 := by simp [e0Vec, EuclideanSpace.single]
private lemma ofLp_smul_e0Vec_zero (t : ℝ) : (t • e0Vec).ofLp 0 = t := by
  simp [e0Vec, EuclideanSpace.single]
private lemma norm_smul_e0Vec (t : ℝ) : ‖t • e0Vec‖ = |t| := by
  rw [norm_smul, norm_e0Vec, Real.norm_eq_abs, mul_one]
private lemma norm_coord0CLM_le : ‖coord0CLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, coord0CLM, innerSL_apply_apply]
    exact (norm_inner_le_norm e0Vec x).trans_eq (by rw [norm_e0Vec, one_mul])
private noncomputable def rankOneCoord0 (p : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin p) ℝ).compContinuousLinearMap fun _ ↦ coord0CLM
private lemma rankOneCoord0_apply (p : ℕ) (v : Fin p → EuclideanSpace ℝ (Fin 2)) :
    rankOneCoord0 p v = ∏ i : Fin p, (v i).ofLp 0 := by simp [rankOneCoord0, coord0CLM_apply]
private lemma norm_rankOneCoord0_le (p : ℕ) : ‖rankOneCoord0 p‖ ≤ 1 :=
  ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v ↦ by
    rw [one_mul, rankOneCoord0_apply, Real.norm_eq_abs, Finset.abs_prod]; gcongr with i
    have hx := coord0CLM.le_opNorm (v i); rw [coord0CLM_apply, Real.norm_eq_abs] at hx
    exact hx.trans (mul_le_of_le_one_left (norm_nonneg _) norm_coord0CLM_le)
private lemma norm_smul_rankOneCoord0 {p : ℕ} (c : ℝ) : ‖c • rankOneCoord0 p‖ = |c| := by
  refine le_antisymm ((norm_smul c _).trans_le ?_) ?_
  · rw [Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg c) (norm_rankOneCoord0_le p)
  · simpa [rankOneCoord0_apply, e0Vec, norm_e0Vec] using
      (c • rankOneCoord0 p).le_opNorm fun _ ↦ e0Vec
private lemma twoTensorMatrix_smul_rankOneCoord0 (c : ℝ) :
    twoTensorMatrix (c • rankOneCoord0 2) = Matrix.of ![![c, 0], ![0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [twoTensorMatrix_apply, rankOneCoord0_apply]
private lemma bilinearTensor_diag_one_zero :
    bilinearTensor (Matrix.of ![![(1 : ℝ), 0], ![0, 0]]) = rankOneCoord0 2 := by
  ext v; simp [bilinearTensor_apply, rankOneCoord0_apply, Fin.prod_univ_two, PiLp.inner_apply,
    mulVec, dotProduct, Fin.sum_univ_two]; ring
private lemma contDiff_comp_coord0 {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y.ofLp 0)) :=
  (show (fun y ↦ g (y.ofLp 0)) = g ∘ coord0CLM by ext y; simp [coord0CLM_apply]) ▸
    hg.comp coord0CLM.contDiff
private lemma iteratedFDeriv_comp_coord0 {g : ℝ → ℝ} {n : ℕ} (hg : ContDiff ℝ n g)
    (x : EuclideanSpace ℝ (Fin 2)) {i : ℕ} (hi : i ≤ n) :
    iteratedFDeriv ℝ i (fun y ↦ g (y.ofLp 0)) x =
      iteratedDeriv i g (x.ofLp 0) • rankOneCoord0 i := by
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y.ofLp 0)) = g ∘ coord0CLM by
    ext y; simp [coord0CLM_apply], coord0CLM.iteratedFDeriv_comp_right hg x (by exact_mod_cast hi)]
  ext v; simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, rankOneCoord0_apply, coord0CLM_apply, mul_comm]
private lemma fderiv_comp_coord0 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ g (y.ofLp 0)) x = deriv g (x.ofLp 0) • coord0CLM := by
  ext v; simpa [iteratedFDeriv_one_apply, iteratedDeriv_one, rankOneCoord0_apply, coord0CLM_apply]
    using congrArg (fun M ↦ M ![v]) (iteratedFDeriv_comp_coord0 hg x le_rfl)
private lemma hessianMatrix_comp_coord0 {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (fun y ↦ g (y.ofLp 0)) x =
      Matrix.of ![![iteratedDeriv 2 g (x.ofLp 0), 0], ![0, 0]] := by
  rw [← twoTensorMatrix_iteratedFDeriv_two, iteratedFDeriv_comp_coord0 hg x le_rfl,
    twoTensorMatrix_smul_rankOneCoord0]
private lemma inexactTaylorPoly_two_comp_coord0 {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (b : ℝ)
    (x w : EuclideanSpace ℝ (Fin 2)) :
    inexactTaylorPoly (fun y ↦ g (y.ofLp 0)) 2 (b • rankOneCoord0 2) x w =
      g (x.ofLp 0) + deriv g (x.ofLp 0) * w.ofLp 0 + (1 / 2 : ℝ) * b * (w.ofLp 0) ^ 2 := by
  rw [inexactTaylorPoly_def, show 2 - 1 = 1 from rfl, highOrderTaylorPoly_succ,
    highOrderTaylorPoly_zero, iteratedDirectionalDeriv_one, add_sub_cancel_left,
    fderiv_comp_coord0 hg]; simp [coord0CLM_apply, rankOneCoord0_apply, pow_two]; ring
private lemma minEigenvalue_diag_zero (c : ℝ) :
    Matrix.minEigenvalue (Matrix.of ![![c, (0 : ℝ)], ![0, 0]]) = min c 0 := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![c, 0], ![0, 0]]
  refine le_antisymm (le_min ?_ ?_) ?_
  · simpa [M, dotProduct, mulVec, Fin.sum_univ_two] using
      Matrix.minEigenvalue_le_dotProduct M (v := ![1, 0]) (by simp [dotProduct, Fin.sum_univ_two])
  · simpa [M, dotProduct, mulVec, Fin.sum_univ_two] using
      Matrix.minEigenvalue_le_dotProduct M (v := ![0, 1]) (by simp [dotProduct, Fin.sum_univ_two])
  · obtain ⟨v, hv_unit, hv_eq⟩ := Matrix.exists_unit_dotProduct_eq_minEigenvalue M
    rw [← hv_eq, show v ⬝ᵥ (M *ᵥ v) = c * (v 0 * v 0) by
      simp [M, dotProduct, mulVec, Fin.sum_univ_two]; ring]
    have hv_sum : v 0 * v 0 + v 1 * v 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two] using hv_unit
    by_cases hc : 0 ≤ c
    · rw [min_eq_right hc]; exact mul_nonneg hc (mul_self_nonneg _)
    · rw [min_eq_left (le_of_not_ge hc)]; nlinarith [mul_self_nonneg (v 1)]
private lemma hasLipschitzIteratedFDeriv_comp_coord0 {g : ℝ → ℝ} {p : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ContDiff ℝ (p + 1) g) (hbd : ∀ t : ℝ, |iteratedDeriv (p + 1) g t| ≤ L) :
    HasLipschitzIteratedFDeriv (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y.ofLp 0)) p L := by
  refine ⟨hL, fun x y ↦ ?_⟩
  rw [iteratedFDeriv_comp_coord0 (hg.of_le (by norm_cast; omega)) x le_rfl,
    iteratedFDeriv_comp_coord0 (hg.of_le (by norm_cast; omega)) y le_rfl,
    ← sub_smul, norm_smul_rankOneCoord0]
  have hd := hg.differentiable_iteratedDeriv p (by norm_cast; omega)
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hd t)
    (fun t _ ↦ by rw [Real.norm_eq_abs, ← iteratedDeriv_succ]; exact hbd t)
    convex_univ (Set.mem_univ (y.ofLp 0)) (Set.mem_univ (x.ofLp 0))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hcoord := coord0CLM.le_opNorm (x - y)
  rw [map_sub, coord0CLM_apply, coord0CLM_apply, Real.norm_eq_abs] at hcoord
  exact hmvt.trans (mul_le_mul_of_nonneg_left
    (hcoord.trans (mul_le_of_le_one_left (norm_nonneg _) norm_coord0CLM_le)) hL)
private lemma isARpStep_two_axis {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {x : EuclideanSpace ℝ (Fin 2)}
    (b θ₁ σ t : ℝ) (hb : 0 ≤ b) (hσ : 0 ≤ σ)
    (hdec : deriv g (x.ofLp 0) * t + (1 / 2 : ℝ) * b * t ^ 2 + (σ / 6 : ℝ) * |t| ^ 3 ≤ 0)
    (hgrad : |deriv g (x.ofLp 0) + b * t| ≤ (θ₁ * σ / 2 : ℝ) * t ^ 2) :
    IsARpStep (fun y ↦ g (y.ofLp 0)) 2 θ₁ 2 (b • rankOneCoord0 2) σ x (t • e0Vec) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (y.ofLp 0)
  let qPoly : ℝ → ℝ := fun z ↦ g (x.ofLp 0) + deriv g (x.ofLp 0) * z + (1 / 2 : ℝ) * b * z ^ 2
  have hpoly : (fun w ↦ inexactTaylorPoly f 2 (b • rankOneCoord0 2) x w) =
      fun w ↦ qPoly (w.ofLp 0) := funext fun w ↦ inexactTaylorPoly_two_comp_coord0 hg b x w
  have hq_cd : ContDiff ℝ 1 qPoly := (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (contDiff_id.pow 2))
  have hq_d1 : deriv qPoly t = deriv g (x.ofLp 0) + b * t := by
    have h1 : HasDerivAt (fun z : ℝ ↦ g (x.ofLp 0) + deriv g (x.ofLp 0) * z)
        (deriv g (x.ofLp 0)) t := by
      simpa using ((hasDerivAt_id t).const_mul (deriv g (x.ofLp 0))).const_add (g (x.ofLp 0))
    exact (h1.add (((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * b)).congr_deriv (by ring))).deriv
  rw [isARpStep_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [regularizedModel_zero_right f one_le_two, regularizedModel_def, congrFun hpoly (t • e0Vec),
      ofLp_smul_e0Vec_zero, norm_smul_e0Vec, show (((2 + 1 : ℕ).factorial : ℝ)) = 6 by norm_num]
    dsimp only [f, qPoly]; linarith [hdec]
  · rw [hpoly, fderiv_comp_coord0 hq_cd, ofLp_smul_e0Vec_zero, hq_d1, norm_smul,
      Real.norm_eq_abs, norm_smul_e0Vec, sq_abs, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num]
    exact (mul_le_of_le_one_right (abs_nonneg _) norm_coord0CLM_le).trans hgrad
  · rw [minEigenvalue_hessianMatrix_inexactTaylorPoly_two, twoTensorMatrix_smul_rankOneCoord0,
      minEigenvalue_diag_zero, min_eq_right hb, neg_zero, max_self]; positivity
private lemma isTensorApproxStep_exact_one {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p : ℕ}
    {κ_A κ_B κ_C : ℝ} (hA : 0 ≤ κ_A) (hB : 0 ≤ κ_B) (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    IsTensorApproxStep f p 1 κ_A κ_B κ_C x s (fun j ↦ iteratedFDeriv ℝ p f (x j)) k := by
  simp only [isTensorApproxStep_of_mod_eq_zero (Nat.mod_one k), sub_self, norm_zero, le_min_iff]
  exact ⟨mul_nonneg hA (Finset.sum_nonneg fun _ _ ↦ extStepNorm_nonneg s _), hB⟩
private lemma iteratedDeriv_mul_cos (a ω : ℝ) : let g : ℝ → ℝ := fun t ↦ a * Real.cos (ω * t)
    ContDiff ℝ ⊤ g ∧ (∀ t, deriv g t = -(a * ω) * Real.sin (ω * t)) ∧
      (∀ t, iteratedDeriv 2 g t = -(a * ω ^ 2) * Real.cos (ω * t)) ∧
      (∀ t, iteratedDeriv 3 g t = a * ω ^ 3 * Real.sin (ω * t)) ∧
      (∀ t, iteratedDeriv 4 g t = a * ω ^ 4 * Real.cos (ω * t)) := by
  intro g; have hlin (t : ℝ) : HasDerivAt (fun u : ℝ ↦ ω * u) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hd_cos (c : ℝ) : deriv (fun t ↦ c * Real.cos (ω * t)) =
      fun t ↦ -(c * ω) * Real.sin (ω * t) := funext fun t ↦
    ((((Real.hasDerivAt_cos (ω * t)).comp t (hlin t)).const_mul c).congr_deriv (by ring)).deriv
  have hd_sin (c : ℝ) : deriv (fun t ↦ c * Real.sin (ω * t)) =
      fun t ↦ (c * ω) * Real.cos (ω * t) := funext fun t ↦
    ((((Real.hasDerivAt_sin (ω * t)).comp t (hlin t)).const_mul c).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun t ↦ -(a * ω ^ 2) * Real.cos (ω * t) := by
    change iteratedDeriv (1 + 1) g = _; rw [iteratedDeriv_succ, iteratedDeriv_one, hd_cos a]
    ext t; rw [congrFun (hd_sin (-(a * ω))) t]; ring
  have hd3 : iteratedDeriv 3 g = fun t ↦ a * ω ^ 3 * Real.sin (ω * t) := by
    change iteratedDeriv (2 + 1) g = _; rw [iteratedDeriv_succ, hd2]
    ext t; rw [congrFun (hd_cos (-(a * ω ^ 2))) t]; ring
  have hd4 : iteratedDeriv 4 g = fun t ↦ a * ω ^ 4 * Real.cos (ω * t) := by
    change iteratedDeriv (3 + 1) g = _; rw [iteratedDeriv_succ, hd3]
    ext t; rw [congrFun (hd_sin (a * ω ^ 3)) t]; ring
  exact ⟨contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)),
    fun t ↦ congrFun (hd_cos a) t, fun t ↦ congrFun hd2 t,
    fun t ↦ congrFun hd3 t, fun t ↦ congrFun hd4 t⟩
private lemma scalar_smul_one_posDef {c : ℝ} (hc : 0 < c) :
    ∃ hW : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef,
      hW.isHermitian.minEigenvalue = c ∧ hW.isHermitian.maxEigenvalue = c := by
  set W : Matrix (Fin 2) (Fin 2) ℝ := c • 1
  have hWs : W.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  have htr : W.trace = 2 * c := by simp [W]; ring
  have hdisc : W.trace ^ 2 - 4 * W.det = 0 := by rw [htr, show W.det = c ^ 2 by simp [W, sq]]; ring
  refine ⟨(Matrix.isHermitian_iff_isSymm.mpr hWs).posDef_iff_minEigenvalue_pos.mpr ?_, ?_, ?_⟩
  · rw [Matrix.minEigenvalue_fin_two_of_isSymm hWs, hdisc, Real.sqrt_zero, htr]; linarith
  · rw [Matrix.minEigenvalue_fin_two_of_isSymm hWs, hdisc, Real.sqrt_zero, htr]; ring
  · rw [Matrix.maxEigenvalue_fin_two_of_isSymm hWs, hdisc, Real.sqrt_zero, htr]; ring

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`p = 2`) to both inequalities in
`\label{weightednormcomparison}` (`lazytensor.tex`, L210–215): for `T = bilinearTensor 1`,
`W₁ = 2 • 1` fails the lower bound and `W₂ = (1 / 2) • 1` fails the upper bound. -/
theorem weightedOpNorm_comparison_literal_counterexample :
    let T := bilinearTensor (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let W₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let W₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    IsSymmetricTensor T ∧ T ≠ 0 ∧ ‖T‖ = 1 ∧ ∃ (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef),
      ¬ (hW₁.isHermitian.minEigenvalue ^ 2 * weightedOpNorm T W₁ ≤ ‖T‖) ∧
      ¬ (‖T‖ ≤ hW₂.isHermitian.maxEigenvalue ^ 2 * weightedOpNorm T W₂) := by
  intro T W₁ W₂; have hnT : ‖T‖ = 1 := by simp [T, norm_bilinearTensor]
  obtain ⟨hW₁, hmin₁, -⟩ := scalar_smul_one_posDef (c := 2) (by norm_num)
  obtain ⟨hW₂, -, hmax₂⟩ := scalar_smul_one_posDef (c := 1 / 2) (by norm_num)
  have hw (c : ℝ) : weightedOpNorm T (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = c ^ 2 := by
    rw [weightedOpNorm_def, weightedTensor_bilinearTensor,
      show (c • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ * 1 * (c • 1) = (c ^ 2) • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sq],
      norm_bilinearTensor, norm_smul]; simp [Real.norm_of_nonneg (sq_nonneg c)]
  exact ⟨isSymmetricTensor_bilinearTensor Matrix.isSymm_one,
    fun h0 ↦ by rw [h0, norm_zero] at hnT; norm_num at hnT, hnT, hW₁, hW₂,
    by rw [hmin₁, hw 2, hnT]; norm_num, by rw [hmax₂, hw (1 / 2), hnT]; norm_num⟩

private lemma sq_coord0_derivs (a : ℝ) : let g : ℝ → ℝ := fun t ↦ a * t ^ 2
    ContDiff ℝ ⊤ g ∧ (∀ t, deriv g t = 2 * a * t) ∧
      (∀ t, iteratedDeriv 2 g t = 2 * a) ∧ (∀ t, iteratedDeriv 3 g t = 0) := by
  intro g
  have hd1 : deriv g = fun t ↦ 2 * a * t := funext fun t ↦
    (((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by ring)).deriv
  have hd2 : iteratedDeriv 2 g = fun _ ↦ 2 * a := by
    change iteratedDeriv (1 + 1) g = _; rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    exact funext fun t ↦ (((hasDerivAt_id t).const_mul (2 * a)).congr_deriv (by ring)).deriv
  have hd3 : iteratedDeriv 3 g = fun _ ↦ 0 := by
    change iteratedDeriv (2 + 1) g = _; rw [iteratedDeriv_succ, hd2]
    exact funext fun t ↦ (hasDerivAt_const t (2 * a)).deriv
  exact ⟨contDiff_const.mul (contDiff_id.pow 2), fun t ↦ congrFun hd1 t,
    fun t ↦ congrFun hd2 t, fun t ↦ congrFun hd3 t⟩
private lemma sqCoord0_props {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : f = fun y ↦ (3 / 2 : ℝ) * (y.ofLp 0) ^ 2) :
    ContDiff ℝ 2 f ∧ (∀ y, 0 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 2 3 ∧
      HasLowerBoundedIntermDerivs f 2 0 ∧ HasBoundedPthDeriv f 2 3 := by
  subst hf; set g : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * t ^ 2
  obtain ⟨hg_cd, -, -, hg_d3⟩ := sq_coord0_derivs (3 / 2)
  refine ⟨contDiff_comp_coord0 (g := g) (n := 2) (hg_cd.of_le le_top), fun _ ↦ by positivity,
    hasLipschitzIteratedFDeriv_comp_coord0 (g := g) (p := 2) (L := 3) (by norm_num)
      (hg_cd.of_le le_top) (fun t ↦ by rw [hg_d3 t]; norm_num),
    hasLowerBoundedIntermDerivs_of_le_three _ (by omega), hasBoundedPthDeriv_two _ 3⟩
private lemma sqCoord0_zero_traj {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : f = fun y ↦ (3 / 2 : ℝ) * (y.ofLp 0) ^ 2) {c₀ κ : ℝ} (hc₀ : 0 ≤ c₀) (_hκ1 : 1 ≤ κ)
    (hcκ : c₀ ≤ κ) {T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ}
    (hT : ∀ k, T k = (if k = 0 then c₀ else 0) • rankOneCoord0 2 + iteratedFDeriv ℝ 2 f 0) :
    IsARpApproxTrajectory f 2 1 1 2 2 κ κ 1 (fun _ ↦ 0) (fun _ ↦ 0) T (fun _ ↦ 1) := by
  obtain ⟨hg_cd, hg_d1, hg_d2, -⟩ := sq_coord0_derivs (3 / 2)
  have hf_eq : f = fun y ↦ ((3 / 2 : ℝ) * · ^ 2) (y.ofLp 0) := hf; rw [isARpApproxTrajectory_def]
  refine ⟨le_rfl, zero_lt_one, one_lt_two, one_lt_two, by linarith, by linarith, le_rfl, rfl,
    fun k ↦ ⟨by simp, by simp, ?_, ?_⟩⟩
  · have hTk : T k = ((if k = 0 then c₀ else 0) + 3) • rankOneCoord0 2 := by
      rw [hT k, hf_eq, iteratedFDeriv_comp_coord0 (n := 2) (hg_cd.of_le le_top) 0 le_rfl, hg_d2,
        ← add_smul]; norm_num
    have hck : 0 ≤ (if k = 0 then c₀ else 0) + 3 := by by_cases hk : k = 0 <;> simp [hk]; linarith
    rw [hTk, hf_eq]; simpa only [zero_smul] using isARpStep_two_axis (hg_cd.of_le le_top)
      ((if k = 0 then c₀ else 0) + 3) 2 1 0 hck zero_le_one (by simp [hg_d1]) (by simp [hg_d1])
  · rw [isTensorApproxStep_of_mod_eq_zero (Nat.mod_one k), hT k, add_sub_cancel_right]
    by_cases hk : k = 0
    · subst hk; simp [norm_smul_rankOneCoord0, abs_of_nonneg hc₀, extStepNorm_def, hcκ]
    · simp only [hk, ↓reduceIte, zero_smul, norm_zero, le_min_iff]
      exact ⟨mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ ↦ extStepNorm_nonneg _ _),
        by linarith⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`p = 2`, `m = 1`) showing that if
`\label{approxtaylor}` (`lazytensor.tex`, L264) divides `T_k[s]^p` by `(p + 1)!` rather than `p!`,
`\label{Hessbounderror}` (`\label{boundliphess}`, L537–548) fails at `k = 1` for all `κ₁, κ₂, α`. -/
theorem approxTaylor_factorial_hessian_error_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (3 / 2 : ℝ) * (y.ofLp 0) ^ 2
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0; let σ : ℕ → ℝ := fun _ ↦ 1
    let T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
      fun k ↦ iteratedFDeriv ℝ 2 f (x k)
    let approxTaylorLit : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun z w ↦ highOrderTaylorPoly f (2 - 1) z (z + w) +
        (1 / ((2 + 1).factorial : ℝ)) * (T 1) (fun _ ↦ w)
    ContDiff ℝ 2 f ∧ (∀ y, 0 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 2 3 ∧
      HasLowerBoundedIntermDerivs f 2 0 ∧ HasBoundedPthDeriv f 2 3 ∧
      IsARpApproxTrajectory f 2 1 1 2 2 1 1 1 x s T σ ∧ ∀ κ₁ κ₂ α : ℝ,
        ¬ (‖fderiv ℝ (fderiv ℝ f) (x 2) -
              fderiv ℝ (fderiv ℝ (approxTaylorLit (x 1))) (s 1)‖ ^
                (((2 : ℝ) + 1) / ((2 : ℝ) - 1)) / σ 2 ^ α ≤
            κ₁ * (‖s 1‖ ^ (2 + 1) / σ 2 ^ α) + κ₂ * (xiSeq 1 2 s 1 / σ 1 ^ α)) := by
  intro f x s σ T approxTaylorLit; obtain ⟨hcd, hnn, hlip, hlb, hbd⟩ := sqCoord0_props (f := f) rfl
  obtain ⟨hg_cd, hg_d1, hg_d2, -⟩ := sq_coord0_derivs (3 / 2)
  have htraj : IsARpApproxTrajectory f 2 1 1 2 2 1 1 1 x s T σ :=
    sqCoord0_zero_traj (f := f) rfl le_rfl le_rfl zero_le_one fun k ↦ by
      dsimp only [T, x]; rw [ite_self, zero_smul, zero_add]
  refine ⟨hcd, hnn, hlip, hlb, hbd, htraj, fun κ₁ κ₂ α hle ↦ ?_⟩
  let fLit : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w.ofLp 0) ^ 2
  have hlit_eq : approxTaylorLit (x 1) = fLit := by
    ext w; dsimp only [approxTaylorLit, x, T, fLit]
    rw [show 2 - 1 = 1 from rfl, highOrderTaylorPoly_succ, highOrderTaylorPoly_zero,
      iteratedDirectionalDeriv_one, show f = fun y ↦ ((3 / 2 : ℝ) * · ^ 2) (y.ofLp 0) from rfl,
      fderiv_comp_coord0 (hg_cd.of_le le_top),
      iteratedFDeriv_comp_coord0 (n := 2) (hg_cd.of_le le_top) 0 le_rfl, hg_d1, hg_d2]
    simp [rankOneCoord0_apply, pow_two]; ring
  obtain ⟨hl_cd, -, hl_d2, -⟩ := sq_coord0_derivs (1 / 2)
  have hdiff_ge : 2 ≤ ‖fderiv ℝ (fderiv ℝ f) (x 2) -
      fderiv ℝ (fderiv ℝ (approxTaylorLit (x 1))) (s 1)‖ := by
    set Δ := fderiv ℝ (fderiv ℝ f) (x 2) - fderiv ℝ (fderiv ℝ (approxTaylorLit (x 1))) (s 1)
    have h2f : (fderiv ℝ (fderiv ℝ f) 0 e0Vec) e0Vec = iteratedFDeriv ℝ 2 f 0 ![e0Vec, e0Vec] := by
      simpa using (iteratedFDeriv_two_apply f 0 ![e0Vec, e0Vec]).symm
    have h2l : (fderiv ℝ (fderiv ℝ fLit) 0 e0Vec) e0Vec =
        iteratedFDeriv ℝ 2 fLit 0 ![e0Vec, e0Vec] := by
      simpa using (iteratedFDeriv_two_apply fLit 0 ![e0Vec, e0Vec]).symm
    have happ : Δ e0Vec e0Vec = 2 := by
      dsimp only [Δ]; rw [hlit_eq]; dsimp only [x, s]; rw [sub_apply, sub_apply, h2f, h2l,
        show f = fun y ↦ ((3 / 2 : ℝ) * · ^ 2) (y.ofLp 0) from rfl,
        show fLit = fun y ↦ ((1 / 2 : ℝ) * · ^ 2) (y.ofLp 0) from rfl,
        iteratedFDeriv_comp_coord0 (n := 2) (hg_cd.of_le le_top) 0 le_rfl,
        iteratedFDeriv_comp_coord0 (n := 2) (hl_cd.of_le le_top) 0 le_rfl, hg_d2, hl_d2]
      simp [rankOneCoord0_apply]; norm_num
    have h1 := (Δ e0Vec).le_opNorm e0Vec; have h2 := Δ.le_opNorm e0Vec
    rw [happ, Real.norm_eq_abs, norm_e0Vec, mul_one] at h1; rw [norm_e0Vec, mul_one] at h2
    linarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hxi0 : xiSeq 1 2 s 1 = 0 := by
    rw [xiSeq_def, show Finset.Icc 1 (2 * 1 - 1) = {1} from rfl, Finset.sum_singleton]
    simp [extStepNorm_def, s]
  rw [hxi0, show ‖s 1‖ ^ (2 + 1) = 0 by simp [s], show σ 2 ^ α = 1 by simp [σ],
    show ((2 : ℝ) + 1) / ((2 : ℝ) - 1) = (3 : ℝ) by norm_num] at hle
  simp only [div_one, mul_zero, add_zero] at hle
  linarith [(show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num) ▸
    Real.rpow_le_rpow (by norm_num) hdiff_ge (by norm_num : (0 : ℝ) ≤ 3)]

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`p = 2`, `m = 1`, `L_2 = 3`) showing that
without the exponent `p + 1` on `max[...]` in `\label{kappaDdef}` (`lazytensor.tex`, L452),
both `\label{condTkapprox}` (L448) and `\label{Tkxikrelation}` (L504) fail at `k = 0`. -/
theorem kappaD_unexponentiated_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (3 / 2 : ℝ) * (y.ofLp 0) ^ 2
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0; let σ : ℕ → ℝ := fun _ ↦ 1
    let T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
      fun k ↦ if k = 0 then (10 : ℝ) • bilinearTensor (Matrix.of ![![1, 0], ![0, 0]]) +
        iteratedFDeriv ℝ 2 f 0 else iteratedFDeriv ℝ 2 f 0
    let κ_D_lit : ℝ := ((2 * 1 - 1 : ℕ) : ℝ) ^ 2 *
      max ((1 : ℝ) ^ (1 - 1) * 10) ((3 / 2 : ℝ) * (1 + 1) * (1 : ℝ) ^ (1 - 1))
    ContDiff ℝ 2 f ∧ (∀ y, 0 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 2 3 ∧
      HasLowerBoundedIntermDerivs f 2 0 ∧ HasBoundedPthDeriv f 2 3 ∧
      IsARpApproxTrajectory f 2 1 1 2 2 10 10 1 x s T σ ∧
      ¬ (‖T 0 - iteratedFDeriv ℝ 2 f (x 0)‖ ^ (2 + 1) ≤
          κ_D_lit * ∑ i ∈ Finset.Icc (max (-(1 : ℤ)) ((0 : ℤ) - 2 * 1 + 1)) ((0 : ℤ) - 1),
            extStepNorm s i ^ (2 + 1)) ∧
      ¬ (‖T 0 - iteratedFDeriv ℝ 2 f (x 0)‖ ^ (2 + 1) ≤ κ_D_lit * xiSeq 1 2 s 0) := by
  intro f x s σ T κ_D_lit; obtain ⟨hcd, hnn, hlip, hlb, hbd⟩ := sqCoord0_props (f := f) rfl
  have hnorm0 : ‖T 0 - iteratedFDeriv ℝ 2 f (x 0)‖ = 10 := by
    change ‖(10 : ℝ) • bilinearTensor (Matrix.of ![![1, 0], ![0, 0]]) +
      iteratedFDeriv ℝ 2 f 0 - iteratedFDeriv ℝ 2 f 0‖ = 10
    rw [add_sub_cancel_right, bilinearTensor_diag_one_zero, norm_smul_rankOneCoord0]; norm_num
  have htraj : IsARpApproxTrajectory f 2 1 1 2 2 10 10 1 x s T σ :=
    sqCoord0_zero_traj (f := f) rfl (by norm_num) (by norm_num) le_rfl fun k ↦ by
      dsimp only [T]; split_ifs with hk; · rw [bilinearTensor_diag_one_zero]
      · rw [zero_smul, zero_add]
  have hsum1 : (∑ i ∈ Finset.Icc (max (-(1 : ℤ)) ((0 : ℤ) - 2 * 1 + 1)) ((0 : ℤ) - 1),
      extStepNorm s i ^ (2 + 1)) = 1 := by
    rw [show Finset.Icc (max (-(1 : ℤ)) ((0 : ℤ) - 2 * 1 + 1)) ((0 : ℤ) - 1) = {-1} by decide,
      Finset.sum_singleton]; simp
  exact ⟨hcd, hnn, hlip, hlb, hbd, htraj, by dsimp only [κ_D_lit]; rw [hnorm0, hsum1]; norm_num,
    by dsimp only [κ_D_lit]; rw [hnorm0, show xiSeq 1 2 s 0 = 1 by simp [xiSeq_def]]; norm_num⟩

private noncomputable def g3b (t : ℝ) : ℝ := (t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1)
private noncomputable def g3b1 (t : ℝ) : ℝ := 3 * t * Real.sqrt (t ^ 2 + 1)
private noncomputable def g3b2 (t : ℝ) : ℝ := (6 * t ^ 2 + 3) / Real.sqrt (t ^ 2 + 1)
private noncomputable def g3b3 (t : ℝ) : ℝ :=
  (6 * t ^ 3 + 9 * t) / ((t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1))
private lemma g3b_derivs : ContDiff ℝ 3 g3b ∧ deriv g3b = g3b1 ∧
    iteratedDeriv 2 g3b = g3b2 ∧ iteratedDeriv 3 g3b = g3b3 := by
  have hp (t : ℝ) : HasDerivAt (fun u : ℝ ↦ u ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const 1
  have hs (t : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1))
      (t / Real.sqrt (t ^ 2 + 1)) t := ((hp t).sqrt (by positivity)).congr_deriv
    (by field_simp [(by positivity : Real.sqrt (t ^ 2 + 1) ≠ 0)])
  have hd0 (t : ℝ) : HasDerivAt g3b (g3b1 t) t := ((hp t).mul (hs t)).congr_deriv (by
    rw [g3b1]; field_simp [(by positivity : Real.sqrt (t ^ 2 + 1) ≠ 0)]
    rw [Real.sq_sqrt (by positivity)]; ring)
  have hd1 (t : ℝ) : HasDerivAt g3b1 (g3b2 t) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ 3 * u) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    exact (hlin.mul (hs t)).congr_deriv (by
      rw [g3b2]; field_simp [(by positivity : Real.sqrt (t ^ 2 + 1) ≠ 0)]
      rw [Real.sq_sqrt (by positivity)]; ring)
  have hd2 (t : ℝ) : HasDerivAt g3b2 (g3b3 t) t := by
    have hnum : HasDerivAt (fun u : ℝ ↦ 6 * u ^ 2 + 3) (12 * t) t := by
      simpa using (((hasDerivAt_pow 2 t).const_mul 6).congr_deriv (by ring)).add_const 3
    exact (hnum.div (hs t) (by positivity)).congr_deriv (by
      rw [g3b3, Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 1)]
      field_simp [(by positivity : Real.sqrt (t ^ 2 + 1) ≠ 0), (by positivity : t ^ 2 + 1 ≠ 0)]
      rw [Real.sq_sqrt (by positivity)]; ring)
  have he1 : deriv g3b = g3b1 := funext fun t ↦ (hd0 t).deriv
  have he2 : deriv g3b1 = g3b2 := funext fun t ↦ (hd1 t).deriv
  have hid2 : iteratedDeriv 2 g3b = g3b2 := by
    change iteratedDeriv (1 + 1) g3b = g3b2; rw [iteratedDeriv_succ, iteratedDeriv_one, he1, he2]
  have hcd : ContDiff ℝ 3 g3b := (contDiff_id.pow 2 |>.add contDiff_const).mul
    ((contDiff_id.pow 2 |>.add contDiff_const).sqrt fun _ ↦ by positivity)
  exact ⟨hcd, he1, hid2, by change iteratedDeriv (2 + 1) g3b = g3b3; rw [iteratedDeriv_succ, hid2]
                            exact funext fun t ↦ (hd2 t).deriv⟩
private lemma abs_g3b3_le_nine (t : ℝ) : |g3b3 t| ≤ 9 := by
  rw [g3b3, abs_div, abs_of_pos (by positivity : 0 < (t ^ 2 + 1) * Real.sqrt (t ^ 2 + 1)),
    div_le_iff₀ (by positivity), show 6 * t ^ 3 + 9 * t = t * (6 * t ^ 2 + 9) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < 6 * t ^ 2 + 9)]
  have h2 : |t| ≤ Real.sqrt (t ^ 2 + 1) := Real.sqrt_sq_eq_abs t ▸ Real.sqrt_le_sqrt (by linarith)
  exact (mul_le_mul h2 (by nlinarith : 6 * t ^ 2 + 9 ≤ 9 * (t ^ 2 + 1)) (by positivity)
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`p = 2`, `m = 1`) showing that omitting `3 ≤ p`
from `\label{Tkbound}` (`lazytensor.tex`, L454–457; cf. L479) makes the bound fail: on
`f(y) = ((y₀)^2 + 1) * √((y₀)^2 + 1)`, all standing assumptions (`f_low = 1`, `L_2 = 9 ≥ 3`) hold,
yet for every `κ_p : ℝ` an `IsARpApproxTrajectory` has `‖T 0‖ > κ_E`. -/
theorem tensorNorm_bound_two_without_three_le_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ ((y.ofLp 0) ^ 2 + 1) * Real.sqrt ((y.ofLp 0) ^ 2 + 1)
    ContDiff ℝ 2 f ∧ (∀ y, 1 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 2 9 ∧
      HasLowerBoundedIntermDerivs f 2 0 ∧ (∀ κ_p : ℝ, HasBoundedPthDeriv f 2 κ_p) ∧
      ∀ κ_p : ℝ, ∃ (σ₀ θ₁ : ℝ) (x s : ℕ → EuclideanSpace ℝ (Fin 2))
        (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ)
        (σ : ℕ → ℝ), IsARpApproxTrajectory f 2 1 σ₀ θ₁ 2 1 1 1 x s T σ ∧
        ¬ (‖T 0‖ ≤ (1 : ℝ) ^ (0 - 0) * (1 + κ_p) +
            (1 + 1) * κ_p * ∑ j ∈ Finset.range 1, (1 : ℝ) ^ j) := by
  intro f; have hf_eq : f = fun y ↦ g3b (y.ofLp 0) := rfl
  have hcd2 : ContDiff ℝ 2 g3b := g3b_derivs.1.of_le (by norm_num)
  have hf_low (y : EuclideanSpace ℝ (Fin 2)) : 1 ≤ f y := by
    have h1 : (1 : ℝ) ≤ (y.ofLp 0) ^ 2 + 1 := by linarith [sq_nonneg (y.ofLp 0)]
    dsimp only [f]; nlinarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt h1]
  have hf_lip : HasLipschitzIteratedFDeriv f 2 9 :=
    hf_eq ▸ hasLipschitzIteratedFDeriv_comp_coord0 (by norm_num) g3b_derivs.1 fun t ↦ by
      rw [g3b_derivs.2.2.2]; exact abs_g3b3_le_nine t
  refine ⟨hf_eq ▸ contDiff_comp_coord0 hcd2, hf_low, hf_lip,
    hasLowerBoundedIntermDerivs_of_le_three _ (by omega),
    fun κ_p ↦ hasBoundedPthDeriv_two _ κ_p, fun κ_p ↦ ?_⟩
  set M : ℝ := max 1 (|1 + 3 * κ_p| + 1); have hM_pos : 0 < M := by positivity
  set σ₀ : ℝ := 1 / M ^ 2; set θ₁ : ℝ := 6 * M ^ 3 + 2
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then M • e0Vec else 0
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then (-M) • e0Vec else 0
  let σ : ℕ → ℝ := fun k ↦ if k = 0 then σ₀ else σ₀ + σ₀ * M ^ 3
  let T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    fun k ↦ iteratedFDeriv ℝ 2 f (x k)
  have htraj : IsARpApproxTrajectory f 2 1 σ₀ θ₁ 2 1 1 1 x s T σ := by
    rw [isARpApproxTrajectory_def]
    refine ⟨le_rfl, by positivity, by dsimp [θ₁]; linarith [pow_pos hM_pos 3], one_lt_two,
      zero_le_one, zero_le_one, le_rfl, rfl, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨by simp [x, s], by simp [σ, s, norm_smul_e0Vec, abs_of_pos hM_pos], ?_,
        isTensorApproxStep_exact_one zero_le_one zero_le_one x s 0⟩
      simp only [x, s, T, σ, ↓reduceIte]; set b := g3b2 M; set sqM := Real.sqrt (M ^ 2 + 1)
      have hsqM_pos : 0 < sqM := by dsimp [sqM]; positivity
      have hsqM_ge1 : 1 ≤ sqM := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by linarith [sq_nonneg M])
      have hsqM_le : sqM ≤ 2 * M := Real.sqrt_sq (by positivity : 0 ≤ 2 * M) ▸
        Real.sqrt_le_sqrt (by nlinarith [le_max_left 1 (|1 + 3 * κ_p| + 1)])
      rw [show iteratedFDeriv ℝ 2 f (M • e0Vec) = b • rankOneCoord0 2 by
        rw [hf_eq, iteratedFDeriv_comp_coord0 hcd2 (M • e0Vec) le_rfl, g3b_derivs.2.2.1,
          ofLp_smul_e0Vec_zero], hf_eq]
      refine isARpStep_two_axis (hcd2.of_le one_le_two) b θ₁ σ₀ (-M)
        (by dsimp [b, g3b2]; positivity) (by positivity) ?_ ?_
      · rw [g3b_derivs.2.1, ofLp_smul_e0Vec_zero, abs_neg, abs_of_pos hM_pos,
          show g3b1 M * (-M) + (1 / 2 : ℝ) * b * (-M) ^ 2 = -(3 / 2 * M ^ 2 / sqM) by
            dsimp [b, g3b1, g3b2, sqM]; field_simp [hsqM_pos.ne']
            rw [Real.sq_sqrt (by positivity)]; ring,
          show σ₀ / 6 * M ^ 3 = M / 6 by dsimp [σ₀]; field_simp [hM_pos.ne']]
        linarith [(le_div_iff₀ hsqM_pos).mpr (by nlinarith : M / 6 * sqM ≤ 3 / 2 * M ^ 2)]
      · rw [g3b_derivs.2.1, ofLp_smul_e0Vec_zero, show g3b1 M + b * (-M) = -(3 * M ^ 3 / sqM) by
            dsimp [b, g3b1, g3b2, sqM]; field_simp [hsqM_pos.ne']
            rw [Real.sq_sqrt (by positivity)]; ring, abs_neg, abs_of_pos (by positivity),
          show (θ₁ * σ₀ / 2 : ℝ) * (-M) ^ 2 = 3 * M ^ 3 + 1 by
            dsimp [θ₁, σ₀]; field_simp [hM_pos.ne']; ring]
        exact (div_le_self (by positivity) hsqM_ge1).trans (by linarith)
    | succ k' =>
      refine ⟨by simp [x, s], by simp [σ, s], ?_,
        isTensorApproxStep_exact_one zero_le_one zero_le_one x s (k' + 1)⟩
      simp only [x, s, T, σ, Nat.succ_ne_zero, ↓reduceIte]
      rw [show iteratedFDeriv ℝ 2 f 0 = (3 : ℝ) • rankOneCoord0 2 by
        rw [hf_eq, iteratedFDeriv_comp_coord0 hcd2 0 le_rfl, g3b_derivs.2.2.1]; simp [g3b2], hf_eq]
      simpa only [zero_smul] using isARpStep_two_axis (hcd2.of_le one_le_two) 3 θ₁
        (σ₀ + σ₀ * M ^ 3) 0 (by norm_num) (by positivity) (by simp [g3b_derivs.2.1, g3b1])
        (by simp [g3b_derivs.2.1, g3b1])
  refine ⟨σ₀, θ₁, x, s, T, σ, htraj, fun hle ↦ ?_⟩
  have hT0_norm : ‖T 0‖ = (6 * M ^ 2 + 3) / Real.sqrt (M ^ 2 + 1) := by
    change ‖iteratedFDeriv ℝ 2 f (M • e0Vec)‖ = _
    rw [hf_eq, iteratedFDeriv_comp_coord0 hcd2 (M • e0Vec) le_rfl, norm_smul_rankOneCoord0,
      g3b_derivs.2.2.1, ofLp_smul_e0Vec_zero, g3b2, abs_of_pos (by positivity)]
  have hgt_3M : 3 * M < ‖T 0‖ := by
    rw [hT0_norm, lt_div_iff₀ (by positivity)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)
  rw [show (1 : ℝ) ^ (0 - 0) * (1 + κ_p) +
    (1 + 1) * κ_p * (∑ j ∈ Finset.range 1, (1 : ℝ) ^ j) = 1 + 3 * κ_p by simp; ring] at hle
  linarith [le_max_right 1 (|1 + 3 * κ_p| + 1), le_abs_self (1 + 3 * κ_p)]

private lemma isARpStep_cos_axis {x : EuclideanSpace ℝ (Fin 2)} (d₃ σ t : ℝ) (hσ : 0 ≤ σ)
    (hd1 : deriv (fun u ↦ (-3 : ℝ) * Real.cos (1 * u)) (x.ofLp 0) = 0)
    (hd2 : iteratedDeriv 2 (fun u ↦ (-3 : ℝ) * Real.cos (1 * u)) (x.ofLp 0) = 3)
    (hdec : (3 / 2 : ℝ) * t ^ 2 + (1 / 6 : ℝ) * d₃ * t ^ 3 + (σ / 24 : ℝ) * t ^ 4 ≤ 0)
    (hgrad : |3 * t + (1 / 2 : ℝ) * d₃ * t ^ 2| ≤ (σ / 3 : ℝ) * |t| ^ 3)
    (hcurv : -σ * t ^ 2 ≤ 3 + d₃ * t) :
    IsARpStep (fun y ↦ (-3 : ℝ) * Real.cos (1 * y.ofLp 0)) 3 2 2
      (d₃ • rankOneCoord0 3) σ x (t • e0Vec) := by
  set g : ℝ → ℝ := fun u ↦ (-3 : ℝ) * Real.cos (1 * u)
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ g (y.ofLp 0); set T := d₃ • rankOneCoord0 3
  have hg_cd : ContDiff ℝ 3 g := (iteratedDeriv_mul_cos (-3) 1).1.of_le (by simp)
  let qPoly : ℝ → ℝ := fun z ↦ g (x.ofLp 0) + (3 / 2 : ℝ) * z ^ 2 + (1 / 6 : ℝ) * d₃ * z ^ 3
  have hpoly : (fun w : EuclideanSpace ℝ (Fin 2) ↦ inexactTaylorPoly f 3 T x w) =
      fun w ↦ qPoly (w.ofLp 0) := by
    ext w; rw [inexactTaylorPoly_def, show 3 - 1 = 2 from rfl, highOrderTaylorPoly_succ,
      highOrderTaylorPoly_succ, highOrderTaylorPoly_zero, iteratedDirectionalDeriv_one,
      iteratedDirectionalDeriv_def, add_sub_cancel_left,
      fderiv_comp_coord0 (hg_cd.of_le (by norm_num)),
      iteratedFDeriv_comp_coord0 (hg_cd.of_le (by norm_num)) x le_rfl, hd1, hd2]
    simp [f, T, qPoly, rankOneCoord0_apply]; ring
  have hq_cd : ContDiff ℝ 2 qPoly :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).add
      (contDiff_const.mul (contDiff_id.pow 3))
  have hq_d1 (z : ℝ) : HasDerivAt qPoly (3 * z + (1 / 2 : ℝ) * d₃ * z ^ 2) z := by
    have h1 : HasDerivAt (fun u : ℝ ↦ g (x.ofLp 0) + (3 / 2 : ℝ) * u ^ 2) (3 * z) z := by
      simpa using (((hasDerivAt_pow 2 z).const_mul (3 / 2 : ℝ)).congr_deriv
        (by ring)).const_add (g (x.ofLp 0))
    exact h1.add (((hasDerivAt_pow 3 z).const_mul ((1 / 6 : ℝ) * d₃)).congr_deriv (by ring))
  have hq_d2 : iteratedDeriv 2 qPoly t = 3 + d₃ * t := by
    change iteratedDeriv (1 + 1) qPoly t = _; rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv qPoly = fun z ↦ 3 * z + (1 / 2 : ℝ) * d₃ * z ^ 2 from
        funext fun z ↦ (hq_d1 z).deriv]
    have h1 : HasDerivAt (fun z : ℝ ↦ 3 * z) 3 t := by simpa using (hasDerivAt_id t).const_mul 3
    exact (h1.add (((hasDerivAt_pow 2 t).const_mul ((1 / 2 : ℝ) * d₃)).congr_deriv (by ring))).deriv
  rw [isARpStep_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [regularizedModel_zero_right f (by omega), regularizedModel_def, congrFun hpoly (t • e0Vec),
      ofLp_smul_e0Vec_zero, norm_smul_e0Vec,
      show |t| ^ (3 + 1) = t ^ 4 by rw [show 3 + 1 = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul],
      show (((3 + 1 : ℕ).factorial : ℝ)) = 24 by norm_num]
    dsimp only [f, qPoly]; linarith [hdec]
  · rw [hpoly, fderiv_comp_coord0 (hq_cd.of_le one_le_two), ofLp_smul_e0Vec_zero, (hq_d1 t).deriv,
      norm_smul, Real.norm_eq_abs, norm_smul_e0Vec, show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]
    exact ((mul_le_of_le_one_right (abs_nonneg _) norm_coord0CLM_le).trans hgrad).trans_eq (by ring)
  · rw [hpoly, hessianMatrix_comp_coord0 hq_cd, ofLp_smul_e0Vec_zero, hq_d2,
      minEigenvalue_diag_zero, norm_smul_e0Vec, show (3 : ℕ) - 1 = 2 from rfl,
      show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, sq_abs]
    have hmin_ge : -σ * t ^ 2 ≤ min (3 + d₃ * t) 0 := le_min hcurv (by nlinarith [sq_nonneg t])
    exact max_le (by positivity) (by linarith)

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`p = 3`, `m = 1`) showing that omitting `(p + 1)`
on `κ_E / σ₀` in `\label{etadef}` (`lazytensor.tex`, L636; cf. Appendix A L1213) falsifies
`\label{skboundneg}` (L632): on `f(y) = -3 cos(y₀)`, all standing assumptions (`f_low = -3`,
`L_3 = 3 ≥ 3`, `κ_high = 0`, `κ_3 = 3`) hold with `‖s 0‖ = 96 π > 288 > 218`. -/
theorem stepLength_eta_missing_factor_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ -3 * Real.cos (y.ofLp 0)
    let κ_E : ℝ := (1 : ℝ) ^ 0 * (100 + 3) + (1 + 1) * 3 * ∑ j ∈ Finset.range 1, (1 : ℝ) ^ j
    let η_lit : ℝ := max 0 (κ_E / 1)
    ContDiff ℝ 3 f ∧ (∀ y, -3 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 3 3 ∧
      HasLowerBoundedIntermDerivs f 3 0 ∧ HasBoundedPthDeriv f 3 3 ∧
      ∃ (x s : ℕ → EuclideanSpace ℝ (Fin 2))
        (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ)
        (σ : ℕ → ℝ), IsARpApproxTrajectory f 3 1 1 2 2 100 100 1 x s T σ ∧
        ¬ (‖s 0‖ ≤ 2 * max η_lit
            (max ((((3 + 1).factorial : ℝ) * ‖fderiv ℝ f (x 0)‖ / σ 0) ^ (1 / (3 : ℝ)))
              ((((3 + 1).factorial : ℝ) * approxNegCurv f 3 (T 0) (x 0) / (2 * σ 0)) ^
                (1 / ((3 : ℝ) - 1))))) := by
  intro f κ_E η_lit; set g4 : ℝ → ℝ := fun u ↦ (-3 : ℝ) * Real.cos (1 * u)
  obtain ⟨hg4_cd, hg4_d1, hg4_d2, hg4_d3, hg4_d4⟩ := iteratedDeriv_mul_cos (-3) 1
  have hf_eq : f = fun y ↦ g4 (y.ofLp 0) := by ext y; simp [f, g4]
  have hf_low (y : EuclideanSpace ℝ (Fin 2)) : -3 ≤ f y := by
    dsimp only [f]; linarith [Real.cos_le_one (y.ofLp 0)]
  have hf_lip : HasLipschitzIteratedFDeriv f 3 3 :=
    hf_eq ▸ hasLipschitzIteratedFDeriv_comp_coord0 (by norm_num) (hg4_cd.of_le (by simp)) fun t ↦ by
      rw [hg4_d4 t, one_pow, mul_one, abs_mul]
      simpa using mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 3) (Real.abs_cos_le_one (1 * t))
  have hf_bd3 : HasBoundedPthDeriv f 3 3 := by
    rw [hasBoundedPthDeriv_iff]; intro _ y
    rw [hf_eq, iteratedFDeriv_comp_coord0 (hg4_cd.of_le (by simp)) y le_rfl,
      norm_smul_rankOneCoord0, hg4_d3 (y.ofLp 0), one_pow, mul_one, abs_mul]
    simpa using mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 3)
      (Real.abs_sin_le_one (1 * y.ofLp 0))
  set t₀ : ℝ := 96 * Real.pi; have ht0_gt : 288 < t₀ := by dsimp [t₀]; linarith [Real.pi_gt_three]
  have ht0_lt : t₀ < 303 := by dsimp [t₀]; linarith [Real.pi_lt_d2]
  have hper : t₀ = 0 + (48 : ℕ) * (2 * Real.pi) := by dsimp [t₀]; ring
  have hsin_t0 : Real.sin t₀ = 0 := by rw [hper, (Real.sin_periodic.nat_mul 48) 0, Real.sin_zero]
  have hcos_t0 : Real.cos t₀ = 1 := by rw [hper, (Real.cos_periodic.nat_mul 48) 0, Real.cos_zero]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then 0 else t₀ • e0Vec
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ if k = 0 then t₀ • e0Vec else 0
  let σ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else 1 + t₀ ^ 4
  let T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
    fun k ↦ if k = 0 then (-100 : ℝ) • rankOneCoord0 3 else 0
  have hTA (k : ℕ) : IsTensorApproxStep f 3 1 100 100 1 x s T k := by
    rw [isTensorApproxStep_of_mod_eq_zero (Nat.mod_one k)]
    have hDk : iteratedFDeriv ℝ 3 f (x k) = 0 := by
      rw [hf_eq, iteratedFDeriv_comp_coord0 (hg4_cd.of_le (by simp)) _ le_rfl, hg4_d3]
      by_cases hk : k = 0 <;> simp [x, hk, hsin_t0]
    rw [hDk, sub_zero]; by_cases hk : k = 0
    · subst hk; simp [T, norm_smul_rankOneCoord0, extStepNorm_def]
    · simp only [T, hk, ↓reduceIte, norm_zero, le_min_iff]
      exact ⟨mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ extStepNorm_nonneg s _),
        by norm_num⟩
  have htraj : IsARpApproxTrajectory f 3 1 1 2 2 100 100 1 x s T σ := by
    rw [isARpApproxTrajectory_def]; refine ⟨le_rfl, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, le_rfl, rfl, fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨by simp [x, s], by simp [σ, s, norm_smul_e0Vec, abs_of_pos (by linarith : 0 < t₀)],
        ?_, hTA 0⟩
      simp only [x, s, T, σ, ↓reduceIte, hf_eq]
      refine isARpStep_cos_axis (-100) 1 t₀ zero_le_one
        (by rw [hg4_d1]; simp) (by rw [hg4_d2]; simp) ?_ ?_ (by nlinarith)
      · rw [show (3 / 2 : ℝ) * t₀ ^ 2 + (1 / 6 : ℝ) * (-100) * t₀ ^ 3 + (1 / 24 : ℝ) * t₀ ^ 4 =
          (t₀ ^ 2 / 24) * ((t₀ - 200) ^ 2 - 39964) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) (by norm_num)) (by nlinarith)
      · rw [abs_of_pos (by linarith : 0 < t₀),
          abs_of_neg (by nlinarith : 3 * t₀ + (1 / 2 : ℝ) * (-100) * t₀ ^ 2 < 0)]
        nlinarith [sq_nonneg t₀]
    | succ k' =>
      refine ⟨by simp [x, s], by simp [σ, s], ?_, hTA (k' + 1)⟩
      simp only [x, s, T, σ, Nat.succ_ne_zero, ↓reduceIte, hf_eq]
      rw [show (0 : EuclideanSpace ℝ (Fin 2) [×3]→L[ℝ] ℝ) = (0 : ℝ) • rankOneCoord0 3 by simp,
        show (0 : EuclideanSpace ℝ (Fin 2)) = (0 : ℝ) • e0Vec by simp]
      exact isARpStep_cos_axis (x := t₀ • e0Vec) 0 (1 + t₀ ^ 4) 0 (by positivity)
        (by rw [hg4_d1, ofLp_smul_e0Vec_zero, one_mul, hsin_t0]; ring)
        (by rw [hg4_d2, ofLp_smul_e0Vec_zero, one_mul, hcos_t0]; ring)
        (by simp) (by simp) (by norm_num)
  refine ⟨hf_eq ▸ contDiff_comp_coord0 (hg4_cd.of_le (by simp)), hf_low, hf_lip,
    hasLowerBoundedIntermDerivs_of_le_three _ le_rfl, hf_bd3, x, s, T, σ, htraj, fun hle ↦ ?_⟩
  have hg0 : fderiv ℝ f (x 0) = 0 := by
    rw [hf_eq, fderiv_comp_coord0 (hg4_cd.of_le (by simp)), hg4_d1]; simp [x]
  have hchi0 : approxNegCurv f 3 (T 0) (x 0) = 0 := by
    rw [approxNegCurv_of_three_le le_rfl, trueNegCurv_def, hf_eq,
      hessianMatrix_comp_coord0 (hg4_cd.of_le (by simp)), hg4_d2]; simp [x, minEigenvalue_diag_zero]
  have hs0 : ‖s 0‖ = t₀ := by simp [s, norm_smul_e0Vec, abs_of_pos (by linarith : 0 < t₀)]
  dsimp only [η_lit, κ_E] at hle; rw [hs0, hg0, hchi0] at hle
  simp only [σ, ↓reduceIte, norm_zero, mul_zero, zero_div] at hle
  rw [Real.zero_rpow (by positivity : (1 / (3 : ℝ)) ≠ 0),
    Real.zero_rpow (by norm_num : (1 / ((3 : ℝ) - 1)) ≠ 0)] at hle; norm_num at hle; linarith

private lemma sin_five_div_sqrt_two_neg : Real.sin (5 / Real.sqrt 2) < 0 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpi_lt : Real.pi < 5 / Real.sqrt 2 := Real.pi_lt_d2.trans ((lt_div_iff₀ hsqrt_pos).mpr
    (lt_of_pow_lt_pow_left₀ 2 (by positivity)
      (by rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num)))
  have hlt_2pi : 5 / Real.sqrt 2 < 2 * Real.pi := by
    have hsqrt_gt1 : 1 < Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith [div_lt_self (by norm_num : (0 : ℝ) < 5) hsqrt_gt1, Real.pi_gt_three]
  have hsin_u := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hpi_lt) (by linarith)
  rw [show 5 / Real.sqrt 2 = (5 / Real.sqrt 2 - Real.pi) + Real.pi by ring, Real.sin_add_pi]
  linarith

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` (`p = 2`, `m = 1`) for finite-difference
approximations (`\label{hdef}`, `\label{approx$p$thtensor}`, `\label{FDoffo}`,
`\label{ComplexARpFD}`, `lazytensor.tex`, L899–947): on `f(y) = cos(5 y₀)` at the strict saddle
`0` (`λ_min(∇²f(0)) = -25`), `0 < h_0` and `IsTensorApproxStep` hold at `k = 0`, `s k = 0` globally
minimizes `m_k` and satisfies `IsARpStep`, yet `h_1 = 0` and `IsTensorApproxStep` fails at `1`. -/
theorem finiteDiff_two_saddle_stalling_counterexample :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.cos (5 * y.ofLp 0)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0; let σ : ℕ → ℝ := fun _ ↦ 1
    let hStep : ℕ → ℝ := fun k ↦
      min (∑ i ∈ Finset.Icc 1 1, extStepNorm s ((k : ℤ) - (i : ℤ))) 1 / Real.sqrt 2
    let B : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ :=
      fun k ↦ symmetrizeTensor (bilinearTensor (Matrix.of fun j i ↦
        (fderiv ℝ f (x k + hStep k • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          fderiv ℝ f (x k) (EuclideanSpace.single j 1)) / hStep k))
    ContDiff ℝ 2 f ∧ (∀ y, -1 ≤ f y) ∧ HasLipschitzIteratedFDeriv f 2 125 ∧
      HasLowerBoundedIntermDerivs f 2 0 ∧ HasBoundedPthDeriv f 2 25 ∧
      (0 < hStep 0 ∧ IsTensorApproxStep f 2 1 (125 / 2) (125 / 2) 1 x s B 0) ∧
      (∀ k : ℕ, (∀ w, regularizedModel f 2 (B k) (σ k) (x k) (s k) ≤
          regularizedModel f 2 (B k) (σ k) (x k) w) ∧ IsARpStep f 2 2 2 (B k) (σ k) (x k) (s k)) ∧
      (hStep 1 = 0 ∧ ¬ IsTensorApproxStep f 2 1 (125 / 2) (125 / 2) 1 x s B 1 ∧
        ∀ k : ℕ, Matrix.minEigenvalue (hessianMatrix f (x k)) = -25) := by
  intro f x s σ hStep B; set g5 : ℝ → ℝ := fun u ↦ (1 : ℝ) * Real.cos (5 * u)
  obtain ⟨hg5_cd, hg5_d1, hg5_d2, hg5_d3, -⟩ := iteratedDeriv_mul_cos 1 5
  have hf_eq : f = fun y ↦ g5 (y.ofLp 0) := by ext y; simp [f, g5]
  have hf_lip : HasLipschitzIteratedFDeriv f 2 125 :=
    hf_eq ▸ hasLipschitzIteratedFDeriv_comp_coord0 (by norm_num) (hg5_cd.of_le (by simp)) fun t ↦ by
      rw [hg5_d3 t, one_mul, abs_mul]; norm_num; nlinarith [Real.abs_sin_le_one (5 * t)]
  have hh0 : hStep 0 = 1 / Real.sqrt 2 := by simp [hStep]
  have hh_succ (k : ℕ) : hStep (k + 1) = 0 := by simp [hStep, extStepNorm_def, s]
  set c₀ : ℝ := (-5 * Real.sin (5 * (1 / Real.sqrt 2))) / (1 / Real.sqrt 2)
  have hc0_pos : 0 < c₀ := div_pos (by
    rw [show 5 * (1 / Real.sqrt 2) = 5 / Real.sqrt 2 by ring]
    linarith [sin_five_div_sqrt_two_neg]) (by positivity)
  have hB_eq (k : ℕ) : B k = (if k = 0 then c₀ else 0) • rankOneCoord0 2 := by
    cases k with
    | zero =>
      dsimp only [B]; have hmat : (Matrix.of fun j i : Fin 2 ↦
          (fderiv ℝ f (x 0 + hStep 0 • EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            fderiv ℝ f (x 0) (EuclideanSpace.single j 1)) / hStep 0) =
          Matrix.of ![![c₀, 0], ![0, 0]] := by
        ext j i; simp only [Matrix.of_apply, hf_eq]
        rw [fderiv_comp_coord0 (hg5_cd.of_le (by simp)),
          fderiv_comp_coord0 (hg5_cd.of_le (by simp)), hg5_d1, hg5_d1, hh0]
        fin_cases j <;> fin_cases i <;> simp [x, coord0CLM_apply, EuclideanSpace.single, c₀]
      have hsym : (Matrix.of ![![c₀, 0], ![0, 0]]).IsSymm := by
        ext j i; fin_cases j <;> fin_cases i <;> simp
      rw [hmat, (isSymmetricTensor_bilinearTensor hsym).symmetrizeTensor_eq_self,
        show Matrix.of ![![c₀, (0 : ℝ)], ![0, 0]] = c₀ • Matrix.of ![![1, 0], ![0, 0]] by
          ext j i; fin_cases j <;> fin_cases i <;> simp]
      ext v; simp [bilinearTensor_apply, rankOneCoord0_apply, Fin.prod_univ_two, PiLp.inner_apply,
        mulVec, dotProduct, Fin.sum_univ_two]; ring
    | succ k' =>
      dsimp only [B]; rw [show (Matrix.of fun j i : Fin 2 ↦
          (fderiv ℝ f (x (k' + 1) + hStep (k' + 1) • EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) -
            fderiv ℝ f (x (k' + 1)) (EuclideanSpace.single j 1)) / hStep (k' + 1)) = 0 by
        ext j i; simp [hh_succ k'],
        show bilinearTensor (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 by ext v; simp,
        symmetrizeTensor_zero]; simp
  have hB0_approx : IsTensorApproxStep f 2 1 (125 / 2) (125 / 2) 1 x s B 0 := by
    rw [isTensorApproxStep_of_mod_eq_zero (Nat.mod_one 0), hB_eq 0, hf_eq,
      iteratedFDeriv_comp_coord0 (hg5_cd.of_le (by simp)) (x 0) le_rfl, hg5_d2,
      show (if (0 : ℕ) = 0 then c₀ else 0) = c₀ by simp,
      (sub_smul c₀ _ (rankOneCoord0 2)).symm, norm_smul_rankOneCoord0]
    simp only [x, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Real.cos_zero, extStepNorm_def]
    have hc0_le : c₀ ≤ 10 := by
      have h1 : c₀ = -5 * Real.sqrt 2 * Real.sin (5 / Real.sqrt 2) := by
        dsimp [c₀]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      nlinarith [Real.neg_one_le_sin (5 / Real.sqrt 2), Real.sqrt_nonneg 2,
        show Real.sqrt 2 ≤ 2 by rw [Real.sqrt_le_left zero_le_two]; norm_num]
    norm_num at *; rw [abs_of_pos (by linarith)]; linarith
  have hstep_all (k : ℕ) : (∀ w, regularizedModel f 2 (B k) (σ k) (x k) (s k) ≤
      regularizedModel f 2 (B k) (σ k) (x k) w) ∧ IsARpStep f 2 2 2 (B k) (σ k) (x k) (s k) := by
    set ck : ℝ := if k = 0 then c₀ else 0; have hBk : B k = ck • rankOneCoord0 2 := hB_eq k
    have hck_nn : 0 ≤ ck := by by_cases hk : k = 0 <;> simp [ck, hk, hc0_pos.le]
    refine ⟨fun w ↦ ?_, ?_⟩
    · dsimp only [x, s, σ]; rw [regularizedModel_zero_right f one_le_two, regularizedModel_def,
        hBk, hf_eq, inexactTaylorPoly_two_comp_coord0 (hg5_cd.of_le (by simp)), hg5_d1]
      simp only [g5, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Real.sin_zero, Real.cos_zero,
        zero_mul, add_zero]
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * ck) (sq_nonneg (w.ofLp 0)),
        (by positivity : (0 : ℝ) ≤ (1 / ((2 + 1).factorial : ℝ)) * ‖w‖ ^ (2 + 1))]
    · dsimp only [x, s, σ]; rw [hBk, hf_eq]
      simpa only [zero_smul] using isARpStep_two_axis (g := g5) (x := 0) (hg5_cd.of_le (by simp))
        ck 2 1 0 hck_nn zero_le_one (by rw [hg5_d1]; simp) (by rw [hg5_d1]; simp)
  have hnotB1 : ¬ IsTensorApproxStep f 2 1 (125 / 2) (125 / 2) 1 x s B 1 := by
    rw [isTensorApproxStep_of_mod_eq_zero (Nat.mod_one 1), hB_eq 1, hf_eq,
      iteratedFDeriv_comp_coord0 (hg5_cd.of_le (by simp)) (x 1) le_rfl, hg5_d2]
    simp [x, s, extStepNorm_def, norm_smul_rankOneCoord0]
  have hhess_all (k : ℕ) : Matrix.minEigenvalue (hessianMatrix f (x k)) = -25 := by
    rw [hf_eq, hessianMatrix_comp_coord0 (hg5_cd.of_le (by simp)), hg5_d2]
    simp [x, minEigenvalue_diag_zero]; norm_num
  exact ⟨hf_eq ▸ contDiff_comp_coord0 (hg5_cd.of_le (by simp)), fun y ↦ Real.neg_one_le_cos _,
    hf_lip, hasLowerBoundedIntermDerivs_of_le_three _ (by omega), hasBoundedPthDeriv_two _ 25,
    ⟨by rw [hh0]; positivity, hB0_approx⟩, hstep_all, ⟨hh_succ 0, hnotB1, hhess_all⟩⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` to `(W⁻¹)ᵀ * W⁻¹ *ᵥ s = y` in `\label{constructWk}`
(`lazytensor.tex`, L1083–1088): for `L = μ = ς = 1`, `s = e₀`, `y = -e₀`, all hypotheses hold, yet
no matrix `W` satisfies `((W⁻¹)ᵀ * W⁻¹) *ᵥ s.ofLp = y.ofLp`. -/
theorem dfpWeight_neg_curvature_no_exact_secant_counterexample :
    let L : ℝ := 1; let μ : ℝ := 1; let ς : ℝ := 1
    let s : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    0 < L ∧ 0 < μ ∧ 0 < ς ∧ μ ≤ L ∧
      μ * ‖s‖ ^ 2 ≤ |⟪s, y⟫| ∧ |⟪s, y⟫| ≤ L * ‖s‖ ^ 2 ∧ ‖y‖ ≤ L * ‖s‖ ∧
      ∀ W : Matrix (Fin 2) (Fin 2) ℝ, ((W⁻¹)ᵀ * W⁻¹) *ᵥ s.ofLp ≠ y.ofLp := by
  intro L μ ς s y
  have hs : ‖s‖ = 1 := by simp [s]
  have hsy : ⟪s, y⟫ = -1 := by simp [s, y, inner_neg_right]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by rw [hs, hsy]; norm_num,
    by rw [hs, hsy]; norm_num, by simp [hs, y, L], fun W hEq ↦ ?_⟩
  have hdot := congrArg (fun v : Fin 2 → ℝ ↦ s.ofLp ⬝ᵥ v) hEq
  have hlhs : 0 ≤ s.ofLp ⬝ᵥ (((W⁻¹)ᵀ * W⁻¹) *ᵥ s.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((W⁻¹ *ᵥ s.ofLp) i)
  linarith [show s.ofLp ⬝ᵥ y.ofLp = -1 by simp [s, y, dotProduct, EuclideanSpace.single]]

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` to `\label{constructWk}` (`\label{kappaW}`,
`lazytensor.tex`, L1083–1088) and `\label{ARpDFP}` (L1099) without `μ ≤ L`: for `L = 1 / 4`,
`μ = 4`, `ς = 1`, `s = y = 0`, `κ_max < 1`, so no `W.PosDef` satisfies `cond(W) ≤ κ_max`. -/
theorem dfpWeight_kappaMax_lt_one_without_mu_le_L_counterexample :
    let L : ℝ := 1 / 4; let μ : ℝ := 4; let ς : ℝ := 1
    let s : EuclideanSpace ℝ (Fin 2) := 0; let y : EuclideanSpace ℝ (Fin 2) := 0
    let κ_max : ℝ := max (Real.sqrt (1 / μ)) (Real.sqrt (L + (ς + L ^ 2) / μ) *
      Real.sqrt (max (1 / ς) (max 1 ((ς + L ^ 2) / (μ * ς)))))
    0 < L ∧ 0 < μ ∧ 0 < ς ∧ μ * ‖s‖ ^ 2 ≤ |⟪s, y⟫| ∧ |⟪s, y⟫| ≤ L * ‖s‖ ^ 2 ∧ ‖y‖ ≤ L * ‖s‖ ∧
      κ_max < 1 ∧ (∀ p : ℕ, 1 ≤ p → κ_max ^ p < 1) ∧
      ¬ ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (hW : W.PosDef),
          hW.isHermitian.maxEigenvalue / hW.isHermitian.minEigenvalue ≤ κ_max := by
  intro L μ ς s y κ_max
  have hκ_pos : 0 ≤ κ_max := le_max_of_le_left (Real.sqrt_nonneg _)
  have hκ_lt : κ_max < 1 := by
    dsimp only [κ_max, L, μ, ς]
    refine max_lt (by rw [Real.sqrt_lt' zero_lt_one]; norm_num) ?_
    rw [show max (1 / (1 : ℝ)) (max 1 ((1 + (1 / 4 : ℝ) ^ 2) / (4 * 1))) = 1 by norm_num,
      Real.sqrt_one, mul_one, Real.sqrt_lt' zero_lt_one]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by simp [s, y], by simp [s, y], by simp [s, y],
    hκ_lt, fun p hp ↦ pow_lt_one₀ hκ_pos hκ_lt (Nat.ne_of_gt hp), fun ⟨W, hW, hcond⟩ ↦ ?_⟩
  linarith [(one_le_div hW.minEigenvalue_pos).mpr hW.isHermitian.minEigenvalue_le_maxEigenvalue]

end Papers.arxiv_2509_07580
