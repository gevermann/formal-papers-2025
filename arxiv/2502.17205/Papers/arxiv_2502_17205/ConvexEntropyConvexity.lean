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

public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2502_17205.HyperbolicSystem
public import Papers.arxiv_2502_17205.ConvexEntropyDefs
public import Papers.arxiv_2502_17205.ConvexEntropyPair
public import Papers.arxiv_2502_17205.ConvexEntropyPosDef
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hessian Derivative of the Entropy Gradient and Strict Convexity

Section 4.2 (Theorem 4.4) second-derivative Fréchet verification and strict convexity of
$\bar E$ on convex subsets of $\mathcal{U}$ (`arXiv:2502.17205v2`, `main.tex:1126–1141`).

## Main results

* `hasFDerivAt_gradConvexEntropy`: exact Fréchet derivative of `gradConvexEntropy` on
  $\mathcal{U}$, represented by `convexEntropyHessian`.
* `convexEntropy_strictConvexOn`: strict convexity of $\bar E$ on every convex subset
  $S \subseteq \mathcal{U}$ (**Theorem 4.4**).

## References

* Rahul Barthwal and Christian Rohde, *A hyperbolic model for two-layer thin film flow with a
  perfectly soluble anti-surfactant*, `arXiv:2502.17205v2`, DOI `10.1137/25m1736992`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

open Matrix

private abbrev proj4 (i : Fin 4) : State →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

/-! ### Exact Fréchet derivative of `gradConvexEntropy` (`main.tex:1126–1130`) -/

private lemma hasFDerivAt_s_inv_sq {U : State} (hs : U 0 * U 1 + U 2 * U 3 ≠ 0) :
    HasFDerivAt (fun V : State ↦ ((V 0 * V 1 + V 2 * V 3) ^ 2)⁻¹)
      ((-(2 / (U 0 * U 1 + U 2 * U 3) ^ 3)) •
        ((U 0 • proj4 1 + U 1 • proj4 0) + (U 2 • proj4 3 + U 3 • proj4 2))) U := by
  have hds := (((proj4 0).hasFDerivAt (x := U)).mul ((proj4 1).hasFDerivAt (x := U))).add
    (((proj4 2).hasFDerivAt (x := U)).mul ((proj4 3).hasFDerivAt (x := U)))
  refine ((hasDerivAt_inv (pow_ne_zero 2 hs)).comp_hasFDerivAt U (hds.pow 2)).congr_fderiv ?_
  ext w; simp only [smul_apply, add_apply, ContinuousLinearMap.proj_apply, Pi.add_apply,
    Pi.mul_apply, smul_eq_mul]; field_simp [hs]; ring

private lemma hasFDerivAt_three_halves_sqrt_div {U : State} {a b : Fin 4}
    (ha : 0 < U a) (hb : 0 < U b) :
    HasFDerivAt (fun V : State ↦ (3 / 2 : ℝ) * Real.sqrt (V a) / Real.sqrt (V b))
      ((3 / (4 * Real.sqrt (U a) * Real.sqrt (U b))) • proj4 a -
        (3 * Real.sqrt (U a) / (4 * U b * Real.sqrt (U b))) • proj4 b) U := by
  have hsqa := (Real.hasDerivAt_sqrt ha.ne').comp_hasFDerivAt U ((proj4 a).hasFDerivAt (x := U))
  have hsqb := (Real.hasDerivAt_sqrt hb.ne').comp_hasFDerivAt U ((proj4 b).hasFDerivAt (x := U))
  have hinv := (hasDerivAt_inv (Real.sqrt_pos.mpr hb).ne').comp_hasFDerivAt U hsqb
  refine (((hsqa.const_mul (3 / 2 : ℝ)).mul hinv).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ (3 / 2 : ℝ) * Real.sqrt (V a) / Real.sqrt (V b))
    (Filter.Eventually.of_forall fun V ↦ by simp [div_eq_mul_inv])).congr_fderiv ?_
  ext w
  have hsa := (Real.sqrt_pos.mpr ha).ne'
  have hsb := (Real.sqrt_pos.mpr hb).ne'
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    smul_eq_mul]
  field_simp [hb.ne', hsa, hsb]
  ring_nf
  rw [Real.sq_sqrt hb.le]

private lemma hasFDerivAt_half_mul_sqrt_div {U : State} {a b : Fin 4}
    (ha : 0 < U a) (hb : 0 < U b) :
    HasFDerivAt (fun V : State ↦ (1 / 2 : ℝ) * (V a * Real.sqrt (V a)) / (V b * Real.sqrt (V b)))
      ((3 * Real.sqrt (U a) / (4 * U b * Real.sqrt (U b))) • proj4 a -
        (3 * U a * Real.sqrt (U a) / (4 * U b ^ 2 * Real.sqrt (U b))) • proj4 b) U := by
  have hca := (proj4 a).hasFDerivAt (x := U)
  have hcb := (proj4 b).hasFDerivAt (x := U)
  have hsqa := (Real.hasDerivAt_sqrt ha.ne').comp_hasFDerivAt U hca
  have hsqb := (Real.hasDerivAt_sqrt hb.ne').comp_hasFDerivAt U hcb
  have hinv := (hasDerivAt_inv (mul_ne_zero hb.ne' (Real.sqrt_pos.mpr hb).ne')).comp_hasFDerivAt U
    (hcb.mul hsqb)
  refine ((((hca.mul hsqa).const_mul (1 / 2 : ℝ)).mul hinv).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ (1 / 2 : ℝ) * (V a * Real.sqrt (V a)) / (V b * Real.sqrt (V b)))
    (Filter.Eventually.of_forall fun V ↦ by simp [div_eq_mul_inv])).congr_fderiv ?_
  ext w
  have hsa := (Real.sqrt_pos.mpr ha).ne'
  have hsb := (Real.sqrt_pos.mpr hb).ne'
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, Function.comp_apply,
    Pi.mul_apply, smul_eq_mul]
  field_simp [hb.ne', hsa, hsb]
  ring_nf
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  ring

private lemma hasFDerivAt_gradConvexEntropy_0 {U : State} (hU : InStateSpace U) :
    HasFDerivAt (fun V ↦ gradConvexEntropy V 0)
      (dotCLM (fun j ↦ convexEntropyHessian U 0 j)) U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have hc0 := (proj4 0).hasFDerivAt (x := U)
  have hc1 := (proj4 1).hasFDerivAt (x := U)
  have h1 := ((hasDerivAt_inv (mul_ne_zero (pow_ne_zero 2 hf.ne') hb.ne')).comp_hasFDerivAt U
    ((hc0.pow 2).mul hc1)).neg
  have h2 := hasFDerivAt_three_halves_sqrt_div hf hb
  have h3 := hc1.mul (hasFDerivAt_s_inv_sq hs)
  refine (((h1.add h2).sub h3).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ gradConvexEntropy V 0)
    (Filter.Eventually.of_forall fun V ↦ by
      simp [gradConvexEntropy_apply, div_eq_mul_inv])).congr_fderiv ?_
  ext w
  have hsf := (Real.sqrt_pos.mpr hf).ne'
  have hsb := (Real.sqrt_pos.mpr hb).ne'
  simp only [dotCLM_apply, dotProduct, Fin.sum_univ_four, convexEntropyHessian_apply,
    add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hf.ne', hb.ne', hs, hsf, hsb]
  ring

private lemma hasFDerivAt_gradConvexEntropy_1 {U : State} (hU : InStateSpace U) :
    HasFDerivAt (fun V ↦ gradConvexEntropy V 1)
      (dotCLM (fun j ↦ convexEntropyHessian U 1 j)) U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have hc0 := (proj4 0).hasFDerivAt (x := U)
  have hc1 := (proj4 1).hasFDerivAt (x := U)
  have h1 := ((hasDerivAt_inv (mul_ne_zero hf.ne' (pow_ne_zero 2 hb.ne'))).comp_hasFDerivAt U
    (hc0.mul (hc1.pow 2))).neg
  have h2 := hasFDerivAt_half_mul_sqrt_div hf hb
  have h3 := hc0.mul (hasFDerivAt_s_inv_sq hs)
  refine (((h1.sub h2).sub h3).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ gradConvexEntropy V 1)
    (Filter.Eventually.of_forall fun V ↦ by
      simp [gradConvexEntropy_apply, div_eq_mul_inv])).congr_fderiv ?_
  ext w
  have hsb := (Real.sqrt_pos.mpr hb).ne'
  simp only [dotCLM_apply, dotProduct, Fin.sum_univ_four, convexEntropyHessian_apply,
    add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hf.ne', hb.ne', hs, hsb]
  ring

private lemma hasFDerivAt_gradConvexEntropy_2 {U : State} (hU : InStateSpace U) :
    HasFDerivAt (fun V ↦ gradConvexEntropy V 2)
      (dotCLM (fun j ↦ convexEntropyHessian U 2 j)) U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have hc3 := (proj4 3).hasFDerivAt (x := U)
  have h1 := (hc3.mul (hasFDerivAt_s_inv_sq hs)).neg
  have h2 := hasFDerivAt_three_halves_sqrt_div hg hq
  refine ((h1.add h2).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ gradConvexEntropy V 2)
    (Filter.Eventually.of_forall fun V ↦ by
      simp [gradConvexEntropy_apply, div_eq_mul_inv])).congr_fderiv ?_
  ext w
  have hsg := (Real.sqrt_pos.mpr hg).ne'
  have hsq := (Real.sqrt_pos.mpr hq).ne'
  simp only [dotCLM_apply, dotProduct, Fin.sum_univ_four, convexEntropyHessian_apply,
    add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hq.ne', hs, hsg, hsq]
  ring

private lemma hasFDerivAt_gradConvexEntropy_3 {U : State} (hU : InStateSpace U) :
    HasFDerivAt (fun V ↦ gradConvexEntropy V 3)
      (dotCLM (fun j ↦ convexEntropyHessian U 3 j)) U := by
  rcases (inStateSpace_iff _).mp hU with ⟨hf, hb, hg, hq, _⟩
  have hs : U 0 * U 1 + U 2 * U 3 ≠ 0 := by positivity
  have hc2 := (proj4 2).hasFDerivAt (x := U)
  have h1 := (hc2.mul (hasFDerivAt_s_inv_sq hs)).neg
  have h2 := hasFDerivAt_half_mul_sqrt_div hg hq
  refine ((h1.sub h2).congr_of_eventuallyEq
    (f₁ := fun V : State ↦ gradConvexEntropy V 3)
    (Filter.Eventually.of_forall fun V ↦ by
      simp [gradConvexEntropy_apply, div_eq_mul_inv])).congr_fderiv ?_
  ext w
  have hsq := (Real.sqrt_pos.mpr hq).ne'
  simp only [dotCLM_apply, dotProduct, Fin.sum_univ_four, convexEntropyHessian_apply,
    add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hq.ne', hs, hsq]
  ring

private lemma dotCLM_row_eq_proj_hessian (U : State) (k : Fin 4) :
    dotCLM (fun j ↦ convexEntropyHessian U k j) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (convexEntropyHessian U))) := by
  ext w
  simp [Matrix.mulVec, dotProduct]

/-- `convexEntropyHessian U` represents the exact Fréchet derivative of `gradConvexEntropy`. -/
theorem hasFDerivAt_gradConvexEntropy {U : State} (hU : InStateSpace U) :
    HasFDerivAt gradConvexEntropy
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (convexEntropyHessian U))) U := by
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · exact (hasFDerivAt_gradConvexEntropy_0 hU).congr_fderiv
      (dotCLM_row_eq_proj_hessian U 0)
  · exact (hasFDerivAt_gradConvexEntropy_1 hU).congr_fderiv
      (dotCLM_row_eq_proj_hessian U 1)
  · exact (hasFDerivAt_gradConvexEntropy_2 hU).congr_fderiv
      (dotCLM_row_eq_proj_hessian U 2)
  · exact (hasFDerivAt_gradConvexEntropy_3 hU).congr_fderiv
      (dotCLM_row_eq_proj_hessian U 3)

/-- **Theorem 4.4 (strict convexity)**: $\bar E$ is strictly convex on every convex
$S \subseteq \mathcal{U}$. -/
theorem convexEntropy_strictConvexOn {S : Set State} (hS : Convex ℝ S)
    (hSU : S ⊆ {U : State | InStateSpace U}) : StrictConvexOn ℝ S convexEntropy := by
  refine ⟨hS, fun U hU V hV hUV a b ha hb hab ↦ ?_⟩
  let γ : ℝ → State := fun t ↦ (1 - t) • U + t • V
  let g := fun t ↦ convexEntropy (γ t)
  let g' := fun t ↦ dotProduct (gradConvexEntropy (γ t)) (V - U)
  have hγm : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ S := fun t ht ↦
    hS hU hV (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγd : ∀ t : ℝ, HasDerivAt γ (V - U) t := fun t ↦ by
    simpa [γ, neg_one_smul, sub_eq_add_neg, add_comm] using
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).smul_const U).fun_add
        ((hasDerivAt_id t).smul_const V)
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    simpa [g, g', Function.comp_def, dotCLM_apply] using
      (hasFDerivAt_convexEntropy (hSU (hγm t ht))).comp_hasDerivAt t (hγd t)
  have hg'd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g'
      (dotProduct (V - U) (convexEntropyHessian (γ t) *ᵥ (V - U))) t := fun t ht ↦
    ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (((proj4 i).hasFDerivAt).comp_hasDerivAt
      t ((hasFDerivAt_gradConvexEntropy (hSU (hγm t ht))).comp_hasDerivAt t
        (hγd t))).mul_const (V i - U i)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp [g', dotProduct])).congr_deriv
      (by simp [dotProduct, mul_comm])
  have hg'm : StrictMonoOn g' (Set.Icc 0 1) := strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun t ht ↦ (hg'd t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [(hg'd t (interior_subset ht)).deriv]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp (convexEntropyHessian_posDef
        (hSU (hγm t (interior_subset ht))))).2 (sub_ne_zero.mpr hUV.symm)
  have hb1 : b < 1 := by linarith
  obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope g g' hb
    (fun t ht ↦ (hgd t ⟨ht.1, ht.2.trans hb1.le⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ hgd t ⟨ht.1.le, ht.2.le.trans hb1.le⟩
  obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope g g' hb1
    (fun t ht ↦ (hgd t ⟨hb.le.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    fun t ht ↦ hgd t ⟨hb.le.trans ht.1.le, ht.2.le⟩
  have hlt := hg'm ⟨hc1.1.le, hc1.2.le.trans hb1.le⟩ ⟨hb.le.trans hc2.1.le, hc2.2.le⟩
    (hc1.2.trans hc2.1)
  rw [hs1, hs2, sub_zero, div_lt_div_iff₀ hb (sub_pos.mpr hb1)] at hlt
  simpa only [g, γ, show a = 1 - b by linarith, sub_zero, zero_smul, add_zero, sub_self,
    one_smul, zero_add, smul_eq_mul] using (by nlinarith : g b < (1 - b) * g 0 + b * g 1)

end Papers.arxiv_2502_17205
