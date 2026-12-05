module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen-Hang Yang, "Extension of a complete
   monotonicity theorem with applications", arXiv:2507.10954, https://arxiv.org/abs/2507.10954v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10954.LaplaceBase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Two-Variable Simplex Change of Variables and Beta-Kernel Base Cases

This module establishes the two-dimensional simplex change-of-variables representation for products
of Laplace moments and proves the `n = 2` base cases for Zhen-Hang Yang's extension of the complete
monotonicity theorem (`arXiv:2507.10954v1`):

1. **Two-dimensional simplex change of variables** (`pairKernel`, `pairKernelCombo`, and Fubini
   Laplace representations).
2. **Beta-ratio crossing analysis and `n = 2` base cases**:
   `base_case_logConcave`, `base_case_strictLogConcave_pos`, `base_case_logConvex`,
   `base_case_strictLogConvex_neg`, `base_case_one`, and `base_case_one_neg`.

## Main declarations

* `Papers.arxiv_2507_10954.base_case_logConcave`,
  `Papers.arxiv_2507_10954.base_case_strictLogConcave_pos`,
  `Papers.arxiv_2507_10954.base_case_logConvex`,
  `Papers.arxiv_2507_10954.base_case_strictLogConvex_neg`,
  `Papers.arxiv_2507_10954.base_case_one`,
  `Papers.arxiv_2507_10954.base_case_one_neg`

## Source correspondence

Read against `An_extension_of_the_complete_monotonicity_theorem.tex`
(`arXiv:2507.10954v1`):

* Section 3 (`n = 2` base cases for Theorem `\label{T1}` and Remark `\label{R-T1}`):
  `base_case_logConcave`, `base_case_strictLogConcave_pos`, `base_case_logConvex`,
  `base_case_strictLogConvex_neg`, `base_case_one`, `base_case_one_neg`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10954

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Section 1: Two-dimensional simplex change of variables -/

private noncomputable def coordMeasEquiv : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

@[simp] private lemma coordMeasEquiv_fst (p : ℝ × ℝ) : (coordMeasEquiv p) 0 = p.1 := rfl
@[simp] private lemma coordMeasEquiv_snd (p : ℝ × ℝ) : (coordMeasEquiv p) 1 = p.2 := rfl

private lemma measurePreserving_coordMeasEquiv :
    MeasurePreserving coordMeasEquiv volume volume :=
  (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).symm.trans (PiLp.volume_preserving_toLp (Fin 2))

private noncomputable def simplexMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0 * x 1, x 0 * (1 - x 1)]

private noncomputable abbrev proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0

private noncomputable abbrev proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1

private noncomputable def toLpCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private noncomputable def simplexFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  toLpCLM.comp (ContinuousLinearMap.pi
    ![x 0 • proj1 + x 1 • proj0, x 0 • (-proj1) + (1 - x 1) • proj0])

private lemma hasFDerivAt_simplexMap (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt simplexMap (simplexFDeriv x) x := by
  have hpi : HasFDerivAt
      (fun (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) ↦ ![y 0 * y 1, y 0 * (1 - y 1)] i)
      (ContinuousLinearMap.pi
        ![x 0 • proj1 + x 1 • proj0, x 0 • (-proj1) + (1 - x 1) • proj0]) x := by
    refine hasFDerivAt_pi.mpr ?_
    rw [Fin.forall_fin_two]
    refine ⟨proj0.hasFDerivAt.mul proj1.hasFDerivAt, ?_⟩
    refine (proj0.hasFDerivAt.mul
      ((hasFDerivAt_const (1 : ℝ) x).sub proj1.hasFDerivAt)).congr_fderiv ?_
    ext z; simp [sub_eq_add_neg]
  exact toLpCLM.hasFDerivAt.comp x hpi

private lemma det_simplexFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    (simplexFDeriv x).det = - x 0 := by
  let b := PiLp.basisFun 2 ℝ (Fin 2)
  have hof : ∀ v : Fin 2 → ℝ, (toLpCLM v).ofLp = v := fun _ => rfl
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, simplexFDeriv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, PiLp.basisFun_apply,
    PiLp.basisFun_repr, hof, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.single_apply,
    PiLp.proj_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, b]
  norm_num; ring

private lemma injOn_simplexMap :
    Set.InjOn simplexMap (coordMeasEquiv '' (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) := by
  rintro x ⟨⟨t₁, w₁⟩, ⟨ht₁, _⟩, rfl⟩ y ⟨⟨t₂, w₂⟩, ⟨ht₂, _⟩, rfl⟩ heq
  have h0 : t₁ * w₁ = t₂ * w₂ := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
  have h1 : t₁ * (1 - w₁) = t₂ * (1 - w₂) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) heq
  have ht : t₁ = t₂ := by linarith
  subst ht
  have hw : w₁ = w₂ := mul_left_cancel₀ ht₁.ne' h0
  subst hw; rfl

private lemma image_simplexMap :
    simplexMap '' (coordMeasEquiv '' (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) =
      coordMeasEquiv '' (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  ext y
  constructor
  · rintro ⟨x, ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩, rfl⟩
    refine ⟨(t * w, t * (1 - w)), ⟨mul_pos ht hw.1, mul_pos ht (sub_pos.mpr hw.2)⟩, ?_⟩
    ext i; fin_cases i <;> rfl
  · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have huv : 0 < u + v := add_pos hu hv
    refine ⟨coordMeasEquiv (u + v, u / (u + v)),
      ⟨(u + v, u / (u + v)), ⟨huv, div_pos hu huv, (div_lt_one huv).mpr (lt_add_of_pos_right u hv)⟩,
        rfl⟩, ?_⟩
    ext i; fin_cases i
    · simp [simplexMap, coordMeasEquiv]; field_simp
    · simp [simplexMap, coordMeasEquiv]; field_simp; ring

private noncomputable def pairKernel (f : ℝ → ℝ) (r₁ r₂ : ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ p.1 * ((p.1 * p.2) ^ r₁ * (p.1 * (1 - p.2)) ^ r₂ * f (p.1 * p.2) * f (p.1 * (1 - p.2)))

private lemma pairKernel_mul_exp_integrable_and_integral {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {r₁ r₂ x : ℝ}
    (hr₁ : MeasureTheory.IntegrableOn (fun u ↦ u ^ r₁ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (hr₂ : MeasureTheory.IntegrableOn (fun v ↦ v ^ r₂ * f v * Real.exp (-(x * v))) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn
        (fun p : ℝ × ℝ ↦ pairKernel f r₁ r₂ p * Real.exp (-(x * p.1)))
        (Set.Ioi 0 ×ˢ Set.Ioo 0 1) ∧
      laplaceMoment f r₁ x * laplaceMoment f r₂ x =
        ∫ p in Set.Ioi 0 ×ˢ Set.Ioo 0 1, pairKernel f r₁ r₂ p * Real.exp (-(x * p.1)) := by
  let G : ℝ × ℝ → ℝ := fun p ↦
    (p.1 ^ r₁ * f p.1 * Real.exp (-(x * p.1))) * (p.2 ^ r₂ * f p.2 * Real.exp (-(x * p.2)))
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ G (y 0, y 1)
  have hcomp : g ∘ coordMeasEquiv = G := by ext ⟨u, v⟩; rfl
  have hr₁' : MeasureTheory.IntegrableOn
      (fun u ↦ u ^ r₁ * f u * Real.exp (-(x * u))) (Set.Ioi 0) :=
    ⟨((by fun_prop : Measurable fun u : ℝ ↦ u ^ r₁).aestronglyMeasurable.mul hf_meas).mul
      (by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-(x * u))).aestronglyMeasurable,
     hr₁.hasFiniteIntegral⟩
  have hG_int : MeasureTheory.IntegrableOn G (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hr₁'.mul_prod hr₂
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := coordMeasEquiv '' (Set.Ioi 0 ×ˢ Set.Ioo 0 1)
  let T₀ : Set (EuclideanSpace ℝ (Fin 2)) := coordMeasEquiv '' (Set.Ioi 0 ×ˢ Set.Ioi 0)
  have hS₀_meas : MeasurableSet S₀ := coordMeasEquiv.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Ioi.prod measurableSet_Ioo)
  have hpreT : coordMeasEquiv ⁻¹' T₀ = Set.Ioi 0 ×ˢ Set.Ioi 0 := coordMeasEquiv.preimage_image _
  have hpreS : coordMeasEquiv ⁻¹' S₀ = Set.Ioi 0 ×ˢ Set.Ioo 0 1 := coordMeasEquiv.preimage_image _
  have hG_T₀ : MeasureTheory.IntegrableOn g T₀ := by
    rw [← measurePreserving_coordMeasEquiv.integrableOn_comp_preimage
      coordMeasEquiv.measurableEmbedding, hpreT, hcomp]
    exact hG_int
  have h_cov_int : MeasureTheory.IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ |(simplexFDeriv z).det| • g (simplexMap z)) S₀ := by
    rw [← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS₀_meas
      (fun z _ => (hasFDerivAt_simplexMap z).hasFDerivWithinAt) injOn_simplexMap,
      image_simplexMap]
    exact hG_T₀
  have h_back_int : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦ |(simplexFDeriv (coordMeasEquiv p)).det| •
        g (simplexMap (coordMeasEquiv p))) (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
    rw [← measurePreserving_coordMeasEquiv.integrableOn_comp_preimage
      coordMeasEquiv.measurableEmbedding, hpreS] at h_cov_int
    exact h_cov_int
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦ |(simplexFDeriv (coordMeasEquiv p)).det| •
        g (simplexMap (coordMeasEquiv p)))
      (fun p : ℝ × ℝ ↦ pairKernel f r₁ r₂ p * Real.exp (-(x * p.1)))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := by
    rintro ⟨t, w⟩ ⟨ht, _⟩
    simp only [smul_eq_mul, det_simplexFDeriv, abs_neg, coordMeasEquiv_fst, coordMeasEquiv_snd,
      simplexMap, Matrix.cons_val_zero, Matrix.cons_val_one, g, G, pairKernel]
    have hexp : Real.exp (-(x * (t * w))) * Real.exp (-(x * (t * (1 - w)))) =
        Real.exp (-(x * t)) := by rw [← Real.exp_add]; congr 1; ring
    have hmul : t * ((t * w) ^ r₁ * f (t * w) * Real.exp (-(x * (t * w))) *
        ((t * (1 - w)) ^ r₂ * f (t * (1 - w)) * Real.exp (-(x * (t * (1 - w)))))) =
        t * ((t * w) ^ r₁ * (t * (1 - w)) ^ r₂ * f (t * w) * f (t * (1 - w))) *
          (Real.exp (-(x * (t * w))) * Real.exp (-(x * (t * (1 - w))))) := by ring
    rw [abs_of_pos ht, hmul, hexp]
  refine ⟨h_back_int.congr_fun hcongr (measurableSet_Ioi.prod measurableSet_Ioo), ?_⟩
  have hprod_meas : (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) =
      MeasureTheory.volume.restrict (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [laplaceMoment_def, laplaceMoment_def,
    ← integral_prod_mul (fun u ↦ u ^ r₁ * f u * Real.exp (-(x * u)))
      (fun v ↦ v ^ r₂ * f v * Real.exp (-(x * v))), hprod_meas]
  have h1 : (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, G p) = ∫ y in T₀, g y := by
    erw [← measurePreserving_coordMeasEquiv.setIntegral_preimage_emb
      coordMeasEquiv.measurableEmbedding g T₀, hpreT]
    rfl
  have h_cov_eq : ∫ y in T₀, g y =
      ∫ z in S₀, |(simplexFDeriv z).det| • g (simplexMap z) := by
    dsimp only [T₀]
    rw [← image_simplexMap]
    exact integral_image_eq_integral_abs_det_fderiv_smul volume hS₀_meas
      (fun z _ => (hasFDerivAt_simplexMap z).hasFDerivWithinAt) injOn_simplexMap g
  have h2 : (∫ z in S₀, |(simplexFDeriv z).det| • g (simplexMap z)) =
      ∫ p in Set.Ioi 0 ×ˢ Set.Ioo 0 1,
        |(simplexFDeriv (coordMeasEquiv p)).det| • g (simplexMap (coordMeasEquiv p)) := by
    erw [← measurePreserving_coordMeasEquiv.setIntegral_preimage_emb
      coordMeasEquiv.measurableEmbedding
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ |(simplexFDeriv z).det| • g (simplexMap z)) S₀, hpreS]
  rw [show (∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0,
      (p.1 ^ r₁ * f p.1 * Real.exp (-(x * p.1))) * (p.2 ^ r₂ * f p.2 * Real.exp (-(x * p.2)))) =
      ∫ p in Set.Ioi 0 ×ˢ Set.Ioi 0, G p from rfl, h1, h_cov_eq, h2]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr

/-! ### Section 2: Beta-ratio crossing analysis and `n = 2` base cases -/

private lemma cosh_div_cosh_strictMonoOn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    StrictMonoOn (fun y ↦ Real.cosh (b * y) / Real.cosh (a * y)) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun y ↦ Real.cosh (b * y) / Real.cosh (a * y)) (Set.Ici 0) :=
    (by fun_prop (disch := intro y; exact (Real.cosh_pos _).ne') :
      Continuous fun y ↦ Real.cosh (b * y) / Real.cosh (a * y)).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
  rw [interior_Ici]
  intro y hy
  have hb_deriv : HasDerivAt (fun z ↦ Real.cosh (b * z)) (b * Real.sinh (b * y)) y := by
    have h := (Real.hasDerivAt_cosh (b * y)).comp y ((hasDerivAt_id y).const_mul b)
    rwa [mul_one, mul_comm (Real.sinh (b * y)) b] at h
  have ha_deriv : HasDerivAt (fun z ↦ Real.cosh (a * z)) (a * Real.sinh (a * y)) y := by
    have h := (Real.hasDerivAt_cosh (a * y)).comp y ((hasDerivAt_id y).const_mul a)
    rwa [mul_one, mul_comm (Real.sinh (a * y)) a] at h
  have hdiv : HasDerivAt (fun z ↦ Real.cosh (b * z) / Real.cosh (a * z))
      ((b * Real.sinh (b * y) * Real.cosh (a * y) - Real.cosh (b * y) * (a * Real.sinh (a * y))) /
        Real.cosh (a * y) ^ 2) y := hb_deriv.div ha_deriv (Real.cosh_pos _).ne'
  rw [hdiv.deriv]
  refine div_pos ?_ (sq_pos_of_pos (Real.cosh_pos _))
  have hid : 2 * (b * Real.sinh (b * y) * Real.cosh (a * y) -
      Real.cosh (b * y) * (a * Real.sinh (a * y))) =
      (b - a) * Real.sinh ((b + a) * y) + (b + a) * Real.sinh ((b - a) * y) := by
    rw [show (b + a) * y = b * y + a * y by ring, show (b - a) * y = b * y - a * y by ring,
      Real.sinh_add, Real.sinh_sub]; ring
  have hba_pos : 0 < b + a := by linarith
  linarith [mul_pos (sub_pos.mpr hab) (Real.sinh_pos_iff.mpr (mul_pos hba_pos hy)),
    mul_pos hba_pos (Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr hab) hy))]

private lemma rpow_beta_eq_cosh {m c w : ℝ} (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    2 * (w * (1 - w)) ^ (m - 1) * Real.cosh (c * Real.log (w / (1 - w))) =
      w ^ (m - 1 + c) * (1 - w) ^ (m - 1 - c) +
        w ^ (m - 1 - c) * (1 - w) ^ (m - 1 + c) := by
  have hw0 : 0 < w := hw.1; have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  rw [Real.cosh_eq, Real.exp_neg, mul_comm c, Real.exp_mul,
    Real.exp_log (div_pos hw0 hw1), Real.div_rpow hw0.le hw1.le, Real.mul_rpow hw0.le hw1.le,
    Real.rpow_add hw0 (m - 1) c, Real.rpow_sub hw0 (m - 1) c,
    Real.rpow_add hw1 (m - 1) c, Real.rpow_sub hw1 (m - 1) c]
  have hwc : w ^ c ≠ 0 := (Real.rpow_pos_of_pos hw0 c).ne'
  have h1wc : (1 - w) ^ c ≠ 0 := (Real.rpow_pos_of_pos hw1 c).ne'
  field_simp

private lemma betaKernelDiff_integrable_and_integral_eq_zero
    {αp βp αq βq lam : ℝ} (hαp : 0 < αp) (hβp : 0 < βp) (hαq : 0 < αq) (hβq : 0 < βq)
    (hsum : αp + βp = αq + βq)
    (hlam : lam = (Real.Gamma αp / Real.Gamma αq) * (Real.Gamma βp / Real.Gamma βq)) :
    let g₁ : ℝ → ℝ := fun w ↦ w ^ (αp - 1) * (1 - w) ^ (βp - 1) + w ^ (βp - 1) * (1 - w) ^ (αp - 1)
    let g₂ : ℝ → ℝ := fun w ↦
      lam * (w ^ (αq - 1) * (1 - w) ^ (βq - 1) + w ^ (βq - 1) * (1 - w) ^ (αq - 1))
    MeasureTheory.IntegrableOn (fun w ↦ g₁ w - g₂ w) (Set.Ioo (0 : ℝ) 1) ∧
      ∫ w in Set.Ioo (0 : ℝ) 1, (g₁ w - g₂ w) = 0 := by
  intro g₁ g₂
  have i1 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hαp, hβp⟩
  have i2 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hβp, hαp⟩
  have i3 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hαq, hβq⟩
  have i4 := TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hβq, hαq⟩
  refine ⟨(i1.add i2).sub ((i3.add i4).const_mul lam), ?_⟩
  have hsub_eq : (∫ w in Set.Ioo (0 : ℝ) 1, g₁ w - g₂ w) =
      (∫ w in Set.Ioo (0 : ℝ) 1, g₁ w) - ∫ w in Set.Ioo (0 : ℝ) 1, g₂ w :=
    integral_sub (i1.add i2) ((i3.add i4).const_mul lam)
  have hbeta : ∀ u v : ℝ, 0 < u → 0 < v →
      (∫ w in Set.Ioo (0 : ℝ) 1, w ^ (u - 1) * (1 - w) ^ (v - 1)) =
        ProbabilityTheory.beta u v := fun u v hu hv => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow hu hv
  have hg₁_eq : (∫ w in Set.Ioo (0 : ℝ) 1, g₁ w) = 2 * ProbabilityTheory.beta αp βp := by
    have hadd : (∫ w in Set.Ioo (0 : ℝ) 1, g₁ w) =
        (∫ w in Set.Ioo (0 : ℝ) 1, w ^ (αp - 1) * (1 - w) ^ (βp - 1)) +
          ∫ w in Set.Ioo (0 : ℝ) 1, w ^ (βp - 1) * (1 - w) ^ (αp - 1) := integral_add i1 i2
    rw [hadd, hbeta αp βp hαp hβp, hbeta βp αp hβp hαp, ProbabilityTheory.beta_comm]; ring
  have hg₂_eq : (∫ w in Set.Ioo (0 : ℝ) 1, g₂ w) = 2 * (lam * ProbabilityTheory.beta αq βq) := by
    have hadd : (∫ w in Set.Ioo (0 : ℝ) 1, g₂ w) =
        lam * ((∫ w in Set.Ioo (0 : ℝ) 1, w ^ (αq - 1) * (1 - w) ^ (βq - 1)) +
          ∫ w in Set.Ioo (0 : ℝ) 1, w ^ (βq - 1) * (1 - w) ^ (αq - 1)) := by
      rw [← integral_add i3 i4, ← integral_const_mul]
    rw [hadd, hbeta αq βq hαq hβq, hbeta βq αq hβq hαq, ProbabilityTheory.beta_comm]; ring
  rw [hsub_eq, hg₁_eq, hg₂_eq, hlam, ProbabilityTheory.beta, ProbabilityTheory.beta, hsum]
  have hΓq1 : Real.Gamma αq ≠ 0 := (Real.Gamma_pos_of_pos hαq).ne'
  have hΓq2 : Real.Gamma βq ≠ 0 := (Real.Gamma_pos_of_pos hβq).ne'
  have hΓs : Real.Gamma (αq + βq) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hαq hβq)).ne'
  field_simp; ring

private lemma exists_crossing_betaKernelDiff
    {αp βp αq βq lam : ℝ} (hβq : 0 < βq) (hqp : βq < βp) (hp : βp ≤ αp) (hpq : αp < αq)
    (hsum : αp + βp = αq + βq)
    (hlam : lam = (Real.Gamma αp / Real.Gamma αq) * (Real.Gamma βp / Real.Gamma βq)) :
    let g₁ : ℝ → ℝ := fun w ↦ w ^ (αp - 1) * (1 - w) ^ (βp - 1) + w ^ (βp - 1) * (1 - w) ^ (αp - 1)
    let g₂ : ℝ → ℝ := fun w ↦
      lam * (w ^ (αq - 1) * (1 - w) ^ (βq - 1) + w ^ (βq - 1) * (1 - w) ^ (αq - 1))
    ∃ w₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (∀ w ∈ Set.Ioo 0 w₀, g₁ w - g₂ w < 0) ∧ (g₁ w₀ - g₂ w₀ = 0) ∧
      (∀ w ∈ Set.Ioo w₀ (1 / 2), 0 < g₁ w - g₂ w) ∧ (0 < g₁ (1 / 2) - g₂ (1 / 2)) ∧
      (∀ w ∈ Set.Ioo 0 1, g₁ (1 - w) - g₂ (1 - w) = g₁ w - g₂ w) := by
  intro g₁ g₂
  have hβp := hβq.trans hqp; have hαp := hβp.trans_le hp; have hαq := hαp.trans hpq
  obtain ⟨hdiff_int, hdiff_zero⟩ :=
    betaKernelDiff_integrable_and_integral_eq_zero hαp hβp hαq hβq hsum hlam
  have hlam_pos : 0 < lam := by
    rw [hlam]; exact mul_pos (div_pos (Real.Gamma_pos_of_pos hαp) (Real.Gamma_pos_of_pos hαq))
      (div_pos (Real.Gamma_pos_of_pos hβp) (Real.Gamma_pos_of_pos hβq))
  let m : ℝ := (αp + βp) / 2; let a : ℝ := (αp - βp) / 2; let b : ℝ := (αq - βq) / 2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hp) zero_le_two
  have hab : a < b := by dsimp [a, b]; linarith
  let r : ℝ → ℝ := fun y ↦ lam * (Real.cosh (b * y) / Real.cosh (a * y))
  have hr_even : ∀ y, r (-y) = r y := fun y => by simp [r, mul_neg, Real.cosh_neg]
  have hr_mono : StrictMonoOn r (Set.Ici 0) := fun x hx y hy hxy =>
    mul_lt_mul_of_pos_left (cosh_div_cosh_strictMonoOn ha hab hx hy hxy) hlam_pos
  have hfactor : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      g₁ w - g₂ w = 2 * (w * (1 - w)) ^ (m - 1) * Real.cosh (a * Real.log (w / (1 - w))) *
        (1 - r (Real.log (w / (1 - w)))) := fun w hw => by
    have hg1 : g₁ w = 2 * (w * (1 - w)) ^ (m - 1) * Real.cosh (a * Real.log (w / (1 - w))) := by
      dsimp only [g₁]
      rw [show αp - 1 = m - 1 + a by dsimp [m, a]; ring,
        show βp - 1 = m - 1 - a by dsimp [m, a]; ring, rpow_beta_eq_cosh hw]
    have hg2 : g₂ w = 2 * (w * (1 - w)) ^ (m - 1) * Real.cosh (a * Real.log (w / (1 - w))) *
        r (Real.log (w / (1 - w))) := by
      dsimp only [g₂, r]
      rw [show αq - 1 = m - 1 + b by dsimp [m, b]; linarith,
        show βq - 1 = m - 1 - b by dsimp [m, b]; linarith, ← rpow_beta_eq_cosh hw]
      have hca : Real.cosh (a * Real.log (w / (1 - w))) ≠ 0 := (Real.cosh_pos _).ne'
      field_simp
    rw [hg1, hg2]; ring
  have hpref_pos : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      0 < 2 * (w * (1 - w)) ^ (m - 1) * Real.cosh (a * Real.log (w / (1 - w))) := fun w hw =>
    mul_pos (mul_pos zero_lt_two (Real.rpow_pos_of_pos (mul_pos hw.1 (sub_pos.mpr hw.2)) _))
      (Real.cosh_pos _)
  have hneg_factor : ∀ w ∈ Set.Ioo (0 : ℝ) 1,
      g₂ w - g₁ w = 2 * (w * (1 - w)) ^ (m - 1) * Real.cosh (a * Real.log (w / (1 - w))) *
        (r (Real.log (w / (1 - w))) - 1) := fun w hw => by rw [← neg_sub (g₁ w), hfactor w hw]; ring
  have hr0 : r 0 < 1 := by
    by_contra hge; rw [not_lt] at hge
    have hnonneg :
        0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun w ↦ g₂ w - g₁ w) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      have hry : 1 ≤ r (Real.log (w / (1 - w))) := by
        have habs := hr_mono.monotoneOn (le_rfl : (0 : ℝ) ≤ 0) (abs_nonneg _)
          (abs_nonneg (Real.log (w / (1 - w))))
        rcases le_total 0 (Real.log (w / (1 - w))) with h | h
        · rw [abs_of_nonneg h] at habs; exact hge.trans habs
        · rw [abs_of_nonpos h, hr_even] at habs; exact hge.trans habs
      rw [hneg_factor w hw]; exact mul_nonneg (hpref_pos w hw).le (sub_nonneg.mpr hry)
    have hneg_eq : ∀ w, -(g₁ w - g₂ w) = g₂ w - g₁ w := fun w => by ring
    have hpos_int : 0 < ∫ w in Set.Ioo (0 : ℝ) 1, (g₂ w - g₁ w) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg
        (hdiff_int.neg.congr_fun (fun w _ => hneg_eq w) measurableSet_Ioo)]
      have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
          Function.support (fun w ↦ g₂ w - g₁ w) ∩ Set.Ioo 0 1 := fun w hw => by
        have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
        have hy_neg : Real.log (w / (1 - w)) < 0 := Real.log_neg (div_pos hw.1 (sub_pos.mpr hw01.2))
          ((div_lt_one (sub_pos.mpr hw01.2)).mpr (by linarith [hw.2]))
        have hry : 1 < r (Real.log (w / (1 - w))) := by
          rw [← hr_even]
          exact hge.trans_lt
            (hr_mono (le_rfl : (0 : ℝ) ≤ 0) (neg_pos.mpr hy_neg).le (neg_pos.mpr hy_neg))
        exact ⟨fun h0 => (mul_pos (hpref_pos w hw01) (sub_pos.mpr hry)).ne'
          ((hneg_factor w hw01).symm.trans h0), hw01⟩
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; norm_num
    have hneg_int : (∫ w in Set.Ioo (0 : ℝ) 1, (g₂ w - g₁ w)) =
        - ∫ w in Set.Ioo (0 : ℝ) 1, (g₁ w - g₂ w) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioo fun w _ => (hneg_eq w).symm
    rw [hneg_int, hdiff_zero, neg_zero] at hpos_int; exact lt_irrefl 0 hpos_int
  let Y : ℝ := max 1 ((Real.log (4 / lam) + 1) / (b - a))
  have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hrY : 1 < r Y := by
    have hcb : Real.exp (b * Y) / 2 ≤ Real.cosh (b * Y) := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-(b * Y))]
    have hca : Real.cosh (a * Y) ≤ Real.exp (a * Y) := by
      rw [Real.cosh_eq]; have haY : 0 ≤ a * Y := mul_nonneg ha hY_pos.le
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr haY), Real.one_le_exp haY]
    have hexp_ge : 4 / lam < Real.exp ((b - a) * Y) := by
      rw [← Real.exp_log (div_pos (by norm_num) hlam_pos)]; refine Real.exp_lt_exp.mpr ?_
      have hba : 0 < b - a := sub_pos.mpr hab
      calc Real.log (4 / lam) < Real.log (4 / lam) + 1 := lt_add_one _
        _ = (b - a) * ((Real.log (4 / lam) + 1) / (b - a)) := by field_simp
        _ ≤ (b - a) * Y := mul_le_mul_of_nonneg_left (le_max_right _ _) hba.le
    have hdiv : Real.exp ((b - a) * Y) / 2 ≤ Real.cosh (b * Y) / Real.cosh (a * Y) := by
      rw [sub_mul, Real.exp_sub]
      convert div_le_div₀ (by positivity) hcb (Real.cosh_pos _) hca using 1; ring
    have h1 : 2 < lam * (Real.exp ((b - a) * Y) / 2) := by
      calc (2 : ℝ) = lam * ((4 / lam) / 2) := by field_simp; ring
        _ < lam * (Real.exp ((b - a) * Y) / 2) := by gcongr
    linarith [mul_le_mul_of_nonneg_left hdiv hlam_pos.le]
  have hr_cont : Continuous r := by fun_prop (disch := intro y; exact (Real.cosh_pos _).ne')
  obtain ⟨y₀, hy₀, hry₀⟩ := intermediate_value_Ioo hY_pos.le hr_cont.continuousOn ⟨hr0, hrY⟩
  have hy₀_pos : 0 < y₀ := hy₀.1
  let w₀ : ℝ := (1 + Real.exp y₀)⁻¹
  have hw₀_pos : 0 < w₀ := inv_pos.mpr (by positivity)
  have hexp_gt_one : 1 < Real.exp y₀ := Real.one_lt_exp_iff.mpr hy₀_pos
  have hw₀_lt : w₀ < 1 / 2 := by
    rw [show w₀ = (1 + Real.exp y₀)⁻¹ from rfl, one_div, inv_lt_inv₀ (by positivity) zero_lt_two]
    linarith
  have hw₀_01 : w₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw₀_pos, by linarith⟩
  have hlog_w₀ : Real.log (w₀ / (1 - w₀)) = -y₀ := by
    have h1w₀ : 1 - w₀ = Real.exp y₀ / (1 + Real.exp y₀) := by
      rw [show w₀ = (1 + Real.exp y₀)⁻¹ from rfl]; field_simp; ring
    rw [show w₀ / (1 - w₀) = Real.exp (-y₀) from by
      rw [show w₀ = (1 + Real.exp y₀)⁻¹ from rfl, h1w₀, Real.exp_neg]; field_simp, Real.log_exp]
  refine ⟨w₀, ⟨hw₀_pos, hw₀_lt⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw.1, by linarith [hw.2]⟩
    have hlog_lt : Real.log (w / (1 - w)) < -y₀ := by
      rw [← hlog_w₀]; refine Real.log_lt_log (div_pos hw.1 (sub_pos.mpr hw01.2)) ?_
      rw [div_lt_div_iff₀ (sub_pos.mpr hw01.2) (sub_pos.mpr hw₀_01.2)]; nlinarith [hw.2]
    have hry : 1 < r (Real.log (w / (1 - w))) := by
      rw [← hr_even]; conv_lhs => rw [← hry₀]
      exact hr_mono hy₀_pos.le (by linarith : 0 ≤ -Real.log (w / (1 - w))) (by linarith)
    rw [hfactor w hw01]; exact mul_neg_of_pos_of_neg (hpref_pos w hw01) (sub_neg.mpr hry)
  · rw [hfactor w₀ hw₀_01, hlog_w₀, hr_even, hry₀, sub_self, mul_zero]
  · intro w hw
    have hw01 : w ∈ Set.Ioo (0 : ℝ) 1 := ⟨hw₀_pos.trans hw.1, by linarith [hw.2]⟩
    have hlog_gt : -y₀ < Real.log (w / (1 - w)) := by
      rw [← hlog_w₀]; refine Real.log_lt_log (div_pos hw₀_pos (sub_pos.mpr hw₀_01.2)) ?_
      rw [div_lt_div_iff₀ (sub_pos.mpr hw₀_01.2) (sub_pos.mpr hw01.2)]; nlinarith [hw.1]
    have hlog_le : Real.log (w / (1 - w)) ≤ 0 := Real.log_nonpos
      (div_pos hw01.1 (sub_pos.mpr hw01.2)).le
      ((div_le_one (sub_pos.mpr hw01.2)).mpr (by linarith [hw.2]))
    have hry : r (Real.log (w / (1 - w))) < 1 := by
      rw [← hr_even]; conv_rhs => rw [← hry₀]
      exact hr_mono (neg_nonneg.mpr hlog_le) hy₀_pos.le (by linarith)
    rw [hfactor w hw01]; exact mul_pos (hpref_pos w hw01) (sub_pos.mpr hry)
  · have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hlog_half : Real.log ((1 / 2 : ℝ) / (1 - 1 / 2)) = 0 := by norm_num
    have hp := hpref_pos (1 / 2) hhalf
    rw [hfactor (1 / 2) hhalf, hlog_half]; rw [hlog_half] at hp; exact mul_pos hp (sub_pos.mpr hr0)
  · intro w _; dsimp only [g₁, g₂]; rw [sub_sub_cancel]; ring

private lemma convex_comb_simplex {t w₁ w₂ : ℝ}
    (hw₂ : w₂ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hlt : w₁ < w₂) :
    ∃ μ : ℝ, 0 < μ ∧ 0 < 1 - μ ∧
      μ * (t * w₁) + (1 - μ) * (t * (1 - w₁)) = t * w₂ ∧
      (1 - μ) * (t * w₁) + μ * (t * (1 - w₁)) = t * (1 - w₂) := by
  have hden : 0 < 1 - 2 * w₁ := by linarith [hw₂.2, hlt]
  refine ⟨(1 - w₁ - w₂) / (1 - 2 * w₁), div_pos (by linarith [hw₂.2, hlt]) hden, ?_, ?_, ?_⟩
  · rw [one_sub_div hden.ne', show 1 - 2 * w₁ - (1 - w₁ - w₂) = w₂ - w₁ by ring]
    exact div_pos (by linarith) hden
  · rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hden.ne']; ring
  · rw [one_sub_div hden.ne', div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
      div_eq_iff hden.ne']; ring

private lemma mul_comp_sub_monotoneOn_of_logConcaveOnIoi {h : ℝ → ℝ}
    (hh : Convex.LogConcaveOn (Set.Ioi 0) h) {t : ℝ} (ht : 0 < t) :
    MonotoneOn (fun w ↦ h (t * w) * h (t * (1 - w))) (Set.Ioc 0 (1 / 2)) := by
  intro w₁ hw₁ w₂ hw₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  obtain ⟨μ, hμ, h1μ, hcomb1, hcomb2⟩ := convex_comb_simplex (t := t) hw₂ hlt
  have m1 := mul_pos ht hw₁.1; have m2 := mul_pos ht (by linarith [hw₁.2] : 0 < 1 - w₁)
  have n1 := mul_pos ht hw₂.1; have n2 := mul_pos ht (by linarith [hw₂.2] : 0 < 1 - w₂)
  have c1 := hh.concaveOn_log.2 m1 m2 hμ.le h1μ.le (by ring : μ + (1 - μ) = 1)
  have c2 := hh.concaveOn_log.2 m1 m2 h1μ.le hμ.le (by ring : (1 - μ) + μ = 1)
  dsimp only at c1 c2; simp only [smul_eq_mul] at c1 c2; rw [hcomb1] at c1; rw [hcomb2] at c2
  have hsum : Real.log (h (t * w₁)) + Real.log (h (t * (1 - w₁))) ≤
      Real.log (h (t * w₂)) + Real.log (h (t * (1 - w₂))) := by linarith
  rw [← Real.log_mul (hh.pos m1).ne' (hh.pos m2).ne',
    ← Real.log_mul (hh.pos n1).ne' (hh.pos n2).ne'] at hsum
  exact (Real.log_le_log_iff (mul_pos (hh.pos m1) (hh.pos m2))
    (mul_pos (hh.pos n1) (hh.pos n2))).mp hsum

private lemma mul_comp_sub_strictMonoOn_of_strictLogConcaveOnIoi {h : ℝ → ℝ}
    (hh : StrictLogConcaveOnIoi h) {t : ℝ} (ht : 0 < t) :
    StrictMonoOn (fun w ↦ h (t * w) * h (t * (1 - w))) (Set.Ioc 0 (1 / 2)) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  obtain ⟨μ, hμ, h1μ, hcomb1, hcomb2⟩ := convex_comb_simplex (t := t) hw₂ hlt
  have m1 := mul_pos ht hw₁.1; have m2 := mul_pos ht (by linarith [hw₁.2] : 0 < 1 - w₁)
  have n1 := mul_pos ht hw₂.1; have n2 := mul_pos ht (by linarith [hw₂.2] : 0 < 1 - w₂)
  have hne : t * w₁ ≠ t * (1 - w₁) := fun heq => by
    have : w₁ = 1 - w₁ := mul_left_cancel₀ ht.ne' heq; linarith [hw₁.2, hw₂.2]
  have c1 := hh.2.2 m1 m2 hne hμ h1μ (by ring : μ + (1 - μ) = 1)
  have c2 := hh.2.2 m1 m2 hne h1μ hμ (by ring : (1 - μ) + μ = 1)
  dsimp only at c1 c2; simp only [smul_eq_mul] at c1 c2; rw [hcomb1] at c1; rw [hcomb2] at c2
  have hsum : Real.log (h (t * w₁)) + Real.log (h (t * (1 - w₁))) <
      Real.log (h (t * w₂)) + Real.log (h (t * (1 - w₂))) := by linarith
  rw [← Real.log_mul (hh.pos m1).ne' (hh.pos m2).ne',
    ← Real.log_mul (hh.pos n1).ne' (hh.pos n2).ne'] at hsum
  exact (Real.log_lt_log_iff (mul_pos (hh.pos m1) (hh.pos m2))
    (mul_pos (hh.pos n1) (hh.pos n2))).mp hsum

private lemma mul_comp_sub_antitoneOn_of_logConvexOnIoi {h : ℝ → ℝ}
    (hpos : ∀ t > 0, 0 < h t) (hh : Convex.LogConvexOn (Set.Ioi 0) h) {t : ℝ} (ht : 0 < t) :
    AntitoneOn (fun w ↦ h (t * w) * h (t * (1 - w))) (Set.Ioc 0 (1 / 2)) := by
  intro w₁ hw₁ w₂ hw₂ hle
  have hm := mul_comp_sub_monotoneOn_of_logConcaveOnIoi (hh.logConcaveOn_inv hpos) ht hw₁ hw₂ hle
  simp only [← mul_inv] at hm
  have h1 : 0 < h (t * w₁) * h (t * (1 - w₁)) :=
    mul_pos (hpos _ (mul_pos ht hw₁.1)) (hpos _ (mul_pos ht (by linarith [hw₁.2])))
  have h2 : 0 < h (t * w₂) * h (t * (1 - w₂)) :=
    mul_pos (hpos _ (mul_pos ht hw₂.1)) (hpos _ (mul_pos ht (by linarith [hw₂.2])))
  exact (inv_le_inv₀ h1 h2).mp hm

private lemma mul_comp_sub_strictAntiOn_of_strictLogConvexOnIoi {h : ℝ → ℝ}
    (hh : StrictLogConvexOnIoi h) {t : ℝ} (ht : 0 < t) :
    StrictAntiOn (fun w ↦ h (t * w) * h (t * (1 - w))) (Set.Ioc 0 (1 / 2)) := by
  have hneg : StrictConcaveOn ℝ (Set.Ioi 0) (fun t ↦ -Real.log (h t)) := hh.2.neg
  have hinv : StrictLogConcaveOnIoi (fun u ↦ (h u)⁻¹) :=
    ⟨fun u hu => inv_pos.mpr (hh.pos hu), by simpa only [Real.log_inv] using hneg⟩
  intro w₁ hw₁ w₂ hw₂ hlt
  have hm := mul_comp_sub_strictMonoOn_of_strictLogConcaveOnIoi hinv ht hw₁ hw₂ hlt
  simp only [← mul_inv] at hm
  have h1 : 0 < h (t * w₁) * h (t * (1 - w₁)) :=
    mul_pos (hh.pos (mul_pos ht hw₁.1)) (hh.pos (mul_pos ht (by linarith [hw₁.2])))
  have h2 : 0 < h (t * w₂) * h (t * (1 - w₂)) :=
    mul_pos (hh.pos (mul_pos ht hw₂.1)) (hh.pos (mul_pos ht (by linarith [hw₂.2])))
  exact (inv_lt_inv₀ h1 h2).mp hm

private lemma integrableOn_Ioo_rpow_mul_comp_mul {f : ℝ → ℝ} {r t : ℝ} (ht : 0 < t)
    (hint : MeasureTheory.IntegrableOn
      (fun u ↦ u ^ r * f u * Real.exp (-(t⁻¹ * u))) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn (fun w ↦ w ^ r * f (t * w)) (Set.Ioo (0 : ℝ) 1) := by
  have himg : (fun w ↦ t * w) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo 0 t := by
    ext u; exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨mul_pos ht hw.1, by nlinarith [hw.2]⟩,
      fun hu => ⟨u / t, ⟨div_pos hu.1 ht, (div_lt_one ht).mpr hu.2⟩, mul_div_cancel₀ u ht.ne'⟩⟩
  have hderiv : ∀ w ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt (fun w ↦ t * w) t (Set.Ioo 0 1) w :=
    fun w _ => by simpa using ((hasDerivAt_id w).const_mul t).hasDerivWithinAt
  have hpull : MeasureTheory.IntegrableOn
      (fun w ↦ |t| • ((t * w) ^ r * f (t * w) * Real.exp (-(t⁻¹ * (t * w)))))
      (Set.Ioo (0 : ℝ) 1) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
      (mul_right_injective₀ ht.ne').injOn
      (fun u ↦ u ^ r * f u * Real.exp (-(t⁻¹ * u)))).mp (himg ▸ hint.mono_set Ioo_subset_Ioi_self)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun w : ℝ ↦ (t ^ (r + 1))⁻¹ * Real.exp w).continuousOn
  have hmul : MeasureTheory.IntegrableOn
      (fun w ↦ ((t ^ (r + 1))⁻¹ * Real.exp w) *
        (|t| • ((t * w) ^ r * f (t * w) * Real.exp (-(t⁻¹ * (t * w)))))) (Set.Ioo (0 : ℝ) 1) :=
    hpull.bdd_mul
      (by fun_prop : Continuous fun w : ℝ ↦ (t ^ (r + 1))⁻¹ * Real.exp w).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => hC w (Ioo_subset_Icc_self hw))
  refine hmul.congr_fun (fun w hw => ?_) measurableSet_Ioo
  have hexp : Real.exp (-(t⁻¹ * (t * w))) = (Real.exp w)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; field_simp
  have htr : t ^ (r + 1) = t * t ^ r := by rw [Real.rpow_add ht, Real.rpow_one, mul_comm]
  have h1 : (t * t ^ r)⁻¹ * (t * t ^ r) = 1 :=
    inv_mul_cancel₀ (mul_pos ht (Real.rpow_pos_of_pos ht r)).ne'
  have h2 : Real.exp w * (Real.exp w)⁻¹ = 1 := mul_inv_cancel₀ (Real.exp_ne_zero w)
  simp only [smul_eq_mul, abs_of_pos ht]; rw [Real.mul_rpow ht.le hw.1.le, hexp, htr]
  calc (t * t ^ r)⁻¹ * Real.exp w * (t * (t ^ r * w ^ r * f (t * w) * (Real.exp w)⁻¹))
      = ((t * t ^ r)⁻¹ * (t * t ^ r)) * (Real.exp w * (Real.exp w)⁻¹) * (w ^ r * f (t * w)) := by
        ring
    _ = w ^ r * f (t * w) := by rw [h1, h2, one_mul, one_mul]

private lemma integrableOn_Ioc_half_betaKernel_mul {f : ℝ → ℝ} {r₁ r₂ theta t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn (fun u ↦ u ^ theta * f u) (Set.Ioi 0))
    (hr₁ : MeasureTheory.IntegrableOn
      (fun u ↦ u ^ r₁ * f u * Real.exp (-(t⁻¹ * u))) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn
      (fun w ↦ w ^ (r₁ - theta) * (1 - w) ^ (r₂ - theta) *
        ((t * w) ^ theta * f (t * w) * ((t * (1 - w)) ^ theta * f (t * (1 - w)))))
      (Set.Ioc 0 (1 / 2)) := by
  let B₁ : ℝ → ℝ :=
    fun w ↦ t ^ theta * (1 - w) ^ (r₂ - theta) * ((t * (1 - w)) ^ theta * f (t * (1 - w)))
  have hB₁_cont : ContinuousOn B₁ (Set.Icc 0 (1 / 2)) :=
    (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const (by fun_prop) fun w hw => Or.inl (by linarith [hw.2]))).mul
      (hc.comp (by fun_prop) fun w hw => mul_pos ht (by linarith [hw.2]))
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hB₁_cont
  have hprod₁ : MeasureTheory.IntegrableOn
      (fun w ↦ B₁ w * (w ^ r₁ * f (t * w))) (Set.Ioc 0 (1 / 2)) :=
    ((integrableOn_Ioo_rpow_mul_comp_mul ht hr₁).mono_set
      (Ioc_subset_Ioo_right (by norm_num))).bdd_mul
      ((hB₁_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun w hw => hC₁ w (Ioc_subset_Icc_self hw))
  refine hprod₁.congr_fun (fun w hw => ?_) measurableSet_Ioc
  dsimp only [B₁]
  rw [Real.mul_rpow ht.le hw.1.le,
    show w ^ r₁ = w ^ (r₁ - theta) * w ^ theta from by rw [← Real.rpow_add hw.1, sub_add_cancel]]
  ring

private lemma integrableOn_Ioo_betaKernel_mul {f : ℝ → ℝ} {r₁ r₂ theta t : ℝ} (ht : 0 < t)
    (hc : ContinuousOn (fun u ↦ u ^ theta * f u) (Set.Ioi 0))
    (hr₁ : MeasureTheory.IntegrableOn (fun u ↦ u ^ r₁ * f u * Real.exp (-(t⁻¹ * u))) (Set.Ioi 0))
    (hr₂ : MeasureTheory.IntegrableOn (fun u ↦ u ^ r₂ * f u * Real.exp (-(t⁻¹ * u))) (Set.Ioi 0)) :
    MeasureTheory.IntegrableOn
      (fun w ↦ w ^ (r₁ - theta) * (1 - w) ^ (r₂ - theta) *
        ((t * w) ^ theta * f (t * w) * ((t * (1 - w)) ^ theta * f (t * (1 - w)))))
      (Set.Ioo (0 : ℝ) 1) := by
  have hleft := integrableOn_Ioc_half_betaKernel_mul (r₂ := r₂) ht hc hr₁
  have hswap := integrableOn_Ioc_half_betaKernel_mul (r₂ := r₁) ht hc hr₂
  have himg : (fun w : ℝ ↦ 1 - w) '' Set.Ioc (0 : ℝ) (1 / 2) = Set.Ico (1 / 2) 1 := by
    ext u; exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨by linarith [hw.2], sub_lt_self 1 hw.1⟩,
      fun hu => ⟨1 - u, ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩, sub_sub_cancel 1 u⟩⟩
  have hderiv : ∀ w ∈ Set.Ioc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun w : ℝ ↦ 1 - w) (-1) (Set.Ioc 0 (1 / 2)) w := fun w _ =>
    ((hasDerivAt_id w).const_sub 1).hasDerivWithinAt
  have hright_pull : MeasureTheory.IntegrableOn
      (fun u ↦ (1 - u) ^ (r₂ - theta) * u ^ (r₁ - theta) *
        ((t * (1 - u)) ^ theta * f (t * (1 - u)) * ((t * u) ^ theta * f (t * u))))
      (Set.Ico (1 / 2) 1) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hderiv
      sub_right_injective.injOn]
    simpa [abs_neg, abs_one, one_smul, sub_sub_cancel] using hswap
  exact (hleft.union (hright_pull.congr_fun (fun u _ => by ring) measurableSet_Ico)).mono_set
    fun w hw => (le_or_gt w (1 / 2)).elim (fun h => Or.inl ⟨hw.1, h⟩) (fun h => Or.inr ⟨h.le, hw.2⟩)

private lemma pairKernel_theta_eq {f : ℝ → ℝ} {r₁ r₂ theta s t w : ℝ}
    (ht : 0 < t) (hw : w ∈ Set.Ioo (0 : ℝ) 1) (hs : s = r₁ + r₂ - 2 * theta + 2) :
    pairKernel f r₁ r₂ (t, w) =
      t ^ (s - 1) * (w ^ (r₁ - theta) * (1 - w) ^ (r₂ - theta) *
        ((t * w) ^ theta * f (t * w) * ((t * (1 - w)) ^ theta * f (t * (1 - w))))) := by
  have hw0 : 0 < w := hw.1; have hw1 : 0 < 1 - w := sub_pos.mpr hw.2
  dsimp only [pairKernel]
  rw [show (t * w) ^ r₁ = (t * w) ^ (r₁ - theta) * (t * w) ^ theta
      from by rw [← Real.rpow_add (mul_pos ht hw0), sub_add_cancel],
    show (t * (1 - w)) ^ r₂ = (t * (1 - w)) ^ (r₂ - theta) * (t * (1 - w)) ^ theta
      from by rw [← Real.rpow_add (mul_pos ht hw1), sub_add_cancel],
    Real.mul_rpow ht.le hw0.le, Real.mul_rpow ht.le hw1.le]
  have ht_pow : t * (t ^ (r₁ - theta) * t ^ (r₂ - theta)) = t ^ (s - 1) := by
    conv_lhs => arg 1; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; linarith
  rw [← ht_pow]; ring

private noncomputable def pairKernelCombo2D
    (f : ℝ → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c : ℝ) (r : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (pairKernel f a₁ b₁ r + pairKernel f a₂ b₂ r -
    c * pairKernel f a₃ b₃ r - c * pairKernel f a₄ b₄ r)

private noncomputable def pairKernelCombo
    (f : ℝ → ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c t : ℝ) : ℝ :=
  ∫ w in Set.Ioo (0 : ℝ) 1, pairKernelCombo2D f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c (t, w)

private lemma setIntegral_combo4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (c : ℝ)
    (h₁ : IntegrableOn f₁ s μ) (h₂ : IntegrableOn f₂ s μ)
    (h₃ : IntegrableOn f₃ s μ) (h₄ : IntegrableOn f₄ s μ) :
    (1 / 2 : ℝ) * ((∫ x in s, f₁ x ∂μ) + (∫ x in s, f₂ x ∂μ) -
      c * (∫ x in s, f₃ x ∂μ) - c * (∫ x in s, f₄ x ∂μ)) =
    ∫ x in s, (1 / 2 : ℝ) * (f₁ x + f₂ x - c * f₃ x - c * f₄ x) ∂μ := by
  have s1 := integral_add h₁ h₂
  have s2 := integral_sub (h₁.add h₂) (h₃.const_mul c)
  have s3 := integral_sub ((h₁.add h₂).sub (h₃.const_mul c)) (h₄.const_mul c)
  rw [integral_const_mul]; dsimp only [Pi.add_apply, Pi.sub_apply] at s1 s2 s3
  rw [s3, s2, s1, integral_const_mul, integral_const_mul]

private lemma pairKernelCombo_props {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c : ℝ)
    (ha₁ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ a₁ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (hb₁ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ b₁ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (ha₂ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ a₂ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (hb₂ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ b₂ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (ha₃ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ a₃ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (hb₃ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ b₃ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (ha₄ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ a₄ * f u * Real.exp (-(x * u))) (Set.Ioi 0))
    (hb₄ : ∀ x > 0,
      MeasureTheory.IntegrableOn (fun u ↦ u ^ b₄ * f u * Real.exp (-(x * u))) (Set.Ioi 0)) :
    (∀ x > 0, MeasureTheory.IntegrableOn
        (fun r : ℝ × ℝ ↦ pairKernelCombo2D f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c r * Real.exp (-(x * r.1)))
        (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) ∧
      MeasureTheory.AEStronglyMeasurable (pairKernelCombo f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) ∧
      (∀ x > 0, MeasureTheory.IntegrableOn
        (fun t ↦ pairKernelCombo f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c t * Real.exp (-(x * t))) (Set.Ioi 0)) ∧
      (∀ x > 0, (1 / 2 : ℝ) * (laplaceMoment f a₁ x * laplaceMoment f b₁ x +
          laplaceMoment f a₂ x * laplaceMoment f b₂ x -
          c * (laplaceMoment f a₃ x * laplaceMoment f b₃ x) -
          c * (laplaceMoment f a₄ x * laplaceMoment f b₄ x)) =
        ∫ t in Set.Ioi 0,
          pairKernelCombo f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c t * Real.exp (-(x * t))) := by
  have hH_int : ∀ x > 0, MeasureTheory.IntegrableOn
      (fun r : ℝ × ℝ ↦ pairKernelCombo2D f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c r * Real.exp (-(x * r.1)))
      (Set.Ioi 0 ×ˢ Set.Ioo 0 1) := fun x hx => by
    obtain ⟨i1, _⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₁ x hx) (hb₁ x hx)
    obtain ⟨i2, _⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₂ x hx) (hb₂ x hx)
    obtain ⟨i3, _⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₃ x hx) (hb₃ x hx)
    obtain ⟨i4, _⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₄ x hx) (hb₄ x hx)
    exact MeasureTheory.IntegrableOn.congr_fun
      ((((i1.add i2).sub (i3.const_mul c)).sub (i4.const_mul c)).const_mul (1 / 2 : ℝ))
      (fun r _ => by simp only [pairKernelCombo2D, Pi.add_apply, Pi.sub_apply]; ring)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  have hprod_of : ∀ x > 0, Integrable
      (fun r : ℝ × ℝ ↦ pairKernelCombo2D f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c r * Real.exp (-(x * r.1)))
      ((MeasureTheory.volume.restrict (Set.Ioi 0)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 1))) := fun x hx => by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hH_int x hx
  have hK_int : ∀ x > 0, MeasureTheory.IntegrableOn
      (fun t ↦ pairKernelCombo f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c t * Real.exp (-(x * t))) (Set.Ioi 0) :=
    fun x hx => MeasureTheory.IntegrableOn.congr_fun (hprod_of x hx).integral_prod_left
      (fun t _ => by dsimp only [pairKernelCombo]; rw [integral_mul_const]) measurableSet_Ioi
  have hK_meas : MeasureTheory.AEStronglyMeasurable (pairKernelCombo f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c)
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
    refine ((hK_int 1 zero_lt_one).aestronglyMeasurable.mul
      Real.continuous_exp.aestronglyMeasurable).congr ?_
    filter_upwards with t; simp only [Pi.mul_apply, one_mul]
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨hH_int, hK_meas, hK_int, fun x hx => ?_⟩
  obtain ⟨i1, e1⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₁ x hx) (hb₁ x hx)
  obtain ⟨i2, e2⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₂ x hx) (hb₂ x hx)
  obtain ⟨i3, e3⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₃ x hx) (hb₃ x hx)
  obtain ⟨i4, e4⟩ := pairKernel_mul_exp_integrable_and_integral hf_meas (ha₄ x hx) (hb₄ x hx)
  have hfub : (∫ r in Set.Ioi 0 ×ˢ Set.Ioo 0 1,
        pairKernelCombo2D f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c r * Real.exp (-(x * r.1))) =
      ∫ t in Set.Ioi 0, pairKernelCombo f a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ c t * Real.exp (-(x * t)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ (hprod_of x hx)]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by
      simp only [pairKernelCombo, integral_mul_const]
  rw [← hfub, e1, e2, e3, e4, setIntegral_combo4 c i1 i2 i3 i4]
  exact setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    fun ⟨t, w⟩ _ => by simp only [pairKernelCombo2D]; ring

private noncomputable def thetaDiffG1 (p : Fin 2 → ℝ) (theta w : ℝ) : ℝ :=
  w ^ (p 0 - theta) * (1 - w) ^ (p 1 - theta) + w ^ (p 1 - theta) * (1 - w) ^ (p 0 - theta)

private noncomputable def thetaDiffG2 (p q : Fin 2 → ℝ) (theta w : ℝ) : ℝ :=
  lambdaTheta p q theta *
    (w ^ (q 0 - theta) * (1 - w) ^ (q 1 - theta) + w ^ (q 1 - theta) * (1 - w) ^ (q 0 - theta))

private noncomputable def thetaDiffSlice (f : ℝ → ℝ) (theta t w : ℝ) : ℝ :=
  (t * w) ^ theta * f (t * w) * ((t * (1 - w)) ^ theta * f (t * (1 - w)))

private lemma thetaDiffSlice_symm (f : ℝ → ℝ) (theta t w : ℝ) :
    thetaDiffSlice f theta t (1 - w) = thetaDiffSlice f theta t w := by
  simp only [thetaDiffSlice, sub_sub_cancel]; ring

private noncomputable def thetaDiffKernel (f : ℝ → ℝ) (p q : Fin 2 → ℝ) (theta t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * t ^ (p 0 + p 1 - 2 * theta + 1) *
    ∫ w in Set.Ioo (0 : ℝ) 1,
      (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) * thetaDiffSlice f theta t w

private lemma thetaDiffKernel_props {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hne : p ≠ q)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {theta : ℝ} (htheta : theta < 1 + q 1)
    (hc : ContinuousOn (fun t ↦ t ^ theta * f t) (Set.Ioi 0)) :
    ∃ w₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      MeasureTheory.AEStronglyMeasurable (thetaDiffKernel f p q theta)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) ∧
      (∀ x > 0, MeasureTheory.IntegrableOn
        (fun t ↦ thetaDiffKernel f p q theta t * Real.exp (-(x * t))) (Set.Ioi 0)) ∧
      (∀ x > 0, mathcalD f p q (lambdaTheta p q theta) x =
        ∫ t in Set.Ioi 0, thetaDiffKernel f p q theta t * Real.exp (-(x * t))) ∧
      (∀ t > 0, MeasureTheory.IntegrableOn
        (fun w ↦ (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) *
          (thetaDiffSlice f theta t w - thetaDiffSlice f theta t w₀)) (Set.Ioo (0 : ℝ) 1)) ∧
      (∀ t > 0, (∫ w in Set.Ioo (0 : ℝ) 1,
          (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) * thetaDiffSlice f theta t w) =
        ∫ w in Set.Ioo (0 : ℝ) 1,
          (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) *
            (thetaDiffSlice f theta t w - thetaDiffSlice f theta t w₀)) ∧
      (∀ w ∈ Set.Ioo 0 w₀, thetaDiffG1 p theta w - thetaDiffG2 p q theta w < 0) ∧
      (thetaDiffG1 p theta w₀ - thetaDiffG2 p q theta w₀ = 0) ∧
      (∀ w ∈ Set.Ioo w₀ (1 / 2), 0 < thetaDiffG1 p theta w - thetaDiffG2 p q theta w) ∧
      (0 < thetaDiffG1 p theta (1 / 2) - thetaDiffG2 p q theta (1 / 2)) ∧
      (∀ w ∈ Set.Ioo (0 : ℝ) 1,
        thetaDiffG1 p theta (1 - w) - thetaDiffG2 p q theta (1 - w) =
          thetaDiffG1 p theta w - thetaDiffG2 p q theta w) := by
  have hp0_ne : p 0 ≠ q 0 := fun h0 => hne (by
    ext j; fin_cases j
    · exact h0
    · change p 1 = q 1; linarith [hpq.2.2.2])
  set αp := p 0 - theta + 1; set βp := p 1 - theta + 1
  set αq := q 0 - theta + 1; set βq := q 1 - theta + 1; set lam := lambdaTheta p q theta
  have hβq_pos : 0 < βq := by dsimp [βq]; linarith
  have hqp : βq < βp := by dsimp [βq, βp]; linarith [lt_of_le_of_ne hpq.1 hp0_ne, hpq.2.2.2]
  have hp : βp ≤ αp := by dsimp [βp, αp]; linarith [hpq.2.1]
  have hpq_lt : αp < αq := by dsimp [αp, αq]; linarith [lt_of_le_of_ne hpq.1 hp0_ne]
  have hsum : αp + βp = αq + βq := by dsimp [αp, βp, αq, βq]; linarith [hpq.2.2.2]
  have hlam_eq : lam = (Real.Gamma αp / Real.Gamma αq) * (Real.Gamma βp / Real.Gamma βq) := by
    rw [show lam = lambdaTheta p q theta from rfl, lambdaTheta_def, Fin.prod_univ_two]
  obtain ⟨w₀, hw₀, hneg_w, hzero_w, hpos_w, hhalf_w, hsym_w⟩ :=
    exists_crossing_betaKernelDiff hβq_pos hqp hp hpq_lt hsum hlam_eq
  obtain ⟨hdiff_int, hdiff_zero⟩ :=
    betaKernelDiff_integrable_and_integral_eq_zero (hβq_pos.trans hqp |>.trans_le hp)
      (hβq_pos.trans hqp) (hβq_pos.trans hqp |>.trans_le hp |>.trans hpq_lt) hβq_pos hsum hlam_eq
  have hg1_eq : ∀ w, thetaDiffG1 p theta w =
      w ^ (αp - 1) * (1 - w) ^ (βp - 1) + w ^ (βp - 1) * (1 - w) ^ (αp - 1) := fun w => by
    simp only [thetaDiffG1, αp, βp, add_sub_cancel_right]
  have hg2_eq : ∀ w, thetaDiffG2 p q theta w =
      lam * (w ^ (αq - 1) * (1 - w) ^ (βq - 1) + w ^ (βq - 1) * (1 - w) ^ (αq - 1)) := fun w => by
    simp only [thetaDiffG2, lam, αq, βq, add_sub_cancel_right]
  obtain ⟨_, hK₀_meas, hK₀_int, hK₀_eq⟩ := pairKernelCombo_props hf_meas
    (p 0) (p 1) (p 1) (p 0) (q 0) (q 1) (q 1) (q 0) lam
    (hp_int 0) (hp_int 1) (hp_int 1) (hp_int 0) (hq_int 0) (hq_int 1) (hq_int 1) (hq_int 0)
  have hK_eq_on : Set.EqOn (thetaDiffKernel f p q theta)
      (pairKernelCombo f (p 0) (p 1) (p 1) (p 0) (q 0) (q 1) (q 1) (q 0) lam) (Set.Ioi 0) := by
    intro t (ht : 0 < t)
    dsimp only [thetaDiffKernel, pairKernelCombo, pairKernelCombo2D]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
    set s := p 0 + p 1 - 2 * theta + 2
    have e1 := pairKernel_theta_eq (f := f) (r₁ := p 0) (r₂ := p 1) (theta := theta) (s := s)
      ht hw (by ring)
    have e2 := pairKernel_theta_eq (f := f) (r₁ := p 1) (r₂ := p 0) (theta := theta) (s := s)
      ht hw (by ring)
    have e3 := pairKernel_theta_eq (f := f) (r₁ := q 0) (r₂ := q 1) (theta := theta) (s := s)
      ht hw (by dsimp [s]; linarith [hpq.2.2.2])
    have e4 := pairKernel_theta_eq (f := f) (r₁ := q 1) (r₂ := q 0) (theta := theta) (s := s)
      ht hw (by dsimp [s]; linarith [hpq.2.2.2])
    have hs1 : s - 1 = p 0 + p 1 - 2 * theta + 1 := by dsimp [s]; ring
    dsimp only [thetaDiffG1, thetaDiffG2, thetaDiffSlice, lam]
    rw [e1, e2, e3, e4, hs1]
    set A := t ^ (p 0 + p 1 - 2 * theta + 1)
    set B := (t * w) ^ theta * f (t * w) * ((t * (1 - w)) ^ theta * f (t * (1 - w)))
    ring
  have hK_int : ∀ x > 0, MeasureTheory.IntegrableOn
      (fun t ↦ thetaDiffKernel f p q theta t * Real.exp (-(x * t))) (Set.Ioi 0) := fun x hx =>
    (hK₀_int x hx).congr_fun (fun t ht => by rw [hK_eq_on ht]) measurableSet_Ioi
  have hK_eq : ∀ x > 0, mathcalD f p q (lambdaTheta p q theta) x =
      ∫ t in Set.Ioi 0, thetaDiffKernel f p q theta t * Real.exp (-(x * t)) := by
    intro x hx
    have hD : mathcalD f p q (lambdaTheta p q theta) x =
        (1 / 2 : ℝ) * (laplaceMoment f (p 0) x * laplaceMoment f (p 1) x +
          laplaceMoment f (p 1) x * laplaceMoment f (p 0) x -
          lam * (laplaceMoment f (q 0) x * laplaceMoment f (q 1) x) -
          lam * (laplaceMoment f (q 1) x * laplaceMoment f (q 0) x)) := by
      rw [mathcalD_def, Fin.prod_univ_two, Fin.prod_univ_two]
      change laplaceMoment f (p 0) x * laplaceMoment f (p 1) x -
        lam * (laplaceMoment f (q 0) x * laplaceMoment f (q 1) x) = _
      ring
    rw [hD, hK₀_eq x hx]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht => by rw [hK_eq_on ht]
  have hprod_int_all : ∀ t > 0, MeasureTheory.IntegrableOn
      (fun w ↦ (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) * thetaDiffSlice f theta t w)
      (Set.Ioo (0 : ℝ) 1) := fun t ht => by
    have hi_p01 := integrableOn_Ioo_betaKernel_mul (r₁ := p 0) (r₂ := p 1) ht hc
      (hp_int 0 t⁻¹ (inv_pos.mpr ht)) (hp_int 1 t⁻¹ (inv_pos.mpr ht))
    have hi_p10 := integrableOn_Ioo_betaKernel_mul (r₁ := p 1) (r₂ := p 0) ht hc
      (hp_int 1 t⁻¹ (inv_pos.mpr ht)) (hp_int 0 t⁻¹ (inv_pos.mpr ht))
    have hi_q01 := integrableOn_Ioo_betaKernel_mul (r₁ := q 0) (r₂ := q 1) ht hc
      (hq_int 0 t⁻¹ (inv_pos.mpr ht)) (hq_int 1 t⁻¹ (inv_pos.mpr ht))
    have hi_q10 := integrableOn_Ioo_betaKernel_mul (r₁ := q 1) (r₂ := q 0) ht hc
      (hq_int 1 t⁻¹ (inv_pos.mpr ht)) (hq_int 0 t⁻¹ (inv_pos.mpr ht))
    have hg₁ : MeasureTheory.IntegrableOn
        (fun w ↦ thetaDiffG1 p theta w * thetaDiffSlice f theta t w) (Set.Ioo (0 : ℝ) 1) :=
      (hi_p01.add hi_p10).congr_fun
        (fun w _ => by dsimp [thetaDiffG1, thetaDiffSlice]; ring) measurableSet_Ioo
    have hg₂_0 : MeasureTheory.IntegrableOn
        (fun w ↦ lam * ((w ^ (q 0 - theta) * (1 - w) ^ (q 1 - theta) * thetaDiffSlice f theta t w) +
          (w ^ (q 1 - theta) * (1 - w) ^ (q 0 - theta) * thetaDiffSlice f theta t w)))
        (Set.Ioo (0 : ℝ) 1) := (hi_q01.add hi_q10).const_mul lam
    have hg₂ : MeasureTheory.IntegrableOn
        (fun w ↦ thetaDiffG2 p q theta w * thetaDiffSlice f theta t w) (Set.Ioo (0 : ℝ) 1) :=
      hg₂_0.congr_fun
        (fun w _ => by dsimp [thetaDiffG2, thetaDiffSlice, lam]; ring) measurableSet_Ioo
    exact (hg₁.sub hg₂).congr_fun
      (fun w _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
  have hdiff_int' : MeasureTheory.IntegrableOn
      (fun w ↦ thetaDiffG1 p theta w - thetaDiffG2 p q theta w) (Set.Ioo (0 : ℝ) 1) :=
    hdiff_int.congr_fun (fun w _ => by rw [hg1_eq, hg2_eq]) measurableSet_Ioo
  have hdiff_zero' :
      (∫ w in Set.Ioo (0 : ℝ) 1, thetaDiffG1 p theta w - thetaDiffG2 p q theta w) = 0 := by
    conv_rhs => rw [← hdiff_zero]
    exact setIntegral_congr_fun measurableSet_Ioo fun w _ => by rw [hg1_eq, hg2_eq]
  refine ⟨w₀, hw₀,
    hK₀_meas.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (hK_eq_on ht).symm),
    hK_int, hK_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ((hprod_int_all t ht).sub (hdiff_int'.mul_const (thetaDiffSlice f theta t w₀))).congr_fun
      (fun w _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioo
  · intro t ht
    have h0 : (∫ w in Set.Ioo (0 : ℝ) 1,
        (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) * thetaDiffSlice f theta t w₀) = 0 := by
      rw [integral_mul_const, hdiff_zero', zero_mul]
    have hsub := integral_sub (hprod_int_all t ht)
      (hdiff_int'.mul_const (thetaDiffSlice f theta t w₀))
    rw [h0, sub_zero] at hsub; rw [← hsub]
    exact setIntegral_congr_fun measurableSet_Ioo fun w _ => by ring
  · intro w hw; rw [hg1_eq, hg2_eq]; exact hneg_w w hw
  · rw [hg1_eq, hg2_eq]; exact hzero_w
  · intro w hw; rw [hg1_eq, hg2_eq]; exact hpos_w w hw
  · rw [hg1_eq, hg2_eq]; exact hhalf_w
  · intro w hw; rw [hg1_eq, hg2_eq, hg1_eq, hg2_eq]; exact hsym_w w hw

private lemma betaWeighted_Ioc_nonneg {g φ : ℝ → ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hneg : ∀ w ∈ Set.Ioo 0 w₀, g w < 0) (hpos : ∀ w ∈ Set.Ioo w₀ (1 / 2), 0 < g w)
    (hhalf : 0 < g (1 / 2)) (hmono : MonotoneOn φ (Set.Ioc (0 : ℝ) (1 / 2))) :
    ∀ w ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 ≤ g w * (φ w - φ w₀) := fun w hw => by
  have hw₀_Ioc : w₀ ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hw₀.1, hw₀.2.le⟩
  rcases lt_trichotomy w w₀ with hlt | rfl | hgt
  · exact mul_nonneg_of_nonpos_of_nonpos (hneg w ⟨hw.1, hlt⟩).le
      (sub_nonpos.mpr (hmono hw hw₀_Ioc hlt.le))
  · simp
  · exact mul_nonneg ((eq_or_lt_of_le hw.2).elim (fun h => h ▸ hhalf)
      (fun h => hpos w ⟨hgt, h⟩)).le (sub_nonneg.mpr (hmono hw₀_Ioc hw hgt.le))

private lemma betaWeighted_integral_nonneg {g φ : ℝ → ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hneg : ∀ w ∈ Set.Ioo 0 w₀, g w < 0) (hpos : ∀ w ∈ Set.Ioo w₀ (1 / 2), 0 < g w)
    (hhalf : 0 < g (1 / 2)) (hsym_g : ∀ w ∈ Set.Ioo (0 : ℝ) 1, g (1 - w) = g w)
    (hmono : MonotoneOn φ (Set.Ioc (0 : ℝ) (1 / 2)))
    (hsym_φ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, φ (1 - w) = φ w) :
    0 ≤ ∫ w in Set.Ioo (0 : ℝ) 1, g w * (φ w - φ w₀) := by
  have h_Ioc := betaWeighted_Ioc_nonneg hw₀ hneg hpos hhalf hmono
  refine setIntegral_nonneg measurableSet_Ioo fun w hw => (le_or_gt w (1 / 2)).elim
    (fun h => h_Ioc w ⟨hw.1, h⟩)
    (fun h => by
      rw [← hsym_g w hw, ← hsym_φ w hw]
      exact h_Ioc (1 - w) ⟨sub_pos.mpr hw.2, by linarith⟩)

private lemma betaWeighted_integral_pos {g φ : ℝ → ℝ} {w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hint : MeasureTheory.IntegrableOn (fun w ↦ g w * (φ w - φ w₀)) (Set.Ioo (0 : ℝ) 1))
    (hneg : ∀ w ∈ Set.Ioo 0 w₀, g w < 0) (hpos : ∀ w ∈ Set.Ioo w₀ (1 / 2), 0 < g w)
    (hhalf : 0 < g (1 / 2)) (hsym_g : ∀ w ∈ Set.Ioo (0 : ℝ) 1, g (1 - w) = g w)
    (hmono : StrictMonoOn φ (Set.Ioc (0 : ℝ) (1 / 2)))
    (hsym_φ : ∀ w ∈ Set.Ioo (0 : ℝ) 1, φ (1 - w) = φ w) :
    0 < ∫ w in Set.Ioo (0 : ℝ) 1, g w * (φ w - φ w₀) := by
  have h_Ioc := betaWeighted_Ioc_nonneg hw₀ hneg hpos hhalf hmono.monotoneOn
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      (fun w ↦ g w * (φ w - φ w₀)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    exact (le_or_gt w (1 / 2)).elim (fun h => h_Ioc w ⟨hw.1, h⟩)
      (fun h => by
        rw [← hsym_g w hw, ← hsym_φ w hw]
        exact h_Ioc (1 - w) ⟨sub_pos.mpr hw.2, by linarith⟩)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint]
  have hsub : Set.Ioo 0 w₀ ⊆ Function.support (fun w ↦ g w * (φ w - φ w₀)) ∩ Set.Ioo 0 1 :=
    fun w hw => ⟨(mul_pos_of_neg_of_neg (hneg w hw)
      (sub_neg.mpr (hmono ⟨hw.1, by linarith [hw.2, hw₀.2]⟩ ⟨hw₀.1, hw₀.2.le⟩ hw.2))).ne',
      ⟨hw.1, by linarith [hw.2, hw₀.2]⟩⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; exact hw₀.1

private lemma mathcalD_self_lambdaTheta (f : ℝ → ℝ) {p q : Fin 2 → ℝ} (theta : ℝ)
    (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (htheta : theta < 1 + q 1) (hp_eq : p = q) :
    mathcalD f p q (lambdaTheta p q theta) = fun _ ↦ 0 := by
  subst hp_eq
  ext x
  have hlt : ∀ j, theta < 1 + p j := fun j => by
    fin_cases j <;> simp <;> linarith [hpq.1, hpq.2.1, hpq.2.2.1]
  rw [lambdaTheta_self p theta hlt, mathcalD_self]

private lemma neg_thetaDiffKernel_eq (f : ℝ → ℝ) (p q : Fin 2 → ℝ) (theta t w₀ : ℝ)
    (hslice_eq : (∫ w in Set.Ioo (0 : ℝ) 1,
        (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) * thetaDiffSlice f theta t w) =
      ∫ w in Set.Ioo (0 : ℝ) 1,
        (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) *
          (thetaDiffSlice f theta t w - thetaDiffSlice f theta t w₀)) :
    -thetaDiffKernel f p q theta t =
      (1 / 2 : ℝ) * t ^ (p 0 + p 1 - 2 * theta + 1) *
        ∫ w in Set.Ioo (0 : ℝ) 1,
          (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) *
            ((-thetaDiffSlice f theta t w) - (-thetaDiffSlice f theta t w₀)) := by
  dsimp only [thetaDiffKernel]; rw [← mul_neg, hslice_eq, ← integral_neg]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun w _ => by ring

/-- Base case (`n = 2`) of complete monotonicity when `t ↦ t ^ theta * f t` is
log-concave on `(0, ∞)`. -/
theorem base_case_logConcave {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {theta : ℝ} (htheta : theta < 1 + q 1)
    (hlog : Convex.LogConcaveOn (Set.Ioi 0) (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi (mathcalD f p q (lambdaTheta p q theta)) := by
  by_cases hp_eq : p = q
  · rw [mathcalD_self_lambdaTheta f theta hpq htheta hp_eq]
    exact (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi
  · have hc : ContinuousOn (fun t ↦ t ^ theta * f t) (Set.Ioi 0) :=
      continuousOn_of_logConcaveOn_Ioi hlog
    obtain ⟨w₀, hw₀, hK_meas, hK_int, hK_eq, _, hslice_eq, hneg_w, _, hpos_w, hhalf_w, hsym_w⟩ :=
      thetaDiffKernel_props hf_meas hpq hp_eq hp_int hq_int htheta hc
    refine (isCompletelyMonotoneOnIoi_integral_mul_exp hK_meas (fun t ht => ?_) hK_int).congr hK_eq
    dsimp only [thetaDiffKernel]
    refine mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _)) ?_
    rw [hslice_eq t ht]
    exact betaWeighted_integral_nonneg hw₀ hneg_w hpos_w hhalf_w hsym_w
      (mul_comp_sub_monotoneOn_of_logConcaveOnIoi hlog ht)
      (fun w _ => thetaDiffSlice_symm f theta t w)

/-- Strict positivity of `mathcalD f p q (lambdaTheta p q theta) x` for `x > 0` when
`t ↦ t ^ theta * f t` is strictly log-concave on `(0, ∞)` and `p ≠ q`. -/
theorem base_case_strictLogConcave_pos {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hne : p ≠ q)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {theta : ℝ} (htheta : theta < 1 + q 1)
    (hlog : StrictLogConcaveOnIoi (fun t ↦ t ^ theta * f t))
    {x : ℝ} (hx : 0 < x) :
    0 < mathcalD f p q (lambdaTheta p q theta) x := by
  have hc : ContinuousOn (fun t ↦ t ^ theta * f t) (Set.Ioi 0) :=
    continuousOn_of_logConcaveOn_Ioi hlog.logConcaveOn
  obtain ⟨w₀, hw₀, _, hK_int, hK_eq, hslice_int, hslice_eq, hneg_w, _, hpos_w, hhalf_w, hsym_w⟩ :=
    thetaDiffKernel_props hf_meas hpq hne hp_int hq_int htheta hc
  rw [hK_eq x hx]
  refine integral_mul_exp_pos_of_pos (fun t ht => ?_) hx (hK_int x hx)
  dsimp only [thetaDiffKernel]
  refine mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _)) ?_
  rw [hslice_eq t ht]
  exact betaWeighted_integral_pos hw₀ (hslice_int t ht) hneg_w hpos_w hhalf_w hsym_w
    (mul_comp_sub_strictMonoOn_of_strictLogConcaveOnIoi hlog ht)
    (fun w _ => thetaDiffSlice_symm f theta t w)

/-- Base case (`n = 2`) of complete monotonicity when `t ↦ t ^ theta * f t` is
log-convex on `(0, ∞)`. -/
theorem base_case_logConvex {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hf_pos : ∀ t > 0, 0 < f t)
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {theta : ℝ} (htheta : theta < 1 + q 1)
    (hlog : Convex.LogConvexOn (Set.Ioi 0) (fun t ↦ t ^ theta * f t)) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun x ↦ -mathcalD f p q (lambdaTheta p q theta) x) := by
  by_cases hp_eq : p = q
  · have hzero : (fun x ↦ -mathcalD f p q (lambdaTheta p q theta) x) = fun _ ↦ 0 := by
      ext x; rw [mathcalD_self_lambdaTheta f theta hpq htheta hp_eq]; simp
    rw [hzero]; exact (TauCeti.isCompletelyMonotone_const le_rfl).isCompletelyMonotoneOnIoi
  · have hpos : ∀ t > 0, 0 < t ^ theta * f t :=
      fun t ht => mul_pos (Real.rpow_pos_of_pos ht theta) (hf_pos t ht)
    have hc : ContinuousOn (fun t ↦ t ^ theta * f t) (Set.Ioi 0) :=
      continuousOn_of_logConvexOn_Ioi hpos hlog
    obtain ⟨w₀, hw₀, hK_meas, hK_int, hK_eq, _, hslice_eq, hneg_w, _, hpos_w, hhalf_w, hsym_w⟩ :=
      thetaDiffKernel_props hf_meas hpq hp_eq hp_int hq_int htheta hc
    have hK_nonpos : ∀ t > 0, 0 ≤ -thetaDiffKernel f p q theta t := fun t ht => by
      rw [neg_thetaDiffKernel_eq f p q theta t w₀ (hslice_eq t ht)]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.le _))
        (betaWeighted_integral_nonneg hw₀ hneg_w hpos_w hhalf_w hsym_w
          (mul_comp_sub_antitoneOn_of_logConvexOnIoi hpos hlog ht).neg
          (fun w _ => by simp [thetaDiffSlice_symm f theta t w]))
    have hnegK_int : ∀ x > 0, MeasureTheory.IntegrableOn
        (fun t ↦ (-thetaDiffKernel f p q theta t) * Real.exp (-(x * t))) (Set.Ioi 0) :=
      fun x hx => by simpa [neg_mul] using (hK_int x hx).neg
    refine (isCompletelyMonotoneOnIoi_integral_mul_exp hK_meas.neg hK_nonpos hnegK_int).congr
      fun x hx => ?_
    rw [hK_eq x hx, ← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp only [Pi.neg_apply]; ring

/-- Strict negativity of `mathcalD f p q (lambdaTheta p q theta) x` for `x > 0` when
`t ↦ t ^ theta * f t` is strictly log-convex on `(0, ∞)` and `p ≠ q`. -/
theorem base_case_strictLogConvex_neg {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hf_pos : ∀ t > 0, 0 < f t)
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hne : p ≠ q)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {theta : ℝ} (htheta : theta < 1 + q 1)
    (hlog : StrictLogConvexOnIoi (fun t ↦ t ^ theta * f t))
    {x : ℝ} (hx : 0 < x) :
    mathcalD f p q (lambdaTheta p q theta) x < 0 := by
  have hc : ContinuousOn (fun t ↦ t ^ theta * f t) (Set.Ioi 0) :=
    continuousOn_of_logConvexOn_Ioi
      (fun t ht => mul_pos (Real.rpow_pos_of_pos ht theta) (hf_pos t ht)) hlog.logConvexOn
  obtain ⟨w₀, hw₀, _, hK_int, hK_eq, hslice_int, hslice_eq, hneg_w, _, hpos_w, hhalf_w, hsym_w⟩ :=
    thetaDiffKernel_props hf_meas hpq hne hp_int hq_int htheta hc
  have hnegK_pos : ∀ t > 0, 0 < -thetaDiffKernel f p q theta t := fun t ht => by
    rw [neg_thetaDiffKernel_eq f p q theta t w₀ (hslice_eq t ht)]
    refine mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos ht _)) ?_
    have hint_neg : MeasureTheory.IntegrableOn
        (fun w ↦ (thetaDiffG1 p theta w - thetaDiffG2 p q theta w) *
          ((-thetaDiffSlice f theta t w) - (-thetaDiffSlice f theta t w₀))) (Set.Ioo (0 : ℝ) 1) :=
      (hslice_int t ht).neg.congr_fun
        (fun w _ => by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioo
    exact betaWeighted_integral_pos hw₀ hint_neg hneg_w hpos_w hhalf_w hsym_w
      (mul_comp_sub_strictAntiOn_of_strictLogConvexOnIoi hlog ht).neg
      (fun w _ => by simp [thetaDiffSlice_symm f theta t w])
  have hnegK_int : MeasureTheory.IntegrableOn
      (fun t ↦ (-thetaDiffKernel f p q theta t) * Real.exp (-(x * t))) (Set.Ioi 0) := by
    simpa [neg_mul] using (hK_int x hx).neg
  have hpos_int : 0 < ∫ t in Set.Ioi 0, (-thetaDiffKernel f p q theta t) * Real.exp (-(x * t)) :=
    integral_mul_exp_pos_of_pos hnegK_pos hx hnegK_int
  have heq : (∫ t in Set.Ioi 0, (-thetaDiffKernel f p q theta t) * Real.exp (-(x * t))) =
      - ∫ t in Set.Ioi 0, thetaDiffKernel f p q theta t * Real.exp (-(x * t)) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by ring
  rw [heq, ← hK_eq x hx, neg_pos] at hpos_int; exact hpos_int

private lemma rpow_factor_identity {u v q₀ q₁ p₀ p₁ : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hpq : q₀ ≥ p₀ ∧ p₀ ≥ p₁ ∧ p₁ ≥ q₁ ∧ p₀ + p₁ = q₀ + q₁) :
    u ^ q₀ * v ^ q₁ + u ^ q₁ * v ^ q₀ - u ^ p₀ * v ^ p₁ - u ^ p₁ * v ^ p₀ =
      u ^ q₁ * v ^ q₁ * (u ^ (q₀ - p₁) - v ^ (q₀ - p₁)) * (u ^ (q₀ - p₀) - v ^ (q₀ - p₀)) := by
  rw [show u ^ q₀ = u ^ q₁ * u ^ (q₀ - p₁) * u ^ (q₀ - p₀) from by
      rw [← Real.rpow_add hu, ← Real.rpow_add hu]; congr 1; linarith [hpq.2.2.2],
    show v ^ q₀ = v ^ q₁ * v ^ (q₀ - p₁) * v ^ (q₀ - p₀) from by
      rw [← Real.rpow_add hv, ← Real.rpow_add hv]; congr 1; linarith [hpq.2.2.2],
    show u ^ p₀ = u ^ q₁ * u ^ (q₀ - p₁) from by
      rw [← Real.rpow_add hu]; congr 1; linarith [hpq.2.2.2],
    show v ^ p₀ = v ^ q₁ * v ^ (q₀ - p₁) from by
      rw [← Real.rpow_add hv]; congr 1; linarith [hpq.2.2.2],
    show u ^ p₁ = u ^ q₁ * u ^ (q₀ - p₀) from by
      rw [← Real.rpow_add hu]; congr 1; linarith [hpq.2.2.2],
    show v ^ p₁ = v ^ q₁ * v ^ (q₀ - p₀) from by
      rw [← Real.rpow_add hv]; congr 1; linarith [hpq.2.2.2]]
  ring

private noncomputable def oneDiffKernel2D (f : ℝ → ℝ) (p q : Fin 2 → ℝ) (r : ℝ × ℝ) : ℝ :=
  pairKernelCombo2D f (q 0) (q 1) (q 1) (q 0) (p 0) (p 1) (p 1) (p 0) 1 r

private noncomputable def oneDiffKernel (f : ℝ → ℝ) (p q : Fin 2 → ℝ) (t : ℝ) : ℝ :=
  pairKernelCombo f (q 0) (q 1) (q 1) (q 0) (p 0) (p 1) (p 1) (p 0) 1 t

private lemma oneDiffKernel2D_factor {f : ℝ → ℝ} {p q : Fin 2 → ℝ}
    (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    {t w : ℝ} (ht : 0 < t) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    oneDiffKernel2D f p q (t, w) =
      ((1 / 2 : ℝ) * t * f (t * w) * f (t * (1 - w)) * ((t * w) ^ q 1 * (t * (1 - w)) ^ q 1)) *
      (((t * w) ^ (q 0 - p 1) - (t * (1 - w)) ^ (q 0 - p 1)) *
        ((t * w) ^ (q 0 - p 0) - (t * (1 - w)) ^ (q 0 - p 0))) := by
  have hfac := rpow_factor_identity (mul_pos ht hw.1) (mul_pos ht (sub_pos.mpr hw.2)) hpq
  dsimp only [oneDiffKernel2D, pairKernelCombo2D, pairKernel]
  linear_combination ((1 / 2 : ℝ) * t * f (t * w) * f (t * (1 - w))) * hfac

private lemma oneDiffKernel2D_nonneg {f : ℝ → ℝ} (hf_pos : ∀ t > 0, 0 < f t)
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    {t w : ℝ} (ht : 0 < t) (hw : w ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ oneDiffKernel2D f p q (t, w) := by
  rw [oneDiffKernel2D_factor hpq ht hw]
  have hu : 0 < t * w := mul_pos ht hw.1
  have hv : 0 < t * (1 - w) := mul_pos ht (sub_pos.mpr hw.2)
  have h1 : 0 ≤ (1 / 2 : ℝ) * t * f (t * w) * f (t * (1 - w)) *
      ((t * w) ^ q 1 * (t * (1 - w)) ^ q 1) := by
    have hf1 := (hf_pos (t * w) hu).le; have hf2 := (hf_pos (t * (1 - w)) hv).le
    have hp1 := Real.rpow_nonneg hu.le (q 1); have hp2 := Real.rpow_nonneg hv.le (q 1); positivity
  have ha : 0 ≤ q 0 - p 1 := by linarith [hpq.1, hpq.2.1]
  have hb : 0 ≤ q 0 - p 0 := sub_nonneg.mpr hpq.1
  rcases le_or_gt (t * (1 - w)) (t * w) with hle | hgt
  · exact mul_nonneg h1 (mul_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hv.le hle ha))
      (sub_nonneg.mpr (Real.rpow_le_rpow hv.le hle hb)))
  · exact mul_nonneg h1 (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow hu.le hgt.le ha))
      (sub_nonpos.mpr (Real.rpow_le_rpow hu.le hgt.le hb)))

private lemma mathcalD_one_eq_integral_kernel {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    {p q : Fin 2 → ℝ}
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    (∀ x > 0, MeasureTheory.IntegrableOn
        (fun r : ℝ × ℝ ↦ oneDiffKernel2D f p q r * Real.exp (-(x * r.1)))
        (Set.Ioi 0 ×ˢ Set.Ioo 0 1)) ∧
      MeasureTheory.AEStronglyMeasurable (oneDiffKernel f p q)
        (MeasureTheory.volume.restrict (Set.Ioi 0)) ∧
      (∀ x > 0, MeasureTheory.IntegrableOn
        (fun t ↦ oneDiffKernel f p q t * Real.exp (-(x * t))) (Set.Ioi 0)) ∧
      (∀ x > 0, -mathcalD f p q 1 x =
        ∫ t in Set.Ioi 0, oneDiffKernel f p q t * Real.exp (-(x * t))) := by
  obtain ⟨hH_int, hK_meas, hK_int, hK_eq⟩ := pairKernelCombo_props hf_meas
    (q 0) (q 1) (q 1) (q 0) (p 0) (p 1) (p 1) (p 0) 1
    (hq_int 0) (hq_int 1) (hq_int 1) (hq_int 0) (hp_int 0) (hp_int 1) (hp_int 1) (hp_int 0)
  refine ⟨hH_int, hK_meas, hK_int, fun x hx => ?_⟩
  have hD : -mathcalD f p q 1 x =
      (1 / 2 : ℝ) * (laplaceMoment f (q 0) x * laplaceMoment f (q 1) x +
        laplaceMoment f (q 1) x * laplaceMoment f (q 0) x -
        1 * (laplaceMoment f (p 0) x * laplaceMoment f (p 1) x) -
        1 * (laplaceMoment f (p 1) x * laplaceMoment f (p 0) x)) := by
    rw [mathcalD_def, Fin.prod_univ_two, Fin.prod_univ_two]; ring
  rw [hD, hK_eq x hx]; rfl

/-- Base case (`n = 2`) of complete monotonicity for `lam = 1` without log-convexity
assumptions. -/
theorem base_case_one {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hf_pos : ∀ t > 0, 0 < f t)
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0)) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun x ↦ -mathcalD f p q 1 x) := by
  obtain ⟨_, hK_meas, hK_int, hK_eq⟩ := mathcalD_one_eq_integral_kernel hf_meas hp_int hq_int
  exact (isCompletelyMonotoneOnIoi_integral_mul_exp hK_meas
    (fun t ht => setIntegral_nonneg measurableSet_Ioo
      fun w hw => oneDiffKernel2D_nonneg hf_pos hpq ht hw) hK_int).congr hK_eq

/-- Strict negativity of `mathcalD f p q 1 x` for `x > 0` when `p ≠ q`. -/
theorem base_case_one_neg {f : ℝ → ℝ}
    (hf_meas : MeasureTheory.AEStronglyMeasurable f (MeasureTheory.volume.restrict (Set.Ioi 0)))
    (hf_pos : ∀ t > 0, 0 < f t)
    {p q : Fin 2 → ℝ} (hpq : q 0 ≥ p 0 ∧ p 0 ≥ p 1 ∧ p 1 ≥ q 1 ∧ p 0 + p 1 = q 0 + q 1)
    (hne : p ≠ q)
    (hp_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ p j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    (hq_int : ∀ j : Fin 2, ∀ x > 0,
      MeasureTheory.IntegrableOn (fun t ↦ t ^ q j * f t * Real.exp (-(x * t))) (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    mathcalD f p q 1 x < 0 := by
  have hp0_ne : p 0 ≠ q 0 := fun h0 => hne (by
    ext j; fin_cases j
    · exact h0
    · change p 1 = q 1; linarith [hpq.2.2.2])
  have hq0_p0 : 0 < q 0 - p 0 := sub_pos.mpr (lt_of_le_of_ne hpq.1 hp0_ne)
  have hq0_p1 : 0 < q 0 - p 1 := by linarith [hpq.1, hpq.2.1]
  obtain ⟨hH_int, _, hK_int, hK_eq⟩ := mathcalD_one_eq_integral_kernel hf_meas hp_int hq_int
  have hH_pos : ∀ t > 0, ∀ w ∈ Set.Ioo (0 : ℝ) 1, w ≠ 1 / 2 →
      0 < oneDiffKernel2D f p q (t, w) := fun t ht w hw hw_ne => by
    rw [oneDiffKernel2D_factor hpq ht hw]
    have hu : 0 < t * w := mul_pos ht hw.1
    have hv : 0 < t * (1 - w) := mul_pos ht (sub_pos.mpr hw.2)
    have h1 : 0 < (1 / 2 : ℝ) * t * f (t * w) * f (t * (1 - w)) *
        ((t * w) ^ q 1 * (t * (1 - w)) ^ q 1) := by
      have hf1 := hf_pos (t * w) hu; have hf2 := hf_pos (t * (1 - w)) hv
      have hp1 := Real.rpow_pos_of_pos hu (q 1)
      have hp2 := Real.rpow_pos_of_pos hv (q 1)
      positivity
    rcases lt_or_gt_of_ne hw_ne with hlt | hgt
    · have huv : t * w < t * (1 - w) := by nlinarith
      exact mul_pos h1 (mul_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_rpow hu.le huv hq0_p1))
        (sub_neg.mpr (Real.rpow_lt_rpow hu.le huv hq0_p0)))
    · have huv : t * (1 - w) < t * w := by nlinarith
      exact mul_pos h1 (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hv.le huv hq0_p1))
        (sub_pos.mpr (Real.rpow_lt_rpow hv.le huv hq0_p0)))
  have hK_nonneg_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), 0 ≤ oneDiffKernel f p q t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact setIntegral_nonneg measurableSet_Ioo fun w hw => oneDiffKernel2D_nonneg hf_pos hpq ht hw
  have hprod1 : Integrable (fun r : ℝ × ℝ ↦ oneDiffKernel2D f p q r * Real.exp (-(1 * r.1)))
      ((MeasureTheory.volume.restrict (Set.Ioi 0)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hH_int 1 zero_lt_one
  have hK_pos_ae :
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioi 0)), 0 < oneDiffKernel f p q t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hprod1.prod_right_ae] with
      t (ht : 0 < t) ht_int
    have hmul : MeasureTheory.IntegrableOn
        (fun w ↦ Real.exp t * (oneDiffKernel2D f p q (t, w) * Real.exp (-(1 * t))))
        (Set.Ioo (0 : ℝ) 1) := ht_int.const_mul (Real.exp t)
    have hw_int :
        MeasureTheory.IntegrableOn (fun w ↦ oneDiffKernel2D f p q (t, w)) (Set.Ioo (0 : ℝ) 1) :=
      hmul.congr_fun (fun w _ => by
        simp only [one_mul]
        rw [mul_comm (Real.exp t), mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]) measurableSet_Ioo
    have hw_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun w ↦ oneDiffKernel2D f p q (t, w)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
      exact oneDiffKernel2D_nonneg hf_pos hpq ht hw
    change 0 < ∫ w in Set.Ioo (0 : ℝ) 1, oneDiffKernel2D f p q (t, w)
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hw_nonneg hw_int]
    have hsub : Set.Ioo (0 : ℝ) (1 / 2) ⊆
        Function.support (fun w ↦ oneDiffKernel2D f p q (t, w)) ∩ Set.Ioo 0 1 := fun w hw =>
      ⟨(hH_pos t ht w ⟨hw.1, by linarith [hw.2]⟩ hw.2.ne).ne', ⟨hw.1, by linarith [hw.2]⟩⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]; norm_num
  have hpos_int : 0 < ∫ t in Set.Ioi 0, oneDiffKernel f p q t * Real.exp (-(x * t)) :=
    integral_mul_exp_pos_of_nonneg_ae_pos hK_nonneg_ae hK_pos_ae (hK_int x hx)
  rw [← hK_eq x hx, neg_pos] at hpos_int; exact hpos_int

end Papers.arxiv_2507_10954
