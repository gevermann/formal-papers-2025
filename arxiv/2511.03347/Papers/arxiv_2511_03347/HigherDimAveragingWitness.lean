module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2511_03347.HigherDimAveraging
public import TauCeti.Probability.Concentration.Poincare.LogSobolev

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Concentration.Poincare.Gaussian.Basic

/-!
# Symmetric-Flux Effective Generator, Fast Poincaré, and Higher-Dimensional Witness

This module completes Section 4.4 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`)
under standard Lean axioms by connecting `higherDimEffectiveDirichletForm` to the symmetric-flux
effective generator and instantiating all hypotheses jointly on a smooth uniformly elliptic
confining Gaussian witness in arbitrary dimensions $(d, m)$:

1. **Symmetric-flux effective generator and preservation of reversibility**: integration-by-parts
   consistency of `higherDimEffectiveDirichletForm` with `symmetricFluxGenerator`
   (`higherDimEffectiveDirichletForm_bilinear_contDiff_eq_neg_integral_symmetricFluxGenerator`) and
   detailed balance (`isReversibleFor_higherDimEffective_symmetricFluxGenerator`).
2. **Higher-dimensional fast Poincaré inequality and quadratic Gaussian witness**:
   `HasUniformHigherDimFastPoincare`, exact identification of the quadratic conditional slice
   measure with `stdGaussian` (`higherDimConditionalSliceMeasure_quadratic_eq_stdGaussian`),
   uniform Poincaré constant $C_P = 1$ (`hasUniformHigherDimFastPoincare_quadratic`), and the full
   joint non-vacuity and convergence witness (`higherDim_quadratic_mosco_semigroup_witness`).

## Main declarations

* `higherDimEffectiveDirichletForm_bilinear_contDiff_eq_neg_integral_symmetricFluxGenerator`,
  `Papers.arxiv_2511_03347.isReversibleFor_higherDimEffective_symmetricFluxGenerator`
  (in `namespace Papers.arxiv_2511_03347`).
* `Papers.arxiv_2511_03347.HasUniformHigherDimFastPoincare`,
  `Papers.arxiv_2511_03347.hasUniformHigherDimFastPoincare_def`,
  `Papers.arxiv_2511_03347.hasUniformHigherDimFastPoincare_iff`,
  `Papers.arxiv_2511_03347.higherDimConditionalSliceMeasure_quadratic_eq_stdGaussian`,
  `Papers.arxiv_2511_03347.hasUniformHigherDimFastPoincare_quadratic`,
  `Papers.arxiv_2511_03347.higherDim_quadratic_mosco_semigroup_witness`.

## Source correspondence

Corresponds to `main.tex` lines `936-941` (§4.4) and Appendix B
lines `1069-1162`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory TauCeti
open scoped ContDiff ENNReal

/-! ### Section 4.4.12: Symmetric-Flux Effective Generator and Preservation of Reversibility -/

private lemma hasCompactSupport_coordPartial_hd {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hsupp : HasCompactSupport f) : HasCompactSupport (coordPartial i f) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := eventuallyEq_iff_exists_mem.mpr
    ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hnot,
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
  exact hx (by rw [coordPartial_apply, hzero.lineDeriv_eq, ← coordPartial_apply, coordPartial_zero])

private lemma continuous_coordPartial_hd {d : ℕ} (i : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (coordPartial i F) := by
  have hdf : Differentiable ℝ F := hF.differentiable one_ne_zero
  have heq : coordPartial i F =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ F y) :=
    funext fun y ↦ by rw [coordPartial_apply, (hdf y).lineDeriv_eq_fderiv]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private lemma integral_coordPartial_mul_eq_neg_hd {d : ℕ} (i : Fin d)
    {F G : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hsupp : HasCompactSupport F ∨ HasCompactSupport G) :
    ∫ y, coordPartial i F y * G y = -∫ y, F y * coordPartial i G y := by
  have hdF : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hdG : Differentiable ℝ G := hG.differentiable one_ne_zero
  have hcpF : ∀ y, coordPartial i F y = fderiv ℝ F y (Pi.single i 1) :=
    fun y ↦ by rw [coordPartial_apply, (hdF y).lineDeriv_eq_fderiv]
  have hcpG : ∀ y, coordPartial i G y = fderiv ℝ G y (Pi.single i 1) :=
    fun y ↦ by rw [coordPartial_apply, (hdG y).lineDeriv_eq_fderiv]
  have hFG : Integrable (fun y ↦ F y * G y) volume :=
    (hF.continuous.mul hG.continuous).integrable_of_hasCompactSupport
      (hsupp.elim (·.mul_right) (·.mul_left))
  have hdFG : Integrable (fun y ↦ fderiv ℝ F y (Pi.single i 1) * G y) volume := by
    simp_rw [← hcpF]
    exact ((continuous_coordPartial_hd i hF).mul hG.continuous).integrable_of_hasCompactSupport
      (hsupp.elim (fun h ↦ (hasCompactSupport_coordPartial_hd i h).mul_right) (·.mul_left))
  have hFdG : Integrable (fun y ↦ F y * fderiv ℝ G y (Pi.single i 1)) volume := by
    simp_rw [← hcpG]
    exact (hF.continuous.mul (continuous_coordPartial_hd i hG)).integrable_of_hasCompactSupport
      (hsupp.elim (·.mul_right) (fun h ↦ (hasCompactSupport_coordPartial_hd i h).mul_left))
  simp_rw [hcpF, hcpG]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := Pi.single i (1 : ℝ)) (μ := volume) hdFG hFdG hFG
    (fun x _ ↦ hdF x) (fun x _ ↦ hdG x)
  linarith

/-- Generator integration-by-parts consistency for `higherDimEffectiveDirichletForm`: on compactly
supported smooth observables $f_0, g_0 \in C_c^\infty(\mathbb{R}^d)$, the bilinear form equals
$-\int_{\mathbb{R}^d} g_0(\mathbf{x})\,(L_{p, \bar{M}_1} f_0)(\mathbf{x})\,\mu_\infty(d\mathbf{x})$
with the symmetric-flux effective generator (`main.tex:940`). -/
theorem higherDimEffectiveDirichletForm_bilinear_contDiff_eq_neg_integral_symmetricFluxGenerator
    {d m d' : ℕ} {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {Z_V : ℝ}
    (hV : IsHigherDimConfining V) (hZ : 0 < Z_V) (hZ_cont : Continuous (avgPartitionZ V))
    (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
    (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (hZ_c1 : ContDiff ℝ 1 (avgPartitionZ V))
    (hMeff_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
    {f g : (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
      hc₁ hell₁).domain}
    {f₀ g₀ : (Fin d → ℝ) → ℝ}
    (hf : (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) =ᵐ[
      higherDimMarginalGibbsMeasure V Z_V] f₀)
    (hfc : HasCompactSupport f₀) (hfd : ContDiff ℝ ∞ f₀)
    (hg : (g : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) =ᵐ[
      higherDimMarginalGibbsMeasure V Z_V] g₀)
    (hgc : HasCompactSupport g₀) (hgd : ContDiff ℝ ∞ g₀) :
    (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).bilinear f g =
      -∫ x : Fin d → ℝ,
        g₀ x * symmetricFluxGenerator (fun z ↦ Z_V⁻¹ * avgPartitionZ V z)
          (effectiveDiffMatrix V σ₁) f₀ x ∂(higherDimMarginalGibbsMeasure V Z_V) := by
  let p : (Fin d → ℝ) → ℝ := fun z ↦ Z_V⁻¹ * avgPartitionZ V z
  let M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := effectiveDiffMatrix V σ₁
  have hp_c1 : ContDiff ℝ 1 p := contDiff_const.mul hZ_c1
  have hp_pos : ∀ x, 0 < p x := fun x ↦ mul_pos (inv_pos.mpr hZ) (hV.avgPartitionZ_pos x)
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hp_c1.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ENNReal.ofReal (p x) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hle1 : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by decide
  have hweak : ∀ (u : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) (u₀ : (Fin d → ℝ) → ℝ),
      (u : _ → ℝ) =ᵐ[higherDimMarginalGibbsMeasure V Z_V] u₀ → ContDiff ℝ ∞ u₀ →
      ∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (u : _ → ℝ) (coordPartial i u₀) (Pi.single i 1) :=
    fun u u₀ hu hu_cd i ↦ by
      have hae := (volume_absolutelyContinuous_higherDimMarginalGibbsMeasure hV hZ).ae_eq hu.symm
      have h1 : HasWeakLineDerivOn volume ⊤ u₀ (coordPartial i u₀) (Pi.single i 1) :=
        TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
          (hu_cd.continuous.locallyIntegrable.locallyIntegrableOn _)
          ((continuous_coordPartial_hd i (hu_cd.of_le hle1)).locallyIntegrable.locallyIntegrableOn
            _)
          fun x _ ↦ by
            rw [coordPartial_apply]
            exact ((hu_cd.differentiable (by simp) x).lineDifferentiableAt).hasLineDerivAt
      exact h1.congr_ae (ae_restrict_of_ae hae)
  rw [higherDimEffectiveDirichletForm_bilinear_eq (hweak f f₀ hf hfd) (hweak g g₀ hg hgd),
    higherDimMarginalGibbsMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hp_meas hlt_top,
    integral_withDensity_eq_integral_toReal_smul hp_meas hlt_top]
  let J : (Fin d → ℝ) → Fin d → ℝ := fun y i ↦ p y * ∑ j : Fin d, M y i j * coordPartial j f₀ y
  have hJ_c1 : ∀ i : Fin d, ContDiff ℝ 1 (fun y ↦ J y i) := fun i ↦
    hp_c1.mul (ContDiff.sum fun j _ ↦
      (hMeff_c1 i j).mul ((contDiff_coordPartial j hfd).of_le hle1))
  have hJ_supp : ∀ i : Fin d, HasCompactSupport (fun y ↦ J y i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact hfc fun y hy ↦ by
      by_contra hnot
      have hzero : f₀ =ᶠ[𝓝 y] 0 := eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport f₀)ᶜ, (isClosed_tsupport f₀).isOpen_compl.mem_nhds hnot,
          fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz⟩
      exact hy (by simp [J, coordPartial_apply, hzero.lineDeriv_eq])
  have hRHS_eq : (fun x ↦ (ENNReal.ofReal (p x)).toReal •
      (g₀ x * symmetricFluxGenerator p M f₀ x)) =
      fun x ↦ ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x * g₀ x := funext fun x ↦ by
    have hp_ne : p x ≠ 0 := (hp_pos x).ne'
    rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul, symmetricFluxGenerator_apply,
      vecDiv_apply]
    change p x * (g₀ x * ((p x)⁻¹ * ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x)) = _
    have hcancel : p x * (g₀ x * ((p x)⁻¹ * ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x)) =
        g₀ x * ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x := by field_simp [hp_ne]
    rw [hcancel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hint_R : ∀ i : Fin d, Integrable (fun x ↦ coordPartial i (fun y ↦ J y i) x * g₀ x) volume :=
    fun i ↦ ((continuous_coordPartial_hd i (hJ_c1 i)).mul
      hgd.continuous).integrable_of_hasCompactSupport hgc.mul_left
  have hint_L : ∀ i : Fin d, Integrable (fun x ↦ J x i * coordPartial i g₀ x) volume := fun i ↦
    ((hJ_c1 i).continuous.mul
      (continuous_coordPartial_hd i (hgd.of_le hle1))).integrable_of_hasCompactSupport
      (hasCompactSupport_coordPartial_hd i hgc).mul_left
  rw [hRHS_eq, integral_finsetSum _ fun i _ ↦ hint_R i]
  have hibp : -(∑ i : Fin d, ∫ x, coordPartial i (fun y ↦ J y i) x * g₀ x) =
      ∑ i : Fin d, ∫ x, J x i * coordPartial i g₀ x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_coordPartial_mul_eq_neg_hd i (hJ_c1 i) (hgd.of_le hle1) (Or.inl (hJ_supp i)),
      neg_neg]
  rw [hibp, ← integral_finsetSum _ fun i _ ↦ hint_L i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul]
  dsimp only [J]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : M x i j = M x j i := ((effectiveDiffMatrix_isSymm V σ₁ x).apply i j).symm
  rw [hsym]; ring

/-- Preservation of reversibility under higher-dimensional averaging (`main.tex:940`):
the symmetric-flux effective generator $L_{p_\infty, \bar{M}_1}$ is reversible on
$C_c^\infty(\mathbb{R}^d)$ with respect to `higherDimMarginalGibbsMeasure V Z_V`. -/
theorem isReversibleFor_higherDimEffective_symmetricFluxGenerator {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {Z_V : ℝ}
    (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hZ_c1 : ContDiff ℝ 1 (avgPartitionZ V))
    (hMeff_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ effectiveDiffMatrix V σ₁ x i j)) :
    IsReversibleFor
      (symmetricFluxGenerator (fun z ↦ Z_V⁻¹ * avgPartitionZ V z) (effectiveDiffMatrix V σ₁))
      (smoothCompactSupport d) (higherDimMarginalGibbsMeasure V Z_V) := by
  rw [higherDimMarginalGibbsMeasure_def]
  exact isReversibleFor_symmetricFluxGenerator (contDiff_const.mul hZ_c1)
    (fun x ↦ mul_pos (inv_pos.mpr hZ) (hV.avgPartitionZ_pos x)) hMeff_c1
    (effectiveDiffMatrix_isSymm V σ₁)

/-! ### Section 4.4.13: Higher-Dimensional Fast Poincaré Inequality and Quadratic Witness -/

/-- Uniform-in-$\mathbf{x}$ higher-dimensional fast conditional slice Poincaré inequality: every
frozen conditional slice measure $\mu^{\mathbf{x}}$ (pushed forward to `EuclideanSpace ℝ (Fin m)`)
satisfies `Measure.PoincareInequality C_P`. -/
def HasUniformHigherDimFastPoincare {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (C_P : ℝ) : Prop :=
  ∀ x : Fin d → ℝ,
    ((higherDimConditionalSliceMeasure V x).map (WithLp.toLp 2)).PoincareInequality C_P

/-- Definitional equality for `HasUniformHigherDimFastPoincare`. -/
theorem hasUniformHigherDimFastPoincare_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (C_P : ℝ) :
    HasUniformHigherDimFastPoincare V C_P =
      (∀ x : Fin d → ℝ,
        ((higherDimConditionalSliceMeasure V x).map (WithLp.toLp 2)).PoincareInequality C_P) := by
  rfl

/-- Logical characterization of `HasUniformHigherDimFastPoincare`. -/
@[simp, grind =] theorem hasUniformHigherDimFastPoincare_iff {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (C_P : ℝ) :
    HasUniformHigherDimFastPoincare V C_P ↔
      ∀ x : Fin d → ℝ,
        ((higherDimConditionalSliceMeasure V x).map (WithLp.toLp 2)).PoincareInequality C_P := by
  rfl

private lemma avgPartitionZ_quadratic_hd (d m : ℕ) (x : Fin d → ℝ) :
    avgPartitionZ (fun (u : Fin d → ℝ) (v : Fin m → ℝ) ↦
        (1 / 2 : ℝ) * (∑ i : Fin d, u i ^ 2 + ∑ a : Fin m, v a ^ 2)) x =
      (Real.sqrt (2 * Real.pi)) ^ m * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) := by
  rw [avgPartitionZ_apply]
  have heq : (fun y : Fin m → ℝ ↦
      Real.exp (-((1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ a : Fin m, y a ^ 2)))) =
      fun y ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) *
        ∏ a : Fin m, Real.exp (-(1 / 2 : ℝ) * y a ^ 2) := funext fun y ↦ by
    rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]; congr 1; ring
  rw [heq, integral_const_mul]
  have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ : Fin m ↦ volume := rfl
  rw [hvol, integral_fintype_prod_eq_prod (fun (_ : Fin m) t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
  have hg : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hg, mul_comm]

private lemma lintegral_fin_prod_eq_prod_hd :
    ∀ {m : ℕ} (f : Fin m → ℝ → ℝ≥0∞), (∀ a, Measurable (f a)) →
      (∫⁻ y : Fin m → ℝ, ∏ a : Fin m, f a (y a) ∂(Measure.pi fun _ : Fin m ↦ volume)) =
        ∏ a : Fin m, ∫⁻ t : ℝ, f a t ∂volume
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, Measure.pi_empty_univ]
  | k + 1, f, hf => by
      have hmp :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ (volume : Measure ℝ)) 0).symm
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
        cast_eq, Fin.cons_zero]
      rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin k → ℝ ↦ ∏ x : Fin k, f x.succ (y x))
          (hf 0).aemeasurable (Finset.measurable_prod Finset.univ fun i _ ↦
            (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
        lintegral_fin_prod_eq_prod_hd (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]

/-- On the quadratic confining potential
$V(\mathbf{x}, \mathbf{y}) = \frac{1}{2}(\sum_i x_i^2 + \sum_a y_a^2)$, every frozen conditional
slice measure $\mu^{\mathbf{x}}$ pushes forward under `WithLp.toLp 2` to the standard Gaussian
`stdGaussian (EuclideanSpace ℝ (Fin m))`. -/
theorem higherDimConditionalSliceMeasure_quadratic_eq_stdGaussian (d m : ℕ) (x : Fin d → ℝ) :
    (higherDimConditionalSliceMeasure
        (fun (u : Fin d → ℝ) (v : Fin m → ℝ) ↦
          (1 / 2 : ℝ) * (∑ i : Fin d, u i ^ 2 + ∑ a : Fin m, v a ^ 2)) x).map (WithLp.toLp 2) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  let V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ :=
    fun u v ↦ (1 / 2 : ℝ) * (∑ i : Fin d, u i ^ 2 + ∑ a : Fin m, v a ^ 2)
  have hslice : higherDimConditionalSliceMeasure V x =
      Measure.pi fun _ : Fin m ↦ gaussianReal 0 1 := by
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [higherDimConditionalSliceMeasure_def, withDensity_apply _ (MeasurableSet.univ_pi hs),
      ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hdens : ∀ y : Fin m → ℝ,
        ENNReal.ofReal ((avgPartitionZ V x)⁻¹ * Real.exp (-V x y)) =
          ∏ a : Fin m, gaussianPDF 0 1 (y a) := fun y ↦ by
      rw [avgPartitionZ_quadratic_hd d m x]
      have hreal : ((Real.sqrt (2 * Real.pi)) ^ m *
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2))⁻¹ * Real.exp (-V x y) =
          ∏ a : Fin m, gaussianPDFReal 0 1 (y a) := by
        simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, V]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, mul_inv, inv_pow, mul_assoc]
        have hexp : Real.exp (-((1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ a : Fin m, y a ^ 2))) =
            Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) *
              Real.exp (∑ a : Fin m, -(y a ^ 2) / 2) := by
          rw [← Real.exp_add, ← Finset.sum_div, Finset.sum_neg_distrib]; congr 1; ring
        rw [hexp, ← mul_assoc (Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2))⁻¹,
          inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
      rw [hreal, ENNReal.ofReal_prod_of_nonneg fun a _ ↦ gaussianPDFReal_nonneg 0 1 (y a)]
      exact Finset.prod_congr rfl fun a _ ↦ (congrFun (gaussianPDF_def 0 1) (y a)).symm
    have hind : (Set.univ.pi s).indicator
        (fun y : Fin m → ℝ ↦ ENNReal.ofReal ((avgPartitionZ V x)⁻¹ * Real.exp (-V x y))) =
        fun y ↦ ∏ a : Fin m, (s a).indicator (gaussianPDF 0 1) (y a) := funext fun y ↦ by
      by_cases hy : y ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hy, hdens]
        exact Finset.prod_congr rfl fun a _ ↦
          (Set.indicator_of_mem (hy a (Set.mem_univ a)) _).symm
      · rw [Set.indicator_of_notMem hy]
        simp only [Set.mem_univ_pi, not_forall] at hy
        obtain ⟨a, ha⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)).symm
    have hvol : (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ : Fin m ↦ volume := rfl
    rw [hind, hvol, lintegral_fin_prod_eq_prod_hd _ fun a ↦
      (measurable_gaussianPDF 0 1).indicator (hs a)]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs a),
      lintegral_indicator (hs a)]
  rw [hslice, stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin m) ℝ)]
  congr 1
  ext y b
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]

/-- `HasUniformHigherDimFastPoincare` holds with constant $C_P = 1$ on the quadratic potential
$V(\mathbf{x}, \mathbf{y}) = \frac{1}{2}(\sum_i x_i^2 + \sum_a y_a^2)$ in every dimension pair
$(d, m)$. -/
theorem hasUniformHigherDimFastPoincare_quadratic (d m : ℕ) :
    HasUniformHigherDimFastPoincare
      (fun (u : Fin d → ℝ) (v : Fin m → ℝ) ↦
        (1 / 2 : ℝ) * (∑ i : Fin d, u i ^ 2 + ∑ a : Fin m, v a ^ 2)) 1 := fun x ↦ by
  rw [higherDimConditionalSliceMeasure_quadratic_eq_stdGaussian]
  exact TauCeti.Probability.poincareInequality_stdGaussian (EuclideanSpace ℝ (Fin m))

/-- Joint non-vacuity and full verification on the smooth uniformly elliptic confining quadratic
Gaussian witness $V(\mathbf{x}, \mathbf{y}) = \frac{1}{2}(\sum_i x_i^2 + \sum_a y_a^2)$,
$\sigma_1 \equiv I_d$, $\sigma_2 \equiv I_m$, $Z_V = (\sqrt{2\pi})^{d+m}$: normalization,
probability measure, block and effective uniform ellipticity, symmetric-flux reversibility,
uniform fast Poincaré inequality, Mosco convergence, strong resolvent convergence, and strong
semigroup convergence all hold jointly for arbitrary $d, m \in \mathbb{N}$. -/
theorem higherDim_quadratic_mosco_semigroup_witness (d m : ℕ) :
    let V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ :=
      fun u v ↦ (1 / 2 : ℝ) * (∑ i : Fin d, u i ^ 2 + ∑ a : Fin m, v a ^ 2)
    let σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 1
    let σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ := fun _ _ ↦ 1
    let Z_V : ℝ := (Real.sqrt (2 * Real.pi)) ^ (d + m)
    ∃ (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
      (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
      (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
      (hZ_cont : Continuous (avgPartitionZ V))
      (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
      (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
        Integrable (fun y : Fin m → ℝ ↦
          Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
      (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
      (hell₁ : ∀ x y (ξ : Fin d → ℝ),
        c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
      (hell₂ : ∀ x y (η : Fin m → ℝ),
        c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)),
      (∫ p : (Fin d → ℝ) × (Fin m → ℝ), Real.exp (-V p.1 p.2) = Z_V) ∧
      IsProbabilityMeasure (higherDimGibbsMeasure V Z_V) ∧
      (∀ n : ℕ, 0 < n → IsUniformlyElliptic (slowFastBlockVol σ₁ σ₂ n)) ∧
      IsUniformlyElliptic (effectiveSqrtMatrix V σ₁) ∧
      IsReversibleFor
        (symmetricFluxGenerator (fun z ↦ Z_V⁻¹ * avgPartitionZ V z) (effectiveDiffMatrix V σ₁))
        (smoothCompactSupport d) (higherDimMarginalGibbsMeasure V Z_V) ∧
      HasUniformHigherDimFastPoincare V 1 ∧
      (higherDimLiftHilbertConvergence V Z_V hV).TendstoMoscoForm
        (fun n : ℕ ↦ higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
          ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
          hc₁ hc₂ hell₁ hell₂)
        (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
          hc₁ hell₁) ∧
      (∀ (α : ℝ) (hα : 0 < α),
        (higherDimLiftHilbertConvergence V Z_V hV).TendstoOpStrong
          (fun n : ℕ ↦ (higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
            ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
            hc₁ hc₂ hell₁ hell₂).resolvent α hα)
          ((higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
            hc₁ hell₁).resolvent α hα)) ∧
      (∀ (t : ℝ), 0 < t →
        (higherDimLiftHilbertConvergence V Z_V hV).TendstoOpStrong
          (fun n : ℕ ↦ ((higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
            ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
            hc₁ hc₂ hell₁ hell₂).semigroup
              (dense_higherDimSlowFastDirichletForm_domain (n := n + 1) (hn := Nat.succ_pos n)
                hV)).op t)
          (((higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
            hc₁ hell₁).semigroup
              (dense_higherDimEffectiveDirichletForm_domain hV)).op t)) := by
  intro V σ₁ σ₂ Z_V
  have hV : IsHigherDimConfining V := isHigherDimConfining_quadratic d m
  have hZ : 0 < Z_V := by dsimp [Z_V]; positivity
  have hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j') :=
    fun _ _ ↦ continuous_const
  have hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b') :=
    fun _ _ ↦ continuous_const
  have hZ_eq : avgPartitionZ V =
      fun x : Fin d → ℝ ↦
        (Real.sqrt (2 * Real.pi)) ^ m * Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) :=
    funext (avgPartitionZ_quadratic_hd d m)
  have hZ_c1 : ContDiff ℝ 1 (avgPartitionZ V) := by
    rw [hZ_eq]
    exact contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul
      (ContDiff.sum fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).pow 2)))
  have hZ_cont : Continuous (avgPartitionZ V) := hZ_c1.continuous
  have hMeff_eq : ∀ x : Fin d → ℝ, effectiveDiffMatrix V σ₁ x = 1 :=
    fun x ↦ (effectiveDiffMatrix_quadratic_one d m x).1
  have hMeff_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ effectiveDiffMatrix V σ₁ x i j) :=
    fun i j ↦ by simp_rw [hMeff_eq]; exact contDiff_const
  have hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j) :=
    fun i j ↦ (hMeff_c1 i j).continuous
  have hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
      Integrable (fun y : Fin m → ℝ ↦
        Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume := fun x i j ↦ by
    have hZ_int := ((isHigherDimConfining_iff V).mp hV).2.2 x
    by_cases hij : i = j <;> simp [σ₁, hij, hZ_int]
  have hell₁ : ∀ x y (ξ : Fin d → ℝ),
      (1 : ℝ) * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ) :=
    fun _ _ ξ ↦ by simp [σ₁, dotProduct, sq]
  have hell₂ : ∀ x y (η : Fin m → ℝ),
      (1 : ℝ) * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η) :=
    fun _ _ η ↦ by simp [σ₂, dotProduct, sq]
  refine ⟨hV, hZ, hσ₁_cont, hσ₂_cont, hZ_cont, hMeff_cont, hσ₁_int, 1, 1, zero_lt_one, zero_lt_one,
    hell₁, hell₂, ?_⟩
  have hnormZ : ∫ p : (Fin d → ℝ) × (Fin m → ℝ), Real.exp (-V p.1 p.2) = Z_V := by
    have hprod : (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.exp (-V p.1 p.2)) =
        fun p ↦ (∏ i : Fin d, Real.exp (-(1 / 2 : ℝ) * p.1 i ^ 2)) *
          (∏ a : Fin m, Real.exp (-(1 / 2 : ℝ) * p.2 a ^ 2)) := funext fun p ↦ by
      dsimp [V]
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; ring
    rw [Measure.volume_eq_prod, hprod,
      integral_prod_mul (fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 / 2 : ℝ) * x i ^ 2))
        (fun y : Fin m → ℝ ↦ ∏ a : Fin m, Real.exp (-(1 / 2 : ℝ) * y a ^ 2))]
    have hvol : ∀ k : ℕ, (volume : Measure (Fin k → ℝ)) = Measure.pi fun _ ↦ volume := fun _ ↦ rfl
    rw [hvol d, hvol m,
      integral_fintype_prod_eq_prod (fun (_ : Fin d) t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)),
      integral_fintype_prod_eq_prod (fun (_ : Fin m) t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2))]
    have hg : ∫ t : ℝ, Real.exp (-(1 / 2 : ℝ) * t ^ 2) = Real.sqrt (2 * Real.pi) := by
      rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Z_V]
    rw [hg, pow_add]
  have hprob : IsProbabilityMeasure (higherDimGibbsMeasure V Z_V) := by
    rw [← hnormZ]; exact isProbabilityMeasure_higherDimGibbsMeasure hV
  refine ⟨hnormZ, hprob,
    fun n hn ↦ isUniformlyElliptic_slowFastBlockVol hn zero_lt_one zero_lt_one hell₁ hell₂,
    isUniformlyElliptic_effectiveSqrtMatrix zero_lt_one hV.avgPartitionZ_pos
      ((isHigherDimConfining_iff V).mp hV).2.2 hσ₁_int hell₁,
    isReversibleFor_higherDimEffective_symmetricFluxGenerator hV hZ hZ_c1 hMeff_c1,
    hasUniformHigherDimFastPoincare_quadratic d m,
    higherDim_tendstoMoscoForm hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      zero_lt_one zero_lt_one hell₁ hell₂,
    fun α hα ↦ higherDim_tendstoResolventStrong hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      zero_lt_one zero_lt_one hell₁ hell₂ α hα,
    fun t ht ↦ higherDim_tendstoSemigroupStrong hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      zero_lt_one zero_lt_one hell₁ hell₂ t ht⟩

end Papers.arxiv_2511_03347
end
