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

public import PaperLib.Probability.Diffusion.Generator
public import Papers.arxiv_2511_03347.Stationarity

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Symmetric-Flux Reversibility and Smooth Nonequilibrium Witness

This module formalizes the zero-current detailed balance criterion and smooth Euclidean
stationarity-versus-reversibility separation from Section 2.1 of Ayala, Dirr, Pavliotis, and
Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms:

1. **Euclidean vector divergence and symmetric-flux generator**: `vecDiv` and
   `symmetricFluxGenerator` representing $L_{p, M} f = p^{-1}\nabla\cdot(p\,M\,\nabla f)$.
2. **Smooth nonequilibrium witness**: `planarRotationGenerator`, showing that the radial
   Gaussian measure on $\mathbb{R}^2$ is stationary on $C_c^\infty(\mathbb{R}^2)$ yet not
   reversible (`isStationaryFor_and_not_isReversibleFor_planarRotation`).
3. **Vanishing stationary current implies detailed balance**:
   `isReversibleFor_symmetricFluxGenerator`.

## Main declarations

* `Papers.arxiv_2511_03347.vecDiv`
* `Papers.arxiv_2511_03347.symmetricFluxGenerator`
* `Papers.arxiv_2511_03347.planarRotationGenerator`
* `Papers.arxiv_2511_03347.isStationaryFor_and_not_isReversibleFor_planarRotation`
* `Papers.arxiv_2511_03347.isReversibleFor_symmetricFluxGenerator`

## Source correspondence

Corresponds to `main.tex`, Section 2.1 and `\label{def.stat-rev-FP}`
(`main.tex:282-316`):
`vecDiv`, `symmetricFluxGenerator`, `planarRotationGenerator`,
`isStationaryFor_and_not_isReversibleFor_planarRotation`,
`isReversibleFor_symmetricFluxGenerator`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ContDiff

/-- Euclidean vector-field divergence $(\nabla \cdot J)(x) := \sum_{i=1}^d \partial_i J_i(x)$ on
$\mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def vecDiv {d : ℕ} (J : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x

/-- Definitional function equality for `vecDiv`. -/
theorem vecDiv_def {d : ℕ} (J : (Fin d → ℝ) → Fin d → ℝ) :
    vecDiv J = fun x ↦ ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x := by rfl

/-- Pointwise evaluation of `vecDiv`. -/
@[simp, grind =] theorem vecDiv_apply {d : ℕ} (J : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    vecDiv J x = ∑ i : Fin d, coordPartial i (fun y ↦ J y i) x := by rfl

/-- Second-order generator in pure symmetric-flux divergence form with zero stationary current:
$(L_{p, M} f)(x) := p(x)^{-1} \nabla \cdot (p(x)\,M(x)\,\nabla f(x))$. -/
noncomputable def symmetricFluxGenerator {d : ℕ}
    (p : (Fin d → ℝ) → ℝ) (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  (p x)⁻¹ * vecDiv (fun y i ↦ p y * ∑ j : Fin d, M y i j * coordPartial j f y) x

/-- Definitional function equality for `symmetricFluxGenerator`. -/
theorem symmetricFluxGenerator_def {d : ℕ}
    (p : (Fin d → ℝ) → ℝ) (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f : (Fin d → ℝ) → ℝ) :
    symmetricFluxGenerator p M f =
      fun x ↦ (p x)⁻¹ * vecDiv (fun y i ↦ p y * ∑ j : Fin d, M y i j * coordPartial j f y) x := by
  rfl

/-- Pointwise evaluation of `symmetricFluxGenerator`. -/
@[simp, grind =] theorem symmetricFluxGenerator_apply {d : ℕ}
    (p : (Fin d → ℝ) → ℝ) (M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    symmetricFluxGenerator p M f x =
      (p x)⁻¹ * vecDiv (fun y i ↦ p y * ∑ j : Fin d, M y i j * coordPartial j f y) x := by rfl

private lemma coordPartial_mul_at {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x =
      coordPartial i F x * G x + F x * coordPartial i G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single i (1 : ℝ)) hF hG

private lemma hasCompactSupport_coordPartial {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hsupp : HasCompactSupport f) : HasCompactSupport (coordPartial i f) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := eventuallyEq_iff_exists_mem.mpr
    ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hnot,
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
  have hcp0 : coordPartial i f x = 0 := by
    rw [coordPartial_apply, hzero.lineDeriv_eq, ← coordPartial_apply, coordPartial_zero]
  exact hx hcp0

private lemma hasCompactSupport_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  have heq : (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i :=
    funext fun x ↦ (Finset.sum_apply x s f).symm
  rw [heq]; exact HasCompactSupport.finset_sum hf

private lemma integrable_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_fn s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuous_coordPartial_of_contDiff_one {d : ℕ} (i : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (coordPartial i F) := by
  have hdf : Differentiable ℝ F := hF.differentiable one_ne_zero
  have heq : coordPartial i F =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ F y) :=
    funext fun y ↦ by rw [coordPartial_apply, (hdf y).lineDeriv_eq_fderiv]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private lemma integral_coordPartial_mul_eq_neg_fin {d : ℕ} (i : Fin d)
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
    exact ((continuous_coordPartial_of_contDiff_one i hF).mul
      hG.continuous).integrable_of_hasCompactSupport
      (hsupp.elim (fun h ↦ (hasCompactSupport_coordPartial i h).mul_right) (·.mul_left))
  have hFdG : Integrable (fun y ↦ F y * fderiv ℝ G y (Pi.single i 1)) volume := by
    simp_rw [← hcpG]
    exact (hF.continuous.mul
      (continuous_coordPartial_of_contDiff_one i hG)).integrable_of_hasCompactSupport
      (hsupp.elim (·.mul_right) (fun h ↦ (hasCompactSupport_coordPartial i h).mul_left))
  simp_rw [hcpF, hcpG]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := Pi.single i (1 : ℝ)) (μ := volume) hdFG hFdG hFG
    (fun x _ ↦ hdF x) (fun x _ ↦ hdG x)
  linarith

/-- Smooth divergence-free planar rotational drift generator
$(L_{\mathrm{rot}} f)(x_0, x_1) = -x_1 \partial_0 f(x) + x_0 \partial_1 f(x)$ on $\mathbb{R}^2$. -/
noncomputable def planarRotationGenerator (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  -x 1 * coordPartial 0 f x + x 0 * coordPartial 1 f x

/-- Definitional function equality for `planarRotationGenerator`. -/
theorem planarRotationGenerator_def (f : (Fin 2 → ℝ) → ℝ) :
    planarRotationGenerator f =
      fun x ↦ -x 1 * coordPartial 0 f x + x 0 * coordPartial 1 f x := by rfl

/-- Pointwise evaluation of `planarRotationGenerator`. -/
@[simp, grind =] theorem planarRotationGenerator_apply (f : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    planarRotationGenerator f x = -x 1 * coordPartial 0 f x + x 0 * coordPartial 1 f x := by rfl

/-- Smooth Euclidean nonequilibrium witness: the radial Gaussian measure on $\mathbb{R}^2$ is
stationary for `planarRotationGenerator` on $C_c^\infty(\mathbb{R}^2)$, yet detailed balance
fails. -/
theorem isStationaryFor_and_not_isReversibleFor_planarRotation :
    IsStationaryFor planarRotationGenerator (smoothCompactSupport 2)
        (volume.withDensity
          (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2)))) ∧
      ¬ IsReversibleFor planarRotationGenerator (smoothCompactSupport 2)
        (volume.withDensity
          (fun x : Fin 2 → ℝ ↦ ENNReal.ofReal (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2)))) := by
  let p : (Fin 2 → ℝ) → ℝ := fun x ↦ Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2)
  have hp_pos : ∀ x, 0 < p x := fun _ ↦ Real.exp_pos _
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 2 → ℝ ↦ x 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hp_smooth : ContDiff ℝ (⊤ : ℕ∞) p :=
    Real.contDiff_exp.comp (((hc0.pow 2).add (hc1.pow 2)).neg.div_const 2)
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hp_smooth.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure (Fin 2 → ℝ)), ENNReal.ofReal (p x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hle1 : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by decide
  have hcp_p0 : ∀ x, coordPartial 0 p x = -x 0 * p x := fun x ↦ by
    rw [coordPartial_eq_deriv_update, show (fun t : ℝ ↦ p (Function.update x 0 t)) =
      fun t ↦ Real.exp (-(t ^ 2 + x 1 ^ 2) / 2) from funext fun _ ↦ by simp [p]]
    have hd : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + x 1 ^ 2) / 2) (-x 0) (x 0) := by
      convert (((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).neg.div_const 2) using 1; ring
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 + x 1 ^ 2) / 2))
        (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * (-x 0)) (x 0) :=
      (Real.hasDerivAt_exp _).comp (x 0) hd
    simpa [p, mul_comm] using hd_exp.deriv
  have hcp_p1 : ∀ x, coordPartial 1 p x = -x 1 * p x := fun x ↦ by
    rw [coordPartial_eq_deriv_update, show (fun t : ℝ ↦ p (Function.update x 1 t)) =
      fun t ↦ Real.exp (-(x 0 ^ 2 + t ^ 2) / 2) from funext fun _ ↦ by simp [p]]
    have hd : HasDerivAt (fun t : ℝ ↦ -(x 0 ^ 2 + t ^ 2) / 2) (-x 1) (x 1) := by
      convert (((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).neg.div_const 2) using 1; ring
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x 0 ^ 2 + t ^ 2) / 2))
        (Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / 2) * (-x 1)) (x 1) :=
      (Real.hasDerivAt_exp _).comp (x 1) hd
    simpa [p, mul_comm] using hd_exp.deriv
  constructor
  · rw [isStationaryFor_iff]
    refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
    · obtain ⟨hf_diff, hf_supp⟩ := mem_smoothCompactSupport_iff.mp hf
      rw [integrable_withDensity_iff hp_meas hlt_top]
      have hcongr : (fun x ↦ planarRotationGenerator f x * (ENNReal.ofReal (p x)).toReal) =
          fun x ↦ planarRotationGenerator f x * p x :=
        funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp_pos x).le]
      rw [hcongr]
      have hcont : Continuous (fun x ↦ planarRotationGenerator f x * p x) := by
        simp only [planarRotationGenerator_apply]
        exact ((((continuous_apply (1 : Fin 2)).neg.mul
          (contDiff_coordPartial 0 hf_diff).continuous).add
          ((continuous_apply (0 : Fin 2)).mul
            (contDiff_coordPartial 1 hf_diff).continuous)).mul hp_smooth.continuous)
      have hsupp : HasCompactSupport (fun x ↦ planarRotationGenerator f x * p x) := by
        simp only [planarRotationGenerator_apply]
        exact (((hasCompactSupport_coordPartial 0 hf_supp).mul_left).add
          ((hasCompactSupport_coordPartial 1 hf_supp).mul_left)).mul_right
      exact hcont.integrable_of_hasCompactSupport hsupp
    · obtain ⟨hf_diff, hf_supp⟩ := mem_smoothCompactSupport_iff.mp hf
      rw [integral_withDensity_eq_integral_toReal_smul hp_meas hlt_top]
      have hcongr : (fun x ↦ (ENNReal.ofReal (p x)).toReal • planarRotationGenerator f x) =
          fun x ↦ coordPartial 0 f x * (-x 1 * p x) + coordPartial 1 f x * (x 0 * p x) :=
        funext fun x ↦ by
          rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul, planarRotationGenerator_apply]; ring
      have hi0 : Integrable (fun x ↦ coordPartial 0 f x * (-x 1 * p x)) volume :=
        ((contDiff_coordPartial 0 hf_diff).continuous.mul ((continuous_apply (1 : Fin 2)).neg.mul
          hp_smooth.continuous)).integrable_of_hasCompactSupport
          ((hasCompactSupport_coordPartial 0 hf_supp).mul_right)
      have hi1 : Integrable (fun x ↦ coordPartial 1 f x * (x 0 * p x)) volume :=
        ((contDiff_coordPartial 1 hf_diff).continuous.mul ((continuous_apply (0 : Fin 2)).mul
          hp_smooth.continuous)).integrable_of_hasCompactSupport
          ((hasCompactSupport_coordPartial 1 hf_supp).mul_right)
      rw [hcongr, integral_add hi0 hi1,
        integral_coordPartial_mul_eq_neg_fin 0 (hf_diff.of_le hle1)
          ((hc1.neg.mul hp_smooth).of_le hle1) (Or.inl hf_supp),
        integral_coordPartial_mul_eq_neg_fin 1 (hf_diff.of_le hle1)
          ((hc0.mul hp_smooth).of_le hle1) (Or.inl hf_supp)]
      have hpt : ∀ x, f x * coordPartial 1 (fun y ↦ y 0 * p y) x =
          -(f x * coordPartial 0 (fun y ↦ -y 1 * p y) x) := fun x ↦ by
        rw [coordPartial_mul_at 0 ((differentiable_apply (1 : Fin 2) x).fun_neg)
          (hp_smooth.differentiable (by decide) x),
          coordPartial_mul_at 1 (differentiable_apply (0 : Fin 2) x)
          (hp_smooth.differentiable (by decide) x)]
        have hd01 : coordPartial 0 (fun y : Fin 2 → ℝ ↦ -y 1) x = 0 := by
          rw [coordPartial_eq_deriv_update,
            show (fun t : ℝ ↦ -(Function.update x 0 t 1)) = fun _ ↦ -x 1 from
              funext fun _ ↦ by simp,
            deriv_const]
        rw [hd01, show coordPartial 1 (fun y : Fin 2 → ℝ ↦ y 0) x = 0 by simp [coordPartial_eval],
          hcp_p0, hcp_p1]
        ring
      simp_rw [hpt, integral_neg]; ring
  · rw [isReversibleFor_iff]
    intro hrev
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
    let r2 : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
    let φ : (Fin 2 → ℝ) → ℝ := fun x ↦ b (r2 x)
    have hφ_diff : ContDiff ℝ (⊤ : ℕ∞) φ := b.contDiff.comp ((hc0.pow 2).add (hc1.pow 2))
    have hφ_supp : HasCompactSupport φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Fin 2 → ℝ) 2) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i; by_contra hgt; push Not at hgt
      have hsq : 2 ^ 2 < (x i) ^ 2 := by
        rw [← sq_abs]; exact sq_lt_sq.mpr (by simpa using hgt)
      have hr2_gt : 2 < r2 x := by
        fin_cases i <;> dsimp [r2] at hsq ⊢ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hnot : r2 x ∉ tsupport b := by
        rw [b.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      exact hx (by simpa [φ] using image_eq_zero_of_notMem_tsupport hnot)
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * φ x
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 1 * φ x
    have hf_diff : ContDiff ℝ (⊤ : ℕ∞) f := hc0.mul hφ_diff
    have hf_supp : HasCompactSupport f := hφ_supp.mul_left
    have hf_mem : f ∈ smoothCompactSupport 2 := mem_smoothCompactSupport_iff.mpr ⟨hf_diff, hf_supp⟩
    have hg_mem : g ∈ smoothCompactSupport 2 :=
      mem_smoothCompactSupport_iff.mpr ⟨hc1.mul hφ_diff, hφ_supp.mul_left⟩
    have hcp_φ0 : ∀ x, coordPartial 0 φ x = deriv b (r2 x) * (2 * x 0) := fun x ↦ by
      rw [coordPartial_eq_deriv_update, show (fun t : ℝ ↦ φ (Function.update x 0 t)) =
        b ∘ fun t : ℝ ↦ t ^ 2 + x 1 ^ 2 from funext fun _ ↦ by simp [φ, r2],
        deriv_comp (x 0) ((b.contDiff (n := 1)).differentiable one_ne_zero _)
          ((differentiableAt_pow 2).fun_add (differentiableAt_const _))]
      simp [r2]
    have hcp_φ1 : ∀ x, coordPartial 1 φ x = deriv b (r2 x) * (2 * x 1) := fun x ↦ by
      rw [coordPartial_eq_deriv_update, show (fun t : ℝ ↦ φ (Function.update x 1 t)) =
        b ∘ fun t : ℝ ↦ x 0 ^ 2 + t ^ 2 from funext fun _ ↦ by simp [φ, r2],
        deriv_comp (x 1) ((b.contDiff (n := 1)).differentiable one_ne_zero _)
          ((differentiableAt_const _).fun_add (differentiableAt_pow 2))]
      simp [r2]
    have hLg : ∀ x, planarRotationGenerator g x = f x := fun x ↦ by
      rw [planarRotationGenerator_apply,
        coordPartial_mul_at 0 (differentiable_apply (1 : Fin 2) x)
          (hφ_diff.differentiable (by decide) x),
        coordPartial_mul_at 1 (differentiable_apply (1 : Fin 2) x)
          (hφ_diff.differentiable (by decide) x)]
      have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      simp only [coordPartial_eval, ↓reduceIte, h10, hcp_φ0, hcp_φ1, f]
      ring
    have hLf : ∀ x, planarRotationGenerator f x = -g x := fun x ↦ by
      rw [planarRotationGenerator_apply,
        coordPartial_mul_at 0 (differentiable_apply (0 : Fin 2) x)
          (hφ_diff.differentiable (by decide) x),
        coordPartial_mul_at 1 (differentiable_apply (0 : Fin 2) x)
          (hφ_diff.differentiable (by decide) x)]
      have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
      simp only [coordPartial_eval, ↓reduceIte, h01, hcp_φ0, hcp_φ1, g]
      ring
    have hsym := hrev.2 f hf_mem g hg_mem
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas hlt_top,
      integral_withDensity_eq_integral_toReal_smul hp_meas hlt_top] at hsym
    have hlhs_pos : 0 < ∫ x, (ENNReal.ofReal (p x)).toReal •
        (f x * planarRotationGenerator g x) := by
      have hfn : (fun x ↦ (ENNReal.ofReal (p x)).toReal •
          (f x * planarRotationGenerator g x)) = fun x ↦ p x * (f x * f x) :=
        funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul, hLg x]
      rw [hfn]
      refine integral_pos_of_integrable_nonneg_ne_zero
        (hp_smooth.continuous.mul (hf_diff.continuous.mul hf_diff.continuous))
        ((hp_smooth.continuous.mul
          (hf_diff.continuous.mul hf_diff.continuous)).integrable_of_hasCompactSupport
          ((hf_supp.mul_left : HasCompactSupport fun x ↦ f x * f x).mul_left))
        (fun x ↦ mul_nonneg (hp_pos x).le (mul_self_nonneg _)) (x := ![(2⁻¹ : ℝ), 0]) ?_
      have hb1 : φ ![(2⁻¹ : ℝ), 0] = 1 := b.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; norm_num [r2])
      have hf_ne : f ![(2⁻¹ : ℝ), 0] ≠ 0 := by simp [f, hb1]
      exact mul_ne_zero (hp_pos _).ne' (mul_ne_zero hf_ne hf_ne)
    have hrhs_nonpos : (∫ x, (ENNReal.ofReal (p x)).toReal •
        (g x * planarRotationGenerator f x)) ≤ 0 := by
      have hfn : (fun x ↦ (ENNReal.ofReal (p x)).toReal •
          (g x * planarRotationGenerator f x)) = fun x ↦ -(p x * g x ^ 2) :=
        funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul, hLf x, sq]; ring
      rw [hfn, integral_neg]
      exact neg_nonpos.mpr (integral_nonneg fun x ↦ mul_nonneg (hp_pos x).le (sq_nonneg _))
    linarith

/-- Detailed balance from vanishing stationary current: when a generator has the symmetric-flux
divergence representation $L f = p^{-1}\nabla\cdot(p\,M\,\nabla f)$ for a positive $C^1$ density
$p$ and entrywise $C^1$ symmetric diffusion matrix $M$, it is reversible on
$C_c^\infty(\mathbb{R}^d)$ with respect to $p\,\mathrm{d}x$. -/
theorem isReversibleFor_symmetricFluxGenerator {d : ℕ}
    {p : (Fin d → ℝ) → ℝ} {M : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (hp : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x)
    (hM : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ M x i j)) (hMsym : ∀ x, (M x).IsSymm) :
    IsReversibleFor (symmetricFluxGenerator p M) (smoothCompactSupport d)
      (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  let μ : Measure (Fin d → ℝ) := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
  have hp_meas : Measurable (fun x ↦ ENNReal.ofReal (p x)) :=
    ENNReal.measurable_ofReal.comp hp.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ENNReal.ofReal (p x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hle1 : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) := by decide
  let J : ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → Fin d → ℝ :=
    fun g y i ↦ p y * ∑ j : Fin d, M y i j * coordPartial j g y
  have hJ_c1 : ∀ g ∈ smoothCompactSupport d, ∀ i : Fin d,
      ContDiff ℝ 1 (fun y ↦ J g y i) ∧ HasCompactSupport (fun y ↦ J g y i) := by
    intro g hg i
    obtain ⟨hg_diff, hg_supp⟩ := mem_smoothCompactSupport_iff.mp hg
    exact ⟨hp.mul (ContDiff.sum fun j _ ↦
      (hM i j).mul ((contDiff_coordPartial j hg_diff).of_le hle1)),
      (hasCompactSupport_sum_fn Finset.univ fun j _ ↦
        (hasCompactSupport_coordPartial j hg_supp).mul_left).mul_left⟩
  have hprod_eq : ∀ (f g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      f x * symmetricFluxGenerator p M g x * p x =
        ∑ i : Fin d, f x * coordPartial i (fun y ↦ J g y i) x := fun f g x ↦ by
    have hp_ne : p x ≠ 0 := (hp_pos x).ne'
    rw [symmetricFluxGenerator_apply, vecDiv_apply]
    change f x * ((p x)⁻¹ * ∑ i : Fin d, coordPartial i (fun y ↦ J g y i) x) * p x =
      ∑ i : Fin d, f x * coordPartial i (fun y ↦ J g y i) x
    have hcancel : f x * ((p x)⁻¹ * ∑ i : Fin d, coordPartial i (fun y ↦ J g y i) x) * p x =
        f x * ∑ i : Fin d, coordPartial i (fun y ↦ J g y i) x := by field_simp [hp_ne]
    rw [hcancel, Finset.mul_sum]
  have hdirichlet : ∀ f ∈ smoothCompactSupport d, ∀ g ∈ smoothCompactSupport d,
      ∫ x, f x * symmetricFluxGenerator p M g x ∂μ =
        -∑ i : Fin d, ∫ x, p x * (∑ j : Fin d, M x i j * coordPartial j g x) *
          coordPartial i f x := fun f hf g hg ↦ by
    obtain ⟨hf_diff, hf_supp⟩ := mem_smoothCompactSupport_iff.mp hf
    rw [integral_withDensity_eq_integral_toReal_smul hp_meas hlt_top]
    have hcongr : (fun x ↦ (ENNReal.ofReal (p x)).toReal •
        (f x * symmetricFluxGenerator p M g x)) =
        fun x ↦ ∑ i : Fin d, coordPartial i (fun y ↦ J g y i) x * f x := funext fun x ↦ by
      rw [ENNReal.toReal_ofReal (hp_pos x).le, smul_eq_mul, mul_comm (p x), hprod_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcongr, integral_sum_fn (f := fun i x ↦ coordPartial i (fun y ↦ J g y i) x * f x)
      Finset.univ fun i _ ↦
      ((continuous_coordPartial_of_contDiff_one i (hJ_c1 g hg i).1).mul
        hf_diff.continuous).integrable_of_hasCompactSupport (hf_supp.mul_left)]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_coordPartial_mul_eq_neg_fin i (hJ_c1 g hg i).1 (hf_diff.of_le hle1)
        (Or.inr hf_supp)
  rw [isReversibleFor_iff]
  refine ⟨fun f hf g hg ↦ ?_, fun f hf g hg ↦ ?_⟩
  · obtain ⟨hf_diff, hf_supp⟩ := mem_smoothCompactSupport_iff.mp hf
    rw [integrable_withDensity_iff hp_meas hlt_top]
    have hcongr : (fun x ↦ f x * symmetricFluxGenerator p M g x *
        (ENNReal.ofReal (p x)).toReal) =
        fun x ↦ ∑ i : Fin d, f x * coordPartial i (fun y ↦ J g y i) x :=
      funext fun x ↦ by rw [ENNReal.toReal_ofReal (hp_pos x).le, hprod_eq]
    rw [hcongr]
    exact integrable_sum_fn (f := fun i x ↦ f x * coordPartial i (fun y ↦ J g y i) x)
      Finset.univ fun i _ ↦
      (hf_diff.continuous.mul (continuous_coordPartial_of_contDiff_one i
        (hJ_c1 g hg i).1)).integrable_of_hasCompactSupport (hf_supp.mul_right)
  · rw [hdirichlet f hf g hg, hdirichlet g hg f hf, neg_inj]
    have hexpand : ∀ (u v : (Fin d → ℝ) → ℝ),
        u ∈ smoothCompactSupport d → v ∈ smoothCompactSupport d →
        (∑ i : Fin d, ∫ x, p x * (∑ j : Fin d, M x i j * coordPartial j v x) *
          coordPartial i u x) =
          ∑ i : Fin d, ∑ j : Fin d,
            ∫ x, p x * M x i j * coordPartial j v x * coordPartial i u x := fun u v hu hv ↦ by
      obtain ⟨hu_diff, hu_supp⟩ := mem_smoothCompactSupport_iff.mp hu
      obtain ⟨hv_diff, _⟩ := mem_smoothCompactSupport_iff.mp hv
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfn : (fun x ↦ p x * (∑ j : Fin d, M x i j * coordPartial j v x) *
          coordPartial i u x) =
          fun x ↦ ∑ j : Fin d, p x * M x i j * coordPartial j v x * coordPartial i u x :=
        funext fun x ↦ by rw [Finset.mul_sum, Finset.sum_mul]; ac_rfl
      rw [hfn, integral_sum_fn
        (f := fun j x ↦ p x * M x i j * coordPartial j v x * coordPartial i u x)
        Finset.univ fun j _ ↦
        (((hp.continuous.mul (hM i j).continuous).mul
          (contDiff_coordPartial j hv_diff).continuous).mul
          (contDiff_coordPartial i hu_diff).continuous).integrable_of_hasCompactSupport
          ((hasCompactSupport_coordPartial i hu_supp).mul_left)]
    rw [hexpand f g hf hg, hexpand g f hg hf, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hsym_ij : M x i j = M x j i := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun (hMsym x) j) i
    rw [hsym_ij]; ring

end Papers.arxiv_2511_03347
end
