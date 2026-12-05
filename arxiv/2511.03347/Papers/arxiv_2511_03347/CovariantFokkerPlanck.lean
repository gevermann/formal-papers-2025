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

public import Papers.arxiv_2511_03347.CovariantOperators

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Covariant Fokker–Planck Operator and Weak Density Adjoint

Formalization of the covariant Fokker–Planck operator and its weak/density-adjoint equivalence
from Section 2.3 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2511_03347.covariantFPAdjoint`
* `Papers.arxiv_2511_03347.covariantFPAdjoint_eq_neg_div_add_laplaceBeltrami`
* `Papers.arxiv_2511_03347.isDensityAdjointOn_langevinLambdaGenerator`
* `Papers.arxiv_2511_03347.isDensityAdjointOn_langevinLambdaGenerator_flat`
* `Papers.arxiv_2511_03347.isStationaryFor_langevinLambdaGenerator_iff_covariantFPAdjoint_eq_zero`

## Source correspondence

Corresponds to `main.tex`, Section 2.3 (`\label{eq:fpe_covariant}`,
`main.tex:341-363`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open Filter MeasureTheory Matrix ProbabilityTheory Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal

/-! ### Private analytic helpers -/

private lemma coordPartial_mul_at {d : ℕ} (i : Fin d) {F G : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    coordPartial i (fun y ↦ F y * G y) x = coordPartial i F x * G x + F x * coordPartial i G x := by
  simpa [coordPartial_apply, vecFieldAct_apply] using
    vecFieldAct_mul (fun _ ↦ Pi.single i (1 : ℝ)) hF hG

private lemma isSymm_diffusionMatrix_entry {d m : ℕ}
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (x : Fin d → ℝ) (i j : Fin d) :
    diffusionMatrix σ x i j = diffusionMatrix σ x j i := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (diffusionMatrix_isSymm σ x).eq j) i

private lemma contDiff_diffusionMatrix_entry {d m : ℕ} {n : ℕ∞ω}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), ContDiff ℝ n (fun y ↦ σ y i ℓ)) (i j : Fin d) :
    ContDiff ℝ n (fun y ↦ diffusionMatrix σ y i j) := by
  simp_rw [diffusionMatrix_entry]
  exact ContDiff.sum fun ℓ _ ↦ (hσ i ℓ).mul (hσ j ℓ)

private lemma contDiff_one_coordPartial_of_two {d : ℕ} {F : (Fin d → ℝ) → ℝ}
    (hF : ContDiff ℝ 2 F) (i : Fin d) : ContDiff ℝ 1 (coordPartial i F) := by
  rw [show coordPartial i F = fun x ↦ fderiv ℝ F x (Pi.single i 1) from funext fun x ↦ by
    rw [coordPartial_apply, (hF.differentiable two_ne_zero x).lineDeriv_eq_fderiv]]
  exact (hF.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply contDiff_const

private lemma continuous_coordPartial_of_contDiff_one {d : ℕ} (i : Fin d)
    {F : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) : Continuous (coordPartial i F) := by
  rw [show coordPartial i F =
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) (fderiv ℝ F y) from
    funext fun y ↦ by
      rw [coordPartial_apply, (hF.differentiable one_ne_zero y).lineDeriv_eq_fderiv]; rfl]
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp
    (hF.continuous_fderiv one_ne_zero)

private lemma continuous_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma hasCompactSupport_coordPartial {d : ℕ} (i : Fin d) {f : (Fin d → ℝ) → ℝ}
    (hsupp : HasCompactSupport f) : HasCompactSupport (coordPartial i f) := by
  refine HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦ ?_
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := eventuallyEq_iff_exists_mem.mpr
    ⟨(tsupport f)ᶜ, (isClosed_tsupport f).isOpen_compl.mem_nhds hnot,
      fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy⟩
  exact hx (by rw [coordPartial_apply, hzero.lineDeriv_eq, ← coordPartial_apply, coordPartial_zero])

private lemma hasCompactSupport_sum_fn {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x ↦ ∑ i ∈ s, f i x) := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun x ↦ (Finset.sum_apply ..).symm]
  exact HasCompactSupport.finset_sum hf

private lemma integrable_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (by simp [hi]))

private lemma integral_sum_fn {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp)) (integrable_sum_fn s fun i hi ↦ hf i (by simp [hi])),
      ih fun i hi ↦ hf i (by simp [hi])]

private lemma integrable_mul_cont {d : ℕ} {A B : (Fin d → ℝ) → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hsupp : HasCompactSupport A ∨ HasCompactSupport B) :
    Integrable (fun x ↦ A x * B x) volume :=
  (hA.mul hB).integrable_of_hasCompactSupport (hsupp.elim (·.mul_right) (·.mul_left))

private lemma integral_coordPartial_mul_eq_neg_fin {d : ℕ} (i : Fin d)
    {F G : (Fin d → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hsupp : HasCompactSupport F ∨ HasCompactSupport G) :
    ∫ y, coordPartial i F y * G y = -∫ y, F y * coordPartial i G y := by
  have hdF := hF.differentiable one_ne_zero
  have hdG := hG.differentiable one_ne_zero
  have hcpF : ∀ y, coordPartial i F y = fderiv ℝ F y (Pi.single i 1) :=
    fun y ↦ by rw [coordPartial_apply, (hdF y).lineDeriv_eq_fderiv]
  have hcpG : ∀ y, coordPartial i G y = fderiv ℝ G y (Pi.single i 1) :=
    fun y ↦ by rw [coordPartial_apply, (hdG y).lineDeriv_eq_fderiv]
  simp_rw [hcpF, hcpG]
  have hint1 : Integrable (fun x ↦ fderiv ℝ F x (Pi.single i 1) * G x) volume := by
    simp_rw [← hcpF]
    exact integrable_mul_cont (continuous_coordPartial_of_contDiff_one i hF) hG.continuous
      (hsupp.imp (hasCompactSupport_coordPartial i) id)
  have hint2 : Integrable (fun x ↦ F x * fderiv ℝ G x (Pi.single i 1)) volume := by
    simp_rw [← hcpG]
    exact integrable_mul_cont hF.continuous (continuous_coordPartial_of_contDiff_one i hG)
      (hsupp.imp id (hasCompactSupport_coordPartial i))
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := Pi.single i (1 : ℝ))
    (μ := volume) hint1 hint2 (integrable_mul_cont hF.continuous hG.continuous hsupp)
    (fun x _ ↦ hdF x) (fun x _ ↦ hdG x)
  linarith

private lemma integral_sum_coordPartial_mul_eq_neg {d : ℕ} (F G : Fin d → (Fin d → ℝ) → ℝ)
    (hF : ∀ i, ContDiff ℝ 1 (F i)) (hG : ∀ i, ContDiff ℝ 1 (G i))
    (hsupp : ∀ i, HasCompactSupport (F i) ∨ HasCompactSupport (G i)) :
    (∫ x, ∑ i : Fin d, coordPartial i (F i) x * G i x) =
      -∫ x, ∑ i : Fin d, F i x * coordPartial i (G i) x := by
  rw [integral_sum_fn _ (f := fun i x ↦ coordPartial i (F i) x * G i x) (fun i _ ↦
      integrable_mul_cont (continuous_coordPartial_of_contDiff_one i (hF i)) (hG i).continuous
        ((hsupp i).imp (hasCompactSupport_coordPartial i) id)),
    integral_sum_fn _ (f := fun i x ↦ F i x * coordPartial i (G i) x) (fun i _ ↦
      integrable_mul_cont (hF i).continuous (continuous_coordPartial_of_contDiff_one i (hG i))
        ((hsupp i).imp id (hasCompactSupport_coordPartial i))),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_coordPartial_mul_eq_neg_fin i (hF i) (hG i) (hsupp i)

/-! ### Covariant Fokker–Planck operator and weak density adjoint -/

/-- Covariant Fokker–Planck adjoint operator acting on scalar densities $K$ relative to
$\sqrt{\omega_M}\,dx$ (`eq:fpe_covariant`):
$(\mathcal{L}^*_{\mathrm{cov}} K)(x) := -\sum_i (\nabla_i (B K))^i(x) +
\sum_{i,j} M^{ij}(x)\,\nabla_i\nabla_j K(x)$. -/
noncomputable def covariantFPAdjoint {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ)
    (K : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  -(∑ i : Fin d, covDerivVec σ i (fun y ↦ K y • langevinCorrectedDrift lam V σ y) x i) +
    ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * covHessian σ K x i j

/-- Definitional equality for `covariantFPAdjoint`. -/
theorem covariantFPAdjoint_def {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (K : (Fin d → ℝ) → ℝ) :
    covariantFPAdjoint lam V σ K = fun x ↦
      -(∑ i : Fin d, covDerivVec σ i (fun y ↦ K y • langevinCorrectedDrift lam V σ y) x i) +
        ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * covHessian σ K x i j := by rfl

/-- Pointwise evaluation of `covariantFPAdjoint`. -/
@[simp, grind =] theorem covariantFPAdjoint_apply {d m : ℕ} (lam : ℝ) (V : (Fin d → ℝ) → ℝ)
    (σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ) (K : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    covariantFPAdjoint lam V σ K x =
      -(∑ i : Fin d, covDerivVec σ i (fun y ↦ K y • langevinCorrectedDrift lam V σ y) x i) +
        ∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * covHessian σ K x i j := by rfl

/-- Expansion of `covariantFPAdjoint` in terms of $\sqrt{\omega_M}$ and `laplaceBeltramiCoord`.
-/
theorem covariantFPAdjoint_eq_neg_div_add_laplaceBeltrami {d m : ℕ} (lam : ℝ)
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} {K : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ}
    (hσ : ∀ (i : Fin d) (ℓ : Fin m), DifferentiableAt ℝ (fun y ↦ σ y i ℓ) x)
    (hpos : (diffusionMatrix σ x).PosDef)
    (hB : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ langevinCorrectedDrift lam V σ y i) x)
    (hK : ContDiffAt ℝ 2 K x) :
    covariantFPAdjoint lam V σ K x = -(riemannianVolDensity σ x)⁻¹ * ∑ i : Fin d, coordPartial i
        (fun y ↦ riemannianVolDensity σ y * K y * langevinCorrectedDrift lam V σ y i) x +
      laplaceBeltramiCoord σ K x := by
  have hρ_pos := riemannianVolDensity_pos hpos
  have hρ_diff := differentiableAt_riemannianVolDensity hσ hpos
  have hprod : ∀ i : Fin d, coordPartial i
        (fun y ↦ riemannianVolDensity σ y * K y * langevinCorrectedDrift lam V σ y i) x =
      coordPartial i (riemannianVolDensity σ) x * (K x * langevinCorrectedDrift lam V σ x i) +
        riemannianVolDensity σ x *
          coordPartial i (fun y ↦ K y * langevinCorrectedDrift lam V σ y i) x := fun i ↦ by
    rw [show (fun y ↦ riemannianVolDensity σ y * K y * langevinCorrectedDrift lam V σ y i) =
        fun y ↦ riemannianVolDensity σ y * (K y * langevinCorrectedDrift lam V σ y i) from
      funext fun y ↦ mul_assoc _ _ _]
    exact coordPartial_mul_at i hρ_diff ((hK.differentiableAt (by simp)).mul (hB i))
  have hdiv : (∑ i : Fin d, covDerivVec σ i (fun y ↦ K y • langevinCorrectedDrift lam V σ y) x i) =
      (riemannianVolDensity σ x)⁻¹ * ∑ i : Fin d, coordPartial i
        (fun y ↦ riemannianVolDensity σ y * K y * langevinCorrectedDrift lam V σ y i) x := by
    simp_rw [covDerivVec_apply, Pi.smul_apply, smul_eq_mul, hprod, Finset.sum_add_distrib,
      mul_add, Finset.mul_sum, ← mul_assoc (riemannianVolDensity σ x)⁻¹,
      inv_mul_cancel₀ hρ_pos.ne', one_mul]
    rw [add_comm]; congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_mul, ← christoffelCoord_trace_eq_inv_sqrt_mul_coordPartial hσ hpos l]
  rw [covariantFPAdjoint_apply, hdiv,
    ← laplaceBeltramiCoord_eq_sum_diffusionMatrix_mul_covHessian hσ hpos hK]
  ring

private lemma contDiff_one_langevinCorrectedDrift {d m : ℕ} (lam : ℝ)
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} (hV : ContDiff ℝ 2 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 2 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) (i : Fin d) :
    ContDiff ℝ 1 (fun x ↦ langevinCorrectedDrift lam V σ x i) := by
  have hV_c1 : ContDiff ℝ 1 (fun x ↦ -(diffusionMatrix σ x *ᵥ euclidGrad V x) i) := by
    simp only [Matrix.mulVec, dotProduct, euclidGrad_apply]
    exact ContDiff.neg (ContDiff.sum fun j _ ↦
      ((contDiff_diffusionMatrix_entry hσ i j).of_le (by norm_num)).mul
        (contDiff_one_coordPartial_of_two hV j))
  have hnoise_c1 : ContDiff ℝ 1 (fun x ↦ ((2 * lam) • noiseDriftCorrection σ x) i) := by
    rw [show (fun x ↦ ((2 * lam) • noiseDriftCorrection σ x) i) = fun x ↦ (2 * lam) *
        ∑ j : Fin d, ∑ ℓ : Fin m, coordPartial j (fun y ↦ σ y i ℓ) x * σ x j ℓ from
      funext fun x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [noiseDriftCorrection_apply_eq_sum (fun a ℓ ↦ (hσ a ℓ).of_le (by norm_num)) x i]]
    exact contDiff_const.mul (ContDiff.sum fun j _ ↦ ContDiff.sum fun ℓ _ ↦
      (contDiff_one_coordPartial_of_two (hσ i ℓ) j).mul ((hσ j ℓ).of_le (by norm_num)))
  have hchr_c1 : ContDiff ℝ 1 (fun x ↦
      ∑ k : Fin d, ∑ j : Fin d, diffusionMatrix σ x k j * christoffelCoord σ x k j i) := by
    refine ContDiff.sum fun k _ ↦ ContDiff.sum fun j _ ↦
      ((contDiff_diffusionMatrix_entry hσ k j).of_le (by norm_num)).mul ?_
    simp_rw [christoffelCoord_apply]
    rw [contDiff_iff_contDiffAt]; intro x
    have hΓ_at := contDiffAt_christoffelSecondKind (m := 2) (n := 1)
      ((contDiff_invMetricBilin (n := 2) hσ hpos).contDiffAt) (by norm_num)
      (nondegenerate_toBilinForm_invMetricBilin (hpos x))
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff.contDiffAt.comp x
      ((hΓ_at.clm_apply (contDiffAt_const (c := Pi.single k (1 : ℝ)))).clm_apply
        (contDiffAt_const (c := Pi.single j (1 : ℝ))))
  simp only [langevinCorrectedDrift_apply, Pi.add_apply]
  exact (hV_c1.add hnoise_c1).add hchr_c1

private lemma continuous_laplaceBeltramiCoord {d m : ℕ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 1 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplaceBeltramiCoord σ f) := by
  have hρ := contDiff_riemannianVolDensity hσ hpos
  simp only [laplaceBeltramiCoord_def]
  exact (hρ.continuous.inv₀ fun x ↦ (riemannianVolDensity_pos (hpos x)).ne').mul
    (continuous_sum_fn _ fun i _ ↦ continuous_coordPartial_of_contDiff_one i
      (hρ.mul (ContDiff.sum fun j _ ↦
        (contDiff_diffusionMatrix_entry hσ i j).mul (contDiff_one_coordPartial_of_two hf j))))

private lemma continuous_covariantFPAdjoint {d m : ℕ} (lam : ℝ)
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ} (hV : ContDiff ℝ 2 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 2 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef) {K : (Fin d → ℝ) → ℝ} (hK : ContDiff ℝ 2 K) :
    Continuous (covariantFPAdjoint lam V σ K) := by
  have hσ1 : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j) := fun i j ↦ (hσ i j).of_le (by norm_num)
  have hρ_c1 := contDiff_riemannianVolDensity hσ1 hpos
  have hB_c1 := contDiff_one_langevinCorrectedDrift lam hV hσ hpos
  rw [show covariantFPAdjoint lam V σ K = fun x ↦ -(riemannianVolDensity σ x)⁻¹ *
      ∑ i : Fin d, coordPartial i (fun y ↦ riemannianVolDensity σ y * K y *
        langevinCorrectedDrift lam V σ y i) x + laplaceBeltramiCoord σ K x from funext fun x ↦
    covariantFPAdjoint_eq_neg_div_add_laplaceBeltrami lam
      (fun i ℓ ↦ (hσ1 i ℓ).differentiable one_ne_zero x) (hpos x)
      (fun i ↦ (hB_c1 i).differentiable one_ne_zero x) hK.contDiffAt]
  exact (((hρ_c1.continuous.inv₀ fun x ↦ (riemannianVolDensity_pos (hpos x)).ne').neg).mul
    (continuous_sum_fn _ fun i _ ↦ continuous_coordPartial_of_contDiff_one i
      ((hρ_c1.mul (hK.of_le (by norm_num))).mul (hB_c1 i)))).add
    (continuous_laplaceBeltramiCoord hσ1 hpos hK)

/-- Weak / density-adjoint identity for the $\lambda$-Langevin generator (`eq:fpe_covariant`):
with respect to $\sqrt{\omega_M}\,dx$, `covariantFPAdjoint lam V σ` is the formal
$L^2(\sqrt{\omega_M}\,dx)$ adjoint of `langevinLambdaGenerator lam V σ` on
$C_c^\infty(\mathbb{R}^d)$. -/
theorem isDensityAdjointOn_langevinLambdaGenerator {d m : ℕ} (lam : ℝ)
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hV : ContDiff ℝ 2 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 2 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef)
    {K : (Fin d → ℝ) → ℝ} (hK : ContDiff ℝ 2 K) :
    IsDensityAdjointOn (langevinLambdaGenerator lam V σ) (covariantFPAdjoint lam V σ)
      (smoothCompactSupport d)
      ((volume : Measure (Fin d → ℝ)).withDensity
        (fun x ↦ ENNReal.ofReal (riemannianVolDensity σ x))) K := by
  let ρ : (Fin d → ℝ) → ℝ := riemannianVolDensity σ
  have hσ1 : ∀ i j, ContDiff ℝ 1 (fun x ↦ σ x i j) := fun i j ↦ (hσ i j).of_le (by norm_num)
  have hρ_c1 : ContDiff ℝ 1 ρ := (contDiff_riemannianVolDensity hσ hpos).of_le (by norm_num)
  have hρ_pos : ∀ x, 0 < ρ x := fun x ↦ riemannianVolDensity_pos (hpos x)
  have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (ρ x)) :=
    ENNReal.measurable_ofReal.comp hρ_c1.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)), ENNReal.ofReal (ρ x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal : ∀ x, (ENNReal.ofReal (ρ x)).toReal = ρ x :=
    fun x ↦ ENNReal.toReal_ofReal (hρ_pos x).le
  have hB_c1 := contDiff_one_langevinCorrectedDrift lam hV hσ hpos
  have hM_c1 : ∀ i j : Fin d, ContDiff ℝ 1 (fun x ↦ diffusionMatrix σ x i j) :=
    fun i j ↦ (contDiff_diffusionMatrix_entry hσ i j).of_le (by norm_num)
  have hL_eq : ∀ f ∈ smoothCompactSupport d, ∀ x, langevinLambdaGenerator lam V σ f x =
      laplaceBeltramiCoord σ f x +
        dotProduct (langevinCorrectedDrift lam V σ x) (euclidGrad f x) := fun f hf x ↦
    langevinLambdaGenerator_eq_laplaceBeltrami_add lam V
      (fun i ℓ ↦ (hσ1 i ℓ).differentiable one_ne_zero x) (hpos x)
      (((mem_smoothCompactSupport_iff.mp hf).1).of_le (by decide)).contDiffAt
  have hLstar_cont := continuous_covariantFPAdjoint lam hV hσ hpos hK
  rw [isDensityAdjointOn_iff]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨hf_diff, hf_supp⟩ := mem_smoothCompactSupport_iff.mp hf
    have hf2 : ContDiff ℝ 2 f := hf_diff.of_le (by decide)
    have hL_cont : Continuous (langevinLambdaGenerator lam V σ f) := by
      rw [show langevinLambdaGenerator lam V σ f = fun x ↦ laplaceBeltramiCoord σ f x +
          dotProduct (langevinCorrectedDrift lam V σ x) (euclidGrad f x) from funext (hL_eq f hf)]
      refine (continuous_laplaceBeltramiCoord hσ1 hpos hf2).add ?_
      simp_rw [dotProduct, euclidGrad_apply]
      exact continuous_sum_fn Finset.univ fun i _ ↦
        (hB_c1 i).continuous.mul (contDiff_one_coordPartial_of_two hf2 i).continuous
    have hL_supp : HasCompactSupport (langevinLambdaGenerator lam V σ f) := by
      rw [show langevinLambdaGenerator lam V σ f = fun x ↦
          ∑ i : Fin d, langevinLambdaDrift lam V σ x i * coordPartial i f x + ∑ i : Fin d,
            ∑ j : Fin d, diffusionMatrix σ x i j * coordPartial i (coordPartial j f) x from
        funext (langevinLambdaGenerator_eq_coord_sum lam V σ f)]
      exact (hasCompactSupport_sum_fn _ fun i _ ↦
        (hasCompactSupport_coordPartial i hf_supp).mul_left).add
        (hasCompactSupport_sum_fn _ fun i _ ↦ hasCompactSupport_sum_fn _ fun j _ ↦
          (hasCompactSupport_coordPartial i (hasCompactSupport_coordPartial j hf_supp)).mul_left)
    refine ⟨?_, ?_⟩
    · rw [integrable_withDensity_iff hρ_meas hlt_top]; simp_rw [htoReal]
      exact integrable_mul_cont (hL_cont.mul hK.continuous) hρ_c1.continuous
        (Or.inl hL_supp.mul_right)
    · rw [integrable_withDensity_iff hρ_meas hlt_top]; simp_rw [htoReal]
      exact integrable_mul_cont (hf_diff.continuous.mul hLstar_cont) hρ_c1.continuous
        (Or.inl hf_supp.mul_right)
  · obtain ⟨hf_diff, hf_supp⟩ := mem_smoothCompactSupport_iff.mp hf
    have hf2 : ContDiff ℝ 2 f := hf_diff.of_le (by decide)
    have hf1 : ContDiff ℝ 1 f := hf_diff.of_le (by decide)
    have hK1 : ContDiff ℝ 1 K := hK.of_le (by norm_num)
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hlt_top,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hlt_top]
    let Jf : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦
      ρ y * ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j f y
    let JK : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦
      ρ y * ∑ j : Fin d, diffusionMatrix σ y i j * coordPartial j K y
    let JB : Fin d → (Fin d → ℝ) → ℝ := fun i y ↦
      ρ y * K y * langevinCorrectedDrift lam V σ y i
    have hJf_c1 : ∀ i, ContDiff ℝ 1 (Jf i) ∧ HasCompactSupport (Jf i) := fun i ↦
      ⟨hρ_c1.mul (ContDiff.sum fun j _ ↦ (hM_c1 i j).mul (contDiff_one_coordPartial_of_two hf2 j)),
        (hasCompactSupport_sum_fn _ fun j _ ↦
          (hasCompactSupport_coordPartial j hf_supp).mul_left).mul_left⟩
    have hJK_c1 : ∀ i, ContDiff ℝ 1 (JK i) := fun i ↦
      hρ_c1.mul (ContDiff.sum fun j _ ↦ (hM_c1 i j).mul (contDiff_one_coordPartial_of_two hK j))
    have hJB_c1 : ∀ i, ContDiff ℝ 1 (JB i) := fun i ↦ (hρ_c1.mul hK1).mul (hB_c1 i)
    have h_lhs_split :
        (fun x ↦ (ENNReal.ofReal (ρ x)).toReal • (langevinLambdaGenerator lam V σ f x * K x)) =
          fun x ↦ (∑ i : Fin d, coordPartial i (Jf i) x * K x) +
            ∑ i : Fin d, coordPartial i f x * JB i x := funext fun x ↦ by
      rw [htoReal, smul_eq_mul, hL_eq f hf x, laplaceBeltramiCoord_apply]
      change ρ x * (((ρ x)⁻¹ * ∑ i : Fin d, coordPartial i (Jf i) x +
          dotProduct (langevinCorrectedDrift lam V σ x) (euclidGrad f x)) * K x) = _
      have h1 : ρ x * ((ρ x)⁻¹ * ∑ i : Fin d, coordPartial i (Jf i) x) * K x =
          ∑ i : Fin d, coordPartial i (Jf i) x * K x := by
        rw [← mul_assoc (ρ x), mul_inv_cancel₀ (hρ_pos x).ne', one_mul, Finset.sum_mul]
      have h2 : ρ x * dotProduct (langevinCorrectedDrift lam V σ x) (euclidGrad f x) * K x =
          ∑ i : Fin d, coordPartial i f x * JB i x := by
        simp only [dotProduct, euclidGrad_apply, JB, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← mul_assoc (ρ x), mul_add, add_mul, h1, h2]
    have h_rhs_eq :
        (fun x ↦ (ENNReal.ofReal (ρ x)).toReal • (f x * covariantFPAdjoint lam V σ K x)) =
          fun x ↦ (∑ j : Fin d, f x * coordPartial j (JK j) x) -
            ∑ i : Fin d, f x * coordPartial i (JB i) x := funext fun x ↦ by
      rw [htoReal, smul_eq_mul, covariantFPAdjoint_eq_neg_div_add_laplaceBeltrami lam
          (fun i ℓ ↦ (hσ1 i ℓ).differentiable one_ne_zero x) (hpos x)
          (fun i ↦ (hB_c1 i).differentiable one_ne_zero x) hK.contDiffAt,
        laplaceBeltramiCoord_apply]
      change ρ x * (f x * (-(ρ x)⁻¹ * ∑ i : Fin d, coordPartial i (JB i) x +
          (ρ x)⁻¹ * ∑ j : Fin d, coordPartial j (JK j) x)) = _
      have hcancel : ρ x * (-(ρ x)⁻¹ * ∑ i : Fin d, coordPartial i (JB i) x +
            (ρ x)⁻¹ * ∑ j : Fin d, coordPartial j (JK j) x) =
          ∑ j : Fin d, coordPartial j (JK j) x - ∑ i : Fin d, coordPartial i (JB i) x := by
        rw [show ρ x * (-(ρ x)⁻¹ * ∑ i : Fin d, coordPartial i (JB i) x +
              (ρ x)⁻¹ * ∑ j : Fin d, coordPartial j (JK j) x) = (ρ x * (ρ x)⁻¹) *
            (∑ j : Fin d, coordPartial j (JK j) x - ∑ i : Fin d, coordPartial i (JB i) x) by ring,
          mul_inv_cancel₀ (hρ_pos x).ne', one_mul]
      rw [← mul_assoc (ρ x) (f x) _, mul_comm (ρ x) (f x), mul_assoc, hcancel, mul_sub,
        Finset.mul_sum, Finset.mul_sum]
    have hsym_JK : (∫ x, ∑ i : Fin d, Jf i x * coordPartial i K x) =
        ∫ x, ∑ j : Fin d, coordPartial j f x * JK j x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      simp only [Jf, JK, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [isSymm_diffusionMatrix_entry σ x i j]; ring
    rw [h_lhs_split,
      integral_add
        (integrable_sum_fn _ fun i _ ↦ integrable_mul_cont
          (continuous_coordPartial_of_contDiff_one i (hJf_c1 i).1) hK.continuous
          (Or.inl (hasCompactSupport_coordPartial i (hJf_c1 i).2)))
        (integrable_sum_fn _ fun i _ ↦ integrable_mul_cont
          (continuous_coordPartial_of_contDiff_one i hf1) (hJB_c1 i).continuous
          (Or.inl (hasCompactSupport_coordPartial i hf_supp))),
      integral_sum_coordPartial_mul_eq_neg Jf (fun _ ↦ K) (fun i ↦ (hJf_c1 i).1) (fun _ ↦ hK1)
        (fun i ↦ Or.inl (hJf_c1 i).2),
      hsym_JK, integral_sum_coordPartial_mul_eq_neg (fun _ ↦ f) JK (fun _ ↦ hf1) hJK_c1
        (fun _ ↦ Or.inl hf_supp),
      neg_neg, integral_sum_coordPartial_mul_eq_neg (fun _ ↦ f) JB (fun _ ↦ hf1) hJB_c1
        (fun _ ↦ Or.inl hf_supp),
      h_rhs_eq,
      integral_sub
        (integrable_sum_fn _ fun j _ ↦ integrable_mul_cont hf_diff.continuous
          (continuous_coordPartial_of_contDiff_one j (hJK_c1 j)) (Or.inl hf_supp))
        (integrable_sum_fn _ fun i _ ↦ integrable_mul_cont hf_diff.continuous
          (continuous_coordPartial_of_contDiff_one i (hJB_c1 i)) (Or.inl hf_supp))]
    ring

/-- Flat-density Fokker–Planck adjoint relation connecting `p(x) = K(x) * √ω_M(x)` (`main.tex`):
against Euclidean Lebesgue measure, `langevinLambdaGenerator lam V σ` has formal adjoint
$L^*_{\mathrm{flat}} p = \sqrt{\omega_M}\,\mathcal{L}^*_{\mathrm{cov}}(p / \sqrt{\omega_M})$. -/
theorem isDensityAdjointOn_langevinLambdaGenerator_flat {d m : ℕ} (lam : ℝ)
    {V : (Fin d → ℝ) → ℝ} {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hV : ContDiff ℝ 2 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 2 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef)
    {p : (Fin d → ℝ) → ℝ} (hp : ContDiff ℝ 2 p) :
    IsDensityAdjointOn (langevinLambdaGenerator lam V σ)
      (fun q x ↦ riemannianVolDensity σ x *
        covariantFPAdjoint lam V σ (fun y ↦ (riemannianVolDensity σ y)⁻¹ * q y) x)
      (smoothCompactSupport d) volume p := by
  let K : (Fin d → ℝ) → ℝ := fun y ↦ (riemannianVolDensity σ y)⁻¹ * p y
  have hρ_c2 := contDiff_riemannianVolDensity hσ hpos
  have hρ_pos : ∀ x, 0 < riemannianVolDensity σ x := fun x ↦ riemannianVolDensity_pos (hpos x)
  have hρ_meas : Measurable (fun x ↦ ENNReal.ofReal (riemannianVolDensity σ x)) :=
    ENNReal.measurable_ofReal.comp hρ_c2.continuous.measurable
  have hlt_top : ∀ᵐ x ∂(volume : Measure (Fin d → ℝ)),
      ENNReal.ofReal (riemannianVolDensity σ x) < (⊤ : ENNReal) :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hK_c2 : ContDiff ℝ 2 K := (hρ_c2.inv fun x ↦ (hρ_pos x).ne').mul hp
  have hmul : ∀ x, riemannianVolDensity σ x * K x = p x := fun x ↦ by
    dsimp only [K]; rw [← mul_assoc, mul_inv_cancel₀ (hρ_pos x).ne', one_mul]
  have hadj := isDensityAdjointOn_langevinLambdaGenerator lam hV hσ hpos hK_c2
  rw [isDensityAdjointOn_iff] at hadj ⊢
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hadj.1 f hf
    rw [integrable_withDensity_iff hρ_meas hlt_top] at h1 h2
    refine ⟨h1.congr (Filter.Eventually.of_forall fun x ↦ ?_),
      h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)⟩
    · dsimp only; rw [ENNReal.toReal_ofReal (hρ_pos x).le, mul_assoc, mul_comm (K x), hmul]
    · dsimp only [K]; rw [ENNReal.toReal_ofReal (hρ_pos x).le]; ring
  · have heq := hadj.2 f hf
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas hlt_top,
      integral_withDensity_eq_integral_toReal_smul hρ_meas hlt_top] at heq
    rw [← integral_congr_ae (f := fun x ↦ (ENNReal.ofReal (riemannianVolDensity σ x)).toReal •
          (langevinLambdaGenerator lam V σ f x * K x))
        (g := fun x ↦ langevinLambdaGenerator lam V σ f x * p x)
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (hρ_pos x).le, smul_eq_mul, ← mul_assoc,
            mul_comm (riemannianVolDensity σ x), mul_assoc, hmul]),
      ← integral_congr_ae (f := fun x ↦ (ENNReal.ofReal (riemannianVolDensity σ x)).toReal •
          (f x * covariantFPAdjoint lam V σ K x))
        (g := fun x ↦ f x * (riemannianVolDensity σ x * covariantFPAdjoint lam V σ K x))
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal (hρ_pos x).le, smul_eq_mul]; ring),
      heq]

/-- Weak Fokker–Planck stationarity characterization: a nonnegative $C^2$ density
$p(x) = K(x)\sqrt{\omega_M(x)}$ defines a stationary measure for `langevinLambdaGenerator` on
$C_c^\infty(\mathbb{R}^d)$ if and only if $\mathcal{L}^*_{\mathrm{cov}} K = 0$ everywhere. -/
theorem isStationaryFor_langevinLambdaGenerator_iff_covariantFPAdjoint_eq_zero
    {d m : ℕ} (lam : ℝ) {V : (Fin d → ℝ) → ℝ}
    {σ : (Fin d → ℝ) → Matrix (Fin d) (Fin m) ℝ}
    (hV : ContDiff ℝ 2 V)
    (hσ : ∀ (i : Fin d) (j : Fin m), ContDiff ℝ 2 (fun x ↦ σ x i j))
    (hpos : ∀ x, (diffusionMatrix σ x).PosDef)
    {K : (Fin d → ℝ) → ℝ} (hK : ContDiff ℝ 2 K) (hK_nonneg : ∀ x, 0 ≤ K x) :
    IsStationaryFor (langevinLambdaGenerator lam V σ) (smoothCompactSupport d)
        ((volume : Measure (Fin d → ℝ)).withDensity
          (fun x ↦ ENNReal.ofReal (K x * riemannianVolDensity σ x))) ↔
      covariantFPAdjoint lam V σ K = 0 := by
  let p : (Fin d → ℝ) → ℝ := fun x ↦ K x * riemannianVolDensity σ x
  have hρ_c2 := contDiff_riemannianVolDensity hσ hpos
  have hρ_pos : ∀ x, 0 < riemannianVolDensity σ x := fun x ↦ riemannianVolDensity_pos (hpos x)
  have hp_c2 : ContDiff ℝ 2 p := hK.mul hρ_c2
  have hadj := isDensityAdjointOn_langevinLambdaGenerator_flat lam hV hσ hpos hp_c2
  have hK_eq : (fun y ↦ (riemannianVolDensity σ y)⁻¹ * p y) = K := funext fun y ↦ by
    simp only [p]; rw [mul_comm (K y), ← mul_assoc, inv_mul_cancel₀ (hρ_pos y).ne', one_mul]
  have hLstar_p : (fun x ↦ riemannianVolDensity σ x *
      covariantFPAdjoint lam V σ (fun y ↦ (riemannianVolDensity σ y)⁻¹ * p y) x) =
      fun x ↦ riemannianVolDensity σ x * covariantFPAdjoint lam V σ K x := by simp only [hK_eq]
  have hcont : Continuous (fun x ↦ riemannianVolDensity σ x *
      covariantFPAdjoint lam V σ (fun y ↦ (riemannianVolDensity σ y)⁻¹ * p y) x) := by
    rw [hLstar_p]; exact hρ_c2.continuous.mul (continuous_covariantFPAdjoint lam hV hσ hpos hK)
  rw [isStationaryFor_smoothCompactSupport_iff_adjoint_eq_zero hp_c2.continuous.measurable
    (fun x ↦ mul_nonneg (hK_nonneg x) (hρ_pos x).le) hadj hcont, hLstar_p]
  exact ⟨fun h0 ↦ funext fun x ↦ (mul_eq_zero.mp (congrFun h0 x)).resolve_left (hρ_pos x).ne',
    fun h0 ↦ funext fun x ↦ by rw [h0]; simp⟩

end Papers.arxiv_2511_03347
end
