module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaël Da Costa, Bálint Mucsányi, Philipp
   Hennig, "Geometric Gaussian Approximations of Probability Distributions", arXiv:2507.00616v1,
   https://arxiv.org/abs/2507.00616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00616.Defs
public import Papers.arxiv_2507_00616.MoserDiv
import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.Wronskian
import PaperLib.Geometry.IndexTheory.CompactLinearization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Noncompact Moser / Greene–Shiohama Density Matching for $d \ge 2$

This module proves **Lemma 1** (`\label{lem:mapping-distributions}`, `main.tex:144-146`)
unconditionally for all dimensions $d \ge 2$ (`exists_diffeomorph_map_eq_of_two_le`): any two
probability measures on $\mathbb{R}^d$ with smooth strictly positive densities are related by a
global smooth diffeomorphism $\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$.

The proof combines:
* The compactly-supported cubical-shell divergence solver from
  `Papers.arxiv_2507_00616.MoserDiv`.
* Compactly-supported Moser isotopies via `ODE.nonautFlow` and the Liouville–Jacobi identity
  (`exists_diffeomorph_compactMoser`).
* Single-step cubical density matching (`exists_diffeomorph_match_on_cube`).
* A Greene–Shiohama back-and-forth recursion yielding a locally stabilizing global diffeomorphism.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_00616

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator

noncomputable section

/-! ### Helper Constructors for Diffeomorphisms and Pushforward Densities -/

/-- Build a `EuclideanDiffeomorph d` from mutual inverse $C^\infty$ maps on $\mathbb{R}^d$. -/
def mkEuclideanDiffeomorph {d : ℕ} (f g : EuclideanSpaceD d → EuclideanSpaceD d)
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : EuclideanDiffeomorph d where
  toFun := f
  invFun := g
  left_inv := hleft
  right_inv := hright
  contMDiff_toFun := contMDiff_iff_contDiff.2 hf
  contMDiff_invFun := contMDiff_iff_contDiff.2 hg

/-- `mkEuclideanDiffeomorph` evaluates as `f`. -/
@[simp]
theorem mkEuclideanDiffeomorph_apply {d : ℕ} (f g : EuclideanSpaceD d → EuclideanSpaceD d)
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : EuclideanSpaceD d) :
    mkEuclideanDiffeomorph f g hleft hright hf hg x = f x := by
  rfl

/-- The inverse of `mkEuclideanDiffeomorph` evaluates as `g`. -/
@[simp]
theorem mkEuclideanDiffeomorph_symm_apply {d : ℕ} (f g : EuclideanSpaceD d → EuclideanSpaceD d)
    (hleft : Function.LeftInverse g f) (hright : Function.RightInverse g f)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (y : EuclideanSpaceD d) :
    (mkEuclideanDiffeomorph f g hleft hright hf hg).symm y = g y := by
  rfl

private theorem contDiff_diffeomorph {d : ℕ} (φ : EuclideanDiffeomorph d) :
    ContDiff ℝ ∞ (φ : EuclideanSpaceD d → EuclideanSpaceD d) :=
  contMDiff_iff_contDiff.1 φ.contMDiff

private theorem contDiff_diffeomorph_symm {d : ℕ} (φ : EuclideanDiffeomorph d) :
    ContDiff ℝ ∞ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) :=
  contMDiff_iff_contDiff.1 φ.symm.contMDiff

/-- Pushforward of a density under a `EuclideanDiffeomorph d` via the change-of-variables formula.
-/
def pushforwardDensity {d : ℕ} (φ : EuclideanDiffeomorph d) (f : EuclideanSpaceD d → ℝ)
    (y : EuclideanSpaceD d) : ℝ :=
  f (φ.symm y) * |(fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det|

/-- Unfolding lemma for `pushforwardDensity`. -/
theorem pushforwardDensity_def {d : ℕ} (φ : EuclideanDiffeomorph d) (f : EuclideanSpaceD d → ℝ)
    (y : EuclideanSpaceD d) :
    pushforwardDensity φ f y =
      f (φ.symm y) * |(fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det| := by
  rfl

private def toMatCLM (d : ℕ) :
    (EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap
      map_add' := fun L₁ L₂ ↦ by
        ext i j; simp [LinearMap.toMatrix_apply]
      map_smul' := fun c L ↦ by
        ext i j; simp [LinearMap.toMatrix_apply] }

private lemma det_toMatCLM {d : ℕ} (L : EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d) :
    (toMatCLM d L).det = L.det := by
  simp [toMatCLM, ContinuousLinearMap.det]

private lemma toMatCLM_comp {d : ℕ} (L₁ L₂ : EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d) :
    toMatCLM d (L₁.comp L₂) = toMatCLM d L₁ * toMatCLM d L₂ := by
  simpa [toMatCLM] using
    LinearMap.toMatrix_comp (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      L₁.toLinearMap L₂.toLinearMap

private lemma toMatCLM_id (d : ℕ) :
    toMatCLM d (ContinuousLinearMap.id ℝ (EuclideanSpaceD d)) = 1 := by
  simpa [toMatCLM] using
    LinearMap.toMatrix_id (v₁ := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis)

private lemma fderiv_diffeomorph_comp_symm {d : ℕ} (φ : EuclideanDiffeomorph d)
    (y : EuclideanSpaceD d) :
    (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) (φ.symm y)).comp
      (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y) =
      ContinuousLinearMap.id ℝ (EuclideanSpaceD d) := by
  have h1 : HasFDerivAt (fun z ↦ φ (φ.symm z))
      ((fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) (φ.symm y)).comp
        (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y)) y :=
    ((contDiff_diffeomorph φ).differentiable (by simp) (φ.symm y)).hasFDerivAt.comp y
      ((contDiff_diffeomorph_symm φ).differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ φ (φ.symm z))
      (ContinuousLinearMap.id ℝ (EuclideanSpaceD d)) y := by
    have hEq : (fun z ↦ φ (φ.symm z)) = id := funext fun z ↦ φ.apply_symm_apply z
    rw [hEq]
    exact hasFDerivAt_id y
  exact h1.unique h2

private lemma fderiv_diffeomorph_symm_comp {d : ℕ} (φ : EuclideanDiffeomorph d)
    (x : EuclideanSpaceD d) :
    (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x)).comp
      (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x) =
      ContinuousLinearMap.id ℝ (EuclideanSpaceD d) := by
  have h1 : HasFDerivAt (fun z ↦ φ.symm (φ z))
      ((fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x)).comp
        (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x)) x :=
    ((contDiff_diffeomorph_symm φ).differentiable (by simp) (φ x)).hasFDerivAt.comp x
      ((contDiff_diffeomorph φ).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun z ↦ φ.symm (φ z))
      (ContinuousLinearMap.id ℝ (EuclideanSpaceD d)) x := by
    have hEq : (fun z ↦ φ.symm (φ z)) = id := funext fun z ↦ φ.symm_apply_apply z
    rw [hEq]
    exact hasFDerivAt_id x
  exact h1.unique h2

private lemma det_fderiv_diffeomorph_ne_zero {d : ℕ} (φ : EuclideanDiffeomorph d)
    (x : EuclideanSpaceD d) :
    (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det ≠ 0 := by
  intro h0
  have hcomp := fderiv_diffeomorph_symm_comp φ x
  have hmul :
      (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x)).det *
        (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det = 1 := by
    rw [← det_toMatCLM, ← det_toMatCLM, ← Matrix.det_mul, ← toMatCLM_comp, hcomp,
      toMatCLM_id, Matrix.det_one]
  rw [h0, mul_zero] at hmul
  exact zero_ne_one hmul

private lemma contDiff_abs_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hne : ∀ x, g x ≠ 0) :
    ContDiff ℝ ∞ (fun x ↦ |g x|) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_gt_of_ne (hne x) with hneg | hpos
  · have hev : (fun y ↦ |g y|) =ᶠ[𝓝 x] fun y ↦ -g y := by
      filter_upwards [hg.continuous.continuousAt.eventually (Iio_mem_nhds hneg)] with y hy
      exact abs_of_neg hy
    exact (hg.neg.contDiffAt).congr_of_eventuallyEq hev
  · have hev : (fun y ↦ |g y|) =ᶠ[𝓝 x] g := by
      filter_upwards [hg.continuous.continuousAt.eventually (Ioi_mem_nhds hpos)] with y hy
      exact abs_of_pos hy
    exact hg.contDiffAt.congr_of_eventuallyEq hev

private lemma contDiff_det_matrix {d : ℕ} {A : EuclideanSpaceD d → Matrix (Fin d) (Fin d) ℝ}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (fun x ↦ (A x).det) := by
  have hdet_eq : (fun x ↦ (A x).det) =
      fun x ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, A x (σ i) i := by
    funext x
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul ?_
  have hprod : ∀ (s : Finset (Fin d)),
      ContDiff ℝ ∞ (fun x ↦ ∏ i ∈ s, A x (σ i) i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      have hEq : (fun x ↦ ∏ i ∈ insert a s, A x (σ i) i) =
          fun x ↦ A x (σ a) a * ∏ i ∈ s, A x (σ i) i := by
        funext x; exact Finset.prod_insert ha
      rw [hEq]
      let evalCLM : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ M (σ a) a
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      exact (evalCLM.contDiff.comp hA).mul ih
  exact hprod Finset.univ

private lemma contDiff_pushforwardDensity {d : ℕ} (φ : EuclideanDiffeomorph d)
    {f : EuclideanSpaceD d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pushforwardDensity φ f) := by
  have hsymm := contDiff_diffeomorph_symm φ
  have hfd : ContDiff ℝ ∞
      (fun y ↦ fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y) :=
    hsymm.fderiv_right (m := ∞) (by simp)
  have hdet : ContDiff ℝ ∞
      (fun y ↦ (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det) := by
    have hEq : (fun y ↦ (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det) =
        fun y ↦ (toMatCLM d (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y)).det := by
      funext y; exact (det_toMatCLM _).symm
    rw [hEq]
    exact contDiff_det_matrix ((toMatCLM d).contDiff.comp hfd)
  have habs : ContDiff ℝ ∞
      (fun y ↦ |(fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det|) :=
    contDiff_abs_of_ne_zero hdet fun y ↦ det_fderiv_diffeomorph_ne_zero φ.symm y
  exact (hf.comp hsymm).mul habs

private lemma pushforwardDensity_pos {d : ℕ} (φ : EuclideanDiffeomorph d)
    {f : EuclideanSpaceD d → ℝ} (hf_pos : ∀ x, 0 < f x) (y : EuclideanSpaceD d) :
    0 < pushforwardDensity φ f y :=
  mul_pos (hf_pos _) (abs_pos.2 (det_fderiv_diffeomorph_ne_zero φ.symm y))

private lemma map_withDensity_eq_withDensity_of_jacobian {d : ℕ} (φ : EuclideanDiffeomorph d)
    {f₀ f₁ : EuclideanSpaceD d → ℝ}
    (hjac : ∀ x, f₁ (φ x) * |(fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det| = f₀ x) :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))).map φ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (f₁ y)) := by
  ext s hs
  rw [Measure.map_apply φ.continuous.measurable hs,
    withDensity_apply _ (φ.continuous.measurable hs), withDensity_apply _ hs]
  have himg : φ '' (φ ⁻¹' s) = s := φ.surjective.image_preimage s
  conv_rhs => rw [← himg]
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (φ.continuous.measurable hs)
    (fun x _ ↦ ((contDiff_diffeomorph φ).differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    φ.injective.injOn]
  refine setLIntegral_congr_fun (φ.continuous.measurable hs) fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, hjac x]

private lemma map_withDensity_pushforwardDensity {d : ℕ} (φ : EuclideanDiffeomorph d)
    {f : EuclideanSpaceD d → ℝ} :
    (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map φ =
      volume.withDensity (fun y ↦ ENNReal.ofReal (pushforwardDensity φ f y)) := by
  refine map_withDensity_eq_withDensity_of_jacobian φ fun x ↦ ?_
  rw [pushforwardDensity_def, φ.symm_apply_apply, mul_assoc, ← abs_mul]
  have hmul :
      (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (φ x)).det *
        (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det = 1 := by
    rw [← det_toMatCLM, ← det_toMatCLM, ← Matrix.det_mul, ← toMatCLM_comp,
      fderiv_diffeomorph_symm_comp φ x, toMatCLM_id, Matrix.det_one]
  rw [hmul, abs_one, mul_one]

private lemma pushforwardDensity_trans {d : ℕ} (φ ψ : EuclideanDiffeomorph d)
    (f : EuclideanSpaceD d → ℝ) (y : EuclideanSpaceD d) :
    pushforwardDensity ψ (pushforwardDensity φ f) y = pushforwardDensity (φ.trans ψ) f y := by
  simp only [pushforwardDensity_def, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, mul_assoc, ← abs_mul]
  congr 2
  have hcomp :
      fderiv ℝ ((φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) ∘
          (ψ.symm : EuclideanSpaceD d → EuclideanSpaceD d)) y =
        (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) (ψ.symm y)).comp
          (fderiv ℝ (ψ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y) := by
    have h :=
      ((contDiff_diffeomorph_symm φ).differentiable (by simp) (ψ.symm y)).hasFDerivAt.comp y
        ((contDiff_diffeomorph_symm ψ).differentiable (by simp) y).hasFDerivAt
    exact h.fderiv
  rw [hcomp, ← det_toMatCLM, ← det_toMatCLM, ← det_toMatCLM, toMatCLM_comp, Matrix.det_mul]

private lemma pushforwardDensity_eq_of_jacobian {d : ℕ} (φ : EuclideanDiffeomorph d)
    {f₀ f₁ : EuclideanSpaceD d → ℝ}
    (hjac : ∀ x, f₁ (φ x) * |(fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det| = f₀ x)
    (y : EuclideanSpaceD d) :
    pushforwardDensity φ f₀ y = f₁ y := by
  rw [pushforwardDensity_def, ← hjac (φ.symm y), φ.apply_symm_apply, mul_assoc, ← abs_mul]
  have hmul :
      (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) (φ.symm y)).det *
        (fderiv ℝ (φ.symm : EuclideanSpaceD d → EuclideanSpaceD d) y).det = 1 := by
    rw [← det_toMatCLM, ← det_toMatCLM, ← Matrix.det_mul, ← toMatCLM_comp,
      fderiv_diffeomorph_comp_symm φ y, toMatCLM_id, Matrix.det_one]
  rw [hmul, abs_one, mul_one]

private lemma integrable_and_integral_eq_one_of_prob_withDensity {d : ℕ}
    {p : Measure (EuclideanSpaceD d)} [IsProbabilityMeasure p]
    {f : EuclideanSpaceD d → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ x, 0 < f x)
    (hp : p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    Integrable f volume ∧ ∫ x, f x = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have h1 := measure_univ (μ := p)
    rw [hp, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1
  have hf_int : Integrable f volume := by
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun x ↦ ‖f x‖ₑ) = fun x ↦ ENNReal.ofReal (f x) := by
      funext x
      rw [Real.eNorm_eq_ofReal (hf_pos x).le]
    rw [hEq, hlint]
    exact ENNReal.one_lt_top
  refine ⟨hf_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (hf_pos x).le)
    hf_cont.aestronglyMeasurable, hlint, ENNReal.toReal_one]

/-! ### Part 2: Compactly-Supported Moser Diffeomorphism via `ODE.nonautFlow` -/

private lemma nonautFlow_fderiv_hasDerivWithinAt {d : ℕ} (hd : 2 ≤ d)
    {X : ℝ → EuclideanSpaceD d → EuclideanSpaceD d}
    (hX_smooth : ∀ τ ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (X τ))
    (hX_iter : ∀ k : ℕ, ContinuousOn
      (fun p : ℝ × EuclideanSpaceD d ↦ iteratedFDeriv ℝ k (X p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hX_cont : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hX_fderiv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpaceD d ↦ fderiv ℝ (X p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ univ))
    {K : ℝ} (hX_deriv_le : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, ‖fderiv ℝ (X τ) x‖ ≤ K)
    (hX_lip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y, ‖X τ x - X τ y‖ ≤ K * ‖x - y‖)
    (x : EuclideanSpaceD d) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ fderiv ℝ (fun y ↦ ODE.nonautFlow X 0 1 0 y s) x)
        ((fderiv ℝ (X t) (ODE.nonautFlow X 0 1 0 x t)).comp
          (fderiv ℝ (fun y ↦ ODE.nonautFlow X 0 1 0 y t) x)) (Icc (0 : ℝ) 1) t := by
  let Φ : ℝ → EuclideanSpaceD d → EuclideanSpaceD d := fun t y ↦ ODE.nonautFlow X 0 1 0 y t
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let P : EuclideanSpaceD d → C(Icc (0 : ℝ) 1, EuclideanSpaceD d) := fun y ↦
    ⟨fun t ↦ Φ t.1 y,
      (ODE.continuousOn_nonautFlow h01 hX_cont hX_lip y).comp_continuous continuous_subtype_val
        fun t ↦ t.2⟩
  have hP_smooth : ContDiff ℝ ∞ P := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) := by
      rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
    simpa [htop] using ODE.contDiff_nonautFlow_path (n := (⊤ : ℕ∞)) h01 hX_cont
      (by simpa [htop] using hX_smooth) (fun k _ ↦ hX_iter k) hX_lip
  have hfderiv_Φ : ∀ (t : Icc (0 : ℝ) 1) (y : EuclideanSpaceD d),
      fderiv ℝ (Φ t.1) y = (ContinuousMap.evalCLM (R := ℝ) t).comp (fderiv ℝ P y) := by
    intro t y
    have h1 := (ContinuousMap.evalCLM (R := ℝ) t).hasFDerivAt.comp y
      ((hP_smooth.differentiable (by simp) y).hasFDerivAt)
    exact h1.fderiv
  have hΦ_cont_pair : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦ Φ p.2 p.1)
      (univ ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : Continuous (fun q : EuclideanSpaceD d × Icc (0 : ℝ) 1 ↦ P q.1 q.2) :=
      continuous_eval.comp (hP_smooth.continuous.prodMap continuous_id)
    have hproj : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦
        (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2)) (univ ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_fst.prodMk (continuous_projIcc.comp continuous_snd).continuousOn
    refine (h1.comp_continuousOn hproj).congr fun p hp ↦ ?_
    simp [P, Set.projIcc_of_mem zero_le_one hp.2]
  have hfderiv_Φ_cont_pair : ContinuousOn
      (fun p : EuclideanSpaceD d × ℝ ↦ fderiv ℝ (Φ p.2) p.1) (univ ×ˢ Icc (0 : ℝ) 1) := by
    have hDP_cont : Continuous (fun y : EuclideanSpaceD d ↦ fderiv ℝ P y) :=
      (hP_smooth.fderiv_right (m := ∞) (by simp)).continuous
    have heval_cont : Continuous
        (fun q : EuclideanSpaceD d × Icc (0 : ℝ) 1 ↦
          (ContinuousMap.evalCLM (R := ℝ) q.2).comp (fderiv ℝ P q.1)) := by
      let ev : (EuclideanSpaceD d →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpaceD d)) × Icc (0 : ℝ) 1 →
          EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d :=
        fun q ↦ (ContinuousMap.evalCLM (R := ℝ) q.2).comp q.1
      have hev_cont : Continuous ev := by
        rw [continuous_iff_continuousAt]
        rintro ⟨L₀, t₀⟩
        rw [Metric.continuousAt_iff]
        intro ε hε
        let b := EuclideanSpace.basisFun (Fin d) ℝ
        have hcont_eval_i : ∀ i : Fin d,
            ContinuousAt (fun q : (EuclideanSpaceD d →L[ℝ] C(Icc (0 : ℝ) 1, EuclideanSpaceD d)) ×
              Icc (0 : ℝ) 1 ↦ q.1 (b i) q.2) (L₀, t₀) := fun i ↦
          (continuous_eval.comp (((ContinuousLinearMap.apply ℝ _ (b i)).continuous.comp
            continuous_fst).prodMk continuous_snd)).continuousAt
        have hnorm_sum : ∀ L : EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d,
            ‖L‖ ≤ ∑ i : Fin d, ‖L (b i)‖ := by
          intro L
          refine ContinuousLinearMap.opNorm_le_bound L (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            fun v ↦ ?_
          have hv : v = ∑ i : Fin d, (v i) • b i := by
            ext j; simp [b, Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hv, map_sum]
          calc ‖∑ i : Fin d, L ((v i) • b i)‖
              ≤ ∑ i : Fin d, ‖L ((v i) • b i)‖ := norm_sum_le _ _
            _ = ∑ i : Fin d, |v i| * ‖L (b i)‖ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [map_smul, norm_smul, Real.norm_eq_abs]
            _ ≤ ∑ i : Fin d, ‖v‖ * ‖L (b i)‖ := by
                refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
            _ = (∑ i : Fin d, ‖L (b i)‖) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]
        have hd_pos : (0 : ℝ) < d := by positivity
        have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
        have hnear : ∀ᶠ q in 𝓝 (L₀, t₀), ∀ i : Fin d,
            ‖ev q (b i) - ev (L₀, t₀) (b i)‖ < ε / d := by
          rw [eventually_all]
          intro i
          have hc := Metric.continuousAt_iff.1 (hcont_eval_i i) (ε / d) (div_pos hε hd_pos)
          rcases hc with ⟨δ, hδ, hδ_lt⟩
          filter_upwards [Metric.ball_mem_nhds (L₀, t₀) hδ] with q hq
          simpa [ev, dist_eq_norm] using hδ_lt hq
        rcases Metric.eventually_nhds_iff.1 hnear with ⟨δ, hδ, hδ_prop⟩
        refine ⟨δ, hδ, fun {q} hq ↦ ?_⟩
        rw [dist_eq_norm]
        calc ‖ev q - ev (L₀, t₀)‖
            ≤ ∑ i : Fin d, ‖(ev q - ev (L₀, t₀)) (b i)‖ := hnorm_sum _
          _ < ∑ _i : Fin d, (ε / d) := by
              refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
              exact hδ_prop hq i
          _ = ε := by simp [mul_div_cancel₀ _ hd_pos.ne']
      exact hev_cont.comp (hDP_cont.prodMap continuous_id)
    have hproj : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦
        (p.1, Set.projIcc (0 : ℝ) 1 zero_le_one p.2)) (univ ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_fst.prodMk (continuous_projIcc.comp continuous_snd).continuousOn
    refine (heval_cont.comp_continuousOn hproj).congr fun p hp ↦ ?_
    have hp_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ) = p.2 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hp.2)
    have hfd := hfderiv_Φ (Set.projIcc (0 : ℝ) 1 zero_le_one p.2) p.1
    rw [hp_eq] at hfd
    exact hfd
  have hvar_int : ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ (Φ t) x = ContinuousLinearMap.id ℝ (EuclideanSpaceD d) +
        ∫ s in (0 : ℝ)..t, (fderiv ℝ (X s) (Φ s x)).comp (fderiv ℝ (Φ s) x) := by
    intro t ht
    have huIcc : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc h01 ht
    let G : EuclideanSpaceD d → ℝ → EuclideanSpaceD d := fun y s ↦ X s (Φ s y)
    let G' : EuclideanSpaceD d → ℝ → (EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d) :=
      fun y s ↦ (fderiv ℝ (X s) (Φ s y)).comp (fderiv ℝ (Φ s) y)
    have hG_cont : ContinuousOn G.uncurry (univ ×ˢ uIcc (0 : ℝ) t) := by
      have hmap : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦ (p.2, Φ p.2 p.1))
          (univ ×ˢ uIcc (0 : ℝ) t) :=
        continuousOn_snd.prodMk (hΦ_cont_pair.mono (prod_mono Subset.rfl huIcc))
      exact hX_cont.comp hmap fun p hp ↦ ⟨huIcc hp.2, mem_univ _⟩
    have hG'_cont : ContinuousOn G'.uncurry (univ ×ˢ uIcc (0 : ℝ) t) := by
      have h1 : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦ fderiv ℝ (X p.2) (Φ p.2 p.1))
          (univ ×ˢ uIcc (0 : ℝ) t) :=
        hX_fderiv_cont.comp (continuousOn_snd.prodMk
          (hΦ_cont_pair.mono (prod_mono Subset.rfl huIcc))) fun p hp ↦ ⟨huIcc hp.2, mem_univ _⟩
      have h2 : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦ fderiv ℝ (Φ p.2) p.1)
          (univ ×ˢ uIcc (0 : ℝ) t) :=
        hfderiv_Φ_cont_pair.mono (prod_mono Subset.rfl huIcc)
      exact (ContinuousLinearMap.compL ℝ (EuclideanSpaceD d) (EuclideanSpaceD d)
        (EuclideanSpaceD d)).continuous₂.comp_continuousOn (h1.prodMk h2)
    have hG_deriv : ∀ s ∈ uIcc (0 : ℝ) t, ∀ y ∈ (univ : Set (EuclideanSpaceD d)),
        HasFDerivAt (fun z ↦ G z s) (G' y s) y := by
      intro s hs y _
      have hs1 : s ∈ Icc (0 : ℝ) 1 := huIcc hs
      have hΦs : ContDiff ℝ ∞ (Φ s) :=
        ODE.contDiff_infty_nonautFlow h01 hs1 hX_smooth hX_iter hX_deriv_le
      exact ((hX_smooth s hs1).differentiable (by simp) (Φ s y)).hasFDerivAt.comp y
        (hΦs.differentiable (by simp) y).hasFDerivAt
    have hG_diffOn : ∀ s ∈ uIcc (0 : ℝ) t,
        DifferentiableOn ℝ (fun z ↦ G z s) univ := fun s hs y hy ↦
      (hG_deriv s hs y hy).differentiableAt.differentiableWithinAt
    have hG_fderiv_cont : ContinuousOn (fun p : EuclideanSpaceD d × ℝ ↦
        fderiv ℝ (fun z ↦ G z p.2) p.1) (univ ×ˢ uIcc (0 : ℝ) t) :=
      hG'_cont.congr fun p hp ↦ (hG_deriv p.2 hp.2 p.1 (mem_univ p.1)).fderiv
    have hint_fderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := volume) (x₀ := x) univ_mem hG_cont hG_diffOn hG_fderiv_cont
    have htotal : HasFDerivAt (Φ t)
        (ContinuousLinearMap.id ℝ (EuclideanSpaceD d) +
          ∫ s in (0 : ℝ)..t, fderiv ℝ (fun z ↦ G z s) x) x :=
      ((hasFDerivAt_id x).add hint_fderiv).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ ODE.nonautFlow_eq_integral h01 hX_cont hX_lip y ht)
    rw [htotal.fderiv]
    congr 1
    exact intervalIntegral.integral_congr fun s hs ↦ (hG_deriv s hs x (mem_univ x)).fderiv
  have hintegrand_cont : ContinuousOn
      (fun s : ℝ ↦ (fderiv ℝ (X s) (Φ s x)).comp (fderiv ℝ (Φ s) x)) (Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (X s) (Φ s x)) (Icc (0 : ℝ) 1) :=
      hX_fderiv_cont.comp
        (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow h01 hX_cont hX_lip x))
        fun s hs ↦ ⟨hs, mem_univ _⟩
    have h2 : ContinuousOn (fun s : ℝ ↦ fderiv ℝ (Φ s) x) (Icc (0 : ℝ) 1) :=
      hfderiv_Φ_cont_pair.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs ↦ ⟨mem_univ _, hs⟩
    exact (ContinuousLinearMap.compL ℝ (EuclideanSpaceD d) (EuclideanSpaceD d)
      (EuclideanSpaceD d)).continuous₂.comp_continuousOn (h1.prodMk h2)
  let H : ℝ → (EuclideanSpaceD d →L[ℝ] EuclideanSpaceD d) := fun s ↦
    (fderiv ℝ (X (Set.projIcc (0 : ℝ) 1 zero_le_one s))
      (Φ (Set.projIcc (0 : ℝ) 1 zero_le_one s) x)).comp
      (fderiv ℝ (Φ (Set.projIcc (0 : ℝ) 1 zero_le_one s)) x)
  have hH_cont : Continuous H :=
    hintegrand_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc (0 : ℝ) 1 zero_le_one s).2
  have hH_eq : ∀ s ∈ Icc (0 : ℝ) 1,
      H s = (fderiv ℝ (X s) (Φ s x)).comp (fderiv ℝ (Φ s) x) := by
    intro s hs
    have hs_eq : (Set.projIcc (0 : ℝ) 1 zero_le_one s : ℝ) = s :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs)
    dsimp [H]
    rw [hs_eq]
  intro t ht
  have hftc : HasDerivWithinAt (fun s ↦ ∫ u in (0 : ℝ)..s, H u) (H t) (Icc (0 : ℝ) 1) t :=
    (intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable 0 t)
      (hH_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hH_cont.continuousAt).hasDerivWithinAt
  rw [hH_eq t ht] at hftc
  refine (hftc.const_add (ContinuousLinearMap.id ℝ (EuclideanSpaceD d))).congr
    (fun s hs ↦ ?_) ?_
  · rw [hvar_int s hs]
    congr 1
    exact intervalIntegral.integral_congr fun u hu ↦ (hH_eq u (uIcc_subset_Icc h01 hs hu)).symm
  · rw [hvar_int t ht]
    congr 1
    exact intervalIntegral.integral_congr fun u hu ↦ (hH_eq u (uIcc_subset_Icc h01 ht hu)).symm

/-- **Compactly-supported Moser isotopy on a cubical shell** ($d \ge 2$):
given smooth strictly positive densities $f_0, f_1$ whose difference is compactly supported in
$U = (-R, R)^d \setminus \overline{(-r, r)^d}$ with $\int (f_1 - f_0) = 0$, there exists a smooth
diffeomorphism $\varphi$ fixing $U^c$ pointwise such that $f_1(\varphi(x))|\det D\varphi(x)| =
f_0(x)$ everywhere. -/
theorem exists_diffeomorph_compactMoser {d : ℕ} (hd : 2 ≤ d) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    {f₀ f₁ : EuclideanSpaceD d → ℝ}
    (hf₀_smooth : ContDiff ℝ ∞ f₀) (hf₀_pos : ∀ x, 0 < f₀ x)
    (hf₁_smooth : ContDiff ℝ ∞ f₁) (hf₁_pos : ∀ x, 0 < f₁ x)
    (hcs : HasCompactSupport (fun x ↦ f₁ x - f₀ x))
    (hsupp : tsupport (fun x ↦ f₁ x - f₀ x) ⊆ openCube d R \ closure (openCube d r))
    (hint : ∫ x, (f₁ x - f₀ x) = 0) :
    ∃ φ : EuclideanDiffeomorph d,
      (∀ x ∉ openCube d R \ closure (openCube d r), φ x = x) ∧
      (∀ x, f₁ (φ x) * |(fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det| = f₀ x) := by
  -- Step 1: Solve `vecDiv V = -(f₁ - f₀)` on the cubical shell.
  let h : EuclideanSpaceD d → ℝ := fun x ↦ -(f₁ x - f₀ x)
  have hh_smooth : ContDiff ℝ ∞ h := (hf₁_smooth.sub hf₀_smooth).neg
  have hh_supp : HasCompactSupport h := hcs.neg
  have hh_sub : tsupport h ⊆ openCube d R \ closure (openCube d r) := by
    have hEq : tsupport h = tsupport (fun x ↦ f₁ x - f₀ x) := tsupport_neg _
    rw [hEq]; exact hsupp
  have hh_int : ∫ x, h x = 0 := by
    dsimp [h]; rw [integral_neg, hint, neg_zero]
  obtain ⟨V, hV_smooth, hV_supp, hV_sub, hV_div⟩ :=
    exists_vecDiv_eq_cubicalShell hd hr hrR hh_smooth hh_supp hh_sub hh_int
  -- Step 2: Time-dependent Moser vector field `X t x = (f_t x)⁻¹ • V x`.
  let ft : ℝ → EuclideanSpaceD d → ℝ := fun t x ↦ (1 - t) * f₀ x + t * f₁ x
  have hft_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 < ft t x := by
    intro t ht x
    dsimp [ft]
    by_cases ht0 : t = 0
    · subst ht0; simpa using hf₀_pos x
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (hf₀_pos x).le)
        (mul_pos ht_pos (hf₁_pos x))
  have hft_uncurry : ContDiff ℝ ∞ (Function.uncurry ft) :=
    ((contDiff_const.sub contDiff_fst).mul (hf₀_smooth.comp contDiff_snd)).add
      (contDiff_fst.mul (hf₁_smooth.comp contDiff_snd))
  let X : ℝ → EuclideanSpaceD d → EuclideanSpaceD d := fun t x ↦ (ft t x)⁻¹ • V x
  have hX_smooth : ∀ τ ∈ Icc (0 : ℝ) 1, ContDiff ℝ ∞ (X τ) := by
    intro τ hτ
    have hft_τ : ContDiff ℝ ∞ (ft τ) :=
      (contDiff_const.mul hf₀_smooth).add (contDiff_const.mul hf₁_smooth)
    exact (hft_τ.inv fun x ↦ (hft_pos τ hτ x).ne').smul hV_smooth
  have hX_contDiffAt : ∀ p : ℝ × EuclideanSpaceD d, p.1 ∈ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ ∞ (Function.uncurry X) p := by
    rintro ⟨τ, x⟩ hτ
    have hft_at : ContDiffAt ℝ ∞ (Function.uncurry ft) (τ, x) := hft_uncurry.contDiffAt
    have hV_at : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpaceD d ↦ V q.2) (τ, x) :=
      (hV_smooth.comp contDiff_snd).contDiffAt
    exact (hft_at.inv (hft_pos τ hτ x).ne').smul hV_at
  have hX_iter : ∀ k : ℕ, ContinuousOn
      (fun p : ℝ × EuclideanSpaceD d ↦ iteratedFDeriv ℝ k (X p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro k p hp
    exact (TauCeti.continuousAt_iteratedFDeriv_slice (hX_contDiffAt p hp.1) k).continuousWithinAt
  have hX_cont : ContinuousOn (Function.uncurry X) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro p hp
    exact (hX_contDiffAt p hp.1).continuousAt.continuousWithinAt
  have hX_fderiv_cont : ContinuousOn
      (fun p : ℝ × EuclideanSpaceD d ↦ fderiv ℝ (X p.1) p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro p hp
    exact (TauCeti.contDiffAt_fderiv_slice (hX_contDiffAt p hp.1)).continuousAt.continuousWithinAt
  -- Uniform bound on `‖fderiv ℝ (X τ) x‖` using compact support `tsupport V`.
  obtain ⟨K, _, hX_deriv_le⟩ :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x, ‖fderiv ℝ (X τ) x‖ ≤ K := by
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport V) := isCompact_Icc.prod hV_supp
    have hcont_norm : ContinuousOn
        (fun p : ℝ × EuclideanSpaceD d ↦ ‖fderiv ℝ (X p.1) p.2‖) (Icc (0 : ℝ) 1 ×ˢ tsupport V) :=
      (hX_fderiv_cont.mono (prod_mono Subset.rfl (subset_univ _))).norm
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_norm
    refine ⟨max C 0, le_max_right C 0, fun τ hτ x ↦ ?_⟩
    by_cases hx : x ∈ tsupport V
    · have hb := hC (τ, x) ⟨hτ, hx⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
      exact hb.trans (le_max_left C 0)
    · have hev : X τ =ᶠ[𝓝 x] fun _ ↦ (0 : EuclideanSpaceD d) := by
        filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds hx] with y hy
        simp [X, image_eq_zero_of_notMem_tsupport hy]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right C 0
  have hX_lip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y, ‖X τ x - X τ y‖ ≤ K * ‖x - y‖ := fun τ hτ x y ↦
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hX_smooth τ hτ).differentiable (by simp) z)
      (fun z _ ↦ hX_deriv_le τ hτ z) (mem_univ y) (mem_univ x)
  -- Step 3: Build the global flow diffeomorphism `φ`.
  let Φ : ℝ → EuclideanSpaceD d → EuclideanSpaceD d := fun t x ↦ ODE.nonautFlow X 0 1 0 x t
  let φ_fwd : EuclideanSpaceD d → EuclideanSpaceD d := fun x ↦ Φ 1 x
  let φ_bwd : EuclideanSpaceD d → EuclideanSpaceD d := fun y ↦ ODE.nonautFlow X 0 1 1 y 0
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hφ_fwd_smooth : ContDiff ℝ ∞ φ_fwd :=
    ODE.contDiff_infty_nonautFlow h01 h11 hX_smooth hX_iter hX_deriv_le
  have hφ_bwd_smooth : ContDiff ℝ ∞ φ_bwd :=
    ODE.contDiff_infty_nonautFlow h11 h01 hX_smooth hX_iter hX_deriv_le
  have hleft : Function.LeftInverse φ_bwd φ_fwd := fun x ↦
    ODE.nonautFlow_inv h01 h11 hX_cont hX_lip x
  have hright : Function.RightInverse φ_bwd φ_fwd := fun y ↦
    ODE.nonautFlow_inv h11 h01 hX_cont hX_lip y
  let φ : EuclideanDiffeomorph d :=
    mkEuclideanDiffeomorph φ_fwd φ_bwd hleft hright hφ_fwd_smooth hφ_bwd_smooth
  have hfix : ∀ x ∉ openCube d R \ closure (openCube d r), φ x = x := by
    intro x hx
    have hxV : x ∉ tsupport V := fun hmem ↦ hx (hV_sub hmem)
    exact ODE.nonautFlow_eq_const_of_notMem h01 h11 hX_cont hX_lip
      (fun τ _ y hy ↦ by simp [X, image_eq_zero_of_notMem_tsupport hy]) hxV
  -- Step 4: Prove the Jacobian density identity pointwise at every `x`.
  refine ⟨φ, hfix, fun x ↦ ?_⟩
  have hDΦ_deriv := nonautFlow_fderiv_hasDerivWithinAt hd hX_smooth hX_iter hX_cont hX_fderiv_cont
    hX_deriv_le hX_lip x
  let M : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ toMatCLM d (fderiv ℝ (Φ t) x)
  let A : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ toMatCLM d (fderiv ℝ (X t) (Φ t x))
  have hA_cont : ContinuousOn A (Icc (0 : ℝ) 1) :=
    (toMatCLM d).continuous.comp_continuousOn
      (hX_fderiv_cont.comp
        (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow h01 hX_cont hX_lip x))
        fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hM_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt M (A t * M t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hc := (toMatCLM d).hasFDerivAt.comp_hasDerivWithinAt t (hDΦ_deriv t ht)
    exact hc.congr_deriv (toMatCLM_comp _ _)
  have hM0 : M 0 = 1 := by
    have hΦ0 : Φ 0 = id := funext fun y ↦ ODE.nonautFlow_init X h01 y
    simp [M, hΦ0, toMatCLM_id]
  have hdet_pos : 0 < (M 1).det := by
    rw [Matrix.det_eq_exp_integral_trace_mul ordConnected_Icc hA_cont hM_deriv h01 h11,
      hM0, Matrix.det_one, mul_one]
    exact Real.exp_pos _
  -- Show `g t := ft t (Φ t x) * (M t).det` has zero derivative on `Icc (0 : ℝ) 1`.
  let g : ℝ → ℝ := fun t ↦ ft t (Φ t x) * (M t).det
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc (0 : ℝ) 1) t := by
    intro t ht
    have hΦ_t : HasDerivWithinAt (fun s ↦ Φ s x) (X t (Φ t x)) (Icc (0 : ℝ) 1) t :=
      ODE.hasDerivWithinAt_nonautFlow h01 hX_cont hX_lip x ht
    have hf0_t : HasDerivWithinAt (fun s ↦ f₀ (Φ s x))
        (fderiv ℝ f₀ (Φ t x) (X t (Φ t x))) (Icc (0 : ℝ) 1) t :=
      (hf₀_smooth.differentiable (by simp) (Φ t x)).hasFDerivAt.comp_hasDerivWithinAt t hΦ_t
    have hf1_t : HasDerivWithinAt (fun s ↦ f₁ (Φ s x))
        (fderiv ℝ f₁ (Φ t x) (X t (Φ t x))) (Icc (0 : ℝ) 1) t :=
      (hf₁_smooth.differentiable (by simp) (Φ t x)).hasFDerivAt.comp_hasDerivWithinAt t hΦ_t
    have hft_t : HasDerivWithinAt (fun s ↦ ft s (Φ s x))
        ((f₁ (Φ t x) - f₀ (Φ t x)) + fderiv ℝ (ft t) (Φ t x) (X t (Φ t x))) (Icc (0 : ℝ) 1) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ (1 - s) * f₀ (Φ s x))
          ((-1) * f₀ (Φ t x) + (1 - t) * fderiv ℝ f₀ (Φ t x) (X t (Φ t x))) (Icc (0 : ℝ) 1) t :=
        ((hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : ℝ)).sub (hasDerivWithinAt_id t _)).mul hf0_t
          |>.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ s * f₁ (Φ s x))
          (1 * f₁ (Φ t x) + t * fderiv ℝ f₁ (Φ t x) (X t (Φ t x))) (Icc (0 : ℝ) 1) t :=
        (hasDerivWithinAt_id t (Icc (0 : ℝ) 1)).mul hf1_t
      have hsum := h1.add h2
      have hfd_ft : fderiv ℝ (ft t) (Φ t x) (X t (Φ t x)) =
          (1 - t) * fderiv ℝ f₀ (Φ t x) (X t (Φ t x)) + t * fderiv ℝ f₁ (Φ t x) (X t (Φ t x)) := by
        have hd1 : HasFDerivAt (ft t)
            ((1 - t) • fderiv ℝ f₀ (Φ t x) + t • fderiv ℝ f₁ (Φ t x)) (Φ t x) :=
          ((hf₀_smooth.differentiable (by simp) (Φ t x)).hasFDerivAt.const_mul (1 - t)).add
            ((hf₁_smooth.differentiable (by simp) (Φ t x)).hasFDerivAt.const_mul t)
        rw [hd1.fderiv]
        simp [smul_eq_mul]
      refine hsum.congr_deriv ?_
      rw [hfd_ft]
      ring
    have hdet_t : HasDerivWithinAt (fun s ↦ (M s).det)
        ((A t).trace * (M t).det) (Icc (0 : ℝ) 1) t :=
      Matrix.hasDerivWithinAt_det_of_mul_left (hM_deriv t ht)
    have hprod := hft_t.mul hdet_t
    refine hprod.congr_deriv ?_
    have htrace : (A t).trace = vecDiv (X t) (Φ t x) :=
      (vecDiv_eq_trace_toMatrix (X t) (Φ t x)).symm
    have hdiv_prod :
        fderiv ℝ (ft t) (Φ t x) (X t (Φ t x)) + ft t (Φ t x) * vecDiv (X t) (Φ t x) =
          vecDiv V (Φ t x) := by
      have hft_diff : DifferentiableAt ℝ (ft t) (Φ t x) :=
        (((contDiff_const.mul hf₀_smooth).add (contDiff_const.mul hf₁_smooth)).differentiable
          (by simp) (Φ t x))
      have hX_diff : DifferentiableAt ℝ (X t) (Φ t x) :=
        (hX_smooth t ht).differentiable (by simp) (Φ t x)
      rw [← vecDiv_smul_fun hft_diff hX_diff]
      have hEq : (fun y ↦ ft t y • X t y) = V := by
        funext y
        dsimp [X]
        rw [smul_smul, mul_inv_cancel₀ (hft_pos t ht y).ne', one_smul]
      rw [hEq]
    rw [htrace]
    have hdivV := hV_div (Φ t x)
    dsimp [h] at hdivV
    linear_combination (M t).det * hdiv_prod + (M t).det * hdivV
  have hg_const : g 1 = g 0 := by
    refine Convex.is_const_of_fderivWithin_eq_zero (convex_Icc (0 : ℝ) 1)
      (fun t ht ↦ (hg_deriv t ht).hasFDerivWithinAt.differentiableWithinAt)
      (fun t ht ↦ ?_) h11 h01
    rw [(hg_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    ext
    simp
  have h1det : (M 1).det = (fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det :=
    det_toMatCLM _
  have habs_eq : |(fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x).det| = (M 1).det := by
    rw [← h1det, abs_of_pos hdet_pos]
  rw [habs_eq]
  have hg1 : g 1 = f₁ (φ x) * (M 1).det := by simp [g, ft, φ, φ_fwd]
  have hg0 : g 0 = f₀ x := by simp [g, ft, hM0, Φ]
  linarith

/-! ### Part 3: Single-Step Cubical Density Matching -/

/-- **Single-step cubical density matching** ($d \ge 2$):
given smooth strictly positive probability densities $f, g$ agreeing on `openCube d r₁` where
`closure (openCube d r₀) ⊆ openCube d r₁`, and any target radius `r' > r₁`, there exists a
diffeomorphism $\varphi$ fixing `closure (openCube d r₀)` pointwise whose pushforward of $f$
matches $g$ on `openCube d (r' + 1 / 2)`. -/
theorem exists_diffeomorph_match_on_cube {d : ℕ} (hd : 2 ≤ d)
    {r₀ r₁ r' : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hr₀₁ : closure (openCube d r₀) ⊆ openCube d r₁)
    (hr₁r' : r₁ < r')
    {f g : EuclideanSpaceD d → ℝ}
    (hf_smooth : ContDiff ℝ ∞ f) (hf_pos : ∀ x, 0 < f x)
    (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1)
    (hg_smooth : ContDiff ℝ ∞ g) (hg_pos : ∀ x, 0 < g x)
    (hg_int : Integrable g volume) (hg_one : ∫ x, g x = 1)
    (hagree : ∀ x ∈ openCube d r₁, f x = g x) :
    ∃ φ : EuclideanDiffeomorph d,
      (∀ x ∈ closure (openCube d r₀), φ x = x) ∧
      (∀ y ∈ openCube d (r' + 1 / 2), pushforwardDensity φ f y = g y) := by
  have hr₀_lt_r' : r₀ < r' := by
    by_cases hr0 : r₀ = 0
    · linarith
    · have hr0_pos : 0 < r₀ := lt_of_le_of_ne hr₀ (Ne.symm hr0)
      let x₀ : EuclideanSpaceD d := (EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ r₀)
      have hx₀_mem : x₀ ∈ closure (openCube d r₀) := by
        rw [closure_openCube_eq_closedCube hr0_pos, mem_closedCube_iff]
        intro i
        simp [x₀, abs_of_pos hr0_pos]
      have hx₀_r1 := (mem_openCube_iff.1 (hr₀₁ hx₀_mem)) ⟨0, by omega⟩
      have hx₀_val : x₀ ⟨0, by omega⟩ = r₀ := by simp [x₀]
      rw [hx₀_val, abs_of_pos hr0_pos] at hx₀_r1
      linarith
  -- Step 1: Compare tail integrals outside `openCube d r₁`.
  have hm_cube : ∀ ρ : ℝ, MeasurableSet (openCube d ρ) := fun ρ ↦
    (isOpen_openCube d ρ).measurableSet
  have htail_eq : ∫ x in (openCube d r₁)ᶜ, f x = ∫ x in (openCube d r₁)ᶜ, g x := by
    have hf_split := integral_add_compl (hm_cube r₁) hf_int
    have hg_split := integral_add_compl (hm_cube r₁) hg_int
    have hinner : ∫ x in openCube d r₁, f x = ∫ x in openCube d r₁, g x :=
      setIntegral_congr_fun (hm_cube r₁) hagree
    linarith
  have hg_lt_tail : ∫ x in openCube d (r' + 1) \ openCube d r₁, g x <
      ∫ x in (openCube d r₁)ᶜ, f x := by
    rw [htail_eq]
    have hdisj : Disjoint (openCube d (r' + 1) \ openCube d r₁) (openCube d (r' + 1))ᶜ :=
      disjoint_compl_right.mono_left sdiff_subset
    have hunion : (openCube d (r' + 1) \ openCube d r₁) ∪ (openCube d (r' + 1))ᶜ =
        (openCube d r₁)ᶜ := by
      ext x
      simp only [mem_union, Set.mem_sdiff, mem_compl_iff]
      constructor
      · rintro (⟨_, h2⟩ | h)
        · exact h2
        · exact fun hr1 ↦ h (openCube_mono (by linarith) hr1)
      · intro hr1
        by_cases h : x ∈ openCube d (r' + 1)
        · exact Or.inl ⟨h, hr1⟩
        · exact Or.inr h
    rw [← hunion, setIntegral_union hdisj (hm_cube (r' + 1)).compl
      hg_int.integrableOn hg_int.integrableOn]
    have hpos_outer : 0 < ∫ x in (openCube d (r' + 1))ᶜ, g x := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦ (hg_pos x).le)
        hg_int.integrableOn]
      have hsupp_g : Function.support g = univ :=
        eq_univ_iff_forall.2 fun x ↦ (hg_pos x).ne'
      rw [hsupp_g, univ_inter]
      have hbox_sub :
          openBox (fun _ : Fin d ↦ r' + 2) (fun _ ↦ r' + 3) ⊆ (openCube d (r' + 1))ᶜ := by
        intro x hx hcube
        have h0 := (mem_openBox_iff.1 hx) ⟨0, by omega⟩
        have hc := abs_lt.1 ((mem_openCube_iff.1 hcube) ⟨0, by omega⟩)
        linarith [h0.1, hc.2]
      have hbox_ne : (openBox (fun _ : Fin d ↦ r' + 2) (fun _ ↦ r' + 3)).Nonempty := by
        refine ⟨(EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ r' + 5 / 2), ?_⟩
        rw [mem_openBox_iff]
        intro i
        simp only [mem_Ioo]
        have hval : ((EuclideanSpace.equiv (Fin d) ℝ).symm (fun _ ↦ r' + 5 / 2)) i = r' + 5 / 2 :=
          by simp
        rw [hval]
        constructor <;> linarith
      exact ((isOpen_openBox _ _).measure_pos volume hbox_ne).trans_le (measure_mono hbox_sub)
    linarith
  -- Step 2: Choose `R > r' + 3` such that `∫_{Q_{R-1} \ Q_{r₁}} f > ∫_{Q_{r'+1} \ Q_{r₁}} g`.
  have htend : Tendsto (fun n : ℕ ↦ ∫ x in openCube d (n : ℝ) \ openCube d r₁, f x) atTop
      (𝓝 (∫ x in (openCube d r₁)ᶜ, f x)) := by
    have hEq : ∀ n : ℕ, ∫ x in openCube d (n : ℝ) \ openCube d r₁, f x =
        ∫ x, (openCube d (n : ℝ) \ openCube d r₁).indicator f x := fun n ↦
      (integral_indicator ((hm_cube n).diff (hm_cube r₁))).symm
    have hEq_lim : ∫ x in (openCube d r₁)ᶜ, f x = ∫ x, (openCube d r₁)ᶜ.indicator f x :=
      (integral_indicator (hm_cube r₁).compl).symm
    simp_rw [hEq, hEq_lim]
    refine tendsto_integral_of_dominated_convergence f
      (fun n ↦ hf_smooth.continuous.aestronglyMeasurable.indicator ((hm_cube n).diff (hm_cube r₁)))
      hf_int (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · by_cases hx : x ∈ openCube d (n : ℝ) \ openCube d r₁
      · simp [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_pos (hf_pos x)]
      · simp [Set.indicator_of_notMem hx, (hf_pos x).le]
    · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hxN : x ∈ openCube d (n : ℝ) := by
        rw [mem_openCube_iff]
        intro i
        have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
        have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        linarith
      by_cases hr1 : x ∈ openCube d r₁
      · simp [Set.indicator_of_notMem, hr1]
      · simp [Set.indicator_of_mem, hxN, hr1]
  have hev_gt : ∀ᶠ n : ℕ in atTop,
      ∫ x in openCube d (r' + 1) \ openCube d r₁, g x <
        ∫ x in openCube d (n : ℝ) \ openCube d r₁, f x :=
    htend.eventually (Ioi_mem_nhds hg_lt_tail)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hev_gt
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (r' + 3)
  set N : ℕ := max N₁ N₂
  set R : ℝ := (N : ℝ) + 1
  have hR_gt : r' + 3 < R - 1 := by
    have h1 : (N₂ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (le_max_right N₁ N₂)
    dsimp [R]; linarith
  have hR_int : ∫ x in openCube d (r' + 1) \ openCube d r₁, g x <
      ∫ x in openCube d (R - 1) \ openCube d r₁, f x := by
    have hEq : R - 1 = (N : ℝ) := by dsimp [R]; ring
    rw [hEq]
    exact hN₁ N (le_max_left N₁ N₂)
  -- Step 3: Smooth cutoffs `η`, `ζ` and normalized bump `θ` in `Q_{R-1} \ \bar{Q}_{r'+1}`.
  let η : EuclideanSpaceD d → ℝ := cubeCutoff d (r' + 1 / 2) (r' + 1)
  let ζ : EuclideanSpaceD d → ℝ := fun x ↦ 1 - cubeCutoff d (R - 1) (R - 1 / 2) x
  have hη_smooth : ContDiff ℝ ∞ η := contDiff_cubeCutoff d _ _
  have hζ_smooth : ContDiff ℝ ∞ ζ := contDiff_const.sub (contDiff_cubeCutoff d _ _)
  let aθ : Fin d → ℝ := fun j ↦ if j = ⟨0, by omega⟩ then r' + 1 else -(R - 1)
  let bθ : Fin d → ℝ := fun _ ↦ R - 1
  have habθ : ∀ j, aθ j < bθ j := by
    intro j; dsimp [aθ, bθ]; split_ifs <;> linarith
  obtain ⟨θ, hθ_smooth, hθ_nonneg, hθ_cs, hθ_sub, hθ_int⟩ := exists_normalizedBump_openBox habθ
  have hθ_in_shell : tsupport θ ⊆ openCube d (R - 1) \ closedCube d (r' + 1) := by
    refine hθ_sub.trans fun x hx ↦ ⟨?_, fun hc ↦ ?_⟩
    · rw [mem_openCube_iff]
      intro j
      have hj := (mem_openBox_iff.1 hx) j
      dsimp [aθ, bθ] at hj
      split_ifs at hj
      · exact abs_lt.2 ⟨by linarith [hj.1], hj.2⟩
      · exact abs_lt.2 ⟨hj.1, hj.2⟩
    · have h0 := (mem_openBox_iff.1 hx) ⟨0, by omega⟩
      dsimp [aθ, bθ] at h0
      have hc0 := abs_le.1 ((mem_closedCube_iff.1 hc) ⟨0, by omega⟩)
      linarith [h0.1, hc0.2]
  -- Step 4: Show `Δ = ∫ (f - (η * g + ζ * f)) > 0`.
  let base : EuclideanSpaceD d → ℝ := fun x ↦ η x * g x + ζ x * f x
  let diffBase : EuclideanSpaceD d → ℝ := fun x ↦ f x - base x
  have hdiffBase_smooth : ContDiff ℝ ∞ diffBase :=
    hf_smooth.sub ((hη_smooth.mul hg_smooth).add (hζ_smooth.mul hf_smooth))
  have hdiffBase_zero_out : ∀ x, x ∉ openCube d (R - 1 / 2) → diffBase x = 0 := by
    intro x hx
    have hη0 : η x = 0 := cubeCutoff_eq_zero_of_notMem_openCube (by linarith) fun h ↦
      hx (openCube_mono (by linarith) h)
    have hζ1 : ζ x = 1 := by
      dsimp [ζ]; rw [cubeCutoff_eq_zero_of_notMem_openCube (by linarith) hx]; ring
    simp [diffBase, base, hη0, hζ1]
  have hdiffBase_cs : HasCompactSupport diffBase :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedCube d (R - 1 / 2)) fun x hx ↦ by
      by_contra hnot
      exact hx (hdiffBase_zero_out x fun ho ↦ hnot (openCube_subset_closedCube _ _ ho))
  have hdiffBase_int : Integrable diffBase volume :=
    hdiffBase_smooth.continuous.integrable_of_hasCompactSupport hdiffBase_cs
  set Δ : ℝ := ∫ x, diffBase x
  have hΔ_pos : 0 < Δ := by
    let S : Set (EuclideanSpaceD d) := openCube d (R - 1) \ openCube d r₁
    have hSm : MeasurableSet S := (hm_cube (R - 1)).diff (hm_cube r₁)
    have hsplit : Δ = (∫ x in S, diffBase x) + ∫ x in Sᶜ, diffBase x :=
      (integral_add_compl hSm hdiffBase_int).symm
    have hSc_nonneg : 0 ≤ ∫ x in Sᶜ, diffBase x := by
      refine setIntegral_nonneg hSm.compl fun x hx ↦ ?_
      by_cases hr1 : x ∈ openCube d r₁
      · have hη1 : η x = 1 := cubeCutoff_eq_one_of_mem_closedCube (by linarith)
          (openCube_subset_closedCube _ _ (openCube_mono (by linarith) hr1))
        have hζ0 : ζ x = 0 := by
          dsimp [ζ]
          rw [cubeCutoff_eq_one_of_mem_closedCube (by linarith)
            (openCube_subset_closedCube _ _ (openCube_mono (by linarith) hr1))]
          ring
        simp [diffBase, base, hη1, hζ0, hagree x hr1]
      · have hnotR : x ∉ openCube d (R - 1) := fun hR ↦ hx ⟨hR, hr1⟩
        have hη0 : η x = 0 := cubeCutoff_eq_zero_of_notMem_openCube (by linarith) fun h ↦
          hnotR (openCube_mono (by linarith) h)
        have hζle : ζ x ≤ 1 := by
          dsimp [ζ]; linarith [cubeCutoff_nonneg d (R - 1) (R - 1 / 2) x]
        dsimp [diffBase, base]
        rw [hη0, zero_mul, zero_add]
        nlinarith [hf_pos x]
    have hS_ge : (∫ x in S, f x) - ∫ x in openCube d (r' + 1) \ openCube d r₁, g x ≤
        ∫ x in S, diffBase x := by
      let S' : Set (EuclideanSpaceD d) := openCube d (r' + 1) \ openCube d r₁
      have hS'm : MeasurableSet S' := (hm_cube (r' + 1)).diff (hm_cube r₁)
      have hS'_sub : S' ⊆ S := sdiff_subset_sdiff_left (openCube_mono (by linarith))
      have hpt : ∀ x ∈ S, f x - S'.indicator g x ≤ diffBase x := by
        intro x hx
        have hζ0 : ζ x = 0 := by
          dsimp [ζ]
          rw [cubeCutoff_eq_one_of_mem_closedCube (by linarith)
            (openCube_subset_closedCube _ _ hx.1)]
          ring
        dsimp [diffBase, base]
        rw [hζ0, zero_mul, add_zero]
        by_cases hx' : x ∈ S'
        · rw [Set.indicator_of_mem hx']
          nlinarith [cubeCutoff_le_one d (r' + 1 / 2) (r' + 1) x, hg_pos x]
        · rw [Set.indicator_of_notMem hx']
          have hnot_r' : x ∉ openCube d (r' + 1) := fun h ↦ hx' ⟨h, hx.2⟩
          have hη0 : η x = 0 := cubeCutoff_eq_zero_of_notMem_openCube (by linarith) hnot_r'
          rw [hη0, zero_mul]
      have hint_ind : IntegrableOn (S'.indicator g) S volume :=
        (hg_int.indicator hS'm).integrableOn
      have hle : ∫ x in S, (f x - S'.indicator g x) ≤ ∫ x in S, diffBase x :=
        setIntegral_mono_on (hf_int.integrableOn.sub hint_ind)
          hdiffBase_int.integrableOn hSm hpt
      rw [integral_sub hf_int.integrableOn hint_ind] at hle
      have hind_eq : ∫ x in S, S'.indicator g x = ∫ x in S', g x := by
        rw [setIntegral_indicator hS'm, inter_eq_self_of_subset_right hS'_sub]
      rwa [hind_eq] at hle
    linarith
  -- Step 5: Choose `ε > 0`, `c > 0` and build `gTilde`.
  let w : EuclideanSpaceD d → ℝ := fun x ↦ (1 - η x) * (1 - ζ x)
  have hw_smooth : ContDiff ℝ ∞ w :=
    (contDiff_const.sub hη_smooth).mul (contDiff_const.sub hζ_smooth)
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦
    mul_nonneg (sub_nonneg.2 (cubeCutoff_le_one _ _ _ x))
      (by dsimp [ζ]; linarith [cubeCutoff_nonneg d (R - 1) (R - 1 / 2) x])
  have hw_cs : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedCube d (R - 1 / 2)) fun x hx ↦ by
      by_contra hnot
      have hζ1 : ζ x = 1 := by
        dsimp [ζ]
        rw [cubeCutoff_eq_zero_of_notMem_openCube (by linarith) fun ho ↦
          hnot (openCube_subset_closedCube _ _ ho)]
        ring
      exact hx (by simp [w, hζ1])
  have hw_int : Integrable w volume := hw_smooth.continuous.integrable_of_hasCompactSupport hw_cs
  set M : ℝ := ∫ x, w x
  have hM_nonneg : 0 ≤ M := integral_nonneg hw_nonneg
  set ε : ℝ := Δ / (2 * (M + 1))
  have hε_pos : 0 < ε := div_pos hΔ_pos (by linarith)
  set c : ℝ := Δ - ε * M
  have hc_pos : 0 < c := by
    have hlt : ε * M < Δ := by
      dsimp [ε]
      have hden : 0 < 2 * (M + 1) := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    dsimp [c]; linarith
  let gTilde : EuclideanSpaceD d → ℝ := fun x ↦ base x + ε * w x + c * θ x
  have hgTilde_smooth : ContDiff ℝ ∞ gTilde :=
    (((hη_smooth.mul hg_smooth).add (hζ_smooth.mul hf_smooth)).add
      (contDiff_const.mul hw_smooth)).add (contDiff_const.mul hθ_smooth)
  have hgTilde_pos : ∀ x, 0 < gTilde x := by
    intro x
    have hcθ : 0 ≤ c * θ x := mul_nonneg hc_pos.le (hθ_nonneg x)
    have hη0 : 0 ≤ η x := cubeCutoff_nonneg d (r' + 1 / 2) (r' + 1) x
    have hζ0 : 0 ≤ ζ x := by dsimp [ζ]; linarith [cubeCutoff_le_one d (R - 1) (R - 1 / 2) x]
    have hbase_pos : 0 < base x + ε * w x := by
      dsimp [base, w]
      rcases hη0.eq_or_lt with hηeq | hηpos
      · rcases hζ0.eq_or_lt with hζeq | hζpos
        · rw [← hηeq, ← hζeq]; linarith
        · have h2 : 0 < ζ x * f x := mul_pos hζpos (hf_pos x)
          have h3 : 0 ≤ ε * ((1 - η x) * (1 - ζ x)) := mul_nonneg hε_pos.le (hw_nonneg x)
          rw [← hηeq] at h3 ⊢
          linarith
      · have h1 : 0 < η x * g x := mul_pos hηpos (hg_pos x)
        have h2 : 0 ≤ ζ x * f x := mul_nonneg hζ0 (hf_pos x).le
        have h3 : 0 ≤ ε * ((1 - η x) * (1 - ζ x)) := mul_nonneg hε_pos.le (hw_nonneg x)
        linarith
    dsimp [gTilde]; linarith
  have hgTilde_eq_g : ∀ x ∈ openCube d (r' + 1 / 2), gTilde x = g x := by
    intro x hx
    have hη1 : η x = 1 :=
      cubeCutoff_eq_one_of_mem_closedCube (by linarith) (openCube_subset_closedCube _ _ hx)
    have hζ0 : ζ x = 0 := by
      dsimp [ζ]
      rw [cubeCutoff_eq_one_of_mem_closedCube (by linarith)
        (openCube_subset_closedCube _ _ (openCube_mono (by linarith) hx))]
      ring
    have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      (hθ_in_shell hmem).2 (openCube_subset_closedCube _ _ (openCube_mono (by linarith) hx))
    simp [gTilde, base, w, hη1, hζ0, hθ0]
  have hdiff_zero_out : ∀ x, x ∉ openCube d (R - 1 / 2) → gTilde x - f x = 0 := by
    intro x hx
    have hdb := hdiffBase_zero_out x hx
    have hζ1 : ζ x = 1 := by
      dsimp [ζ]; rw [cubeCutoff_eq_zero_of_notMem_openCube (by linarith) hx]; ring
    have hw0 : w x = 0 := by simp [w, hζ1]
    have hθ0 : θ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
      hx (openCube_mono (by linarith) (hθ_in_shell hmem).1)
    dsimp [gTilde, diffBase] at hdb ⊢
    rw [hw0, hθ0, mul_zero, mul_zero]
    linarith
  have hdiff_zero_in : ∀ x ∈ openCube d r₁, gTilde x - f x = 0 := by
    intro x hx
    rw [hgTilde_eq_g x (openCube_mono (by linarith) hx), hagree x hx, sub_self]
  have hdiff_cs : HasCompactSupport (fun x ↦ gTilde x - f x) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedCube d (R - 1 / 2)) fun x hx ↦ by
      by_contra hnot
      exact hx (hdiff_zero_out x fun ho ↦ hnot (openCube_subset_closedCube _ _ ho))
  have hdiff_supp : tsupport (fun x ↦ gTilde x - f x) ⊆ openCube d R \ closure (openCube d r₀) := by
    let S : Set (EuclideanSpaceD d) := closedCube d (R - 1 / 2) ∩ (openCube d r₁)ᶜ
    have hS_closed : IsClosed S :=
      (isClosed_closedCube _ _).inter (isOpen_openCube d r₁).isClosed_compl
    have hsub_S : Function.support (fun x ↦ gTilde x - f x) ⊆ S := by
      intro x hx
      refine ⟨?_, fun hr1 ↦ hx (hdiff_zero_in x hr1)⟩
      by_contra hnot
      exact hx (hdiff_zero_out x fun ho ↦ hnot (openCube_subset_closedCube _ _ ho))
    refine (closure_minimal hsub_S hS_closed).trans fun x hx ↦ ⟨?_, ?_⟩
    · exact closedCube_subset_openCube (by linarith) hx.1
    · exact fun hc ↦ hx.2 (hr₀₁ hc)
  have hdiff_int : ∫ x, (gTilde x - f x) = 0 := by
    have hEq : (fun x ↦ gTilde x - f x) = fun x ↦ (-diffBase x + ε * w x) + c * θ x := by
      funext x; dsimp [gTilde, diffBase]; ring
    rw [hEq]
    have hθ_intable : Integrable θ volume :=
      hθ_smooth.continuous.integrable_of_hasCompactSupport hθ_cs
    have hneg_int : Integrable (fun x ↦ -diffBase x) volume := hdiffBase_int.neg
    have h1 : Integrable (fun x ↦ -diffBase x + ε * w x) volume :=
      hneg_int.add (hw_int.const_mul ε)
    rw [integral_add h1 (hθ_intable.const_mul c),
      integral_add hneg_int (hw_int.const_mul ε),
      integral_neg, integral_const_mul, integral_const_mul, hθ_int, mul_one]
    dsimp [c, M, Δ]
    ring
  -- Step 6: Apply Part 2 (compactly-supported Moser isotopy).
  obtain ⟨φ, hφ_fix, hφ_jac⟩ := exists_diffeomorph_compactMoser hd hr₀ (by linarith)
    hf_smooth hf_pos hgTilde_smooth hgTilde_pos hdiff_cs hdiff_supp hdiff_int
  refine ⟨φ, fun x hx ↦ hφ_fix x (fun hmem ↦ hmem.2 hx), fun y hy ↦ ?_⟩
  rw [pushforwardDensity_eq_of_jacobian φ hφ_jac y, hgTilde_eq_g y hy]

/-! ### Part 4: Back-and-Forth Recursion and Unconditional Lemma 1 for $d \ge 2$ -/

private structure MatchState (d : ℕ) (f₁ f₂ : EuclideanSpaceD d → ℝ) where
  r : ℝ
  s : ℝ
  hr : 0 ≤ r
  hs : 0 ≤ s
  hrs : closure (openCube d r) ⊆ openCube d s
  F : EuclideanDiffeomorph d
  G : EuclideanDiffeomorph d
  hagree : ∀ x ∈ openCube d s, pushforwardDensity F f₁ x = pushforwardDensity G f₂ x

private lemma exists_radius_cover_image {d : ℕ} (Φ : EuclideanDiffeomorph d) (R₀ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedCube d R₀, Φ x ∈ openCube d M := by
  have hcomp : IsCompact (Φ '' closedCube d R₀) := (isCompact_closedCube d R₀).image Φ.continuous
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn continuousOn_id
  refine ⟨max C 0 + 1, by linarith [le_max_right C 0], fun x hx ↦ ?_⟩
  rw [mem_openCube_iff]
  intro i
  have h1 : ‖Φ x‖ ≤ C := hC (Φ x) ⟨x, hx, rfl⟩
  have h2 : |Φ x i| ≤ ‖Φ x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Φ x) i
  linarith [le_max_left C 0]

/-- **Lemma 1 (`\label{lem:mapping-distributions}`, `main.tex:144-146`) for $d \ge 2$**:
for any two probability measures $p_1, p_2$ on $\mathbb{R}^d$ ($d \ge 2$) with smooth strictly
positive probability densities $f_1, f_2$, there exists a smooth diffeomorphism
$\boldsymbol{\varphi}\colon \mathbb{R}^d \to \mathbb{R}^d$ such that
$\boldsymbol{\varphi}_* p_1 = p_2$. -/
theorem exists_diffeomorph_map_eq_of_two_le {d : ℕ} (hd : 2 ≤ d)
    {p₁ p₂ : Measure (EuclideanSpaceD d)}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure p₂]
    {f₁ f₂ : EuclideanSpaceD d → ℝ}
    (hf₁_smooth : ContDiff ℝ ∞ f₁) (hf₁_pos : ∀ x, 0 < f₁ x)
    (hp₁ : p₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)))
    (hf₂_smooth : ContDiff ℝ ∞ f₂) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hp₂ : p₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₂ x))) :
    ∃ φ : EuclideanDiffeomorph d, p₁.map φ = p₂ := by
  -- Helper: pushforward of a probability density under any diffeomorphism is a smooth positive
  -- probability density.
  have hpf_prob : ∀ (Φ : EuclideanDiffeomorph d) {p : Measure (EuclideanSpaceD d)}
      [IsProbabilityMeasure p] {f : EuclideanSpaceD d → ℝ},
      ContDiff ℝ ∞ f → (∀ x, 0 < f x) →
      p = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) →
      Integrable (pushforwardDensity Φ f) volume ∧ ∫ x, pushforwardDensity Φ f x = 1 := by
    intro Φ p _ f hfs hfp hp
    have hmap : p.map Φ =
        volume.withDensity (fun y ↦ ENNReal.ofReal (pushforwardDensity Φ f y)) := by
      rw [hp]; exact map_withDensity_pushforwardDensity Φ
    have : IsProbabilityMeasure (p.map Φ) :=
      (Measure.isProbabilityMeasure_map_iff Φ.continuous.measurable.aemeasurable).2 inferInstance
    exact integrable_and_integral_eq_one_of_prob_withDensity
      (contDiff_pushforwardDensity Φ hfs).continuous (pushforwardDensity_pos Φ hfp) hmap
  -- Step 1: Initial state at `n = 0`.
  have hcube0 : openCube d 0 = ∅ := by
    ext x; simp only [mem_openCube_iff, mem_empty_iff_false, iff_false]
    push Not; exact ⟨⟨0, by omega⟩, abs_nonneg _⟩
  let st₀ : MatchState d f₁ f₂ :=
    { r := 0
      s := 0
      hr := le_rfl
      hs := le_rfl
      hrs := by simp [hcube0]
      F := Diffeomorph.refl (EuclideanModel d) (EuclideanSpaceD d) ∞
      G := Diffeomorph.refl (EuclideanModel d) (EuclideanSpaceD d) ∞
      hagree := fun x hx ↦ absurd hx (by simp [hcube0]) }
  -- Step 2: Single step of the back-and-forth recursion.
  have hstep : ∀ (n : ℕ) (st : MatchState d f₁ f₂),
      ∃ st' : MatchState d f₁ f₂,
        st.r ≤ st'.r ∧
        (∀ x, st.F x ∈ openCube d st.r →
          st'.F x = st.F x ∧ st'.G.symm (st'.F x) = st.G.symm (st.F x)) ∧
        (∀ y, st.G y ∈ openCube d st.r →
          st'.G y = st.G y ∧ st'.F.symm (st'.G y) = st.F.symm (st.G y)) ∧
        (n % 2 = 0 → ∀ y ∈ closedCube d (n / 2 + 1 : ℕ), st'.G y ∈ openCube d st'.r) ∧
        (n % 2 ≠ 0 → ∀ x ∈ closedCube d (n / 2 + 1 : ℕ), st'.F x ∈ openCube d st'.r) := by
    intro n st
    have hF_int := hpf_prob st.F hf₁_smooth hf₁_pos hp₁
    have hG_int := hpf_prob st.G hf₂_smooth hf₂_pos hp₂
    by_cases heven : n % 2 = 0
    · obtain ⟨M, _, hM⟩ := exists_radius_cover_image st.G (n / 2 + 1 : ℕ)
      set r' : ℝ := max (max st.r st.s) M + 1
      have hr_le : st.r ≤ r' := by
        dsimp [r']; linarith [le_max_left st.r st.s, le_max_left (max st.r st.s) M]
      have hs_lt : st.s < r' := by
        dsimp [r']; linarith [le_max_right st.r st.s, le_max_left (max st.r st.s) M]
      have hM_le : M ≤ r' := by dsimp [r']; linarith [le_max_right (max st.r st.s) M]
      obtain ⟨φ, hφ_fix, hφ_match⟩ := exists_diffeomorph_match_on_cube hd st.hr st.hs st.hrs hs_lt
        (contDiff_pushforwardDensity st.F hf₁_smooth) (pushforwardDensity_pos st.F hf₁_pos)
        hF_int.1 hF_int.2
        (contDiff_pushforwardDensity st.G hf₂_smooth) (pushforwardDensity_pos st.G hf₂_pos)
        hG_int.1 hG_int.2 st.hagree
      have hφ_symm_fix : ∀ z ∈ closure (openCube d st.r), φ.symm z = z := fun z hz ↦ by
        calc φ.symm z = φ.symm (φ z) := by rw [hφ_fix z hz]
          _ = z := φ.symm_apply_apply z
      let st' : MatchState d f₁ f₂ :=
        { r := r'
          s := r' + 1 / 2
          hr := st.hr.trans hr_le
          hs := by linarith [st.hr]
          hrs := (closure_openCube_subset_closedCube d r').trans
            (closedCube_subset_openCube (by linarith))
          F := st.F.trans φ
          G := st.G
          hagree := fun y hy ↦ by
            rw [← pushforwardDensity_trans]
            exact hφ_match y hy }
      refine ⟨st', hr_le, ?_, ?_, fun _ y hy ↦ openCube_mono hM_le (hM y hy),
        fun hne ↦ absurd heven hne⟩
      · intro x hx
        have hF : st'.F x = st.F x := by
          simp only [st', Diffeomorph.coe_trans, Function.comp_apply]
          exact hφ_fix _ (subset_closure hx)
        exact ⟨hF, by rw [hF]⟩
      · intro y hy
        refine ⟨rfl, ?_⟩
        simp only [st', Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply]
        rw [hφ_symm_fix _ (subset_closure hy)]
    · obtain ⟨M, _, hM⟩ := exists_radius_cover_image st.F (n / 2 + 1 : ℕ)
      set r' : ℝ := max (max st.r st.s) M + 1
      have hr_le : st.r ≤ r' := by
        dsimp [r']; linarith [le_max_left st.r st.s, le_max_left (max st.r st.s) M]
      have hs_lt : st.s < r' := by
        dsimp [r']; linarith [le_max_right st.r st.s, le_max_left (max st.r st.s) M]
      have hM_le : M ≤ r' := by dsimp [r']; linarith [le_max_right (max st.r st.s) M]
      obtain ⟨ψ, hψ_fix, hψ_match⟩ := exists_diffeomorph_match_on_cube hd st.hr st.hs st.hrs hs_lt
        (contDiff_pushforwardDensity st.G hf₂_smooth) (pushforwardDensity_pos st.G hf₂_pos)
        hG_int.1 hG_int.2
        (contDiff_pushforwardDensity st.F hf₁_smooth) (pushforwardDensity_pos st.F hf₁_pos)
        hF_int.1 hF_int.2 (fun x hx ↦ (st.hagree x hx).symm)
      have hψ_symm_fix : ∀ z ∈ closure (openCube d st.r), ψ.symm z = z := fun z hz ↦ by
        calc ψ.symm z = ψ.symm (ψ z) := by rw [hψ_fix z hz]
          _ = z := ψ.symm_apply_apply z
      let st' : MatchState d f₁ f₂ :=
        { r := r'
          s := r' + 1 / 2
          hr := st.hr.trans hr_le
          hs := by linarith [st.hr]
          hrs := (closure_openCube_subset_closedCube d r').trans
            (closedCube_subset_openCube (by linarith))
          F := st.F
          G := st.G.trans ψ
          hagree := fun y hy ↦ by
            rw [← pushforwardDensity_trans]
            exact (hψ_match y hy).symm }
      refine ⟨st', hr_le, ?_, ?_, fun h0 ↦ absurd h0 heven,
        fun _ x hx ↦ openCube_mono hM_le (hM x hx)⟩
      · intro x hx
        refine ⟨rfl, ?_⟩
        simp only [st', Diffeomorph.symm_trans', Diffeomorph.coe_trans, Function.comp_apply]
        rw [hψ_symm_fix _ (subset_closure hx)]
      · intro y hy
        have hG : st'.G y = st.G y := by
          simp only [st', Diffeomorph.coe_trans, Function.comp_apply]
          exact hψ_fix _ (subset_closure hy)
        exact ⟨hG, by rw [hG]⟩
  -- Step 3: Build the recursive sequence of states and prove stabilization.
  let stepFun : ℕ → MatchState d f₁ f₂ → MatchState d f₁ f₂ :=
    fun n prev ↦ Classical.choose (hstep n prev)
  let st : ℕ → MatchState d f₁ f₂ := Nat.rec st₀ stepFun
  have hst_succ : ∀ n,
      (st n).r ≤ (st (n + 1)).r ∧
      (∀ x, (st n).F x ∈ openCube d (st n).r →
        (st (n + 1)).F x = (st n).F x ∧
        (st (n + 1)).G.symm ((st (n + 1)).F x) = (st n).G.symm ((st n).F x)) ∧
      (∀ y, (st n).G y ∈ openCube d (st n).r →
        (st (n + 1)).G y = (st n).G y ∧
        (st (n + 1)).F.symm ((st (n + 1)).G y) = (st n).F.symm ((st n).G y)) ∧
      (n % 2 = 0 → ∀ y ∈ closedCube d (n / 2 + 1 : ℕ),
        (st (n + 1)).G y ∈ openCube d (st (n + 1)).r) ∧
      (n % 2 ≠ 0 → ∀ x ∈ closedCube d (n / 2 + 1 : ℕ),
        (st (n + 1)).F x ∈ openCube d (st (n + 1)).r) := fun n ↦
    Classical.choose_spec (hstep n (st n))
  have hF_stab : ∀ {n m : ℕ} {x : EuclideanSpaceD d}, n ≤ m →
      (st n).F x ∈ openCube d (st n).r →
      (st m).F x = (st n).F x ∧ (st m).F x ∈ openCube d (st m).r ∧
        (st m).G.symm ((st m).F x) = (st n).G.symm ((st n).F x) := by
    intro n m x hnm hmem
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨rfl, hmem, rfl⟩
    | succ k _ ih =>
      have hspec := hst_succ k
      have hstepF := hspec.2.1 x ih.2.1
      refine ⟨hstepF.1.trans ih.1, ?_, hstepF.2.trans ih.2.2⟩
      rw [hstepF.1]
      exact openCube_mono hspec.1 ih.2.1
  have hG_stab : ∀ {n m : ℕ} {y : EuclideanSpaceD d}, n ≤ m →
      (st n).G y ∈ openCube d (st n).r →
      (st m).G y = (st n).G y ∧ (st m).G y ∈ openCube d (st m).r ∧
        (st m).F.symm ((st m).G y) = (st n).F.symm ((st n).G y) := by
    intro n m y hnm hmem
    induction m, hnm using Nat.le_induction with
    | base => exact ⟨rfl, hmem, rfl⟩
    | succ k _ ih =>
      have hspec := hst_succ k
      have hstepG := hspec.2.2.1 y ih.2.1
      refine ⟨hstepG.1.trans ih.1, ?_, hstepG.2.trans ih.2.2⟩
      rw [hstepG.1]
      exact openCube_mono hspec.1 ih.2.1
  have hG_cover : ∀ (k : ℕ) {y : EuclideanSpaceD d}, y ∈ closedCube d (k + 1 : ℕ) →
      (st (2 * k + 1)).G y ∈ openCube d (st (2 * k + 1)).r := by
    intro k y hy
    have hspec := (hst_succ (2 * k)).2.2.2.1 (by omega)
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv] at hspec
    exact hspec y hy
  have hF_cover : ∀ (k : ℕ) {x : EuclideanSpaceD d}, x ∈ closedCube d (k + 1 : ℕ) →
      (st (2 * k + 2)).F x ∈ openCube d (st (2 * k + 2)).r := by
    intro k x hx
    have hspec := (hst_succ (2 * k + 1)).2.2.2.2 (by omega)
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv] at hspec
    exact hspec x hx
  have hmem_ceil : ∀ x : EuclideanSpaceD d,
      x ∈ openCube d ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ) := fun x ↦ by
    rw [mem_openCube_iff]
    intro i
    have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have h2 : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    push_cast
    linarith
  -- Step 4: Define the limit diffeomorphism `Φ` and its inverse `Ψ`.
  let Φ : EuclideanSpaceD d → EuclideanSpaceD d :=
    fun x ↦ (st (2 * Nat.ceil ‖x‖ + 2)).G.symm ((st (2 * Nat.ceil ‖x‖ + 2)).F x)
  let Ψ : EuclideanSpaceD d → EuclideanSpaceD d :=
    fun y ↦ (st (2 * Nat.ceil ‖y‖ + 1)).F.symm ((st (2 * Nat.ceil ‖y‖ + 1)).G y)
  have hΦ_eq : ∀ {m : ℕ} {x : EuclideanSpaceD d},
      (st m).F x ∈ openCube d (st m).r → Φ x = (st m).G.symm ((st m).F x) := by
    intro m x hx
    let m₀ : ℕ := 2 * Nat.ceil ‖x‖ + 2
    have hx₀ : (st m₀).F x ∈ openCube d (st m₀).r :=
      hF_cover (Nat.ceil ‖x‖) (openCube_subset_closedCube _ _ (hmem_ceil x))
    let M : ℕ := max m m₀
    have h1 := (hF_stab (le_max_left m m₀) hx).2.2
    have h2 := (hF_stab (le_max_right m m₀) hx₀).2.2
    exact h2.symm.trans h1
  have hΨ_eq : ∀ {m : ℕ} {y : EuclideanSpaceD d},
      (st m).G y ∈ openCube d (st m).r → Ψ y = (st m).F.symm ((st m).G y) := by
    intro m y hy
    let m₀ : ℕ := 2 * Nat.ceil ‖y‖ + 1
    have hy₀ : (st m₀).G y ∈ openCube d (st m₀).r :=
      hG_cover (Nat.ceil ‖y‖) (openCube_subset_closedCube _ _ (hmem_ceil y))
    let M : ℕ := max m m₀
    have h1 := (hG_stab (le_max_left m m₀) hy).2.2
    have h2 := (hG_stab (le_max_right m m₀) hy₀).2.2
    exact h2.symm.trans h1
  have hΦ_ev : ∀ x : EuclideanSpaceD d,
      Φ =ᶠ[𝓝 x] (((st (2 * Nat.ceil ‖x‖ + 2)).F.trans
        (st (2 * Nat.ceil ‖x‖ + 2)).G.symm) : EuclideanSpaceD d → EuclideanSpaceD d) := by
    intro x
    let k := Nat.ceil ‖x‖
    filter_upwards [(isOpen_openCube d ((k + 1 : ℕ) : ℝ)).mem_nhds (hmem_ceil x)] with z hz
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    exact hΦ_eq (m := 2 * k + 2) (hF_cover k (openCube_subset_closedCube _ _ hz))
  have hΨ_ev : ∀ y : EuclideanSpaceD d,
      Ψ =ᶠ[𝓝 y] (((st (2 * Nat.ceil ‖y‖ + 1)).G.trans
        (st (2 * Nat.ceil ‖y‖ + 1)).F.symm) : EuclideanSpaceD d → EuclideanSpaceD d) := by
    intro y
    let k := Nat.ceil ‖y‖
    filter_upwards [(isOpen_openCube d ((k + 1 : ℕ) : ℝ)).mem_nhds (hmem_ceil y)] with z hz
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    exact hΨ_eq (m := 2 * k + 1) (hG_cover k (openCube_subset_closedCube _ _ hz))
  have hΦ_smooth : ContDiff ℝ ∞ Φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    exact (contDiff_diffeomorph _).contDiffAt.congr_of_eventuallyEq (hΦ_ev x)
  have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    exact (contDiff_diffeomorph _).contDiffAt.congr_of_eventuallyEq (hΨ_ev y)
  have hleft : Function.LeftInverse Ψ Φ := by
    intro x
    let m₁ := 2 * Nat.ceil ‖x‖ + 2
    let m₂ := 2 * Nat.ceil ‖Φ x‖ + 1
    let M := max m₁ m₂
    have hxM : (st M).F x ∈ openCube d (st M).r :=
      (hF_stab (le_max_left m₁ m₂)
        (hF_cover (Nat.ceil ‖x‖) (openCube_subset_closedCube _ _ (hmem_ceil x)))).2.1
    have hyM : (st M).G (Φ x) ∈ openCube d (st M).r :=
      (hG_stab (le_max_right m₁ m₂)
        (hG_cover (Nat.ceil ‖Φ x‖) (openCube_subset_closedCube _ _ (hmem_ceil (Φ x))))).2.1
    rw [hΨ_eq hyM, hΦ_eq hxM, (st M).G.apply_symm_apply, (st M).F.symm_apply_apply]
  have hright : Function.RightInverse Ψ Φ := by
    intro y
    let m₁ := 2 * Nat.ceil ‖Ψ y‖ + 2
    let m₂ := 2 * Nat.ceil ‖y‖ + 1
    let M := max m₁ m₂
    have hxM : (st M).F (Ψ y) ∈ openCube d (st M).r :=
      (hF_stab (le_max_left m₁ m₂)
        (hF_cover (Nat.ceil ‖Ψ y‖) (openCube_subset_closedCube _ _ (hmem_ceil (Ψ y))))).2.1
    have hyM : (st M).G y ∈ openCube d (st M).r :=
      (hG_stab (le_max_right m₁ m₂)
        (hG_cover (Nat.ceil ‖y‖) (openCube_subset_closedCube _ _ (hmem_ceil y)))).2.1
    rw [hΦ_eq hxM, hΨ_eq hyM, (st M).F.apply_symm_apply, (st M).G.symm_apply_apply]
  let φ : EuclideanDiffeomorph d :=
    mkEuclideanDiffeomorph Φ Ψ hleft hright hΦ_smooth hΨ_smooth
  -- Step 5: Verify the pointwise Jacobian density identity and conclude `p₁.map φ = p₂`.
  refine ⟨φ, ?_⟩
  rw [hp₁, hp₂]
  refine map_withDensity_eq_withDensity_of_jacobian φ fun x ↦ ?_
  let m := 2 * Nat.ceil ‖x‖ + 2
  let ψ : EuclideanDiffeomorph d := (st m).F.trans (st m).G.symm
  have hev : (φ : EuclideanSpaceD d → EuclideanSpaceD d) =ᶠ[𝓝 x]
      (ψ : EuclideanSpaceD d → EuclideanSpaceD d) := hΦ_ev x
  have hφ_eq_ψ : φ x = ψ x := hev.self_of_nhds
  have hfderiv_eq : fderiv ℝ (φ : EuclideanSpaceD d → EuclideanSpaceD d) x =
      fderiv ℝ (ψ : EuclideanSpaceD d → EuclideanSpaceD d) x := hev.fderiv_eq
  have hz_mem : (st m).F x ∈ openCube d (st m).s :=
    (st m).hrs (subset_closure
      (hF_cover (Nat.ceil ‖x‖) (openCube_subset_closedCube _ _ (hmem_ceil x))))
  have hagree_x := (st m).hagree ((st m).F x) hz_mem
  rw [pushforwardDensity_def, pushforwardDensity_def, (st m).F.symm_apply_apply] at hagree_x
  have hmul_eq := congrArg
    (fun t : ℝ ↦ t * |(fderiv ℝ ((st m).F : EuclideanSpaceD d → EuclideanSpaceD d) x).det|)
    hagree_x
  have hlhs :
      f₁ x * |(fderiv ℝ ((st m).F.symm : EuclideanSpaceD d → EuclideanSpaceD d) ((st m).F x)).det| *
        |(fderiv ℝ ((st m).F : EuclideanSpaceD d → EuclideanSpaceD d) x).det| = f₁ x := by
    rw [mul_assoc, ← abs_mul]
    have hdet1 :
        (fderiv ℝ ((st m).F.symm : EuclideanSpaceD d → EuclideanSpaceD d) ((st m).F x)).det *
          (fderiv ℝ ((st m).F : EuclideanSpaceD d → EuclideanSpaceD d) x).det = 1 := by
      rw [← det_toMatCLM, ← det_toMatCLM, ← Matrix.det_mul, ← toMatCLM_comp,
        fderiv_diffeomorph_symm_comp (st m).F x, toMatCLM_id, Matrix.det_one]
    rw [hdet1, abs_one, mul_one]
  have hchain :
      fderiv ℝ (ψ : EuclideanSpaceD d → EuclideanSpaceD d) x =
        (fderiv ℝ ((st m).G.symm : EuclideanSpaceD d → EuclideanSpaceD d) ((st m).F x)).comp
          (fderiv ℝ ((st m).F : EuclideanSpaceD d → EuclideanSpaceD d) x) := by
    have h :=
      ((contDiff_diffeomorph_symm (st m).G).differentiable (by simp) ((st m).F x)).hasFDerivAt.comp
        x ((contDiff_diffeomorph (st m).F).differentiable (by simp) x).hasFDerivAt
    rw [show (ψ : EuclideanSpaceD d → EuclideanSpaceD d) = (st m).G.symm ∘ (st m).F from
      Diffeomorph.coe_trans _ _]
    exact h.fderiv
  have hrhs :
      f₂ ((st m).G.symm ((st m).F x)) *
        |(fderiv ℝ ((st m).G.symm : EuclideanSpaceD d → EuclideanSpaceD d) ((st m).F x)).det| *
        |(fderiv ℝ ((st m).F : EuclideanSpaceD d → EuclideanSpaceD d) x).det| =
      f₂ (ψ x) * |(fderiv ℝ (ψ : EuclideanSpaceD d → EuclideanSpaceD d) x).det| := by
    rw [mul_assoc, ← abs_mul]
    have hdetψ :
        (fderiv ℝ (ψ : EuclideanSpaceD d → EuclideanSpaceD d) x).det =
          (fderiv ℝ ((st m).G.symm : EuclideanSpaceD d → EuclideanSpaceD d) ((st m).F x)).det *
            (fderiv ℝ ((st m).F : EuclideanSpaceD d → EuclideanSpaceD d) x).det := by
      rw [hchain, ← det_toMatCLM, ← det_toMatCLM, ← det_toMatCLM, toMatCLM_comp, Matrix.det_mul]
    rw [← hdetψ]
    rfl
  rw [hφ_eq_ψ, hfderiv_eq]
  linarith

end

end Papers.arxiv_2507_00616
