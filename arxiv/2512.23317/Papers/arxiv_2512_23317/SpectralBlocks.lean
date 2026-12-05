module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kansei Ushiyama, Shun Sato, Takayasu
   Matsuo, "Essential Convergence Rates of Continuous-Time Models for Optimization Methods",
   arXiv:2512.23317, https://arxiv.org/abs/2512.23317v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_23317.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization

import PaperLib.Optimization.FirstOrder.SmoothConvexInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Hessian Spectrum, $2 \times 2$ Block Operators, and Quadratic Root Bounds

Reusable spectral machinery for Section 4 and Section 5 of Ushiyama, Sato, and Matsuo
(`arXiv:2512.23317`):

* `hessianOperator_rayleigh_bounds` and `mem_complexifiedSpectrum_hessianOperator_mem_Icc`:
  $[\mu, L]$-Rayleigh and spectral bounds for `TauCeti.hessianOperator f x` of a $C^2$ function
  in $\mathcal{S}_{\mu, L}$.
* `quadObj`, `quadObj_smoothStronglyConvex`, `quadObj_contDiff`, `quadObj_gradient`,
  `quadObj_hessianOperator`, `quadObj_isMinOn`: canonical quadratic witness
  $f(x) = \frac{c}{2}\|x\|^2$.
* `blockTwoOp` and `mem_complexifiedSpectrum_blockTwoOp_iff`: exact complexified-spectrum
  characterization of $2 \times 2$ block operators
  `(x, v) ↦ (p•x + q•v, (r₁•H + s₁•I)x + (r₂•H + s₂•I)v)` on `E × E`.
* Complex quadratic root modulus bounds for the AGM, shifted-NAG, strongly convex AGM, and TMM
  Jacobians.

## Source correspondence

* `arxiv.tex` Section 4 (L799–801): `TauCeti.hessianOperator`,
  `hessianOperator_rayleigh_bounds`, `mem_complexifiedSpectrum_hessianOperator_mem_Icc`.
* `arxiv.tex` Section 4.1–4.5 quadratic witnesses: `quadObj` and its API.
* `arxiv.tex` Section 4.2, 4.3 (`\eqref{NAGS}`), 4.4 (`\eqref{agmsc}`),
  4.5 (TMM): `blockTwoOp`, `mem_complexifiedSpectrum_blockTwoOp_iff`, and quadratic modulus
  bounds.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2512_23317

/-! ### 1. Hessian operator of $C^2$ functions in $\mathcal{S}_{\mu, L}$ -/

section HessianOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Rayleigh-quotient and operator-norm bounds for `TauCeti.hessianOperator f x` when
`f ∈ \mathcal{S}_{\mu, L}` and `f` is `C^2` at `x`. -/
theorem hessianOperator_rayleigh_bounds [CompleteSpace E] {μ L : ℝ} {f : E → ℝ}
    (hf : SmoothStronglyConvex μ L f) {x : E} (hc2 : ContDiffAt ℝ 2 f x) (v : E) :
    μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫ ∧
      ‖TauCeti.hessianOperator f x v‖ ≤ L * ‖v‖ := by
  have hfd := hc2.hasFDerivAt_gradient
  have hline : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • v))
      (TauCeti.hessianOperator f x v) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hfd0 : HasFDerivAt (gradient f) (TauCeti.hessianOperator f x) (x + (0 : ℝ) • v) := by
      simpa using hfd
    exact hfd0.comp_hasDerivAt 0 hpath
  have hupp : ‖TauCeti.hessianOperator f x v‖ ≤ L * ‖v‖ := by
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ‖t⁻¹ • (gradient f (x + t • v) - gradient f x)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖TauCeti.hessianOperator f x v‖) := by
      have hderiv := (hline.tendsto_slope_zero_right).norm
      simpa [slope_def_module, zero_smul, add_zero] using hderiv
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hlip := hf.hasLipschitzGrad.lipschitz (x + t • v) x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htpos)]
    have hnorm : ‖(x + t • v) - x‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
    rw [hnorm] at hlip
    calc
      t⁻¹ * ‖gradient f (x + t • v) - gradient f x‖ ≤ t⁻¹ * (L * (t * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 htpos.le)
      _ = L * ‖v‖ := by field_simp [htpos.ne']
  have hlow : μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫ := by
    have hlim : Filter.Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (gradient f (x + t • v) - gradient f x), v⟫)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪TauCeti.hessianOperator f x v, v⟫) := by
      have hslope : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (x + t • v) - gradient f x))
          (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.hessianOperator f x v)) := by
        simpa [slope_def_module, zero_smul, add_zero] using hline.tendsto_slope_zero_right
      have hcont : Continuous fun y : E ↦ ⟪y, v⟫ := continuous_id.inner continuous_const
      exact hcont.continuousAt.tendsto.comp hslope
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hsm := hf.mul_norm_sub_sq_le_inner_grad_sub (x + t • v) x
    have hleft : (x + t • v) - x = t • v := add_sub_cancel_left x (t • v)
    rw [hleft, norm_smul, Real.norm_eq_abs, abs_of_pos htpos] at hsm
    rw [inner_smul_left, RCLike.conj_to_real]
    have hdiv : μ * (t * ‖v‖) ^ 2 ≤ t * ⟪gradient f (x + t • v) - gradient f x, v⟫ := by
      simpa [inner_smul_right] using hsm
    have hdiv' : μ * ‖v‖ ^ 2 * t ^ 2 ≤ t * ⟪gradient f (x + t • v) - gradient f x, v⟫ := by
      linarith
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    calc
      μ * ‖v‖ ^ 2 = (μ * ‖v‖ ^ 2 * t ^ 2) * (t ^ 2)⁻¹ := by field_simp [htpos.ne']
      _ ≤ (t * ⟪gradient f (x + t • v) - gradient f x, v⟫) * (t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hdiv' (inv_nonneg.2 ht2.le)
      _ = t⁻¹ * ⟪gradient f (x + t • v) - gradient f x, v⟫ := by field_simp [htpos.ne']
  exact ⟨hlow, hupp⟩

/-- Every complexified eigenvalue of `TauCeti.hessianOperator f x` for
`f ∈ \mathcal{S}_{\mu, L}` (`C^2` at `x`) is real and lies in `[μ, L]`. -/
theorem mem_complexifiedSpectrum_hessianOperator_mem_Icc [FiniteDimensional ℝ E] {μ L : ℝ}
    {f : E → ℝ} (hf : SmoothStronglyConvex μ L f) {x : E} (hc2 : ContDiffAt ℝ 2 f x) {z : ℂ}
    (hz : z ∈ Dynamics.complexifiedSpectrum (TauCeti.hessianOperator f x).toLinearMap) :
    z.im = 0 ∧ μ ≤ z.re ∧ z.re ≤ L := by
  have hSymm : (TauCeti.hessianOperator f x).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hc2.isSelfAdjoint_hessianOperator
  rw [Dynamics.mem_complexifiedSpectrum_iff_aeval_charpoly, hSymm.charpoly_eq rfl,
    map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap,
    sub_eq_zero] at hi
  have hz_eq : z = (hSymm.eigenvalues rfl i : ℂ) := hi
  let v := hSymm.eigenvectorBasis rfl i
  have hv_norm : ‖v‖ = 1 := (hSymm.eigenvectorBasis rfl).orthonormal.1 i
  have hray := hessianOperator_rayleigh_bounds hf hc2 v
  have hv_apply : TauCeti.hessianOperator f x v = hSymm.eigenvalues rfl i • v :=
    hSymm.apply_eigenvectorBasis rfl i
  have hinner : ⟪TauCeti.hessianOperator f x v, v⟫ = hSymm.eigenvalues rfl i := by
    rw [hv_apply, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm]
    simp
  have hnorm_apply : ‖TauCeti.hessianOperator f x v‖ = |hSymm.eigenvalues rfl i| := by
    rw [hv_apply, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
  have hlow : μ ≤ hSymm.eigenvalues rfl i := by
    have h1 := hray.1
    rw [hv_norm, one_pow, mul_one, hinner] at h1
    exact h1
  have hupp : hSymm.eigenvalues rfl i ≤ L := by
    have h2 := hray.2
    rw [hv_norm, mul_one, hnorm_apply] at h2
    exact (le_abs_self _).trans h2
  rw [hz_eq]
  simp [hlow, hupp]

end HessianOperator

/-! ### 2. Canonical quadratic witness $f(x) = \frac{c}{2} \|x\|^2$ -/

section QuadraticWitness

variable {E : Type*} [NormedAddCommGroup E]

/-- Canonical quadratic objective $q_c(x) = \frac{c}{2} \|x\|^2$. -/
noncomputable def quadObj (c : ℝ) (x : E) : ℝ :=
  c / 2 * ‖x‖ ^ 2

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (c : ℝ) : quadObj (E := E) c = fun x ↦ c / 2 * ‖x‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply (c : ℝ) (x : E) : quadObj c x = c / 2 * ‖x‖ ^ 2 := by
  rfl

/-- Global minimum of `quadObj c` is achieved at `0` when `0 ≤ c`. -/
theorem quadObj_isMinOn {c : ℝ} (hc : 0 ≤ c) : IsMinOn (quadObj (E := E) c) Set.univ 0 := by
  intro x _
  change quadObj c 0 ≤ quadObj c x
  rw [quadObj_apply, quadObj_apply, norm_zero, zero_pow (by norm_num), mul_zero]
  exact mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg _)

section QuadraticInner

variable [InnerProductSpace ℝ E]

/-- Fréchet derivative of `quadObj c`. -/
theorem hasFDerivAt_quadObj (c : ℝ) (x : E) :
    HasFDerivAt (quadObj c) (innerSL ℝ (c • x)) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2 / 2) (innerSL ℝ x) x :=
    TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt x
  have h2 : HasFDerivAt (fun y : E ↦ c * (‖y‖ ^ 2 / 2)) (c • innerSL ℝ x) x :=
    h1.const_mul c
  have heq : (fun y : E ↦ c * (‖y‖ ^ 2 / 2)) = quadObj c := by
    ext y; simp only [quadObj_apply]; ring
  rw [heq] at h2
  convert h2 using 1
  ext v
  simp

/-- `quadObj c` is globally `C^2`. -/
theorem quadObj_contDiff (c : ℝ) : ContDiff ℝ 2 (quadObj (E := E) c) := by
  have heq : quadObj (E := E) c = fun x ↦ c / 2 * ‖x‖ ^ 2 := rfl
  rw [heq]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

section QuadraticComplete

variable [CompleteSpace E]

/-- Gradient of `quadObj c` is `c • x`. -/
@[simp]
theorem quadObj_gradient (c : ℝ) (x : E) : gradient (quadObj c) x = c • x := by
  have hgrad : HasGradientAt (quadObj c) (c • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_quadObj c x using 1
    ext w
    simp [InnerProductSpace.toDual_apply_apply]
  exact hgrad.gradient

/-- Hessian operator of `quadObj c` equals `c • id`. -/
@[simp]
theorem quadObj_hessianOperator (c : ℝ) (x : E) :
    TauCeti.hessianOperator (quadObj c) x = c • ContinuousLinearMap.id ℝ E := by
  have hg : gradient (quadObj (E := E) c) = fun y ↦ c • y := funext (quadObj_gradient c)
  rw [← TauCeti.fderiv_gradient, hg]
  have hd : HasFDerivAt (fun y : E ↦ c • y) (c • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul c
  exact hd.fderiv

/-- `quadObj c` belongs to $\mathcal{S}_{\mu, L}$ whenever `0 ≤ c` and `μ ≤ c ≤ L`. -/
theorem quadObj_smoothStronglyConvex {μ L c : ℝ} (hc0 : 0 ≤ c) (hμc : μ ≤ c) (hcL : c ≤ L) :
    SmoothStronglyConvex μ L (quadObj (E := E) c) := by
  rw [smoothStronglyConvex_iff, TauCeti.hasLipschitzGrad_iff]
  refine ⟨(Optimization.hasBoundedCurvature_half_mul_norm_sq c).strongConvexOn.mono hμc,
    hc0.trans hcL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa [quadObj_gradient] using hasFDerivAt_quadObj c x
  · rw [quadObj_gradient, quadObj_gradient, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_right hcL (norm_nonneg _)

end QuadraticComplete

end QuadraticInner

end QuadraticWitness

/-! ### 3. $2 \times 2$ block linear operators on `E × E` and their complexified spectra -/

section BlockTwoOp

/-- Block operator on `E × E` given by
`T (x, v) = (p • x + q • v, (r₁ • H + s₁ • id) x + (r₂ • H + s₂ • id) v)`. -/
def blockTwoOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : E →ₗ[ℝ] E) (p q r₁ s₁ r₂ s₂ : ℝ) : (E × E) →ₗ[ℝ] (E × E) :=
  LinearMap.prod
    ((p • LinearMap.id).comp (LinearMap.fst ℝ E E) +
      (q • LinearMap.id).comp (LinearMap.snd ℝ E E))
    (((r₁ • H + s₁ • LinearMap.id).comp (LinearMap.fst ℝ E E)) +
      ((r₂ • H + s₂ • LinearMap.id).comp (LinearMap.snd ℝ E E)))

/-- Definitional unfolding of `blockTwoOp`. -/
theorem blockTwoOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : E →ₗ[ℝ] E) (p q r₁ s₁ r₂ s₂ : ℝ) :
    blockTwoOp H p q r₁ s₁ r₂ s₂ =
      LinearMap.prod
        ((p • LinearMap.id).comp (LinearMap.fst ℝ E E) +
          (q • LinearMap.id).comp (LinearMap.snd ℝ E E))
        (((r₁ • H + s₁ • LinearMap.id).comp (LinearMap.fst ℝ E E)) +
          ((r₂ • H + s₂ • LinearMap.id).comp (LinearMap.snd ℝ E E))) := by
  rfl

/-- Application formula for `blockTwoOp`. -/
@[simp, grind =]
theorem blockTwoOp_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : E →ₗ[ℝ] E) (p q r₁ s₁ r₂ s₂ : ℝ) (x v : E) :
    blockTwoOp H p q r₁ s₁ r₂ s₂ (x, v) =
      (p • x + q • v, r₁ • H x + s₁ • x + (r₂ • H v + s₂ • v)) := by
  simp [blockTwoOp]

private noncomputable def complexBlockOp {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V) (p q r₁ s₁ r₂ s₂ : ℂ) : (V × V) →ₗ[ℂ] (V × V) :=
  LinearMap.prod
    ((p • LinearMap.id).comp (LinearMap.fst ℂ V V) +
      (q • LinearMap.id).comp (LinearMap.snd ℂ V V))
    (((r₁ • H + s₁ • LinearMap.id).comp (LinearMap.fst ℂ V V)) +
      ((r₂ • H + s₂ • LinearMap.id).comp (LinearMap.snd ℂ V V)))

private theorem complexBlockOp_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H : V →ₗ[ℂ] V) (p q r₁ s₁ r₂ s₂ : ℂ) (x v : V) :
    complexBlockOp H p q r₁ s₁ r₂ s₂ (x, v) =
      (p • x + q • v, r₁ • H x + s₁ • x + (r₂ • H v + s₂ • v)) := by
  simp [complexBlockOp]

private theorem conj_baseChange_blockTwoOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (H : E →ₗ[ℝ] E) (p q r₁ s₁ r₂ s₂ : ℝ) :
    (TensorProduct.prodRight ℝ ℂ ℂ E E).conj ((blockTwoOp H p q r₁ s₁ r₂ s₂).baseChange ℂ) =
      complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ := by
  let Φ := TensorProduct.prodRight ℝ ℂ ℂ E E
  refine LinearMap.ext fun y ↦ ?_
  rw [LinearEquiv.conj_apply]
  rcases y with ⟨x, v⟩
  have hL : ∀ x' v' : TensorProduct ℝ ℂ E,
      Φ ((blockTwoOp H p q r₁ s₁ r₂ s₂).baseChange ℂ (Φ.symm (x', v'))) =
        complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ (x', v') := by
    intro x' v'
    have hsmul : ∀ (r : ℝ) (y : TensorProduct ℝ ℂ E), (r : ℂ) • y = r • y := fun r y ↦ by
      rw [← Complex.coe_algebraMap, IsScalarTower.algebraMap_smul]
    have h1 : ∀ a : ℂ, ∀ u : E,
        Φ ((blockTwoOp H p q r₁ s₁ r₂ s₂).baseChange ℂ (Φ.symm (a ⊗ₜ u, 0))) =
          complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ (a ⊗ₜ u, 0) := by
      intro a u
      have hsymm : Φ.symm (a ⊗ₜ u, (0 : TensorProduct ℝ ℂ E)) = a ⊗ₜ (u, (0 : E)) := by
        rw [LinearEquiv.symm_apply_eq]
        simp [Φ]
      rw [hsymm, LinearMap.baseChange_tmul, blockTwoOp_apply, complexBlockOp_apply]
      refine Prod.ext ?_ ?_
      · simp [Φ, TensorProduct.tmul_smul, smul_zero, add_zero, hsmul]
      · simp [Φ, TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_zero, add_zero, hsmul]
    have h2 : ∀ a : ℂ, ∀ w : E,
        Φ ((blockTwoOp H p q r₁ s₁ r₂ s₂).baseChange ℂ (Φ.symm (0, a ⊗ₜ w))) =
          complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ (0, a ⊗ₜ w) := by
      intro a w
      have hsymm : Φ.symm ((0 : TensorProduct ℝ ℂ E), a ⊗ₜ w) = a ⊗ₜ ((0 : E), w) := by
        rw [LinearEquiv.symm_apply_eq]
        simp [Φ]
      rw [hsymm, LinearMap.baseChange_tmul, blockTwoOp_apply, complexBlockOp_apply]
      refine Prod.ext ?_ ?_
      · simp [Φ, TensorProduct.tmul_smul, smul_zero, zero_add, hsmul]
      · simp [Φ, TensorProduct.tmul_add, TensorProduct.tmul_smul, smul_zero, zero_add, hsmul]
    have hx_eq : ∀ x₀ : TensorProduct ℝ ℂ E,
        Φ ((blockTwoOp H p q r₁ s₁ r₂ s₂).baseChange ℂ (Φ.symm (x₀, 0))) =
          complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ (x₀, 0) := by
      intro x₀
      induction x₀ using TensorProduct.inductionOn with
      | tmul a u => exact h1 a u
      | add x₁ x₂ ih₁ ih₂ =>
        have hadd : (x₁ + x₂, (0 : TensorProduct ℝ ℂ E)) = (x₁, 0) + (x₂, 0) := by
          ext <;> simp
        rw [hadd, map_add, map_add, map_add, map_add, ih₁, ih₂]
    have hv_eq : ∀ v₀ : TensorProduct ℝ ℂ E,
        Φ ((blockTwoOp H p q r₁ s₁ r₂ s₂).baseChange ℂ (Φ.symm (0, v₀))) =
          complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ (0, v₀) := by
      intro v₀
      induction v₀ using TensorProduct.inductionOn with
      | tmul a w => exact h2 a w
      | add v₁ v₂ ih₁ ih₂ =>
        have hadd : ((0 : TensorProduct ℝ ℂ E), v₁ + v₂) = (0, v₁) + (0, v₂) := by
          ext <;> simp
        rw [hadd, map_add, map_add, map_add, map_add, ih₁, ih₂]
    have hsplit : (x', v') = (x', 0) + (0, v') := by ext <;> simp
    rw [hsplit, map_add, map_add, map_add, map_add, hx_eq x', hv_eq v']
  exact hL x v

/-- Exact complexified spectrum of `blockTwoOp H p q r₁ s₁ r₂ s₂`: `z` lies in the spectrum iff
`(z - p)(z - (s₂ + r₂ λ)) - q(s₁ + r₁ λ) = 0` for some `λ ∈ Dynamics.complexifiedSpectrum H`. -/
theorem mem_complexifiedSpectrum_blockTwoOp_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (H : E →ₗ[ℝ] E) (p q r₁ s₁ r₂ s₂ : ℝ) (z : ℂ) :
    z ∈ Dynamics.complexifiedSpectrum (blockTwoOp H p q r₁ s₁ r₂ s₂) ↔
      ∃ lam ∈ Dynamics.complexifiedSpectrum H,
        (z - p) * (z - (s₂ + r₂ * lam)) - q * (s₁ + r₁ * lam) = 0 := by
  let Φ := TensorProduct.prodRight ℝ ℂ ℂ E E
  let T := blockTwoOp H p q r₁ s₁ r₂ s₂
  have hT_eig : z ∈ Dynamics.complexifiedSpectrum T ↔
      ∃ w : TensorProduct ℝ ℂ E × TensorProduct ℝ ℂ E, w ≠ 0 ∧
        complexBlockOp (H.baseChange ℂ) p q r₁ s₁ r₂ s₂ w = z • w := by
    rw [Dynamics.mem_complexifiedSpectrum_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨u, hu_mem, hu_ne⟩
      rw [Module.End.mem_eigenspace_iff] at hu_mem
      refine ⟨Φ u, fun h0 ↦ hu_ne (Φ.injective (by simpa using h0)), ?_⟩
      have hconj := congr_arg (fun f ↦ f (Φ u))
        (conj_baseChange_blockTwoOp H p q r₁ s₁ r₂ s₂)
      simpa [Φ, T, LinearEquiv.conj_apply, hu_mem, map_smul] using hconj.symm
    · rintro ⟨w, hw_ne, hw_eq⟩
      refine ⟨Φ.symm w, ?_, fun h0 ↦ hw_ne (Φ.symm.injective (by simpa using h0))⟩
      rw [Module.End.mem_eigenspace_iff]
      have hconj := congr_arg (fun f ↦ f w) (conj_baseChange_blockTwoOp H p q r₁ s₁ r₂ s₂)
      have h1 : Φ (T.baseChange ℂ (Φ.symm w)) = z • w := by
        simpa [Φ, T, LinearEquiv.conj_apply, hw_eq] using hconj
      exact Φ.injective (by simpa [map_smul] using h1)
  have hH_eig : ∀ lam : ℂ, lam ∈ Dynamics.complexifiedSpectrum H ↔
      ∃ u : TensorProduct ℝ ℂ E, u ≠ 0 ∧ H.baseChange ℂ u = lam • u := by
    intro lam
    rw [Dynamics.mem_complexifiedSpectrum_iff, ← Module.End.hasEigenvalue_iff_mem_spectrum,
      Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    simp only [Module.End.mem_eigenspace_iff]
    exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨u, h2, h1⟩, fun ⟨u, h1, h2⟩ ↦ ⟨u, h2, h1⟩⟩
  have hneH : (Dynamics.complexifiedSpectrum H).Nonempty := by
    rw [Set.nonempty_iff_ne_empty, ne_eq, Dynamics.complexifiedSpectrum_eq_empty_iff]
    exact not_subsingleton E
  rw [hT_eig]
  constructor
  · rintro ⟨⟨x, v⟩, hxv_ne, hxv_eq⟩
    rw [complexBlockOp_apply] at hxv_eq
    have hr1 : (p : ℂ) • x + (q : ℂ) • v = z • x := congr_arg Prod.fst hxv_eq
    have hr2 : (r₁ : ℂ) • H.baseChange ℂ x + (s₁ : ℂ) • x +
        ((r₂ : ℂ) • H.baseChange ℂ v + (s₂ : ℂ) • v) = z • v := congr_arg Prod.snd hxv_eq
    by_cases hq : (q : ℂ) = 0
    · by_cases hx : x = 0
      · have hv : v ≠ 0 := fun hv0 ↦ hxv_ne (Prod.ext hx hv0)
        rw [hx, map_zero, smul_zero, smul_zero, add_zero, zero_add] at hr2
        by_cases hr2_0 : (r₂ : ℂ) = 0
        · rw [hr2_0, zero_smul, zero_add] at hr2
          have hzs : (z - (s₂ : ℂ)) • v = 0 := by rw [sub_smul, hr2, sub_self]
          rcases smul_eq_zero.1 hzs with hz0 | hv0
          · obtain ⟨lam, hlam⟩ := hneH
            refine ⟨lam, hlam, ?_⟩
            rw [hq, hr2_0, sub_eq_zero.1 hz0]
            ring
          · exact False.elim (hv hv0)
        · let lam : ℂ := (z - (s₂ : ℂ)) / (r₂ : ℂ)
          have hHu : H.baseChange ℂ v = lam • v := by
            have h1 : (r₂ : ℂ) • H.baseChange ℂ v = (z - (s₂ : ℂ)) • v := by
              rw [sub_smul, ← hr2]
              abel
            calc
              H.baseChange ℂ v = (r₂ : ℂ)⁻¹ • ((r₂ : ℂ) • H.baseChange ℂ v) := by
                rw [inv_smul_smul₀ hr2_0]
              _ = (r₂ : ℂ)⁻¹ • ((z - (s₂ : ℂ)) • v) := by rw [h1]
              _ = lam • v := by simp only [lam, smul_smul, div_eq_inv_mul]
          refine ⟨lam, (hH_eig lam).2 ⟨v, hv, hHu⟩, ?_⟩
          rw [hq]
          have hlam_eq : (s₂ : ℂ) + (r₂ : ℂ) * lam = z := by
            simp only [lam, mul_div_cancel₀ _ hr2_0]; ring
          rw [hlam_eq]
          ring
      · rw [hq, zero_smul, add_zero] at hr1
        have hzp : (z - (p : ℂ)) • x = 0 := by rw [sub_smul, hr1, sub_self]
        rcases smul_eq_zero.1 hzp with hz0 | hx0
        · obtain ⟨lam, hlam⟩ := hneH
          refine ⟨lam, hlam, ?_⟩
          rw [hq, sub_eq_zero.1 hz0]
          ring
        · exact False.elim (hx hx0)
    · have hx : x ≠ 0 := by
        intro hx0
        rw [hx0, smul_zero, zero_add, smul_zero] at hr1
        rcases smul_eq_zero.1 hr1 with hq0 | hv0
        · exact hq hq0
        · exact hxv_ne (Prod.ext hx0 hv0)
      have hv_eq : v = ((z - (p : ℂ)) / (q : ℂ)) • x := by
        have h1 : (q : ℂ) • v = (z - (p : ℂ)) • x := by rw [sub_smul, ← hr1]; abel
        calc
          v = (q : ℂ)⁻¹ • ((q : ℂ) • v) := by rw [inv_smul_smul₀ hq]
          _ = (q : ℂ)⁻¹ • ((z - (p : ℂ)) • x) := by rw [h1]
          _ = ((z - (p : ℂ)) / (q : ℂ)) • x := by rw [smul_smul, div_eq_inv_mul]
      let A : ℂ := (q : ℂ) * (r₁ : ℂ) + (z - (p : ℂ)) * (r₂ : ℂ)
      let B : ℂ := (z - (p : ℂ)) * (z - (s₂ : ℂ)) - (q : ℂ) * (s₁ : ℂ)
      have hcomb : A • H.baseChange ℂ x = B • x := by
        have hq2 := congr_arg ((q : ℂ) • ·) hr2
        have hm1 : (q : ℂ) • ((r₂ : ℂ) • H.baseChange ℂ (((z - (p : ℂ)) / (q : ℂ)) • x)) =
            ((z - (p : ℂ)) * (r₂ : ℂ)) • H.baseChange ℂ x := by
          rw [map_smul, smul_smul, smul_smul]; congr 1; field_simp [hq]
        have hm2 : (q : ℂ) • ((s₂ : ℂ) • (((z - (p : ℂ)) / (q : ℂ)) • x)) =
            ((z - (p : ℂ)) * (s₂ : ℂ)) • x := by
          rw [smul_smul, smul_smul]; congr 1; field_simp [hq]
        have hm3 : (q : ℂ) • (z • (((z - (p : ℂ)) / (q : ℂ)) • x)) =
            ((z - (p : ℂ)) * z) • x := by
          rw [smul_smul, smul_smul]; congr 1; field_simp [hq]
        rw [hv_eq, smul_add, smul_add, smul_add, hm1, hm2, hm3, smul_smul, smul_smul] at hq2
        calc
          A • H.baseChange ℂ x =
              ((q : ℂ) * (r₁ : ℂ)) • H.baseChange ℂ x +
                ((z - (p : ℂ)) * (r₂ : ℂ)) • H.baseChange ℂ x := by
            simp only [A, add_smul]
          _ = ((z - (p : ℂ)) * z) • x - ((z - (p : ℂ)) * (s₂ : ℂ)) • x -
                ((q : ℂ) * (s₁ : ℂ)) • x := by
            rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, ← hq2]
            abel
          _ = B • x := by
            rw [show B = (z - (p : ℂ)) * z - (z - (p : ℂ)) * (s₂ : ℂ) - (q : ℂ) * (s₁ : ℂ) by
              simp only [B]; ring, sub_smul, sub_smul]
      by_cases hA : A = 0
      · rw [hA, zero_smul] at hcomb
        rcases smul_eq_zero.1 hcomb.symm with hB0 | hx0
        · obtain ⟨lam, hlam⟩ := hneH
          refine ⟨lam, hlam, ?_⟩
          have hid : (z - (p : ℂ)) * (z - ((s₂ : ℂ) + (r₂ : ℂ) * lam)) -
              (q : ℂ) * ((s₁ : ℂ) + (r₁ : ℂ) * lam) = B - A * lam := by
            simp only [A, B]; ring
          rw [hid, hA, hB0]
          ring
        · exact False.elim (hx hx0)
      · let lam : ℂ := B / A
        have hHu : H.baseChange ℂ x = lam • x := by
          calc
            H.baseChange ℂ x = A⁻¹ • (A • H.baseChange ℂ x) := by rw [inv_smul_smul₀ hA]
            _ = A⁻¹ • (B • x) := by rw [hcomb]
            _ = lam • x := by simp only [lam, smul_smul, div_eq_inv_mul]
        refine ⟨lam, (hH_eig lam).2 ⟨x, hx, hHu⟩, ?_⟩
        have hid : (z - (p : ℂ)) * (z - ((s₂ : ℂ) + (r₂ : ℂ) * lam)) -
            (q : ℂ) * ((s₁ : ℂ) + (r₁ : ℂ) * lam) = B - A * lam := by
          simp only [A, B]; ring
        rw [hid]
        simp only [lam, mul_div_cancel₀ _ hA, sub_self]
  · rintro ⟨lam, hlam, heq⟩
    obtain ⟨u, hu_ne, hu_eig⟩ := (hH_eig lam).1 hlam
    by_cases hq : (q : ℂ) = 0
    · rw [hq, zero_mul, sub_zero, mul_eq_zero] at heq
      by_cases hzp : z = (p : ℂ)
      · let a : ℂ := z - ((s₂ : ℂ) + (r₂ : ℂ) * lam)
        let b : ℂ := (s₁ : ℂ) + (r₁ : ℂ) * lam
        by_cases hab : a = 0 ∧ b = 0
        · refine ⟨(0, u), fun h0 ↦ hu_ne (congr_arg Prod.snd h0), ?_⟩
          have ha0 : z - ((s₂ : ℂ) + (r₂ : ℂ) * lam) = 0 := hab.1
          rw [complexBlockOp_apply, hq, hu_eig]
          refine Prod.ext (by simp) ?_
          simp only [map_zero, smul_zero, add_zero, zero_add, Prod.smul_snd, smul_smul, ← add_smul]
          refine congr_arg (· • u) ?_
          linear_combination -ha0
        · refine ⟨(a • u, b • u), ?_, ?_⟩
          · intro h0
            have h1 : a • u = 0 := congr_arg Prod.fst h0
            have h2 : b • u = 0 := congr_arg Prod.snd h0
            rcases smul_eq_zero.1 h1 with ha0 | hu0
            · rcases smul_eq_zero.1 h2 with hb0 | hu0
              · exact hab ⟨ha0, hb0⟩
              · exact hu_ne hu0
            · exact hu_ne hu0
          · rw [complexBlockOp_apply, hq, map_smul, map_smul, hu_eig]
            refine Prod.ext ?_ ?_
            · simp [hzp]
            · simp only [Prod.smul_snd, smul_smul, ← add_smul]
              refine congr_arg (· • u) ?_
              dsimp only [a, b]
              ring
      · have hzs : z = (s₂ : ℂ) + (r₂ : ℂ) * lam := by
          rcases heq with h0 | h0
          · exact False.elim (hzp (sub_eq_zero.1 h0))
          · exact sub_eq_zero.1 h0
        refine ⟨(0, u), fun h0 ↦ hu_ne (congr_arg Prod.snd h0), ?_⟩
        rw [complexBlockOp_apply, hq, hu_eig]
        refine Prod.ext (by simp) ?_
        simp only [map_zero, smul_zero, add_zero, zero_add, Prod.smul_snd, smul_smul, ← add_smul]
        refine congr_arg (· • u) ?_
        rw [hzs]; ring
    · refine ⟨((q : ℂ) • u, (z - (p : ℂ)) • u), ?_, ?_⟩
      · intro h0
        have h1 : (q : ℂ) • u = 0 := congr_arg Prod.fst h0
        rcases smul_eq_zero.1 h1 with hq0 | hu0
        · exact hq hq0
        · exact hu_ne hu0
      · rw [complexBlockOp_apply, map_smul, map_smul, hu_eig]
        refine Prod.ext ?_ ?_
        · simp only [Prod.smul_fst, smul_smul, ← add_smul]
          refine congr_arg (· • u) ?_
          ring
        · simp only [Prod.smul_snd, smul_smul, ← add_smul]
          refine congr_arg (· • u) ?_
          linear_combination -heq

end BlockTwoOp

/-! ### 4. Quadratic root modulus bounds for Section 4 examples -/

section QuadraticModulusBounds

private theorem complex_sq_eq_neg_real_normSq {w : ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hw : w ^ 2 = -(d : ℂ)) : w = Complex.I * (Real.sqrt d : ℂ) ∨
      w = -(Complex.I * (Real.sqrt d : ℂ)) := by
  have hsq : w ^ 2 = (Complex.I * (Real.sqrt d : ℂ)) ^ 2 := by
    rw [hw, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hd]
    ring
  exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq

private theorem norm_sq_of_sq_eq_neg {w : ℂ} {m d : ℝ} (hd : 0 ≤ d)
    (hw : (w + (m : ℂ)) ^ 2 = -(d : ℂ)) : ‖w‖ ^ 2 = m ^ 2 + d := by
  rcases complex_sq_eq_neg_real_normSq hd hw with h | h
  · have hw_eq : w = ((-m : ℝ) : ℂ) + (Real.sqrt d : ℂ) * Complex.I := by
      push_cast; linear_combination h
    rw [← Complex.normSq_eq_norm_sq, hw_eq, Complex.normSq_add_mul_I, neg_sq, Real.sq_sqrt hd]
  · have hw_eq : w = ((-m : ℝ) : ℂ) + ((-Real.sqrt d : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination h
    rw [← Complex.normSq_eq_norm_sq, hw_eq, Complex.normSq_add_mul_I, neg_sq, neg_sq,
      Real.sq_sqrt hd]

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Real.sq_sqrt (add_nonneg ha hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Root modulus bound for NAG:
if `z^2 + a*z + (a*d*lam/4) = 0` with `a = d / α`, `0 < α`, `0 ≤ d`, `0 ≤ lam ≤ L`, then
`‖z‖ ≤ max a ((d / 2) * Real.sqrt (L / α))`. -/
theorem norm_le_of_nag_quadratic {a d α lam L : ℝ} (hα : 0 < α) (hd : 0 ≤ d)
    (ha : a = d / α) (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L) {z : ℂ}
    (hz : (z : ℂ) ^ 2 + (a : ℂ) * z + (a * d * lam / 4 : ℂ) = 0) :
    ‖z‖ ≤ max a (d / 2 * Real.sqrt (L / α)) := by
  have ha0 : 0 ≤ a := ha ▸ div_nonneg hd hα.le
  let Δ : ℝ := a ^ 2 - a * d * lam
  have hsq : (2 * z + (a : ℂ)) ^ 2 = (Δ : ℂ) := by
    simp only [Δ]
    push_cast
    linear_combination 4 * hz
  by_cases hΔ : 0 ≤ Δ
  · have hrt : 2 * z + (a : ℂ) = (Real.sqrt Δ : ℂ) ∨
        2 * z + (a : ℂ) = -(Real.sqrt Δ : ℂ) := by
      have h1 : (2 * z + (a : ℂ)) ^ 2 = (Real.sqrt Δ : ℂ) ^ 2 := by
        rw [hsq, ← Complex.ofReal_pow, Real.sq_sqrt hΔ]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
    have hsqrt_le : Real.sqrt Δ ≤ a := by
      have hΔ_le : Δ ≤ a ^ 2 := by
        simp only [Δ, sub_le_self_iff]
        positivity
      calc
        Real.sqrt Δ ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hΔ_le
        _ = a := Real.sqrt_sq ha0
    have hz_norm : ‖2 * z‖ ≤ 2 * a := by
      rcases hrt with h | h
      · have h2z : 2 * z = ((Real.sqrt Δ - a : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [h2z, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.sqrt_nonneg Δ]
      · have h2z : 2 * z = ((-Real.sqrt Δ - a : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [h2z, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.sqrt_nonneg Δ]
    rw [norm_mul, Complex.norm_ofNat] at hz_norm
    exact le_max_of_le_left (by linarith)
  · have hΔ_neg : 0 ≤ -Δ := by linarith
    have hsq_neg : (2 * z + (a : ℂ)) ^ 2 = -((-Δ : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    have hnsq := norm_sq_of_sq_eq_neg hΔ_neg hsq_neg
    have h4norm : 4 * ‖z‖ ^ 2 = a * d * lam := by
      have h1 : ‖2 * z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat]; ring
      rw [h1] at hnsq
      simpa [Δ] using hnsq
    have hle_rhs : 4 * ‖z‖ ^ 2 ≤ 4 * (d / 2 * Real.sqrt (L / α)) ^ 2 := by
      rw [h4norm, ha]
      have h4 : 4 * (d / 2 * Real.sqrt (L / α)) ^ 2 = d ^ 2 * (Real.sqrt (L / α)) ^ 2 := by
        ring
      have hL0 : 0 ≤ L := hlam0.trans hlamL
      rw [h4, Real.sq_sqrt (div_nonneg hL0 hα.le)]
      calc
        d / α * d * lam = d ^ 2 * (lam / α) := by ring
        _ ≤ d ^ 2 * (L / α) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlamL hα.le) (sq_nonneg d)
    have hsq_le : ‖z‖ ^ 2 ≤ (d / 2 * Real.sqrt (L / α)) ^ 2 := by linarith
    have hr_nonneg : 0 ≤ d / 2 * Real.sqrt (L / α) := by positivity
    exact le_max_of_le_right (le_of_sq_le_sq hsq_le hr_nonneg)

/-- Root modulus bound for shifted-gradient NAG (`\eqref{NAGS}`):
if `z^2 + 2*(η + b*lam/2)*z + lam = 0` with `0 ≤ η`, `0 < b`, `0 ≤ lam ≤ L`, then
`‖z‖ ≤ (if b ≤ 2 / Real.sqrt L then Real.sqrt L
  else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) + η + Real.sqrt (η ^ 2 + b * L * η)`. -/
theorem norm_le_of_nags_quadratic {η b lam L : ℝ} (hη : 0 ≤ η) (hb : 0 < b) (hL : 0 < L)
    (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L) {z : ℂ}
    (hz : z ^ 2 + 2 * ((η + b * lam / 2 : ℝ) : ℂ) * z + (lam : ℂ) = 0) :
    ‖z‖ ≤ (if b ≤ 2 / Real.sqrt L then Real.sqrt L
      else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) +
      η + Real.sqrt (η ^ 2 + b * L * η) := by
  let u : ℝ := b * lam / 2
  let m : ℝ := η + u
  let Δ : ℝ := m ^ 2 - lam
  have hm0 : 0 ≤ m := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hsq : (z + (m : ℂ)) ^ 2 = (Δ : ℂ) := by
    have hcast : ((η + b * lam / 2 : ℝ) : ℂ) = (η : ℂ) + (b : ℂ) * (lam : ℂ) / 2 := by
      push_cast; ring
    rw [hcast] at hz
    simp only [Δ, m, u]
    push_cast
    linear_combination hz
  have hmain_bound : u + Real.sqrt (max 0 (u ^ 2 - lam)) ≤
      if b ≤ 2 / Real.sqrt L then Real.sqrt L
      else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2 := by
    split_ifs with hble
    · have hu_le : u ≤ Real.sqrt lam := by
        have h1 : b ^ 2 * L ≤ 4 := by
          have hb_sq : b ^ 2 ≤ (2 / Real.sqrt L) ^ 2 :=
            sq_le_sq' (by linarith [div_pos (two_pos) (Real.sqrt_pos.2 hL)]) hble
          rw [div_pow, Real.sq_sqrt hL.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hb_sq
          exact (le_div_iff₀ hL).1 hb_sq
        have h2 : u ^ 2 ≤ lam := by
          have : (b * lam / 2) ^ 2 = (b ^ 2 * lam / 4) * lam := by ring
          rw [show u = b * lam / 2 from rfl, this]
          have hle1 : b ^ 2 * lam / 4 ≤ 1 := by
            have : b ^ 2 * lam ≤ b ^ 2 * L := mul_le_mul_of_nonneg_left hlamL (sq_nonneg b)
            linarith
          exact mul_le_of_le_one_left hlam0 hle1
        exact Real.le_sqrt_of_sq_le h2
      have hmax0 : max 0 (u ^ 2 - lam) = 0 := by
        rw [max_eq_left_iff, sub_nonpos]
        exact (sq_le_sq' (by linarith [Real.sqrt_nonneg lam]) hu_le).trans (by
          rw [Real.sq_sqrt hlam0])
      rw [hmax0, Real.sqrt_zero, add_zero]
      exact hu_le.trans (Real.sqrt_le_sqrt hlamL)
    · push Not at hble
      have h4bL : 4 * L < (b * L) ^ 2 := by
        have h1 : (2 / Real.sqrt L) ^ 2 < b ^ 2 :=
          sq_lt_sq' (by linarith [div_pos (two_pos) (Real.sqrt_pos.2 hL)]) hble
        rw [div_pow, Real.sq_sqrt hL.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
        have h2 : 4 < b ^ 2 * L := (div_lt_iff₀ hL).1 h1
        nlinarith
      by_cases hulam : u ^ 2 ≤ lam
      · have hmax0 : max 0 (u ^ 2 - lam) = 0 := max_eq_left (sub_nonpos.2 hulam)
        rw [hmax0, Real.sqrt_zero, add_zero]
        have h1 : u ≤ Real.sqrt L :=
          (Real.le_sqrt_of_sq_le hulam).trans (Real.sqrt_le_sqrt hlamL)
        have h2 : Real.sqrt L < (b * L) / 2 := by
          have : 2 < b * Real.sqrt L := (div_lt_iff₀ (Real.sqrt_pos.2 hL)).1 hble
          nlinarith [Real.sq_sqrt hL.le]
        linarith [Real.sqrt_nonneg ((b * L) ^ 2 - 4 * L)]
      · push Not at hulam
        have hmax : max 0 (u ^ 2 - lam) = u ^ 2 - lam := max_eq_right (by linarith)
        rw [hmax]
        have hlam_gt : 4 / b ^ 2 < lam := by
          have : 4 * lam < b ^ 2 * lam ^ 2 := by
            have : lam < (b * lam / 2) ^ 2 := hulam
            linarith
          have hlam_pos : 0 < lam := hlam0.lt_of_ne' fun h0 ↦ by simp [h0, u] at hulam
          have : 4 < b ^ 2 * lam := by nlinarith
          exact (div_lt_iff₀' (sq_pos_of_pos hb)).2 this
        have hprod : u ^ 2 - lam ≤ ((b * L) ^ 2 - 4 * L) / 4 := by
          have hdiff : (b * lam) ^ 2 - 4 * lam ≤ (b * L) ^ 2 - 4 * L := by
            have hfac : ((b * L) ^ 2 - 4 * L) - ((b * lam) ^ 2 - 4 * lam) =
                (L - lam) * (b ^ 2 * (L + lam) - 4) := by ring
            have hpos1 : 0 ≤ L - lam := sub_nonneg.2 hlamL
            have hpos2 : 0 ≤ b ^ 2 * (L + lam) - 4 := by
              have : 4 < b ^ 2 * lam := (div_lt_iff₀' (sq_pos_of_pos hb)).1 hlam_gt
              nlinarith [sq_nonneg b]
            linarith [mul_nonneg hpos1 hpos2]
          have : 4 * (u ^ 2 - lam) = (b * lam) ^ 2 - 4 * lam := by simp only [u]; ring
          linarith
        have hsqrt1 : Real.sqrt (u ^ 2 - lam) ≤ Real.sqrt ((b * L) ^ 2 - 4 * L) / 2 := by
          calc
            Real.sqrt (u ^ 2 - lam) ≤ Real.sqrt (((b * L) ^ 2 - 4 * L) / 4) :=
              Real.sqrt_le_sqrt hprod
            _ = Real.sqrt ((b * L) ^ 2 - 4 * L) / 2 := by
              rw [Real.sqrt_div (by linarith),
                show Real.sqrt 4 = 2 from by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        have hu_le : u ≤ b * L / 2 := by
          simp only [u]; linarith [mul_le_mul_of_nonneg_left hlamL hb.le]
        linarith
  have hbase_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hbase_le : Real.sqrt L ≤
      (if b ≤ 2 / Real.sqrt L then Real.sqrt L
        else (b * L + Real.sqrt ((b * L) ^ 2 - 4 * L)) / 2) := by
    split_ifs with hble
    · exact le_rfl
    · push Not at hble
      have h2 : Real.sqrt L < b * L / 2 := by
        have : 2 < b * Real.sqrt L := (div_lt_iff₀ (Real.sqrt_pos.2 hL)).1 hble
        nlinarith [Real.sq_sqrt hL.le]
      linarith [Real.sqrt_nonneg ((b * L) ^ 2 - 4 * L)]
  by_cases hΔ : 0 ≤ Δ
  · have hrt : z + (m : ℂ) = (Real.sqrt Δ : ℂ) ∨ z + (m : ℂ) = -(Real.sqrt Δ : ℂ) := by
      have h1 : (z + (m : ℂ)) ^ 2 = (Real.sqrt Δ : ℂ) ^ 2 := by
        rw [hsq, ← Complex.ofReal_pow, Real.sq_sqrt hΔ]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
    have hz_norm : ‖z‖ ≤ m + Real.sqrt Δ := by
      rcases hrt with h | h
      · have hz_eq : z = ((Real.sqrt Δ - m : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.sqrt_nonneg Δ]
      · have hz_eq : z = ((-Real.sqrt Δ - m : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [hz_eq, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.sqrt_nonneg Δ]
    have hΔ_le : Δ ≤ max 0 (u ^ 2 - lam) + (η ^ 2 + b * L * η) := by
      have hexp : Δ = (u ^ 2 - lam) + (η ^ 2 + 2 * u * η) := by
        simp only [Δ, m]; ring
      have hu2 : 2 * u * η ≤ b * L * η := by
        have : 2 * u ≤ b * L := by
          simp only [u]; linarith [mul_le_mul_of_nonneg_left hlamL hb.le]
        exact mul_le_mul_of_nonneg_right this hη
      linarith [le_max_right 0 (u ^ 2 - lam)]
    have hsqrt_Δ : Real.sqrt Δ ≤
        Real.sqrt (max 0 (u ^ 2 - lam)) + Real.sqrt (η ^ 2 + b * L * η) :=
      (Real.sqrt_le_sqrt hΔ_le).trans
        (sqrt_add_le_sqrt_add_sqrt (le_max_left _ _) (by positivity))
    linarith
  · have hΔ_neg : 0 ≤ -Δ := by linarith
    have hsq_neg : (z + (m : ℂ)) ^ 2 = -((-Δ : ℝ) : ℂ) := by
      rw [hsq]; push_cast; ring
    have hnsq := norm_sq_of_sq_eq_neg hΔ_neg hsq_neg
    have hz_nsq : ‖z‖ ^ 2 = lam := by linarith
    have hz_le : ‖z‖ ≤ Real.sqrt L := by
      have : ‖z‖ ≤ Real.sqrt lam := by
        rw [← Real.sqrt_sq (norm_nonneg z), hz_nsq]
      exact this.trans (Real.sqrt_le_sqrt hlamL)
    linarith [Real.sqrt_nonneg (η ^ 2 + b * L * η)]

/-- Root modulus identity for strongly convex AGM (`\eqref{agmsc}`):
if `z^2 + 2*√μ*z + lam = 0` with `0 ≤ μ ≤ lam`, then `‖z‖ = Real.sqrt lam`. -/
theorem norm_eq_of_agmsc_quadratic {μ lam : ℝ} (hμ : 0 ≤ μ) (hμlam : μ ≤ lam) {z : ℂ}
    (hz : z ^ 2 + 2 * (Real.sqrt μ : ℂ) * z + (lam : ℂ) = 0) :
    ‖z‖ = Real.sqrt lam := by
  have hsq : (z + (Real.sqrt μ : ℂ)) ^ 2 = -((lam - μ : ℝ) : ℂ) := by
    have hmu : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hμ]
    push_cast
    linear_combination hz + hmu
  have hdiff : 0 ≤ lam - μ := sub_nonneg.2 hμlam
  have hnsq := norm_sq_of_sq_eq_neg hdiff hsq
  rw [Real.sq_sqrt hμ] at hnsq
  have hnorm_sq : ‖z‖ ^ 2 = lam := by linarith
  rw [← Real.sqrt_sq (norm_nonneg z), hnorm_sq]

/-- Root modulus bound for TMM:
if `z^2 + 3*√μ*z + 2*lam = 0` with `0 ≤ μ ≤ lam ≤ L`, then
`‖z‖ ≤ max (2 * Real.sqrt μ) (Real.sqrt (2 * L))`. -/
theorem norm_le_of_tmm_quadratic {μ lam L : ℝ} (hμ : 0 ≤ μ) (hμlam : μ ≤ lam) (hlamL : lam ≤ L)
    {z : ℂ} (hz : z ^ 2 + 3 * (Real.sqrt μ : ℂ) * z + 2 * (lam : ℂ) = 0) :
    ‖z‖ ≤ max (2 * Real.sqrt μ) (Real.sqrt (2 * L)) := by
  let Δ : ℝ := 9 * μ - 8 * lam
  have hsq : (2 * z + 3 * (Real.sqrt μ : ℂ)) ^ 2 = (Δ : ℂ) := by
    have hmu : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hμ]
    simp only [Δ]
    push_cast
    linear_combination 4 * hz + 9 * hmu
  by_cases hΔ : 0 ≤ Δ
  · have hrt : 2 * z + 3 * (Real.sqrt μ : ℂ) = (Real.sqrt Δ : ℂ) ∨
        2 * z + 3 * (Real.sqrt μ : ℂ) = -(Real.sqrt Δ : ℂ) := by
      have h1 : (2 * z + 3 * (Real.sqrt μ : ℂ)) ^ 2 = (Real.sqrt Δ : ℂ) ^ 2 := by
        rw [hsq, ← Complex.ofReal_pow, Real.sq_sqrt hΔ]
      exact sq_eq_sq_iff_eq_or_eq_neg.1 h1
    have hsqrt_le : Real.sqrt Δ ≤ Real.sqrt μ := by
      apply Real.sqrt_le_sqrt
      simp only [Δ]
      linarith
    have h2z_le : ‖2 * z‖ ≤ 4 * Real.sqrt μ := by
      rcases hrt with h | h
      · have hze : 2 * z = ((Real.sqrt Δ - 3 * Real.sqrt μ : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [hze, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.sqrt_nonneg Δ, Real.sqrt_nonneg μ]
      · have hze : 2 * z = ((-Real.sqrt Δ - 3 * Real.sqrt μ : ℝ) : ℂ) := by
          push_cast; linear_combination h
        rw [hze, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [Real.sqrt_nonneg Δ, Real.sqrt_nonneg μ]
    rw [norm_mul, Complex.norm_ofNat] at h2z_le
    exact le_max_of_le_left (by linarith)
  · have hΔ_neg : 0 ≤ -Δ := by linarith
    have hsq_neg : (2 * z + ((3 * Real.sqrt μ : ℝ) : ℂ)) ^ 2 = -((-Δ : ℝ) : ℂ) := by
      push_cast; rw [hsq]; ring
    have hnsq := norm_sq_of_sq_eq_neg hΔ_neg hsq_neg
    have h4norm : 4 * ‖z‖ ^ 2 = 8 * lam := by
      have h1 : ‖2 * z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
        rw [norm_mul, Complex.norm_ofNat]; ring
      have h9 : (3 * Real.sqrt μ) ^ 2 = 9 * μ := by
        rw [mul_pow, Real.sq_sqrt hμ]; ring
      rw [h1, h9] at hnsq
      linarith
    have hsq_le : ‖z‖ ^ 2 ≤ (Real.sqrt (2 * L)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith [hμ.trans (hμlam.trans hlamL)])]
      linarith
    exact le_max_of_le_right (le_of_sq_le_sq hsq_le (Real.sqrt_nonneg _))

end QuadraticModulusBounds

end Papers.arxiv_2512_23317
