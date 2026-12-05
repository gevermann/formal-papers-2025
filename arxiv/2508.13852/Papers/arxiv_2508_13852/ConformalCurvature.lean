module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis J. Alias, Josue Melendez, Matias
   Navarro, Didier A. Solis, "Codimension two spacelike submanifolds into null hypersurfaces of
   generalized Robertson-Walker spacetimes", arXiv:2508.13852, https://arxiv.org/abs/2508.13852v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_13852.GaussWeingarten
public import Papers.arxiv_2508_13852.LorentzMinkowski
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Conformal.Sectional

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Conformal Curvature Formulas and Lorentz--Minkowski Gauss Equation (`arXiv:2508.13852`)

Conformal sectional, scalar, and Gaussian curvature transformation formulas (`lem:conformal` /
`\label{eq:sect_curvatures}` and Remark `\label{eq:gauss_conformal}`, Appendix), together with
the Lorentz--Minkowski Gauss equation, sectional and scalar curvature formulas, codimension-two
normal-frame decomposition, and `Scal = n (n - 1) ⟨H, H⟩` identity (`remark_scal`).

## Main declarations

- `hessian_log_apply`, `mgradient_log_apply`, `lem_conformal_sectionalCurvature`,
  `lem_conformal_scalarCurvature`, `remark_conformal_scalarCurvature_finrank_two`,
  `remark_conformal_gaussCurvature_finrank_two`, `remark_conformal_finrank_two`.
- `ambientCovDerivAlong_minkowskiMetric`, `secondFundForm_eq_sub_leviCivita_minkowski`,
  `inner_curvatureTensor_eq_secondFundamentalForm_minkowski`,
  `sectionalCurvature_eq_secondFundamentalForm_minkowski`,
  `scalarCurvature_eq_sum_secondFundamentalForm_minkowski`.
- `normal_decomposition_nullFrame_minkowski`,
  `sum_secondFundForm_self_eq_finrank_mul_meanCurvatureVec_minkowski`,
  `scalarCurvature_eq_finrank_mul_meanCurvatureVec_minkowski`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section ConformalCurvature

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

omit [T2Space M] in
/-- Hessian of `log ∘ lmb` at a point where `lmb` is smooth and positive:
`Hess (log lmb)(u, v) = lmb⁻¹ Hess lmb(u, v) - lmb⁻² (d lmb(u) * d lmb(v))`. -/
theorem hessian_log_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x)
    (x : M) (u v : TangentSpace I x) :
    hessian I (fun y ↦ Real.log (lmb y)) x u v =
      (lmb x)⁻¹ * hessian I lmb x u v -
        (lmb x ^ 2)⁻¹ * (mvfderiv I lmb x u * mvfderiv I lmb x v) := by
  have hlog : ContDiffAt ℝ 2 Real.log (lmb x) :=
    (Real.contDiffOn_log.contDiffAt
      (isOpen_compl_singleton.mem_nhds (hlmb_pos x).ne') : ContDiffAt ℝ 2 Real.log (lmb x))
  have hdd : deriv (deriv Real.log) (lmb x) = -(lmb x ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  have hc := TauCeti.Manifold.hessian_comp hlog ((hlmb x).of_le (by simp)) u v
  rw [Real.deriv_log, hdd] at hc
  change hessian I (fun y ↦ Real.log (lmb y)) x u v = _ at hc
  rw [hc]
  ring

omit [T2Space M] in
/-- Gradient of `log ∘ lmb`: `grad (log lmb) = lmb⁻¹ • grad lmb`. -/
theorem mgradient_log_apply
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (x : M) :
    mgradient I (fun y ↦ Real.log (lmb y)) x = (lmb x)⁻¹ • mgradient I lmb x :=
  TauCeti.Manifold.mgradient_log ((hlmb.mdifferentiable (by simp)) x)

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private lemma mvfderiv_log_apply {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb)
    (hlmb_pos : ∀ x, 0 < lmb x) (x : M) (u : TangentSpace I x) :
    mvfderiv I (fun y ↦ Real.log (lmb y)) x u = (lmb x)⁻¹ * mvfderiv I lmb x u := by
  have h := TauCeti.mvfderiv_scalar_comp (I := I) (g := lmb) (φ := Real.log) (x := x)
    ((hlmb.mdifferentiable (by simp)) x) (Real.differentiableAt_log (hlmb_pos x).ne')
  change mvfderiv I (Real.log ∘ lmb) x u = _
  rw [h, smul_apply, Real.deriv_log, smul_eq_mul]

omit [TopologicalSpace M] [T2Space M] in
private lemma exp_two_mul_log_eq_sq {lmb : M → ℝ} (hlmb_pos : ∀ x, 0 < lmb x) (x : M) :
    lmb x ^ 2 = Real.exp (2 * Real.log (lmb x)) := by
  rw [show (2 : ℝ) * Real.log (lmb x) = Real.log (lmb x) + Real.log (lmb x) by ring,
    Real.exp_add, Real.exp_log (hlmb_pos x), sq]

/-- **Conformal sectional curvature transformation (`lem:conformal` /
`\label{eq:sect_curvatures}`)**:
under `g_conf = lmb² g`, for any `g`-orthonormal vectors `E₁, E₂` at `x`:
`lmb x ^ 4 * K~(E₁, E₂) = lmb x ^ 2 * K(E₁, E₂) + 2 (d lmb(E₁)² + d lmb(E₂)²)
  - lmb x (Hess lmb(E₁, E₁) + Hess lmb(E₂, E₂)) - ‖grad lmb‖²`. -/
theorem lem_conformal_sectionalCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x)
    (x : M) (E₁ E₂ : TangentSpace I x)
    (hE : let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩;
      Orthonormal ℝ ![E₁, E₂]) :
    let g_conf := g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
      (fun y ↦ sq_pos_of_pos (hlmb_pos y))
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_conf.toRiemannianMetric⟩;
      lmb x ^ 4 * (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x E₁ E₂) =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      lmb x ^ 2 * (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x E₁ E₂ +
        2 * (mvfderiv I lmb x E₁ ^ 2 + mvfderiv I lmb x E₂ ^ 2) -
        lmb x * (hessian I lmb x E₁ E₁ + hessian I lmb x E₂ E₂) -
        ‖mgradient I lmb x‖ ^ 2 := by
  intro g_conf
  have hresc := g.sectionalCurvature_leviCivitaConnection_rescale_of_orthonormal
    (hlmb.pow 2) (fun y ↦ sq_pos_of_pos (hlmb_pos y)) (exp_two_mul_log_eq_sq hlmb_pos)
    x E₁ E₂ hE
  dsimp only
  rw [hresc]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [hessian_log_apply hlmb hlmb_pos x E₁ E₁, hessian_log_apply hlmb hlmb_pos x E₂ E₂,
    mvfderiv_log_apply hlmb hlmb_pos x E₁, mvfderiv_log_apply hlmb hlmb_pos x E₂,
    mgradient_log_apply hlmb x, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (hlmb_pos x), mul_pow]
  have hl0 : lmb x ≠ 0 := (hlmb_pos x).ne'
  field_simp [hl0]
  ring

/-- **Conformal scalar curvature transformation (`lem:conformal`)**:
under `g_conf = lmb² g` on a manifold of dimension `n`:
`lmb x ^ 2 * Scal(g_conf)(x) = Scal(g)(x) - 2 (n - 1) (Δ lmb / lmb)
  - (n - 1) (n - 4) (‖grad lmb‖² / lmb²)`. -/
theorem lem_conformal_scalarCurvature
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x)
    (x : M) :
    let g_conf := g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
      (fun y ↦ sq_pos_of_pos (hlmb_pos y))
    let n : ℝ := (Module.finrank ℝ E : ℝ)
    lmb x ^ 2 * g_conf.scalarCurvature x =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      g.scalarCurvature x - 2 * (n - 1) * (laplaceBeltrami I lmb x / lmb x) -
        (n - 1) * (n - 4) * (‖mgradient I lmb x‖ ^ 2 / lmb x ^ 2) := by
  intro g_conf n
  have hresc := g.scalarCurvature_rescale (hlmb.pow 2) (fun y ↦ sq_pos_of_pos (hlmb_pos y))
    (exp_two_mul_log_eq_sq hlmb_pos) x
  change lmb x ^ 2 * g_conf.scalarCurvature x = _
  rw [hresc]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  rw [TauCeti.Manifold.laplaceBeltrami_log I (hlmb.of_le (by simp))
      (fun y ↦ (hlmb_pos y).ne') x,
    mgradient_log_apply hlmb x, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (hlmb_pos x), mul_pow]
  have hl0 : lmb x ≠ 0 := (hlmb_pos x).ne'
  field_simp [hl0]
  ring

/-- **Conformal scalar curvature in dimension 2 (`\label{eq:gauss_conformal}` prep)**:
under `g_conf = lmb² g` on a surface (`finrank ℝ E = 2`),
`lmb² Scal~ = Scal - 2 (Δ lmb / lmb) + 2 (‖grad lmb‖² / lmb²) = Scal - 2 Δ(log lmb)`. -/
theorem remark_conformal_scalarCurvature_finrank_two
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2)
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x)
    (x : M) :
    let g_conf := g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
      (fun y ↦ sq_pos_of_pos (hlmb_pos y))
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    lmb x ^ 2 * g_conf.scalarCurvature x =
        g.scalarCurvature x - 2 * (laplaceBeltrami I lmb x / lmb x) +
          2 * (‖mgradient I lmb x‖ ^ 2 / lmb x ^ 2) ∧
      lmb x ^ 2 * g_conf.scalarCurvature x =
        g.scalarCurvature x - 2 * laplaceBeltrami I (fun y ↦ Real.log (lmb y)) x := by
  intro g_conf
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  refine ⟨?_, ?_⟩
  · have h := lem_conformal_scalarCurvature g hlmb hlmb_pos x
    dsimp only at h
    rw [h, hE]
    norm_num
  · have h := g.scalarCurvature_rescale_of_finrank_eq_two hE (hlmb.pow 2)
      (fun y ↦ sq_pos_of_pos (hlmb_pos y)) (exp_two_mul_log_eq_sq hlmb_pos) x
    change lmb x ^ 2 * g_conf.scalarCurvature x = _
    rw [h]
    have hl0 : lmb x ≠ 0 := (hlmb_pos x).ne'
    field_simp [hl0]

/-- **Conformal Gaussian curvature in dimension 2**:
for any linearly independent tangent pair `u, v`, `lmb² K~(u, v) = K(u, v) - Δ(log lmb)`. -/
theorem remark_conformal_gaussCurvature_finrank_two
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2)
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x)
    (x : M) (u v : TangentSpace I x) (huv : LinearIndependent ℝ ![u, v]) :
    let g_conf := g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
      (fun y ↦ sq_pos_of_pos (hlmb_pos y))
    (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_conf.toRiemannianMetric⟩;
      lmb x ^ 2 * (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) =
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
      (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v -
        laplaceBeltrami I (fun y ↦ Real.log (lmb y)) x := by
  intro g_conf
  have h := g.sectionalCurvature_leviCivitaConnection_rescale_of_finrank_eq_two hE
    (hlmb.pow 2) (fun y ↦ sq_pos_of_pos (hlmb_pos y)) (exp_two_mul_log_eq_sq hlmb_pos)
    x u v huv
  dsimp only
  rw [h]
  have hl0 : lmb x ≠ 0 := (hlmb_pos x).ne'
  field_simp [hl0]

/-- **Conformal surface curvature remark (`\label{eq:gauss_conformal}`, Appendix L1772–1783)**:
combined scalar and Gaussian curvature identities under `g_conf = lmb² g` (`finrank ℝ E = 2`). -/
theorem remark_conformal_finrank_two
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hE : Module.finrank ℝ E = 2)
    {lmb : M → ℝ} (hlmb : ContMDiff I 𝓘(ℝ) ∞ lmb) (hlmb_pos : ∀ x, 0 < lmb x)
    (x : M) :
    let g_conf := g.rescale (fun y ↦ lmb y ^ 2) (hlmb.pow 2)
      (fun y ↦ sq_pos_of_pos (hlmb_pos y))
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
    (lmb x ^ 2 * g_conf.scalarCurvature x =
        g.scalarCurvature x - 2 * (laplaceBeltrami I lmb x / lmb x) +
          2 * (‖mgradient I lmb x‖ ^ 2 / lmb x ^ 2) ∧
      lmb x ^ 2 * g_conf.scalarCurvature x =
        g.scalarCurvature x - 2 * laplaceBeltrami I (fun y ↦ Real.log (lmb y)) x) ∧
      ∀ u v : TangentSpace I x, LinearIndependent ℝ ![u, v] →
        (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g_conf.toRiemannianMetric⟩;
          lmb x ^ 2 * (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
            (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v) =
          (CovariantDerivative.leviCivitaConnection I M).sectionalCurvature
              (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x u v -
            laplaceBeltrami I (fun y ↦ Real.log (lmb y)) x :=
  ⟨remark_conformal_scalarCurvature_finrank_two g hE hlmb hlmb_pos x,
    fun u v huv ↦ remark_conformal_gaussCurvature_finrank_two g hE hlmb hlmb_pos x u v huv⟩

end ConformalCurvature

section LorentzMinkowskiGauss

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  {E_N : Type*} [NormedAddCommGroup E_N] [InnerProductSpace ℝ E_N] [FiniteDimensional ℝ E_N]

omit [FiniteDimensional ℝ E_N] in
private lemma trivializationAt_model_space_continuousLinearMapAt
    (x y : ℝ × E_N) (v : TangentSpace 𝓘(ℝ, ℝ × E_N) y) :
    (trivializationAt (ℝ × E_N) (TangentSpace 𝓘(ℝ, ℝ × E_N)) x).continuousLinearMapAt ℝ y v =
      NormedSpace.fromTangentSpace y v := by
  have hy : y ∈ (chartAt (ℝ × E_N) x).source := by simp
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hy]
  change (mfderiv 𝓘(ℝ, ℝ × E_N) 𝓘(ℝ, ℝ × E_N) id y) v = v
  rw [mfderiv_id]
  rfl

omit [FiniteDimensional ℝ E_N] in
private lemma trivializationAt_model_space_symm_apply
    (x y : ℝ × E_N) (v : ℝ × E_N) :
    (trivializationAt (ℝ × E_N) (TangentSpace 𝓘(ℝ, ℝ × E_N)) x).symm y v =
      (NormedSpace.fromTangentSpace y).symm v := by
  let e := trivializationAt (ℝ × E_N) (TangentSpace 𝓘(ℝ, ℝ × E_N)) x
  have hy : y ∈ e.baseSet := by simp [e, TangentBundle.trivializationAt_baseSet]
  rw [← e.symmL_apply (R := ℝ) hy, TangentBundle.symmL_model_space]
  rfl

section
variable {I_S}

omit [FiniteDimensional ℝ E_S] [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [FiniteDimensional ℝ E_N] in
private lemma mdifferentiableAt_along_minkowski_iff
    {ψ : S → ℝ × E_N} {V : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ q)} {p : S} :
    MDifferentiableAt I_S 𝓘(ℝ, ℝ × E_N).tangent
        (fun q ↦ TotalSpace.mk' (ℝ × E_N) (ψ q) (V q)) p ↔
      MDifferentiableAt I_S 𝓘(ℝ, ℝ × E_N) ψ p ∧
        MDifferentiableAt I_S 𝓘(ℝ, ℝ × E_N)
          (fun q ↦ NormedSpace.fromTangentSpace (ψ q) (V q)) p := by
  rw [mdifferentiableAt_totalSpace]
  have hfun : (fun q ↦ (trivializationAt (ℝ × E_N) (TangentSpace 𝓘(ℝ, ℝ × E_N))
      (ψ p) ⟨ψ q, V q⟩).2) = fun q ↦ NormedSpace.fromTangentSpace (ψ q) (V q) :=
    funext fun q ↦ by rw [trivializationAt_model_space_apply]; rfl
  rw [hfun]

end

section

variable [I_S.Boundaryless] [T2Space S] [IsManifold I_S ∞ S]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]

/-- **Ambient covariant derivative along a map into Lorentz--Minkowski space**:
in flat `ℝ × E_N`, `ambientCovDerivAlong` reduces to the manifold directional derivative
`mvfderiv` of the vector field read in `ℝ × E_N`. -/
theorem ambientCovDerivAlong_minkowskiMetric
    {ψ : S → ℝ × E_N} {V : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ q)} {p : S}
    (hV : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E_N) (ψ q) (V q)) p)
    (u : TangentSpace I_S p) :
    ambientCovDerivAlong I_S (minkowskiMetric E_N) ψ V p u =
      (NormedSpace.fromTangentSpace (ψ p)).symm
        (mvfderiv I_S (fun q ↦ NormedSpace.fromTangentSpace (ψ q) (V q)) p u) := by
  let e_N := trivializationAt (ℝ × E_N) (TangentSpace 𝓘(ℝ, ℝ × E_N)) (ψ p)
  have hmem : ψ p ∈ e_N.baseSet := mem_baseSet_trivializationAt _ _ _
  have hc := continuousLinearMapAt_ambientCovDerivAlong (I_S := I_S)
    (g_amb := minkowskiMetric E_N) hV u
  dsimp only at hc
  let b := Module.finBasis ℝ (ℝ × E_N)
  let cov := (minkowskiMetric E_N).leviCivitaConnection
  have hΓ : ∀ v w : ℝ × E_N,
      christoffelMap b (cov.isCovariantDerivativeOn (s := e_N.baseSet)) (ψ p) v w = 0 := by
    intro v w
    have hs := covariantDerivative_symm_apply_symm b
      (cov.isCovariantDerivativeOn (s := e_N.baseSet)) hmem v w
    rw [show (fun y ↦ e_N.symm y v) = fun _ ↦ v from
      funext fun y ↦ trivializationAt_model_space_symm_apply (ψ p) y v,
      leviCivitaConnection_minkowskiMetric_const] at hs
    have h1 := congrArg (e_N.continuousLinearMapAt ℝ (ψ p)) hs
    rw [map_zero, ← e_N.symmL_apply (R := ℝ) hmem,
      e_N.continuousLinearMapAt_symmL (R := ℝ) hmem] at h1
    exact h1.symm
  rw [hΓ] at hc
  simp only [add_zero, trivializationAt_model_space_continuousLinearMapAt] at hc
  exact (NormedSpace.fromTangentSpace (ψ p)).eq_symm_apply.mp hc

variable {I_S}

/-- **Minkowski Gauss formula decomposition**:
`II_p(u, Y p) = dψ_p(∇_u Y) - D_u(dψ(Y))`. -/
theorem secondFundForm_eq_sub_leviCivita_minkowski
    {ψ : S → ℝ × E_N} {p : S}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    {Y : Π q : S, TangentSpace I_S q} (hY : MDiffAt (T% Y) p) (u : TangentSpace I_S p) :
    secondFundForm I_S (minkowskiMetric E_N) ψ p u (Y p) =
      mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ p (CovariantDerivative.leviCivitaConnection I_S S Y p u) -
        (NormedSpace.fromTangentSpace (ψ p)).symm
          (mvfderiv I_S (fun q ↦ mvfderiv I_S ψ q (Y q)) p u) := by
  have hg := gauss_formula hψ hY u
  have hdψY := mdifferentiableAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p) hY
  rw [ambientCovDerivAlong_minkowskiMetric I_S hdψY u] at hg
  have hfun : (fun q ↦ NormedSpace.fromTangentSpace (ψ q)
      (mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ q (Y q))) = fun q ↦ mvfderiv I_S ψ q (Y q) :=
    funext fun q ↦ (mvfderiv_apply_eq_mfderiv_apply ψ q (Y q)).symm
  rw [hfun] at hg
  rw [hg]
  abel

/-- **The Lorentz--Minkowski Gauss equation**: for any smooth spacelike isometric immersion
`ψ : S → ℝ × E_N` into `minkowskiMetric E_N`,
`⟪R_p(u, v) w, z⟫_S = g(II_p(v, w), II_p(u, z)) - g(II_p(u, w), II_p(v, z))`. -/
theorem inner_curvatureTensor_eq_secondFundamentalForm_minkowski
    {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    (p : S) (u v w z : TangentSpace I_S p) :
    inner ℝ ((CovariantDerivative.leviCivitaConnection I_S S).curvatureTensor p u v w) z =
      minkowskiMetric E_N (ψ p)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p v w)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p u z) -
        minkowskiMetric E_N (ψ p)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p u w)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p v z) := by
  have : IsManifold I_S (minSmoothness ℝ 2) S := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hn2 : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  let lc := CovariantDerivative.leviCivitaConnection I_S S
  obtain ⟨X, hX, hXp⟩ := FiberBundle.exists_contMDiff_section_eq I_S E_S ∞ u
  obtain ⟨Y, hY, hYp⟩ := FiberBundle.exists_contMDiff_section_eq I_S E_S ∞ v
  obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq I_S E_S ∞ w
  obtain ⟨Z, hZ, hZp⟩ := FiberBundle.exists_contMDiff_section_eq I_S E_S ∞ z
  have hWd := hW.mdifferentiable (by simp)
  have hZd := hZ.mdifferentiable (by simp)
  have hcmd_dfW : ContMDiff I_S 𝓘(ℝ, ℝ × E_N) 2 (fun q ↦ mvfderiv I_S ψ q (W q)) :=
    (hψ.contMDiff.contMDiff_mvfderiv_apply (m := 2) (by simp)).comp (hW.of_le (by simp))
  have hterm : ∀ {A B : Π q : S, TangentSpace I_S q}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)),
      inner ℝ (lc (fun q ↦ lc W q (B q)) p (A p)) (Z p) =
        minkowskiMetric E_N (ψ p) ((NormedSpace.fromTangentSpace (ψ p)).symm
            (mvfderiv I_S (fun q ↦ mvfderiv I_S (fun t ↦ mvfderiv I_S ψ t (W t)) q (B q))
              p (A p)))
          (mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ p (Z p)) +
        minkowskiMetric E_N (ψ p) (secondFundForm I_S (minkowskiMetric E_N) ψ p (B p) (W p))
          (secondFundForm I_S (minkowskiMetric E_N) ψ p (A p) (Z p)) := by
    intro A B _ hB
    have hBWd := (lc.contMDiff_apply hB (hW.of_le (by simp))).mdifferentiable (by simp)
    have hBd := hB.mdifferentiable (by simp)
    have h1 : inner ℝ (lc (fun q ↦ lc W q (B q)) p (A p)) (Z p) =
        minkowskiMetric E_N (ψ p) (ambientCovDerivAlong I_S (minkowskiMetric E_N) ψ
            (fun q ↦ mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ q (lc W q (B q))) p (A p))
          (mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ p (Z p)) := by
      rw [← hψ.inner_mfderiv p, gauss_formula hψ (hBWd p) (A p), map_sub, sub_apply,
        apply_secondFundForm_mfderiv_eq_zero hψ, sub_zero]
    let D : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ q) := fun q ↦
      (NormedSpace.fromTangentSpace (ψ q)).symm
        (mvfderiv I_S (fun t ↦ mvfderiv I_S ψ t (W t)) q (B q))
    let N : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ q) := fun q ↦
      secondFundForm I_S (minkowskiMetric E_N) ψ q (B q) (W q)
    have hsplit : (fun q ↦ mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ q (lc W q (B q))) =
        fun q ↦ D q + N q := by
      funext q; dsimp only [D, N]
      rw [secondFundForm_eq_sub_leviCivita_minkowski hψ (hWd q) (B q)]; abel
    have hD_md : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E_N) (ψ q) (D q)) p := by
      rw [mdifferentiableAt_along_minkowski_iff]
      refine ⟨hψ.mdifferentiableAt p, ?_⟩
      rw [show (fun q ↦ NormedSpace.fromTangentSpace (ψ q) (D q)) =
          fun q ↦ mvfderiv I_S (fun t ↦ mvfderiv I_S ψ t (W t)) q (B q) from
        funext fun q ↦ NormedSpace.fromTangentSpace_symm_apply _ _]
      exact mdifferentiableAt_mvfderiv_apply (hcmd_dfW p) le_rfl (hBd p)
    have hN_md : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E_N) (ψ q) (N q)) p := by
      rw [mdifferentiableAt_along_minkowski_iff]
      refine ⟨hψ.mdifferentiableAt p, ?_⟩
      have hNeq : (fun q ↦ NormedSpace.fromTangentSpace (ψ q) (N q)) =
          fun q ↦ mvfderiv I_S ψ q (lc W q (B q)) -
            mvfderiv I_S (fun t ↦ mvfderiv I_S ψ t (W t)) q (B q) := by
        funext q
        have hq := congrArg (NormedSpace.fromTangentSpace (ψ q)) (congrFun hsplit q)
        dsimp only [D] at hq
        rw [← mvfderiv_apply_eq_mfderiv_apply, map_add,
          NormedSpace.fromTangentSpace_symm_apply] at hq
        exact eq_sub_of_add_eq' hq.symm
      rw [hNeq]
      exact ((mdifferentiableAt_mvfderiv_apply (hψ.contMDiffAt (n := 2) (by simp) p) le_rfl
        (hBWd p)).sub
        (mdifferentiableAt_mvfderiv_apply (hcmd_dfW p) le_rfl (hBd p))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hprod := mvfderiv_apply_ambientCovDerivAlong (g_amb := minkowskiMetric E_N) hN_md
      (mdifferentiableAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p) (hZd p)) (A p)
    rw [show (fun q ↦ minkowskiMetric E_N (ψ q) (N q) (mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ q (Z q))) =
        fun _ ↦ (0 : ℝ) from funext fun q ↦ apply_secondFundForm_mfderiv_eq_zero hψ q _ _ _,
      mvfderiv_const, zero_apply, gauss_formula hψ (hZd p) (A p), map_sub,
      apply_secondFundForm_mfderiv_eq_zero hψ, zero_sub] at hprod
    rw [h1, hsplit, ambientCovDerivAlong_add_right hD_md hN_md (A p), map_add, add_apply,
      ambientCovDerivAlong_minkowskiMetric I_S hD_md (A p)]
    have hDeq : (fun q ↦ NormedSpace.fromTangentSpace (ψ q) (D q)) =
        fun q ↦ mvfderiv I_S (fun t ↦ mvfderiv I_S ψ t (W t)) q (B q) :=
      funext fun _ ↦ NormedSpace.fromTangentSpace_symm_apply _ _
    rw [hDeq]; linarith
  have hbr : inner ℝ (lc W p (mlieBracket I_S X Y p)) (Z p) =
      minkowskiMetric E_N (ψ p) ((NormedSpace.fromTangentSpace (ψ p)).symm
          (mvfderiv I_S (fun q ↦ mvfderiv I_S ψ q (W q)) p (mlieBracket I_S X Y p)))
        (mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ p (Z p)) := by
    rw [← hψ.inner_mfderiv p, eq_add_of_sub_eq (gauss_formula hψ (hWd p) _).symm, map_add,
      add_apply, apply_secondFundForm_mfderiv_eq_zero hψ, add_zero,
      ambientCovDerivAlong_minkowskiMetric I_S
        (mdifferentiableAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p) (hWd p))]
    rfl
  rw [← hXp, ← hYp, ← hWp, ← hZp, lc.curvatureTensor_apply p hX hY hW,
    curvatureOperator_apply, inner_sub_left, inner_sub_left, hterm hX hY, hterm hY hX, hbr,
    mvfderiv_mlieBracket (hcmd_dfW p) hn2 (hX.mdifferentiable (by simp) p)
      (hY.mdifferentiable (by simp) p), map_sub, map_sub, sub_apply]
  ring

/-- **Sectional curvature via the second fundamental form in Lorentz--Minkowski space**:
for `g_S`-orthonormal vectors `u, v` at `p`:
`K_S(u, v) = g(II(u, u), II(v, v)) - g(II(u, v), II(u, v))`. -/
theorem sectionalCurvature_eq_secondFundamentalForm_minkowski
    {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    (p : S) (u v : TangentSpace I_S p) (huv : Orthonormal ℝ ![u, v]) :
    (CovariantDerivative.leviCivitaConnection I_S S).sectionalCurvature
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I_S) p u v =
      minkowskiMetric E_N (ψ p)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p u u)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p v v) -
        minkowskiMetric E_N (ψ p)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p u v)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p u v) := by
  rw [CovariantDerivative.sectionalCurvature_eq_of_orthonormal _ _ p u v huv,
    inner_curvatureTensor_eq_secondFundamentalForm_minkowski hψ p u v v u,
    (minkowskiMetric E_N).apply_comm (ψ p)
      (secondFundForm I_S (minkowskiMetric E_N) ψ p v v)
      (secondFundForm I_S (minkowskiMetric E_N) ψ p u u),
    secondFundForm_symm hψ v u]

/-- **Scalar curvature via the second fundamental form in Lorentz--Minkowski space**:
for any orthonormal basis `b` of `T_p S`,
`Scal_S(p) = n² g(H, H) - ∑ j, ∑ k, g(II(b k, b j), II(b k, b j))`. -/
theorem scalarCurvature_eq_sum_secondFundamentalForm_minkowski
    {ι : Type*} [Fintype ι] {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    (p : S) (b : OrthonormalBasis ι ℝ (TangentSpace I_S p)) :
    let n : ℝ := (Module.finrank ℝ E_S : ℝ)
    (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p =
      n ^ 2 * minkowskiMetric E_N (ψ p)
          (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p)
          (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) -
        ∑ j : ι, ∑ k : ι, minkowskiMetric E_N (ψ p)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j))
          (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j)) := by
  intro n
  rw [CovariantDerivative.scalarCurvature_eq_sum_inner_curvatureTensor _ p b]
  have hsum :
      ∑ j : ι, ∑ k : ι, inner ℝ (b k)
          ((CovariantDerivative.leviCivitaConnection I_S S).curvatureTensor p (b k) (b j) (b j)) =
        ∑ j : ι, ∑ k : ι, (minkowskiMetric E_N (ψ p)
            (secondFundForm I_S (minkowskiMetric E_N) ψ p (b j) (b j))
            (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b k)) -
          minkowskiMetric E_N (ψ p)
            (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j))
            (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j))) := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm,
      inner_curvatureTensor_eq_secondFundamentalForm_minkowski hψ p (b k) (b j) (b j) (b k),
      secondFundForm_symm hψ (b j) (b k)]
  rw [hsum]
  simp only [Finset.sum_sub_distrib]
  congr 1
  by_cases hn : Module.finrank ℝ E_S = 0
  · have : IsEmpty ι := by
      rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_basis b.toBasis,
        finrank_tangentSpace, hn]
    simp [n, hn]
  · have hn0 : n ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hS : ∑ i : ι, secondFundForm I_S (minkowskiMetric E_N) ψ p (b i) (b i) =
        n • meanCurvatureVec I_S (minkowskiMetric E_N) ψ p := by
      rw [meanCurvatureVec_eq_sum_orthonormalBasis hψ p b, smul_smul, mul_one_div_cancel hn0,
        one_smul]
    have hdiag : minkowskiMetric E_N (ψ p)
        (∑ j : ι, secondFundForm I_S (minkowskiMetric E_N) ψ p (b j) (b j))
        (∑ k : ι, secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b k)) =
        n ^ 2 * minkowskiMetric E_N (ψ p)
          (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p)
          (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) := by
      rw [hS]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [← hdiag, Finset.sum_comm, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_sum, sum_apply]

end

variable {I_S}

/-- **Codimension-two normal-frame decomposition in Lorentz--Minkowski space**:
for any normal null frame `{ξ, η}` (`g(ξ, ξ) = g(η, η) = 0`, `g(ξ, η) = -1`) at `p` in
codimension 2 (`finrank ℝ E_N = finrank ℝ E_S + 1`), every normal vector `W` satisfies
`W = -g(W, η) • ξ - g(W, ξ) • η`. -/
theorem normal_decomposition_nullFrame_minkowski
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    {p : S} {ξ η : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)}
    (hξ_nor : tanProj I_S (minkowskiMetric E_N) ψ p ξ = 0)
    (hη_nor : tanProj I_S (minkowskiMetric E_N) ψ p η = 0)
    (hξ_null : minkowskiMetric E_N (ψ p) ξ ξ = 0)
    (hη_null : minkowskiMetric E_N (ψ p) η η = 0)
    (hξη : minkowskiMetric E_N (ψ p) ξ η = -1)
    {W : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)}
    (hW_nor : tanProj I_S (minkowskiMetric E_N) ψ p W = 0) :
    W = -minkowskiMetric E_N (ψ p) W η • ξ - minkowskiMetric E_N (ψ p) W ξ • η := by
  let T_map := (mfderiv I_S 𝓘(ℝ, ℝ × E_N) ψ p).toLinearMap
  let U_T := LinearMap.range T_map
  let U_N := Submodule.span ℝ ({ξ, η} : Set (TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)))
  have hηξ : minkowskiMetric E_N (ψ p) η ξ = -1 := by rw [(minkowskiMetric E_N).apply_comm, hξη]
  have hT_ξ (v : TangentSpace I_S p) : minkowskiMetric E_N (ψ p) (T_map v) ξ = 0 := by
    rw [(minkowskiMetric E_N).apply_comm]; exact (tanProj_eq_zero_iff p ξ).mp hξ_nor v
  have hT_η (v : TangentSpace I_S p) : minkowskiMetric E_N (ψ p) (T_map v) η = 0 := by
    rw [(minkowskiMetric E_N).apply_comm]; exact (tanProj_eq_zero_iff p η).mp hη_nor v
  have hli : LinearIndependent ℝ ![ξ, η] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h1 := congrArg (fun x ↦ minkowskiMetric E_N (ψ p) x η) hc
    have h2 := congrArg (fun x ↦ minkowskiMetric E_N (ψ p) x ξ) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, add_apply, smul_apply, map_zero, zero_apply, hξ_null, hη_null, hξη, hηξ]
      at h1 h2
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    fin_cases i
    · exact hc0
    · exact hc1
  have hspan_N : Submodule.span ℝ (Set.range ![ξ, η]) = U_N := by
    congr 1; ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hdim_N : Module.finrank ℝ U_N = 2 := by
    rw [← hspan_N, finrank_span_eq_card hli, Fintype.card_fin]
  have hinf : U_T ⊓ U_N = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨v, rfl⟩, hzN⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan_N.symm ▸ hzN)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have h1 := congrArg (fun x ↦ minkowskiMetric E_N (ψ p) x η) hc
    have h2 := congrArg (fun x ↦ minkowskiMetric E_N (ψ p) x ξ) hc
    simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply, hT_ξ, hT_η,
      hξ_null, hη_null, hξη, hηξ] at h1 h2
    rw [← hc, show c 0 = 0 by linarith, show c 1 = 0 by linarith, zero_smul, zero_smul, add_zero]
    exact Submodule.zero_mem _
  have hsup_dim : Module.finrank ℝ ↥(U_T ⊔ U_N) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)) := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq U_T U_N
    rw [hinf, finrank_bot, add_zero, hdim_N,
      LinearMap.finrank_range_of_inj (hψ.injective_mfderiv p), finrank_tangentSpace] at hs
    rw [hs, finrank_tangentSpace, Module.finrank_prod, Module.finrank_self, hdim]; ring
  let W₀ : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p) :=
    W + minkowskiMetric E_N (ψ p) W η • ξ + minkowskiMetric E_N (ψ p) W ξ • η
  have hW₀_mem : W₀ ∈ U_T ⊔ U_N := (Submodule.eq_top_of_finrank_eq hsup_dim) ▸ Submodule.mem_top
  obtain ⟨_, ⟨v, rfl⟩, n_vec, hn, htn⟩ := Submodule.mem_sup.mp hW₀_mem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan_N.symm ▸ hn)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hW_ξ : minkowskiMetric E_N (ψ p) W₀ ξ = 0 := by
    simp only [W₀, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hξ_null, hηξ]; ring
  have hW_η : minkowskiMetric E_N (ψ p) W₀ η = 0 := by
    simp only [W₀, map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hη_null, hξη]; ring
  have hc1 : c 1 = 0 := by
    have h := congrArg (fun x ↦ minkowskiMetric E_N (ψ p) x ξ) htn
    rw [hW_ξ, map_add, add_apply, hT_ξ, zero_add, ← hc] at h
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hξ_null, hηξ] at h; linarith
  have hc0 : c 0 = 0 := by
    have h := congrArg (fun x ↦ minkowskiMetric E_N (ψ p) x η) htn
    rw [hW_η, map_add, add_apply, hT_η, zero_add, ← hc] at h
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hη_null, hξη] at h; linarith
  have hW₀_eq : W₀ = T_map v := by
    rw [← htn, ← hc, hc0, hc1, zero_smul, zero_smul, add_zero, add_zero]
  have hT_W : minkowskiMetric E_N (ψ p) (T_map v) W = 0 := by
    rw [(minkowskiMetric E_N).apply_comm]; exact (tanProj_eq_zero_iff p W).mp hW_nor v
  have hW₀_T : minkowskiMetric E_N (ψ p) W₀ (T_map v) = 0 := by
    simp only [W₀, map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rw [(minkowskiMetric E_N).apply_comm (ψ p) W, (minkowskiMetric E_N).apply_comm (ψ p) ξ,
      (minkowskiMetric E_N).apply_comm (ψ p) η, hT_W, hT_ξ v, hT_η v]; ring
  have hv0 : v = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hψ.inner_mfderiv p v v]
    change minkowskiMetric E_N (ψ p) (T_map v) (T_map v) = 0
    rw [← hW₀_eq] at hW₀_T ⊢; exact hW₀_T
  have hW₀_zero : W₀ = 0 := by rw [hW₀_eq, hv0, map_zero]
  dsimp only [W₀] at hW₀_zero
  rw [← sub_eq_zero]; simp only [neg_smul]; rw [← hW₀_zero]; abel

private lemma minkowskiMetric_normal_apply_of_nullFrame
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    {p : S} {ξ η : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)}
    (hξ_nor : tanProj I_S (minkowskiMetric E_N) ψ p ξ = 0)
    (hη_nor : tanProj I_S (minkowskiMetric E_N) ψ p η = 0)
    (hξ_null : minkowskiMetric E_N (ψ p) ξ ξ = 0)
    (hη_null : minkowskiMetric E_N (ψ p) η η = 0)
    (hξη : minkowskiMetric E_N (ψ p) ξ η = -1)
    {W Z : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)}
    (hW_nor : tanProj I_S (minkowskiMetric E_N) ψ p W = 0)
    (hZ_nor : tanProj I_S (minkowskiMetric E_N) ψ p Z = 0) :
    minkowskiMetric E_N (ψ p) W Z =
      -(minkowskiMetric E_N (ψ p) W η * minkowskiMetric E_N (ψ p) Z ξ +
        minkowskiMetric E_N (ψ p) W ξ * minkowskiMetric E_N (ψ p) Z η) := by
  conv_lhs =>
    rw [normal_decomposition_nullFrame_minkowski hdim hψ hξ_nor hη_nor hξ_null hη_null hξη hW_nor,
      normal_decomposition_nullFrame_minkowski hdim hψ hξ_nor hη_nor hξ_null hη_null hξη hZ_nor]
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, neg_smul, map_neg, neg_apply,
    hξ_null, hη_null, hξη, (minkowskiMetric E_N).apply_comm (ψ p) η ξ]
  ring

section

variable [I_S.Boundaryless] [T2Space S] [IsManifold I_S ∞ S]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]

/-- **Squared norm of the second fundamental form when `A_ξ = I`**:
in codimension 2, with a normal null frame `{ξ, η}` where `ξ = ξ_field p` and `A_{ξ_field} = I`
at `p`, `∑ j, ∑ k, g(II(b k, b j), II(b k, b j)) = n * g(H, H)`. -/
theorem sum_secondFundForm_self_eq_finrank_mul_meanCurvatureVec_minkowski
    {ι : Type*} [Fintype ι] (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    {p : S} {ξ_field : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ q)}
    (hξ_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E_N) (ψ q) (ξ_field q)) p)
    (hξ_nor : ∀ᶠ q in 𝓝 p, tanProj I_S (minkowskiMetric E_N) ψ q (ξ_field q) = 0)
    {η : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)}
    (hη_nor : tanProj I_S (minkowskiMetric E_N) ψ p η = 0)
    (hξ_null : minkowskiMetric E_N (ψ p) (ξ_field p) (ξ_field p) = 0)
    (hη_null : minkowskiMetric E_N (ψ p) η η = 0)
    (hξη : minkowskiMetric E_N (ψ p) (ξ_field p) η = -1)
    (hA : shapeOp I_S (minkowskiMetric E_N) ψ ξ_field p = LinearMap.id)
    (b : OrthonormalBasis ι ℝ (TangentSpace I_S p)) :
    ∑ j : ι, ∑ k : ι, minkowskiMetric E_N (ψ p)
        (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j))
        (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j)) =
      (Module.finrank ℝ E_S : ℝ) * minkowskiMetric E_N (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) := by
  classical
  by_cases hn : Module.finrank ℝ E_S = 0
  · have : IsEmpty ι := by
      rw [← Fintype.card_eq_zero_iff, ← Module.finrank_eq_card_basis b.toBasis,
        finrank_tangentSpace, hn]
    simp [hn]
  · have hn0 : (Module.finrank ℝ E_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hξp_nor : tanProj I_S (minkowskiMetric E_N) ψ p (ξ_field p) = 0 := hξ_nor.self_of_nhds
    have hII_ξ (u v : TangentSpace I_S p) :
        minkowskiMetric E_N (ψ p) (secondFundForm I_S (minkowskiMetric E_N) ψ p u v) (ξ_field p) =
          inner ℝ u v := by
      rw [(minkowskiMetric E_N).apply_comm,
        ← inner_shapeOp_eq_apply_secondFundForm hψ hξ_diff hξ_nor, hA, LinearMap.id_apply]
    have hII_diag (k j : ι) :
        minkowskiMetric E_N (ψ p)
            (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j))
            (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j)) =
          if k = j then
            -2 * minkowskiMetric E_N (ψ p)
              (secondFundForm I_S (minkowskiMetric E_N) ψ p (b j) (b j)) η
          else 0 := by
      rw [minkowskiMetric_normal_apply_of_nullFrame hdim hψ hξp_nor hη_nor hξ_null hη_null hξη
          (tanProj_secondFundForm hψ p (b k) (b j)) (tanProj_secondFundForm hψ p (b k) (b j)),
        hII_ξ]
      split_ifs with hkj
      · subst hkj; rw [real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow]; ring
      · rw [b.orthonormal.2 hkj]; ring
    have hH_nor : tanProj I_S (minkowskiMetric E_N) ψ p
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) = 0 := by
      rw [meanCurvatureVec_eq_sum_orthonormalBasis hψ p b, map_smul, map_sum]
      simp only [tanProj_secondFundForm hψ, Finset.sum_const_zero, smul_zero]
    have hH_ξ : minkowskiMetric E_N (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) (ξ_field p) = 1 := by
      rw [meanCurvatureVec_eq_sum_orthonormalBasis hψ p b, map_smul, smul_apply, map_sum,
        sum_apply]
      simp only [hII_ξ, real_inner_self_eq_norm_sq, b.orthonormal.1, one_pow, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one, ← Module.finrank_eq_card_basis b.toBasis,
        finrank_tangentSpace, smul_eq_mul, one_div_mul_cancel hn0]
    have hH_self : minkowskiMetric E_N (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) =
        -2 * minkowskiMetric E_N (ψ p)
          (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) η := by
      rw [minkowskiMetric_normal_apply_of_nullFrame hdim hψ hξp_nor hη_nor hξ_null hη_null hξη
        hH_nor hH_nor, hH_ξ]; ring
    have hS : ∑ j : ι, secondFundForm I_S (minkowskiMetric E_N) ψ p (b j) (b j) =
        (Module.finrank ℝ E_S : ℝ) • meanCurvatureVec I_S (minkowskiMetric E_N) ψ p := by
      rw [meanCurvatureVec_eq_sum_orthonormalBasis hψ p b, smul_smul, mul_one_div_cancel hn0,
        one_smul]
    have hsum_diag : ∑ j : ι, ∑ k : ι, minkowskiMetric E_N (ψ p)
        (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j))
        (secondFundForm I_S (minkowskiMetric E_N) ψ p (b k) (b j)) =
        ∑ j : ι, (-2 * minkowskiMetric E_N (ψ p)
          (secondFundForm I_S (minkowskiMetric E_N) ψ p (b j) (b j)) η) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_congr rfl fun k _ ↦ hII_diag k j, Finset.sum_ite_eq']; simp
    rw [hsum_diag, ← Finset.mul_sum, ← sum_apply, ← map_sum, hS, map_smul, smul_apply,
      smul_eq_mul, mul_left_comm, ← hH_self]

/-- **`Scal = n (n - 1) ⟨H, H⟩` (`remark_scal` / `\label{eq:scal-u}` prep)**:
in codimension 2 in Lorentz--Minkowski space, if a normal null frame `{ξ_field p, η}` has
`A_{ξ_field} = I` at `p`, then `Scal_S(p) = n (n - 1) g(H, H)`. -/
theorem scalarCurvature_eq_finrank_mul_meanCurvatureVec_minkowski
    (hdim : Module.finrank ℝ E_N = Module.finrank ℝ E_S + 1)
    {ψ : S → ℝ × E_N}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E_N) ψ)
    {p : S} {ξ_field : Π q : S, TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ q)}
    (hξ_diff : MDiffAt (fun q ↦ TotalSpace.mk' (ℝ × E_N) (ψ q) (ξ_field q)) p)
    (hξ_nor : ∀ᶠ q in 𝓝 p, tanProj I_S (minkowskiMetric E_N) ψ q (ξ_field q) = 0)
    {η : TangentSpace 𝓘(ℝ, ℝ × E_N) (ψ p)}
    (hη_nor : tanProj I_S (minkowskiMetric E_N) ψ p η = 0)
    (hξ_null : minkowskiMetric E_N (ψ p) (ξ_field p) (ξ_field p) = 0)
    (hη_null : minkowskiMetric E_N (ψ p) η η = 0)
    (hξη : minkowskiMetric E_N (ψ p) (ξ_field p) η = -1)
    (hA : shapeOp I_S (minkowskiMetric E_N) ψ ξ_field p = LinearMap.id) :
    let n : ℝ := (Module.finrank ℝ E_S : ℝ)
    (CovariantDerivative.leviCivitaConnection I_S S).scalarCurvature p =
      n * (n - 1) * minkowskiMetric E_N (ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p)
        (meanCurvatureVec I_S (minkowskiMetric E_N) ψ p) := by
  intro n
  let b := stdOrthonormalBasis ℝ (TangentSpace I_S p)
  rw [scalarCurvature_eq_sum_secondFundamentalForm_minkowski hψ p b,
    sum_secondFundForm_self_eq_finrank_mul_meanCurvatureVec_minkowski
      hdim hψ hξ_diff hξ_nor hη_nor hξ_null hη_null hξη hA b]
  ring

end

end LorentzMinkowskiGauss

end Papers.arxiv_2508_13852

end
