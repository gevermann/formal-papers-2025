/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Cie\'slak, Micha{\l} Gaczkowski,
   Wojciech Kry\'nski, "A functional inequality between Hessians in spaces with non-zero
   curvature", arXiv:2506.07292 (v2), https://arxiv.org/abs/2506.07292v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EndomorphismNorm
public import PaperLib.Geometry.Riemannian.HessianBochnerIdentities
public import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Preliminaries for the Hessian Inequality on Curved Manifolds (`arXiv:2506.07292`)

Recalls inside `namespace Papers.arxiv_2506_07292` the Section 2 preliminary definitions,
regularity and integrability lemmas, and pointwise/integral Riemannian identities from
Tomasz Cieślak, Michał Gaczkowski, and Wojciech Kryński, *A functional inequality between Hessians
in spaces with non-zero curvature* (`arXiv:2506.07292`), built over `PaperLib` and `TauCeti`:

1. **Intrinsic endomorphism norm**: `metricDualEquiv` ($g : V \simeq_{\mathbb{R}} V^*$) and
   `endomorphismSqNorm` ($|A|^2 = \mathrm{tr}(g^{-1} \circ A^* \circ g \circ A)$), together with
   their trace, Hilbert–Schmidt, orthonormal-frame, and Hessian bridge identities from
   `PaperLib.Geometry.Riemannian.EndomorphismNorm`.
2. **Smoothness, continuity, and compact-manifold integrability**: Continuity and compact-manifold
   integrability of `hessianSqNorm` and `ricciTensor (∇u, ∇u)`, plus smoothness of `‖∇u‖^2` and
   `Δ_g u` for smooth `u` from `PaperLib.Geometry.Riemannian.HessianBochnerIdentities`.
3. **Section 2 identities**: `Lemma \ref{auxi}`, the Bochner formula `\eqref{Bochner}`,
   `\eqref{log}` (recalling `TauCeti.Manifold.laplaceBeltrami_log`), `\eqref{sqrt}`, the
   sign-repaired integration-by-parts identity `\eqref{byparts}`, the trace-Hessian inequality
   `\eqref{raz}`, and pointwise gradient chain/quotient rules.

## Main declarations

* `Papers.arxiv_2506_07292.metricDualEquiv`,
  `Papers.arxiv_2506_07292.metricDualEquiv_apply`,
  `Papers.arxiv_2506_07292.metricDualEquiv_symm_inner`
* `Papers.arxiv_2506_07292.endomorphismSqNorm`,
  `Papers.arxiv_2506_07292.endomorphismSqNorm_def`,
  `Papers.arxiv_2506_07292.endomorphismSqNorm_eq_trace_adjoint_comp`,
  `Papers.arxiv_2506_07292.endomorphismSqNorm_eq_tensorInner`,
  `Papers.arxiv_2506_07292.endomorphismSqNorm_eq_sum_of_orthonormalBasis`,
  `Papers.arxiv_2506_07292.endomorphismSqNorm_nonneg`,
  `Papers.arxiv_2506_07292.endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm`,
  `Papers.arxiv_2506_07292.metricDualEquiv_leviCivita_mgradient_apply`
* `Papers.arxiv_2506_07292.continuous_hessianSqNorm`,
  `Papers.arxiv_2506_07292.continuous_ricciTensor_mgradient`,
  `Papers.arxiv_2506_07292.integrable_continuous_compact`,
  `Papers.arxiv_2506_07292.memLp_two_continuous_compact`,
  `Papers.arxiv_2506_07292.integrable_hessianSqNorm`,
  `Papers.arxiv_2506_07292.integrable_ricciTensor_mgradient`
* `Papers.arxiv_2506_07292.inner_mgradient_norm_sq_mgradient` (`Lemma \ref{auxi}`),
  `Papers.arxiv_2506_07292.bochner_laplaceBeltrami_norm_sq_mgradient` (`\eqref{Bochner}`),
  `Papers.arxiv_2506_07292.laplaceBeltrami_log_eq` (`\eqref{log}`),
  `Papers.arxiv_2506_07292.laplaceBeltrami_sqrt_eq` (`\eqref{sqrt}`),
  `Papers.arxiv_2506_07292.integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami`
  (repaired `\eqref{byparts}`),
  `Papers.arxiv_2506_07292.laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm` (`\eqref{raz}`)
* `Papers.arxiv_2506_07292.contMDiff_norm_sq_mgradient_smooth`,
  `Papers.arxiv_2506_07292.contMDiff_laplaceBeltrami_smooth`,
  `Papers.arxiv_2506_07292.mgradient_div_at`, `Papers.arxiv_2506_07292.mgradient_sqrt_of_pos`,
  `Papers.arxiv_2506_07292.norm_sq_mgradient_sqrt_of_pos`,
  `Papers.arxiv_2506_07292.norm_sq_mgradient_log_of_pos`,
  `Papers.arxiv_2506_07292.mgradient_mul_sqrt_self_of_pos`,
  `Papers.arxiv_2506_07292.mgradient_sq_at`

## Source correspondence

* `CGK_0620.tex`, Section 2 (lines 153–205):
  * Endomorphism norm $|A|^2 = \mathrm{tr}(g^{-1} \circ A^* \circ g \circ A)$ (line 154)
  * `Lemma \ref{auxi}` (lines 158–166)
  * Bochner formula `\eqref{Bochner}` (lines 169–172)
  * `\eqref{log}` (lines 173–175)
  * `\eqref{sqrt}` (lines 177–179)
  * Integration by parts `\eqref{byparts}` (lines 181–184)
  * Trace-Hessian inequality `\eqref{raz}` (lines 187–205)

## Formalization notes

* `\eqref{byparts}` (lines 181–183) omits the minus sign on the right-hand side; the repaired
  identity `Papers.arxiv_2506_07292.integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami`
  includes `-` (see `Papers/arxiv_2506_07292/README.md`, `## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2506_07292

/-! ### Section 1: Intrinsic Endomorphism Norm -/

section EndomorphismNorm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The metric duality isomorphism $g : V \simeq_{\mathbb{R}} V^*$ sending $v$ to the covector
$w \mapsto \langle v, w\rangle$. -/
public abbrev metricDualEquiv := @RiemannianGeometry.metricDualEquiv

/-- Evaluation of the metric dual covector $g(v)(w) = \langle v, w\rangle$. -/
theorem metricDualEquiv_apply (v w : V) : metricDualEquiv v w = inner ℝ v w :=
  RiemannianGeometry.metricDualEquiv_apply v w

/-- Inverse metric duality pairing $\langle g^{-1}(\varphi), u\rangle = \varphi(u)$. -/
theorem metricDualEquiv_symm_inner (φ : Module.Dual ℝ V) (u : V) :
    inner ℝ (metricDualEquiv.symm φ) u = φ u :=
  RiemannianGeometry.metricDualEquiv_symm_inner φ u

/-- The squared endomorphism norm
$|A|^2 = \mathrm{tr}\left(g^{-1} \circ A^* \circ g \circ A\right)$ for a linear endomorphism
$A : V \to_{\mathbb{R}} V$ of a finite-dimensional real inner product space. -/
public abbrev endomorphismSqNorm := @RiemannianGeometry.endomorphismSqNorm

/-- Definitional unfolding of `endomorphismSqNorm`. -/
theorem endomorphismSqNorm_def (A : V →ₗ[ℝ] V) :
    endomorphismSqNorm A =
      LinearMap.trace ℝ V
        (((metricDualEquiv.symm.toLinearMap ∘ₗ A.dualMap) ∘ₗ metricDualEquiv.toLinearMap) ∘ₗ A) :=
  RiemannianGeometry.endomorphismSqNorm_def A

/-- Intrinsic identification $|A|^2 = \mathrm{tr}(A^* \circ A)$. -/
theorem endomorphismSqNorm_eq_trace_adjoint_comp (A : V →ₗ[ℝ] V) :
    endomorphismSqNorm A = LinearMap.trace ℝ V (LinearMap.adjoint A ∘ₗ A) :=
  RiemannianGeometry.endomorphismSqNorm_eq_trace_adjoint_comp A

/-- Agreement with the Hilbert–Schmidt self-pairing `Riemannian.tensorInner A A`. -/
theorem endomorphismSqNorm_eq_tensorInner (A : V →ₗ[ℝ] V) :
    endomorphismSqNorm A = Riemannian.tensorInner A A :=
  RiemannianGeometry.endomorphismSqNorm_eq_tensorInner A

/-- Orthonormal-basis expansion $|A|^2 = \sum_{i, j} \langle A b_i, b_j\rangle^2$
($\mathrm{tr}(A^T A)$ in any orthonormal frame). -/
theorem endomorphismSqNorm_eq_sum_of_orthonormalBasis (A : V →ₗ[ℝ] V)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    endomorphismSqNorm A = ∑ i, ∑ j, inner ℝ (A (b i)) (b j) ^ 2 :=
  RiemannianGeometry.endomorphismSqNorm_eq_sum_of_orthonormalBasis A b

/-- The squared endomorphism norm is nonnegative. -/
theorem endomorphismSqNorm_nonneg (A : V →ₗ[ℝ] V) : 0 ≤ endomorphismSqNorm A :=
  RiemannianGeometry.endomorphismSqNorm_nonneg A

end EndomorphismNorm

section RiemannianHessianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- On the covariant derivative of $\nabla u$, `endomorphismSqNorm` agrees pointwise with
`TauCeti.Manifold.hessianSqNorm`. -/
theorem endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm (u : M → ℝ) (x : M) :
    endomorphismSqNorm ((leviCivitaConnection I M (mgradient I u) x).toLinearMap) =
      hessianSqNorm I u x :=
  RiemannianGeometry.endomorphismSqNorm_leviCivita_mgradient_eq_hessianSqNorm I u x

/-- Metric duality identifies the $(1, 1)$-Hessian endomorphism $Y \mapsto \nabla_Y \nabla u$
with the symmetric $(0, 2)$-Hessian bilinear form:
$g((\nabla_Y \nabla u)_x, X) = \nabla^2 u(X, Y)$. -/
theorem metricDualEquiv_leviCivita_mgradient_apply {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) (X Y : TangentSpace I x) :
    metricDualEquiv ((leviCivitaConnection I M (mgradient I u) x) Y) X =
      hessian I u x X Y :=
  RiemannianGeometry.metricDualEquiv_leviCivita_mgradient_apply I hu X Y

/-- **Laplacian of logarithm** (`\eqref{log}`): For any nowhere-vanishing $C^2$ function $f$,
$\Delta_g (\log f) = \frac{\Delta_g f}{f} - \frac{|\nabla f|^2}{f^2}$. -/
theorem laplaceBeltrami_log_eq {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hf0 : ∀ y, f y ≠ 0) (x : M) :
    laplaceBeltrami I (fun y ↦ Real.log (f y)) x =
      laplaceBeltrami I f x / f x - ‖mgradient I f x‖ ^ 2 / f x ^ 2 :=
  TauCeti.Manifold.laplaceBeltrami_log I hf hf0 x

end RiemannianHessianBridge

/-! ### Section 2: Continuity, Compact-Manifold Integrability, and Section 2 Identities -/

section RegularityAndIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For any $C^2$ function $u$ on a smooth Riemannian manifold, `hessianSqNorm I u` is
continuous. -/
theorem continuous_hessianSqNorm {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Continuous (hessianSqNorm I u) :=
  RiemannianGeometry.continuous_hessianSqNorm I hu

/-- On a smooth Hausdorff Riemannian manifold with a $C^2$ function $u$, the Ricci quadratic form
$x \mapsto \mathrm{Ric}_x(\nabla u(x), \nabla u(x))$ is continuous. -/
theorem continuous_ricciTensor_mgradient [T2Space M] {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Continuous (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I u x) (mgradient I u x)) :=
  RiemannianGeometry.continuous_ricciTensor_mgradient I hu

/-- **Gradient of squared gradient norm** (`Lemma \ref{auxi}`): For any function $u$ that is
$C^2$ at $x$, $g(\nabla u, \nabla |\nabla u|^2) = 2 \nabla^2 u(\nabla u, \nabla u)$. -/
theorem inner_mgradient_norm_sq_mgradient {u : M → ℝ} {x : M}
    (hu : ContMDiffAt I 𝓘(ℝ) 2 u x) :
    inner ℝ (mgradient I u x) (mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2) x) =
      2 * hessian I u x (mgradient I u x) (mgradient I u x) :=
  RiemannianGeometry.inner_mgradient_norm_sq_mgradient I hu

/-- **Bochner formula** (`\eqref{Bochner}`): For any smooth function $u$ on a smooth Hausdorff
Riemannian manifold,
$\frac{1}{2} \Delta_g |\nabla u|^2 = g(\nabla u, \nabla \Delta_g u) + |\nabla^2 u|^2
  + \mathrm{Ric}(\nabla u, \nabla u)$. -/
theorem bochner_laplaceBeltrami_norm_sq_mgradient [T2Space M] {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (x : M) :
    (1 / 2 : ℝ) * laplaceBeltrami I (fun y ↦ ‖mgradient I u y‖ ^ 2) x =
      inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) +
        hessianSqNorm I u x +
        (leviCivitaConnection I M).ricciTensor x (mgradient I u x) (mgradient I u x) :=
  RiemannianGeometry.bochner_laplaceBeltrami_norm_sq_mgradient I hu x

/-- **Laplacian of square root** (`\eqref{sqrt}`): For any strictly positive $C^2$ function $u$,
$\Delta_g \sqrt{u} = \frac{1}{2}\frac{\Delta_g u}{\sqrt{u}} - \frac{|\nabla u|^2}{4 u^{3/2}}$. -/
theorem laplaceBeltrami_sqrt_eq {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hpos : ∀ y, 0 < u y) (x : M) :
    laplaceBeltrami I (fun y ↦ √(u y)) x =
      (1 / 2 : ℝ) * (laplaceBeltrami I u x / √(u x)) -
        ‖mgradient I u x‖ ^ 2 / (4 * u x ^ (3 / 2 : ℝ)) :=
  RiemannianGeometry.laplaceBeltrami_sqrt_eq I hu hpos x

/-- **Trace-Hessian inequality** (`\eqref{raz}`): On a smooth $n$-dimensional Riemannian manifold,
$(\Delta_g f)^2 \le n |\nabla^2 f|^2$. -/
theorem laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm (f : M → ℝ) (x : M) :
    laplaceBeltrami I f x ^ 2 ≤ (Module.finrank ℝ E : ℝ) * hessianSqNorm I f x :=
  RiemannianGeometry.laplaceBeltrami_sq_le_finrank_mul_hessianSqNorm I f x

/-- Smoothness of $x \mapsto |\nabla u(x)|^2$ for smooth $u$. -/
theorem contMDiff_norm_sq_mgradient_smooth {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ‖mgradient I u x‖ ^ 2) :=
  RiemannianGeometry.contMDiff_norm_sq_mgradient_smooth I hu

/-- Smoothness of $\Delta_g u$ for smooth $u$. -/
theorem contMDiff_laplaceBeltrami_smooth {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I u) :=
  RiemannianGeometry.contMDiff_laplaceBeltrami_smooth I hu

section CompactVolume

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instContRiemPrelim :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- Any continuous real function on a compact Riemannian manifold is integrable with respect to
`TauCeti.riemannianVolume`. -/
theorem integrable_continuous_compact {f : M → ℝ} (hf : Continuous f) :
    Integrable f (riemannianVolume I M) :=
  RiemannianGeometry.integrable_continuous_compact I hf

/-- Any continuous real function on a compact Riemannian manifold lies in $L^2$. -/
theorem memLp_two_continuous_compact {f : M → ℝ} (hf : Continuous f) :
    MemLp f 2 (riemannianVolume I M) :=
  RiemannianGeometry.memLp_two_continuous_compact I hf

/-- On a compact smooth Riemannian manifold, `hessianSqNorm I u` is integrable for every $C^2$
function $u$. -/
theorem integrable_hessianSqNorm {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Integrable (hessianSqNorm I u) (riemannianVolume I M) :=
  RiemannianGeometry.integrable_hessianSqNorm I hu

/-- On a compact smooth Hausdorff Riemannian manifold,
$x \mapsto \mathrm{Ric}_x(\nabla u(x), \nabla u(x))$ is integrable for every $C^2$ function $u$. -/
theorem integrable_ricciTensor_mgradient [T2Space M] {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    Integrable (fun x ↦ (leviCivitaConnection I M).ricciTensor x
      (mgradient I u x) (mgradient I u x)) (riemannianVolume I M) :=
  RiemannianGeometry.integrable_ricciTensor_mgradient I hu

/-- **Integration by parts (sign-repaired)** (`\eqref{byparts}`): On a compact boundaryless
Hausdorff Riemannian manifold, for $f \in C^1$ and $u \in C^2$,
$\int_M g(\nabla f, \nabla u)\,\mathrm{dVol}_g = -\int_M f\,\Delta_g u\,\mathrm{dVol}_g$. -/
theorem integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami [I.Boundaryless] [T2Space M]
    {f u : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f) (hu : ContMDiff I 𝓘(ℝ) 2 u) :
    ∫ x, inner ℝ (mgradient I f x) (mgradient I u x) ∂riemannianVolume I M =
      -∫ x, f x * laplaceBeltrami I u x ∂riemannianVolume I M :=
  RiemannianGeometry.integral_inner_mgradient_eq_neg_integral_mul_laplaceBeltrami I hf hu

end CompactVolume

end RegularityAndIdentities

/-! ### Section 3: Gradient Chain and Quotient Helpers -/

section GradientChainAndQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Quotient rule for the Riemannian gradient at a point where $g(x) \ne 0$. -/
theorem mgradient_div_at {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x)
    (hgx : g x ≠ 0) :
    mgradient I (fun y ↦ f y / g y) x =
      (g x)⁻¹ • mgradient I f x - (f x / g x ^ 2) • mgradient I g x :=
  RiemannianGeometry.mgradient_div_at I hf hg hgx

/-- Chain rule for the gradient of $\sqrt{u}$. -/
theorem mgradient_sqrt_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    mgradient I (fun y ↦ √(u y)) x = (2 * √(u x))⁻¹ • mgradient I u x :=
  RiemannianGeometry.mgradient_sqrt_of_pos I hu hux

/-- Squared norm identity $|\nabla \sqrt{u}|^2 = \frac{|\nabla u|^2}{4 u}$ for $u(x) > 0$. -/
theorem norm_sq_mgradient_sqrt_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    ‖mgradient I (fun y ↦ √(u y)) x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 / (4 * u x) :=
  RiemannianGeometry.norm_sq_mgradient_sqrt_of_pos I hu hux

/-- Squared norm identity $|\nabla \log u|^2 = \frac{|\nabla u|^2}{u^2}$ for $u(x) > 0$. -/
theorem norm_sq_mgradient_log_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2 = ‖mgradient I u x‖ ^ 2 / u x ^ 2 :=
  RiemannianGeometry.norm_sq_mgradient_log_of_pos I hu hux

/-- Gradient of $y \mapsto u(y)\sqrt{u(y)}$ at $x$ when $u(x) > 0$. -/
theorem mgradient_mul_sqrt_self_of_pos {u : M → ℝ} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ) u x) (hux : 0 < u x) :
    mgradient I (fun y ↦ u y * √(u y)) x = ((3 / 2 : ℝ) * √(u x)) • mgradient I u x :=
  RiemannianGeometry.mgradient_mul_sqrt_self_of_pos I hu hux

/-- Gradient of $y \mapsto u(y)^2$ at $x$. -/
theorem mgradient_sq_at {u : M → ℝ} {x : M} (hu : MDifferentiableAt I 𝓘(ℝ) u x) :
    mgradient I (fun y ↦ u y ^ 2) x = (2 * u x) • mgradient I u x :=
  RiemannianGeometry.mgradient_sq_at I hu

end GradientChainAndQuotient

end Papers.arxiv_2506_07292
