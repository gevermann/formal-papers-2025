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

public import Papers.arxiv_2506_07292.Preliminaries

/-!
# Section 3 Integral Identities for the Hessian Comparison (`arXiv:2506.07292`)

Recalls inside `namespace Papers.arxiv_2506_07292` the smoothness and compact-manifold integral
Bochner identities for positive smooth functions $u : M \to (0, \infty)$ from Section 3 of
Tomasz Cieślak, Michał Gaczkowski, and Wojciech Kryński, *A functional inequality between Hessians
in spaces with non-zero curvature* (`arXiv:2506.07292`), established in
`PaperLib.Geometry.Riemannian.HessianBochnerIdentities`.

## Main declarations

* `Papers.arxiv_2506_07292.contMDiff_sqrt_of_pos`,
  `Papers.arxiv_2506_07292.contMDiff_log_of_pos`,
  `Papers.arxiv_2506_07292.contMDiff_inv_of_pos`,
  `Papers.arxiv_2506_07292.contMDiff_hessian_mgradient_self`,
  `Papers.arxiv_2506_07292.continuous_hessian_mgradient_self`
* `Papers.arxiv_2506_07292.integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami`
  (`\eqref{drugie}`)
* `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt` (repaired `\eqref{pierwsze}`)
* `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt_simplified` (repaired `\eqref{trzecie}`)
* `Papers.arxiv_2506_07292.integral_mul_hessianSqNorm_log` (`\eqref{czwarte}`)
* `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt_eq_comparison` (repaired `\eqref{piate}`)
* `Papers.arxiv_2506_07292.integral_norm_mgradient_pow_four_div_cube_eq` (unnumbered identity in
  proof of `Proposition \ref{Bernis}`)
* `Papers.arxiv_2506_07292.integral_hessian_mgradient_div_sq_eq` (identity in `\eqref{ostatnie}`)

## Source correspondence

* `CGK_0620.tex`, Section 3 (lines 207–286):
  * `\eqref{pierwsze}` (lines 216–220):
    `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt`
  * `\eqref{drugie}` (lines 222–225):
    `Papers.arxiv_2506_07292.integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami`
  * `\eqref{trzecie}` (lines 227–231):
    `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt_simplified`
  * `\eqref{czwarte}` (lines 245–249):
    `Papers.arxiv_2506_07292.integral_mul_hessianSqNorm_log`
  * `\eqref{piate}` (lines 251–255):
    `Papers.arxiv_2506_07292.integral_hessianSqNorm_sqrt_eq_comparison`
  * Bernis identity (lines 257–259):
    `Papers.arxiv_2506_07292.integral_norm_mgradient_pow_four_div_cube_eq`
  * `\eqref{ostatnie}` identity (lines 269–279):
    `Papers.arxiv_2506_07292.integral_hessian_mgradient_div_sq_eq`

## Formalization notes

* On line 213, differentiating $\Delta_g \sqrt{u}$ along
  $-\nabla \sqrt{u} = -\frac{\nabla u}{2\sqrt{u}}$ drops a factor of $\frac{1}{2}$ in the quadratic
  term, writing $+\frac{1}{4}$ instead of $+\frac{1}{8}$. This doubles the last two Hessian/gradient
  coefficients in `\eqref{pierwsze}` ($+\frac{1}{4}, -\frac{3}{16}$ printed as
  $+\frac{1}{2}, -\frac{3}{8}$), `\eqref{trzecie}` ($0, +\frac{1}{16}$ printed as
  $+\frac{1}{4}, -\frac{1}{8}$), and `\eqref{piate}` ($+\frac{1}{4}, -\frac{3}{16}$ printed as
  $+\frac{1}{2}, -\frac{3}{8}$). The identities here state the repaired coefficients; compiling
  counterexamples on $S^1$ are documented in `Papers/arxiv_2506_07292/README.md`
  (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2506_07292

section SmoothnessBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The square root of a positive smooth function is smooth. -/
theorem contMDiff_sqrt_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ √(u y)) :=
  RiemannianGeometry.contMDiff_sqrt_of_pos I hu hpos

/-- The natural logarithm of a positive smooth function is smooth. -/
theorem contMDiff_log_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.log (u y)) :=
  RiemannianGeometry.contMDiff_log_of_pos I hu hpos

/-- The reciprocal of a positive smooth function is smooth. -/
theorem contMDiff_inv_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (u y)⁻¹) :=
  RiemannianGeometry.contMDiff_inv_of_pos I hu hpos

end SmoothnessBasic

section SmoothnessRiemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a smooth function $u$, $x \mapsto \nabla^2 u(x)(\nabla u(x), \nabla u(x))$ is smooth. -/
theorem contMDiff_hessian_mgradient_self {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x)) :=
  RiemannianGeometry.contMDiff_hessian_mgradient_self I hu

/-- For a smooth function $u$, $x \mapsto \nabla^2 u(x)(\nabla u(x), \nabla u(x))$ is continuous. -/
theorem continuous_hessian_mgradient_self {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    Continuous (fun x ↦ hessian I u x (mgradient I u x) (mgradient I u x)) :=
  RiemannianGeometry.continuous_hessian_mgradient_self I hu

end SmoothnessRiemannian

section SectionThreeIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiemSec3 :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- **Gradient-Laplacian integration-by-parts identity** (`\eqref{drugie}`): For a positive smooth
function $u$ on a compact boundaryless Riemannian manifold,
$\int_M \frac{|\nabla u|^2}{u^2}\Delta_g u\,\mathrm{dVol}_g =
  -2\int_M \frac{\nabla^2 u(\nabla u,\nabla u)}{u^2}\,\mathrm{dVol}_g
  + 2\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g$. -/
theorem integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x ∂riemannianVolume I M =
      -2 * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M +
        2 * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M :=
  RiemannianGeometry.integral_norm_sq_mgradient_div_sq_mul_laplaceBeltrami I hu hpos

/-- **Bochner decomposition for $\sqrt{u}$** (repaired `\eqref{pierwsze}`): Expresses
$\int_M |\nabla^2 \sqrt{u}|^2\,\mathrm{dVol}_g$ via integration by parts of the Bochner identity
with exact quadratic coefficients $+\frac{1}{4}$ and $-\frac{3}{16}$. -/
theorem integral_hessianSqNorm_sqrt {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
      -(1 / 4 : ℝ) * ∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M +
        (1 / 8 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 2 / u x ^ 2 * laplaceBeltrami I u x
          ∂riemannianVolume I M +
        (1 / 4 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M -
        (3 / 16 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        (1 / 4 : ℝ) * ∫ x, (leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x
          ∂riemannianVolume I M :=
  RiemannianGeometry.integral_hessianSqNorm_sqrt I hu hpos

/-- **Simplified Bochner decomposition for $\sqrt{u}$** (repaired `\eqref{trzecie}`): Cancels the
$\frac{\nabla^2 u(\nabla u, \nabla u)}{u^2}$ term using `\eqref{drugie}`, yielding coefficient
$+\frac{1}{16}$ on $\frac{|\nabla u|^4}{u^3}$. -/
theorem integral_hessianSqNorm_sqrt_simplified {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
      -(1 / 4 : ℝ) * ∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M +
        (1 / 16 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        (1 / 4 : ℝ) * ∫ x, (leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x
          ∂riemannianVolume I M :=
  RiemannianGeometry.integral_hessianSqNorm_sqrt_simplified I hu hpos

/-- **Weighted Bochner identity for $\log u$** (`\eqref{czwarte}`):
$\int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g =
  -\int_M \frac{1}{u} g(\nabla u, \nabla \Delta_g u)\,\mathrm{dVol}_g
  -\int_M \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g
  + \int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g
  - \int_M \frac{\mathrm{Ric}(\nabla u, \nabla u)}{u}\,\mathrm{dVol}_g$. -/
theorem integral_mul_hessianSqNorm_log {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M =
      -∫ x, inner ℝ (mgradient I u x) (mgradient I (laplaceBeltrami I u) x) / u x
          ∂riemannianVolume I M -
        ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M +
        ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        ∫ x, (leviCivitaConnection I M).ricciTensor x
            (mgradient I u x) (mgradient I u x) / u x
          ∂riemannianVolume I M :=
  RiemannianGeometry.integral_mul_hessianSqNorm_log I hu hpos

/-- **Ricci-free Hessian comparison identity** (repaired `\eqref{piate}`): Eliminates both the
gradient-Laplacian and Ricci curvature terms between the $\sqrt{u}$ and $\log u$ Bochner
decompositions, yielding
$\int_M |\nabla^2 \sqrt{u}|^2 = \frac{1}{4}\int_M u|\nabla^2 \log u|^2
  + \frac{1}{4}\int_M \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2}
  - \frac{3}{16}\int_M \frac{|\nabla u|^4}{u^3}$. -/
theorem integral_hessianSqNorm_sqrt_eq_comparison {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M =
      (1 / 4 : ℝ) * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M +
        (1 / 4 : ℝ) * ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2
          ∂riemannianVolume I M -
        (3 / 16 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M :=
  RiemannianGeometry.integral_hessianSqNorm_sqrt_eq_comparison I hu hpos

/-- **Bernis integration-by-parts identity**: For every smooth positive function $u$,
$\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g =
  -\int_M u\,\Delta_g(\log u)\,|\nabla \log u|^2\,\mathrm{dVol}_g
  - 2\int_M u\,\nabla^2(\log u)(\nabla \log u, \nabla \log u)\,\mathrm{dVol}_g$. -/
theorem integral_norm_mgradient_pow_four_div_cube_eq {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M =
      -∫ x, u x * laplaceBeltrami I (fun y ↦ Real.log (u y)) x *
          ‖mgradient I (fun y ↦ Real.log (u y)) x‖ ^ 2 ∂riemannianVolume I M -
        2 * ∫ x, u x * hessian I (fun y ↦ Real.log (u y)) x
            (mgradient I (fun y ↦ Real.log (u y)) x) (mgradient I (fun y ↦ Real.log (u y)) x)
          ∂riemannianVolume I M :=
  RiemannianGeometry.integral_norm_mgradient_pow_four_div_cube_eq I hu hpos

/-- **Hessian-gradient integral identity via $\Delta_g(\log u)$** (identity in `\eqref{ostatnie}`):
For every smooth positive function $u$,
$\int_M \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g =
  \frac{1}{2}\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g
  - \frac{1}{2}\int_M \Delta_g(\log u)\,\frac{|\nabla u|^2}{u}\,\mathrm{dVol}_g$. -/
theorem integral_hessian_mgradient_div_sq_eq {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2 ∂riemannianVolume I M =
      (1 / 2 : ℝ) * ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M -
        (1 / 2 : ℝ) * ∫ x, laplaceBeltrami I (fun y ↦ Real.log (u y)) x *
            (‖mgradient I u x‖ ^ 2 / u x) ∂riemannianVolume I M :=
  RiemannianGeometry.integral_hessian_mgradient_div_sq_eq I hu hpos

end SectionThreeIdentities

end Papers.arxiv_2506_07292
