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

public import PaperLib.Geometry.Riemannian.BernisComparison
public import Papers.arxiv_2506_07292.IntegralIdentities

/-!
# Functional Inequality Between Hessians on Compact Riemannian Manifolds (`arXiv:2506.07292`)

Recalls inside `namespace Papers.arxiv_2506_07292` the Riemannian Bernis-type inequality,
the intermediate Hessian-gradient integral estimate, and the main functional inequality between
$\int_M |\nabla^2 \sqrt{u}|^2\,\mathrm{dVol}_g$ and
$\int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g$ from Tomasz Cieślak, Michał Gaczkowski, and
Wojciech Kryński, *A functional inequality between Hessians in spaces with non-zero curvature*
(`arXiv:2506.07292v2`), proved in `PaperLib.Geometry.Riemannian.BernisComparison`.

## Main declarations

* `Papers.arxiv_2506_07292.sqrt_integral_norm_mgradient_pow_four_div_cube_le`: sharp
  Cauchy–Schwarz root bound
  $\left(\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g\right)^{1/2} \le
  (\sqrt{n} + 2) \left(\int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g\right)^{1/2}$.
* `Papers.arxiv_2506_07292.bernis_inequality_le`,
  `Papers.arxiv_2506_07292.bernis_inequality`:
  Riemannian Bernis-type inequality (`Proposition \ref{Bernis}`, `\eqref{szoste}`).
* `Papers.arxiv_2506_07292.integral_hessian_mgradient_div_sq_le`:
  intermediate Hessian-gradient bound (`\eqref{ostatnie}`).
* `Papers.arxiv_2506_07292.hessian_sqrt_le_mul_hessian_log_le`,
  `Papers.arxiv_2506_07292.hessian_sqrt_le_mul_hessian_log`:
  main Hessian functional inequality (`Theorem \ref{glowne}`, `\eqref{main}`).

## Source correspondence

* `CGK_0620.tex`:
  * `Theorem \ref{glowne}` / `\eqref{main}` (lines 115–121, 283–286):
    `Papers.arxiv_2506_07292.hessian_sqrt_le_mul_hessian_log_le`,
    `Papers.arxiv_2506_07292.hessian_sqrt_le_mul_hessian_log`.
  * `Proposition \ref{Bernis}` / `\eqref{szoste}` (lines 128–133, 256–267):
    `Papers.arxiv_2506_07292.bernis_inequality_le`,
    `Papers.arxiv_2506_07292.bernis_inequality`.
  * `\eqref{ostatnie}` (lines 278–282):
    `Papers.arxiv_2506_07292.integral_hessian_mgradient_div_sq_le`.
-/

public section

open Bundle CovariantDerivative Filter MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Papers.arxiv_2506_07292

section FunctionalInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local instance instContRiemFunc :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

/-- Square-root form of the Riemannian Bernis-type inequality: on a compact boundaryless Riemannian
manifold of dimension $n$, for every smooth positive function $u$,
$\left(\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g\right)^{1/2} \le
(\sqrt{n} + 2)\left(\int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g\right)^{1/2}$. -/
theorem sqrt_integral_norm_mgradient_pow_four_div_cube_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    √(∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M) ≤
      (√(Module.finrank ℝ E : ℝ) + 2) *
        √(∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M) :=
  RiemannianGeometry.sqrt_integral_norm_mgradient_pow_four_div_cube_le I hu hpos

/-- **Bernis-type inequality (explicit dimension constant)** (`Proposition \ref{Bernis}`,
`\eqref{szoste}`): on a compact boundaryless Riemannian manifold of dimension $n$, for every smooth
positive function $u$,
$\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g \le
(\sqrt{n} + 2)^2 \int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g$. -/
theorem bernis_inequality_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M ≤
      (√(Module.finrank ℝ E : ℝ) + 2) ^ 2 *
        ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  RiemannianGeometry.bernis_inequality_le I hu hpos

/-- **Bernis-type inequality** (`Proposition \ref{Bernis}`): on any compact boundaryless Riemannian
manifold $(M, g)$, there exists a positive constant $C$ such that for every smooth positive
function $u : M \to \mathbb{R}$,
$\int_M \frac{|\nabla u|^4}{u^3}\,\mathrm{dVol}_g \le
C \int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g$. -/
theorem bernis_inequality :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, ‖mgradient I u x‖ ^ 4 / u x ^ 3 ∂riemannianVolume I M ≤
        C * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  RiemannianGeometry.bernis_inequality I

/-- **Intermediate Hessian-gradient estimate** (`\eqref{ostatnie}`): on a compact boundaryless
Riemannian manifold of dimension $n$, for every smooth positive function $u$,
$\int_M \frac{\nabla^2 u(\nabla u, \nabla u)}{u^2}\,\mathrm{dVol}_g \le
(\sqrt{n} + 2)(\sqrt{n} + 1)\int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g$. -/
theorem integral_hessian_mgradient_div_sq_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessian I u x (mgradient I u x) (mgradient I u x) / u x ^ 2 ∂riemannianVolume I M ≤
      (√(Module.finrank ℝ E : ℝ) + 2) * (√(Module.finrank ℝ E : ℝ) + 1) *
        ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  RiemannianGeometry.integral_hessian_mgradient_div_sq_le I hu hpos

/-- **Functional inequality between Hessians (explicit dimension constant)**
(`Theorem \ref{glowne}`, `\eqref{main}`): on a compact boundaryless Riemannian manifold of
dimension $n$, for every smooth positive function $u$,
$\int_M |\nabla^2 \sqrt{u}|^2\,\mathrm{dVol}_g \le
\left(\frac{1}{4} + \frac{(\sqrt{n} + 2)(\sqrt{n} + 1)}{4}\right)
\int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g$. -/
theorem hessian_sqrt_le_mul_hessian_log_le {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M ≤
      (1 / 4 + (√(Module.finrank ℝ E : ℝ) + 2) * (√(Module.finrank ℝ E : ℝ) + 1) / 4) *
        ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  RiemannianGeometry.hessian_sqrt_le_mul_hessian_log_le I hu hpos

/-- **Main theorem — functional inequality between Hessians** (`Theorem \ref{glowne}`,
`\eqref{main}`): on any compact boundaryless Riemannian manifold $(M, g)$, there exists a positive
constant $C$ such that for any smooth positive function $u : M \to \mathbb{R}$,
$\int_M |\nabla^2 \sqrt{u}|^2\,\mathrm{dVol}_g \le
C \int_M u |\nabla^2 \log u|^2\,\mathrm{dVol}_g$. -/
theorem hessian_sqrt_le_mul_hessian_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u → (∀ x, 0 < u x) →
      ∫ x, hessianSqNorm I (fun y ↦ √(u y)) x ∂riemannianVolume I M ≤
        C * ∫ x, u x * hessianSqNorm I (fun y ↦ Real.log (u y)) x ∂riemannianVolume I M :=
  RiemannianGeometry.hessian_sqrt_le_mul_hessian_log I

end FunctionalInequality

end Papers.arxiv_2506_07292
