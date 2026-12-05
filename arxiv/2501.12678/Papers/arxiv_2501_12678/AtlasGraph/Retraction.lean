module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan A. Robinett, Lorenzo Orecchia,
   Samantha J. Riesenfeld, "Manifold learning and optimization using tangent space proxies",
   arXiv:2501.12678 (v1), https://arxiv.org/abs/2501.12678. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12678.AtlasGraph.Charts
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Quasi-Euclidean Updates, Retractions, TauCeti Exponential Bridge, and Geodesic Error

This module formalizes §3.4 (`sec:descent`, `clm:quasi_euclidean_approx`) and Appendix A
(`app:quasi_euclidean`, `app:quasi_instability`, `eqn:quasi_difference_full`) of Robinett,
Orecchia, and Riesenfeld (`arXiv:2501.12678v1`):

1. **Quasi-Euclidean Updates, Retractions, and Logarithms** (§3.4):
   Compressed-chart update `quasiEuclideanChartUpdate`, manifold update `quasiEuclideanUpdate`,
   retraction logarithm `quasiEuclideanLog`, chart and ambient retractions `IsChartRetraction` and
   `IsAmbientRetraction` (with $C^\infty$ smoothness at $\vec{0}$), smooth retraction families
   `IsChartRetractionFamily`, and the coordinate exponential map `chartExpMap`.
2. **$C^2$ Taylor Approximation and TauCeti Riemannian Exponential Bridge** (§3.4, App. A.1):
   1D Taylor remainder bound via `taylor_mean_remainder_bound`, finite-dimensional $C^2$
   quadratic remainder `exists_norm_sub_quasiEuclideanChartUpdate_le_of_contDiffAt` (and retraction
   corollary `exists_norm_sub_quasiEuclideanChartUpdate_le_of_retraction`), pullback Riemannian
   metric norm conversion `exists_pullbackMetric_sub_quasiEuclideanChartUpdate_le`, and the
   canonical bridge `manifoldChartExpMap` to `TauCeti.Manifold.riemannianExp`
   (`contDiffAt_manifoldChartExpMap_zero_infty`).
3. **Geodesic Second-Order Integral Identity and Erratum Witness** (App. A.2):
   Twice-differentiable coordinate geodesic predicate `IsChartGeodesic`, exact coordinate Taylor
   identity `curve_one_eq_taylor_integral`, repaired second-order geodesic endpoint formula
   `chartGeodesic_endpoint_eq` (with the minus sign), exactness and affine rigidity in normal /
   vanishing-Christoffel coordinates
   (`chartGeodesic_eq_quasiEuclideanChartUpdate_of_christoffel_zero`,
   `isChartGeodesic_zero_eq_affine`), and the 1D counterexample `chartGeodesic_printed_plus_sign_ne`
   refuting the printed plus sign in `eqn:quasi_difference_full`.

## Main declarations

* `Papers.«arxiv-2501.12678».quasiEuclideanChartUpdate`,
  `Papers.«arxiv-2501.12678».quasiEuclideanUpdate`,
  `Papers.«arxiv-2501.12678».quasiEuclideanLog`: Quasi-Euclidean chart/manifold updates and
  retraction logarithm.
* `Papers.«arxiv-2501.12678».IsChartRetraction`,
  `Papers.«arxiv-2501.12678».IsAmbientRetraction`,
  `Papers.«arxiv-2501.12678».IsChartRetractionFamily`,
  `Papers.«arxiv-2501.12678».chartExpMap`,
  `Papers.«arxiv-2501.12678».manifoldChartExpMap`: Retraction predicates, smooth retraction
  families, abstract coordinate exponential, and TauCeti `riemannianExp` bridge.
* `Papers.«arxiv-2501.12678».exists_norm_sub_quasiEuclideanChartUpdate_le_of_contDiffAt`,
  `Papers.«arxiv-2501.12678».exists_norm_sub_quasiEuclideanChartUpdate_le_of_retraction`,
  `Papers.«arxiv-2501.12678».exists_pullbackMetric_sub_quasiEuclideanChartUpdate_le`,
  `exists_pullbackMetric_manifoldChartExpMap_sub_quasiEuclideanChartUpdate_le`:
  Claim 1 (`clm:quasi_euclidean_approx`) showing $O(\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$
  approximation of the Riemannian exponential map.
* `Papers.«arxiv-2501.12678».IsChartGeodesic`,
  `Papers.«arxiv-2501.12678».chartGeodesic_endpoint_eq`,
  `Papers.«arxiv-2501.12678».isChartGeodesic_zero_eq_affine`,
  `Papers.«arxiv-2501.12678».chartGeodesic_printed_plus_sign_ne`: Geodesic predicate, repaired
  Eq. (A.1), affine rigidity for $\Gamma = 0$, and 1D log-geodesic counterexample.

## Source correspondence

* §3.4 (`sec:descent`, `clm:quasi_euclidean_approx`, `ex_article.tex` lines 262–275) and
  App. A.1 (`app:quasi_euclidean`, `ex_supplement.tex` lines 27–44).
* App. A.2 (`app:quasi_instability`, `eqn:quasi_difference_full`, `ex_supplement.tex` lines
  47–75): `christoffelQuad`, `curveVel`, `curveAcc`, `IsChartGeodesic`,
  `chartGeodesic_endpoint_eq`, `isChartGeodesic_zero_eq_affine`,
  `chartGeodesic_printed_plus_sign_ne`.

## Formalization notes

* `ex_supplement.tex` line 65 (`eqn:quasi_difference_full`, `arXiv:2501.12678v1`): From
  $\ddot{\xi}^\lambda + \Gamma^\lambda_{\mu\nu}\dot{\xi}^\mu\dot{\xi}^\nu = 0$, the integral
  term carries a minus sign (`chartGeodesic_endpoint_eq`), whereas Eq. (A.1) prints `+`.
  Disproved by `chartGeodesic_printed_plus_sign_ne`.
-/

public section

namespace Papers.arxiv_2501_12678

open Set
open scoped Bundle ContDiff Manifold

/-! ### 1. Quasi-Euclidean Updates, Logarithms, and Retractions -/

section QuasiEuclideanAlgebra

variable {M E : Type*} [TopologicalSpace M] [AddCommGroup E]

/-- Compressed-chart quasi-Euclidean update $\vec{\xi} \mapsto \vec{\xi} + \vec{\tau}$ in the model
space $E$. -/
def quasiEuclideanChartUpdate (ξ τ : E) : E := ξ + τ

lemma quasiEuclideanChartUpdate_apply (ξ τ : E) : quasiEuclideanChartUpdate ξ τ = ξ + τ := by rfl

lemma quasiEuclideanChartUpdate_zero (ξ : E) : quasiEuclideanChartUpdate ξ 0 = ξ := add_zero ξ

variable [TopologicalSpace E] in
/-- Manifold quasi-Euclidean update $p \mapsto \varphi^{-1}(\varphi(p) + \vec{\tau})$ induced by a
coordinate chart $\varphi$. -/
def quasiEuclideanUpdate (φ : OpenPartialHomeomorph M E) (p : M) (τ : E) : M :=
  φ.symm (φ p + τ)

variable [TopologicalSpace E] in
lemma quasiEuclideanUpdate_apply (φ : OpenPartialHomeomorph M E) (p : M) (τ : E) :
    quasiEuclideanUpdate φ p τ = φ.symm (φ p + τ) := by rfl

variable [TopologicalSpace E] in
lemma quasiEuclideanUpdate_zero (φ : OpenPartialHomeomorph M E) {p : M} (hp : p ∈ φ.source) :
    quasiEuclideanUpdate φ p 0 = p := by
  simp [quasiEuclideanUpdate, φ.left_inv hp]

/-- Retraction logarithm $\mathbf{Log}^{\mathbf{Ret}}_{\vec{\xi}_1}(\vec{\xi}_2) =
\vec{\xi}_2 - \vec{\xi}_1$ associated with the quasi-Euclidean update in a compressed chart. -/
def quasiEuclideanLog (ξ₁ ξ₂ : E) : E := ξ₂ - ξ₁

lemma quasiEuclideanLog_apply (ξ₁ ξ₂ : E) : quasiEuclideanLog ξ₁ ξ₂ = ξ₂ - ξ₁ := by rfl

lemma quasiEuclideanChartUpdate_quasiEuclideanLog (ξ₁ ξ₂ : E) :
    quasiEuclideanChartUpdate ξ₁ (quasiEuclideanLog ξ₁ ξ₂) = ξ₂ := add_sub_cancel ξ₁ ξ₂

lemma quasiEuclideanLog_quasiEuclideanChartUpdate (ξ₁ τ : E) :
    quasiEuclideanLog ξ₁ (quasiEuclideanChartUpdate ξ₁ τ) = τ := add_sub_cancel_left ξ₁ τ

end QuasiEuclideanAlgebra

/-! ### 2. Chart/Ambient Retractions, C^2 Taylor Remainder, and TauCeti Exponential Bridge -/

section QuasiEuclideanRetraction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map $R : E \to E$ is a chart retraction at $\vec{\xi} \in E$ if $R(\vec{0}) = \vec{\xi}$,
its Fréchet derivative at $\vec{0}$ is the identity operator $\mathrm{Id}_E$, and $R$ is
$C^\infty$-smooth at $\vec{0}$. -/
def IsChartRetraction (ξ : E) (R : E → E) : Prop :=
  R 0 = ξ ∧ HasFDerivAt R (ContinuousLinearMap.id ℝ E) 0 ∧ ContDiffAt ℝ ∞ R 0

lemma isChartRetraction_iff (ξ : E) (R : E → E) :
    IsChartRetraction ξ R ↔
      R 0 = ξ ∧ HasFDerivAt R (ContinuousLinearMap.id ℝ E) 0 ∧ ContDiffAt ℝ ∞ R 0 := Iff.rfl

lemma IsChartRetraction.apply_zero {ξ : E} {R : E → E} (h : IsChartRetraction ξ R) :
    R 0 = ξ := h.1

lemma IsChartRetraction.hasFDerivAt {ξ : E} {R : E → E} (h : IsChartRetraction ξ R) :
    HasFDerivAt R (ContinuousLinearMap.id ℝ E) 0 := h.2.1

lemma IsChartRetraction.contDiffAt {ξ : E} {R : E → E} (h : IsChartRetraction ξ R) :
    ContDiffAt ℝ ∞ R 0 := h.2.2

/-- An ambient retraction $R : F \to F$ at $p \in F$ viewed in coordinate chart
$(\varphi, \varphi^{-1})$ maps $\vec{0}$ to $p$, has chart-representation derivative
$\mathrm{Id}_E$ at $\vec{0}$, and has $C^\infty$-smooth chart representation at $\vec{0}$. -/
def IsAmbientRetraction (φ : F → E) (φ_inv : E → F) (p : F) (R : F → F) : Prop :=
  R 0 = p ∧
    HasFDerivAt (fun τ ↦ φ (R (fderiv ℝ φ_inv (φ p) τ))) (ContinuousLinearMap.id ℝ E) 0 ∧
    ContDiffAt ℝ ∞ (fun τ ↦ φ (R (fderiv ℝ φ_inv (φ p) τ))) 0

lemma isAmbientRetraction_iff (φ : F → E) (φ_inv : E → F) (p : F) (R : F → F) :
    IsAmbientRetraction φ φ_inv p R ↔
      R 0 = p ∧
        HasFDerivAt (fun τ ↦ φ (R (fderiv ℝ φ_inv (φ p) τ)))
          (ContinuousLinearMap.id ℝ E) 0 ∧
        ContDiffAt ℝ ∞ (fun τ ↦ φ (R (fderiv ℝ φ_inv (φ p) τ))) 0 := Iff.rfl

/-- A smooth family of chart retractions $R : E \to E \to E$ over a chart domain $V \subseteq E$
assigns a chart retraction $R(\vec{\xi}, \cdot)$ at every $\vec{\xi} \in V$ such that
$(\vec{\xi}, \vec{\tau}) \mapsto R(\vec{\xi}, \vec{\tau})$ is $C^\infty$-smooth at
$(\vec{\xi}, \vec{0})$ (`ex_article.tex` line 228; Claim 1). -/
def IsChartRetractionFamily (V : Set E) (R : E → E → E) : Prop :=
  (∀ ξ ∈ V, IsChartRetraction ξ (R ξ)) ∧
    ∀ ξ ∈ V, ContDiffAt ℝ ∞ (fun p : E × E ↦ R p.1 p.2) (ξ, 0)

lemma isChartRetractionFamily_iff (V : Set E) (R : E → E → E) :
    IsChartRetractionFamily V R ↔
      (∀ ξ ∈ V, IsChartRetraction ξ (R ξ)) ∧
        ∀ ξ ∈ V, ContDiffAt ℝ ∞ (fun p : E × E ↦ R p.1 p.2) (ξ, 0) := Iff.rfl

/-- Restriction of the quasi-Euclidean update to a single coordinate chart is a chart retraction at
every point $\vec{\xi} \in E$ (**Claim 1**, part 2). -/
theorem isChartRetraction_quasiEuclideanChartUpdate (ξ : E) :
    IsChartRetraction ξ (quasiEuclideanChartUpdate ξ) :=
  ⟨add_zero ξ, (hasFDerivAt_id (0 : E)).const_add ξ,
    (contDiff_const.add contDiff_id).contDiffAt⟩

/-- On any chart domain $V \subseteq E$, the quasi-Euclidean update forms a smooth family of chart
retractions depending $C^\infty$-smoothly on the basepoint $\vec{\xi} \in V$
(**Claim 1**, part 2; `ex_article.tex` lines 228, 269–271). -/
theorem isChartRetractionFamily_quasiEuclideanChartUpdate (V : Set E) :
    IsChartRetractionFamily V quasiEuclideanChartUpdate :=
  ⟨fun ξ _ ↦ isChartRetraction_quasiEuclideanChartUpdate ξ,
    fun _ _ ↦ (contDiff_fst.add contDiff_snd).contDiffAt⟩

/-- Coordinate-chart representation
$f(\vec{\tau}) = (\varphi \circ \mathbf{Exp}_p)([D\varphi^{-1}]_{\vec{\xi}}(\vec{\tau}))$
of the Riemannian exponential map $\mathbf{Exp}_p$. -/
noncomputable def chartExpMap (φ : F → E) (Exp_p : F → F) (φ_inv : E → F) (ξ τ : E) : E :=
  φ (Exp_p (fderiv ℝ φ_inv ξ τ))

lemma chartExpMap_apply (φ : F → E) (Exp_p : F → F) (φ_inv : E → F) (ξ τ : E) :
    chartExpMap φ Exp_p φ_inv ξ τ = φ (Exp_p (fderiv ℝ φ_inv ξ τ)) := by rfl

/-- Constant term of the Taylor expansion of `chartExpMap` at $\vec{\tau} = \vec{0}$:
$f(\vec{0}) = \varphi(p)$ whenever $\mathbf{Exp}_p(\vec{0}) = p$. -/
lemma chartExpMap_zero {φ : F → E} {Exp_p : F → F} (φ_inv : E → F) {p : F}
    (hExp0 : Exp_p 0 = p) :
    chartExpMap φ Exp_p φ_inv (φ p) 0 = φ p := by
  simp [chartExpMap, hExp0]

/-- Linear term of the Taylor expansion of `chartExpMap` at $\vec{\tau} = \vec{0}$:
$Df_{\vec{0}} = [D\varphi]_p \circ \mathrm{Id}_F \circ [D\varphi^{-1}]_{\varphi(p)} =
\mathrm{Id}_E$. -/
theorem hasFDerivAt_chartExpMap_zero {φ : F → E} {Exp_p : F → F} {φ_inv : E → F} {p : F}
    {Dφ : F →L[ℝ] E} (hExp0 : Exp_p 0 = p)
    (hExp' : HasFDerivAt Exp_p (ContinuousLinearMap.id ℝ F) 0)
    (hφ : HasFDerivAt φ Dφ p)
    (h_inv : Dφ.comp (fderiv ℝ φ_inv (φ p)) = ContinuousLinearMap.id ℝ E) :
    HasFDerivAt (chartExpMap φ Exp_p φ_inv (φ p)) (ContinuousLinearMap.id ℝ E) 0 := by
  let L := fderiv ℝ φ_inv (φ p)
  have hL : HasFDerivAt L L 0 := L.hasFDerivAt
  have hL0 : L 0 = 0 := L.map_zero
  have hExpL : HasFDerivAt (fun τ ↦ Exp_p (L τ)) ((ContinuousLinearMap.id ℝ F).comp L) 0 := by
    have hExp_at : HasFDerivAt Exp_p (ContinuousLinearMap.id ℝ F) (L 0) := by
      simpa [hL0] using hExp'
    exact hExp_at.comp 0 hL
  have hφ_at : HasFDerivAt φ Dφ (Exp_p (L 0)) := by simpa [hL0, hExp0] using hφ
  have hcomp : HasFDerivAt (chartExpMap φ Exp_p φ_inv (φ p))
      (Dφ.comp ((ContinuousLinearMap.id ℝ F).comp L)) 0 := hφ_at.comp 0 hExpL
  simpa [ContinuousLinearMap.id_comp, L, h_inv] using hcomp

/-- Smoothness of `chartExpMap` at $\vec{\tau} = \vec{0}$ obtained by composing $\varphi$ and
$\mathbf{Exp}_p$ with the linear map $[D\varphi^{-1}]_{\varphi(p)}$. -/
theorem contDiffAt_chartExpMap_zero {φ : F → E} {Exp_p : F → F} (φ_inv : E → F) {p : F}
    (hExp0 : Exp_p 0 = p) (hExp_smooth : ContDiffAt ℝ ∞ Exp_p 0)
    (hφ_smooth : ContDiffAt ℝ ∞ φ p) :
    ContDiffAt ℝ ∞ (chartExpMap φ Exp_p φ_inv (φ p)) 0 := by
  let L := fderiv ℝ φ_inv (φ p)
  have hL : ContDiffAt ℝ ∞ (fun τ : E ↦ L τ) 0 := L.contDiff.contDiffAt
  have hExp_at : ContDiffAt ℝ ∞ Exp_p (L 0) := by simpa [L.map_zero] using hExp_smooth
  have hExpL : ContDiffAt ℝ ∞ (fun τ ↦ Exp_p (L τ)) 0 := hExp_at.comp 0 hL
  have hφ_at : ContDiffAt ℝ ∞ φ (Exp_p (L 0)) := by
    simpa [L.map_zero, hExp0] using hφ_smooth
  exact hφ_at.comp 0 hExpL

/-- Under the exponential-map initial conditions $\mathbf{Exp}_p(\vec{0}) = p$,
$D(\mathbf{Exp}_p)_{\vec{0}} = \mathrm{Id}_F$, and $C^\infty$ smoothness at the basepoint,
`chartExpMap` is a chart retraction at $\varphi(p)$ and $\mathbf{Exp}_p$ is an ambient
retraction at $p$. -/
theorem isChartRetraction_chartExpMap {φ : F → E} {Exp_p : F → F} {φ_inv : E → F} {p : F}
    {Dφ : F →L[ℝ] E} (hExp0 : Exp_p 0 = p)
    (hExp' : HasFDerivAt Exp_p (ContinuousLinearMap.id ℝ F) 0)
    (hExp_smooth : ContDiffAt ℝ ∞ Exp_p 0)
    (hφ : HasFDerivAt φ Dφ p)
    (hφ_smooth : ContDiffAt ℝ ∞ φ p)
    (h_inv : Dφ.comp (fderiv ℝ φ_inv (φ p)) = ContinuousLinearMap.id ℝ E) :
    IsChartRetraction (φ p) (chartExpMap φ Exp_p φ_inv (φ p)) ∧
      IsAmbientRetraction φ φ_inv p Exp_p :=
  ⟨⟨chartExpMap_zero φ_inv hExp0, hasFDerivAt_chartExpMap_zero hExp0 hExp' hφ h_inv,
      contDiffAt_chartExpMap_zero φ_inv hExp0 hExp_smooth hφ_smooth⟩,
    ⟨hExp0, hasFDerivAt_chartExpMap_zero hExp0 hExp' hφ h_inv,
      contDiffAt_chartExpMap_zero φ_inv hExp0 hExp_smooth hφ_smooth⟩⟩

/-- First-order Taylor approximation between the exponential map in chart coordinates and the
quasi-Euclidean update:
$(\varphi \circ \mathbf{Exp}_p)([D\varphi^{-1}]_{\varphi(p)}(\vec{\tau})) -
(\varphi(p) + \vec{\tau}) = o(\|\vec{\tau}\|)$ as $\vec{\tau} \to \vec{0}$. -/
theorem chartExpMap_sub_quasiEuclideanChartUpdate_isLittleO
    {φ : F → E} {Exp_p : F → F} {φ_inv : E → F} {p : F} {Dφ : F →L[ℝ] E}
    (hExp0 : Exp_p 0 = p)
    (hExp' : HasFDerivAt Exp_p (ContinuousLinearMap.id ℝ F) 0)
    (hφ : HasFDerivAt φ Dφ p)
    (h_inv : Dφ.comp (fderiv ℝ φ_inv (φ p)) = ContinuousLinearMap.id ℝ E) :
    (fun τ ↦ chartExpMap φ Exp_p φ_inv (φ p) τ - quasiEuclideanChartUpdate (φ p) τ) =o[nhds 0]
      (fun τ ↦ τ) := by
  have hf := (hasFDerivAt_chartExpMap_zero hExp0 hExp' hφ h_inv).isLittleO
  simpa [chartExpMap, hExp0, quasiEuclideanChartUpdate, sub_add_eq_sub_sub] using hf

/-- Direct 1D Taylor remainder bound via `taylor_mean_remainder_bound`: for any $C^2$ curve
$g : \mathbb{R} \to E$ on $[0, 1]$ with $\|g''(t)\| \le C$,
$\|g(1) - (g(0) + g'(0))\| \le C$. -/
theorem norm_sub_taylorWithinEval_one_le {g : ℝ → E} {C : ℝ}
    (hg : ContDiffOn ℝ 2 g (Icc 0 1))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedDerivWithin 2 g (Icc 0 1) t‖ ≤ C) :
    ‖g 1 - (g 0 + derivWithin g (Icc 0 1) 0)‖ ≤ C := by
  have hrem := taylor_mean_remainder_bound (f := g) (a := (0 : ℝ)) (b := 1) (x := 1) (n := 1)
    hg (right_mem_Icc.mpr zero_le_one) hC
  have htay : taylorWithinEval g 1 (Icc 0 1) 0 1 = g 0 + derivWithin g (Icc 0 1) 0 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDerivWithin_one]
  simpa [htay] using hrem

/-- Quadratic $O(\|\vec{\tau}\|^2)$ error bound between any chart map $f : E \to E$ satisfying
$f(\vec{0}) = \vec{\xi}$ with Lipschitz derivative difference
$\|Df_{\vec{x}} - \mathrm{Id}_E\| \le C\|\vec{x}\|$ on the ball of radius $\|\vec{\tau}\|$ and the
quasi-Euclidean update $\vec{\xi} + \vec{\tau}$:
$\|f(\vec{\tau}) - (\vec{\xi} + \vec{\tau})\| \le C \|\vec{\tau}\|^2$. -/
theorem norm_chartExpMap_sub_quasiEuclideanChartUpdate_le
    {f : E → E} {ξ τ : E} {C : ℝ} (h0 : f 0 = ξ) (hC : 0 ≤ C)
    (hf : ∀ x ∈ Metric.closedBall (0 : E) ‖τ‖,
      DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ C * ‖x‖) :
    ‖f τ - quasiEuclideanChartUpdate ξ τ‖ ≤ C * ‖τ‖ ^ 2 := by
  let g : E → E := fun x ↦ f x - (ξ + x)
  have hg0 : g 0 = 0 := by simp [g, h0]
  have hconv : Convex ℝ (Metric.closedBall (0 : E) ‖τ‖) := convex_closedBall 0 ‖τ‖
  have hderiv : ∀ x ∈ Metric.closedBall (0 : E) ‖τ‖,
      HasFDerivWithinAt g (fderiv ℝ f x - ContinuousLinearMap.id ℝ E)
        (Metric.closedBall (0 : E) ‖τ‖) x := fun x hx ↦
    ((hf x hx).1.hasFDerivAt.sub ((hasFDerivAt_id x).const_add ξ)).hasFDerivWithinAt
  have hbound : ∀ x ∈ Metric.closedBall (0 : E) ‖τ‖,
      ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ C * ‖τ‖ := by
    intro x hx
    have hx_norm : ‖x‖ ≤ ‖τ‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact (hf x hx).2.trans (mul_le_mul_of_nonneg_left hx_norm hC)
  have h0_mem : (0 : E) ∈ Metric.closedBall (0 : E) ‖τ‖ := by simp [Metric.mem_closedBall]
  have hτ_mem : τ ∈ Metric.closedBall (0 : E) ‖τ‖ := by
    simp [Metric.mem_closedBall, dist_zero_right]
  have hmvt := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound h0_mem hτ_mem
  simp only [g, hg0, sub_zero] at hmvt
  rw [quasiEuclideanChartUpdate_apply]
  linarith [hmvt, show C * ‖τ‖ * ‖τ‖ = C * ‖τ‖ ^ 2 by ring]

/-- Any $C^2$ map $f : E \to E$ on a finite-dimensional space $E$ with $f(\vec{0}) = \vec{\xi}$
and $Df_{\vec{0}} = \mathrm{Id}_E$ admits a neighborhood $B(0, r)$ and constant $C \ge 0$ such that
$\|f(\vec{\tau}) - (\vec{\xi} + \vec{\tau})\| \le C \|\vec{\tau}\|^2$ for all
$\vec{\tau} \in B(0, r)$. -/
theorem exists_norm_sub_quasiEuclideanChartUpdate_le_of_contDiffAt
    [FiniteDimensional ℝ E] {f : E → E} {ξ : E}
    (h0 : f 0 = ξ) (hf' : HasFDerivAt f (ContinuousLinearMap.id ℝ E) 0)
    (hc2 : ContDiffAt ℝ 2 f 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ τ ∈ Metric.ball (0 : E) r,
      ‖f τ - quasiEuclideanChartUpdate ξ τ‖ ≤ C * ‖τ‖ ^ 2 := by
  obtain ⟨u, hu_mem, hu_c2⟩ := hc2.contDiffOn le_rfl (by decide)
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.mem_nhds_iff.mp hu_mem
  have hball_c2 : ContDiffOn ℝ 2 f (Metric.ball (0 : E) R) := hu_c2.mono hR_sub
  have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball (0 : E) R) := by
    have h := hball_c2.fderiv_of_isOpen Metric.isOpen_ball (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
    simpa using h
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hr_sub : Metric.closedBall (0 : E) r ⊆ Metric.ball (0 : E) R :=
    Metric.closedBall_subset_ball (by dsimp [r]; linarith)
  have hfd_diff : ∀ x ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ (fderiv ℝ f) x := by
    intro x hx
    exact (hfd_c1.differentiableOn one_ne_zero x (hr_sub hx)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hr_sub hx))
  have hf_diff : ∀ x ∈ Metric.closedBall (0 : E) r, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hball_c2.differentiableOn (by norm_num) x (hr_sub hx)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hr_sub hx))
  have hcont_d2 :
      ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ f) x‖) (Metric.closedBall (0 : E) r) := by
    have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ f)) (Metric.ball (0 : E) R) :=
      hfd_c1.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    exact (hcont.mono hr_sub).norm
  have hcomp : IsCompact (Metric.closedBall (0 : E) r) := isCompact_closedBall 0 r
  have hne : (Metric.closedBall (0 : E) r).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hr_pos.le⟩
  obtain ⟨xmax, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont_d2
  let C : ℝ := ‖fderiv ℝ (fderiv ℝ f) xmax‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  refine ⟨r, hr_pos, C, hC_nn, fun τ hτ ↦ ?_⟩
  have hτ_norm : ‖τ‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hτ
  have hτ_sub : Metric.closedBall (0 : E) ‖τ‖ ⊆ Metric.closedBall (0 : E) r :=
    Metric.closedBall_subset_closedBall hτ_norm.le
  refine norm_chartExpMap_sub_quasiEuclideanChartUpdate_le h0 hC_nn fun x hx ↦ ?_
  have hx_r : x ∈ Metric.closedBall (0 : E) r := hτ_sub hx
  refine ⟨hf_diff x hx_r, ?_⟩
  have hmvt := (convex_closedBall (0 : E) ‖τ‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fderiv ℝ f) (f' := fderiv ℝ (fderiv ℝ f))
    (fun y hy ↦ (hfd_diff y (hτ_sub hy)).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy ↦ hmax (hτ_sub hy))
    (Metric.mem_closedBall_self (norm_nonneg τ)) hx
  simpa [hf'.fderiv, sub_zero] using hmvt

/-- Any chart retraction $f : E \to E$ at $\vec{\xi}$ on a finite-dimensional space $E$
admits a neighborhood $B(0, r)$ and constant $C \ge 0$ such that
$\|f(\vec{\tau}) - (\vec{\xi} + \vec{\tau})\| \le C \|\vec{\tau}\|^2$ for all
$\vec{\tau} \in B(0, r)$. -/
theorem exists_norm_sub_quasiEuclideanChartUpdate_le_of_retraction
    [FiniteDimensional ℝ E] {f : E → E} {ξ : E} (hret : IsChartRetraction ξ f) :
    ∃ r > 0, ∃ C ≥ 0, ∀ τ ∈ Metric.ball (0 : E) r,
      ‖f τ - quasiEuclideanChartUpdate ξ τ‖ ≤ C * ‖τ‖ ^ 2 :=
  exists_norm_sub_quasiEuclideanChartUpdate_le_of_contDiffAt hret.apply_zero
    hret.hasFDerivAt (hret.contDiffAt.of_le (by norm_num))

/-- **Claim 1** (`\label{clm:quasi_euclidean_approx}`,
$O(\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$ form): on a finite-dimensional chart model space
$E$, every chart retraction $f$ at $\vec{\xi}$ approximates the quasi-Euclidean update
$\vec{\xi} + \vec{\tau}$ up to $O(\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$ in the pullback
Riemannian metric norm. -/
theorem exists_pullbackMetric_sub_quasiEuclideanChartUpdate_le
    [FiniteDimensional ℝ E] (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hpos : ∀ v ≠ 0, 0 < g_p v v)
    (hcont : Continuous (fun p : F × F ↦ g_p p.1 p.2))
    {Dφ_inv : E →ₗ[ℝ] F} (hinj : Function.Injective Dφ_inv)
    {f : E → E} {ξ : E} (hret : IsChartRetraction ξ f) :
    ∃ r > 0, ∃ K ≥ 0, ∀ τ ∈ Metric.ball (0 : E) r,
      pullbackMetric g_p Dφ_inv (f τ - quasiEuclideanChartUpdate ξ τ)
        (f τ - quasiEuclideanChartUpdate ξ τ) ≤
        K * (pullbackMetric g_p Dφ_inv τ τ) ^ 2 := by
  obtain ⟨r, hr_pos, C, hC_nn, hnorm⟩ :=
    exists_norm_sub_quasiEuclideanChartUpdate_le_of_retraction hret
  obtain ⟨c_g, C_g, hc_g, hc_le, hequiv⟩ :=
    pullbackMetric_equiv_norm_sq g_p hpos hcont hinj
  have hCg_nn : 0 ≤ C_g := (hc_g.trans_le hc_le).le
  refine ⟨r, hr_pos, C_g * C ^ 2 / c_g ^ 2, by positivity, fun τ hτ ↦ ?_⟩
  let Δ := f τ - quasiEuclideanChartUpdate ξ τ
  have h1 : pullbackMetric g_p Dφ_inv Δ Δ ≤ C_g * ‖Δ‖ ^ 2 := (hequiv Δ).2
  have h2 : ‖Δ‖ ^ 2 ≤ (C * ‖τ‖ ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hnorm τ hτ) 2
  have h3 : ‖τ‖ ^ 2 ≤ pullbackMetric g_p Dφ_inv τ τ / c_g :=
    (le_div_iff₀ hc_g).2 (by rw [mul_comm]; exact (hequiv τ).1)
  have h4 : (‖τ‖ ^ 2) ^ 2 ≤ (pullbackMetric g_p Dφ_inv τ τ / c_g) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h3 2
  calc
    pullbackMetric g_p Dφ_inv Δ Δ
      ≤ C_g * ‖Δ‖ ^ 2 := h1
    _ ≤ C_g * (C * ‖τ‖ ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h2 hCg_nn
    _ = C_g * C ^ 2 * (‖τ‖ ^ 2) ^ 2 := by ring
    _ ≤ C_g * C ^ 2 * (pullbackMetric g_p Dφ_inv τ τ / c_g) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (C_g * C ^ 2 / c_g ^ 2) * (pullbackMetric g_p Dφ_inv τ τ) ^ 2 := by ring

section TauCetiExpBridge

variable {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
  [ChartedSpace E M] [IsManifold (𝓘(ℝ, E)) ∞ M]
  [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace (𝓘(ℝ, E)) x)]
  [IsContMDiffRiemannianBundle (𝓘(ℝ, E)) ∞ E (fun x : M ↦ TangentSpace (𝓘(ℝ, E)) x)]

omit [T2Space M] in
/-- Canonical chart-coordinate representation of `TauCeti.Manifold.riemannianExp`:
$\vec{\tau} \mapsto \varphi_p(\mathbf{Exp}_p(\vec{\tau}))$ using `chartAt E p` and
`tangentSpaceCastModel`. -/
noncomputable def manifoldChartExpMap (p : M) (τ : E) : E :=
  chartAt E p (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p
    ((tangentSpaceCastModel (𝓘(ℝ, E)) p).symm τ))

omit [T2Space M] in
lemma manifoldChartExpMap_apply (p : M) (τ : E) :
    manifoldChartExpMap (E := E) p τ =
      chartAt E p (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p
        ((tangentSpaceCastModel (𝓘(ℝ, E)) p).symm τ)) := by rfl

@[simp]
lemma manifoldChartExpMap_zero (p : M) :
    manifoldChartExpMap (E := E) p 0 = chartAt E p p := by
  simp [manifoldChartExpMap, TauCeti.Manifold.riemannianExp_zero]

private lemma manifoldChartExpMap_eq_writtenInExtChartAt (p : M) (τ : E) :
    manifoldChartExpMap (E := E) p τ =
      writtenInExtChartAt (𝓘(ℝ, TangentSpace (𝓘(ℝ, E)) p)) (𝓘(ℝ, E)) 0
        (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p)
        ((tangentSpaceCastModel (𝓘(ℝ, E)) p).symm τ) := by
  simp [manifoldChartExpMap, writtenInExtChartAt, TauCeti.Manifold.riemannianExp_zero,
    extChartAt]

/-- The TauCeti exponential map in chart coordinates has strict Fréchet derivative
$\mathrm{Id}_E$ at $\vec{0}$. -/
theorem hasStrictFDerivAt_manifoldChartExpMap_zero (p : M) :
    HasStrictFDerivAt (manifoldChartExpMap (E := E) p) (ContinuousLinearMap.id ℝ E) 0 := by
  have hfun : manifoldChartExpMap (E := E) p =
      fun τ ↦ writtenInExtChartAt (𝓘(ℝ, TangentSpace (𝓘(ℝ, E)) p)) (𝓘(ℝ, E)) 0
        (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p)
        ((tangentSpaceCastModel (𝓘(ℝ, E)) p).symm τ) := by
    ext τ
    exact manifoldChartExpMap_eq_writtenInExtChartAt p τ
  rw [hfun]
  have hexp : HasStrictFDerivAt
      (writtenInExtChartAt (𝓘(ℝ, TangentSpace (𝓘(ℝ, E)) p)) (𝓘(ℝ, E)) 0
        (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p))
      (tangentSpaceCastModel (𝓘(ℝ, E)) p).toContinuousLinearMap
      ((tangentSpaceCastModel (𝓘(ℝ, E)) p).symm (0 : E)) := by
    simpa using TauCeti.Manifold.hasStrictFDerivAt_riemannianExp_zero (I := 𝓘(ℝ, E)) (M := M) p
  have hcast : HasStrictFDerivAt
      (fun τ : E ↦ (tangentSpaceCastModel (𝓘(ℝ, E)) p).symm τ)
      (tangentSpaceCastModel (𝓘(ℝ, E)) p).symm.toContinuousLinearMap (0 : E) :=
    (tangentSpaceCastModel (𝓘(ℝ, E)) p).symm.toContinuousLinearMap.hasStrictFDerivAt
  have hcomp := hexp.comp (0 : E) hcast
  simpa using hcomp

/-- The TauCeti exponential map in `chartAt E p` coordinates is $C^\infty$ at $\vec{0}$. -/
theorem contDiffAt_manifoldChartExpMap_zero_infty (p : M) :
    ContDiffAt ℝ ∞ (manifoldChartExpMap (E := E) p) 0 := by
  have hsmooth := TauCeti.Manifold.contMDiffAt_riemannianExp (I := 𝓘(ℝ, E)) (M := M)
    (TauCeti.Manifold.zero_mem_expDomain p)
  have hcoord : ContDiffAt ℝ ∞
      (writtenInExtChartAt (𝓘(ℝ, TangentSpace (𝓘(ℝ, E)) p)) (𝓘(ℝ, E)) 0
        (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p))
      ((tangentSpaceCastModel (𝓘(ℝ, E)) p).symm (0 : E)) := by
    have h := (contMDiffAt_iff.1 hsmooth).2.contDiffAt (by simp)
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.comp_id, Function.id_def, TauCeti.Manifold.riemannianExp_zero, map_zero] using h
  have hfun : manifoldChartExpMap (E := E) p =
      (writtenInExtChartAt (𝓘(ℝ, TangentSpace (𝓘(ℝ, E)) p)) (𝓘(ℝ, E)) 0
        (TauCeti.Manifold.riemannianExp (𝓘(ℝ, E)) M p)) ∘
        (tangentSpaceCastModel (𝓘(ℝ, E)) p).symm := by
    ext τ
    exact manifoldChartExpMap_eq_writtenInExtChartAt p τ
  rw [hfun]
  have hlin : ContDiffAt ℝ ∞
      (fun τ : E ↦ (tangentSpaceCastModel (𝓘(ℝ, E)) p).symm τ) (0 : E) :=
    (tangentSpaceCastModel (𝓘(ℝ, E)) p).symm.toContinuousLinearMap.contDiff.contDiffAt
  exact hcoord.comp (0 : E) hlin

/-- The TauCeti exponential map in `chartAt E p` coordinates is $C^2$ at $\vec{0}$. -/
theorem contDiffAt_manifoldChartExpMap_zero (p : M) :
    ContDiffAt ℝ 2 (manifoldChartExpMap (E := E) p) 0 :=
  (contDiffAt_manifoldChartExpMap_zero_infty p).of_le (by norm_num)

/-- The TauCeti exponential map in `chartAt E p` coordinates is a chart retraction at
`chartAt E p p`. -/
theorem isChartRetraction_manifoldChartExpMap (p : M) :
    IsChartRetraction (chartAt E p p) (manifoldChartExpMap (E := E) p) :=
  ⟨manifoldChartExpMap_zero p, (hasStrictFDerivAt_manifoldChartExpMap_zero p).hasFDerivAt,
    contDiffAt_manifoldChartExpMap_zero_infty p⟩

/-- **Claim 1 (`\label{clm:quasi_euclidean_approx}`)** specialized to TauCeti's genuine
`TauCeti.Manifold.riemannianExp`: the quasi-Euclidean update approximates `manifoldChartExpMap p`
up to $O(\|\vec{\tau}\|_{\overline{\mathfrak{g}}}^2)$ near $\vec{0}$. -/
theorem exists_pullbackMetric_manifoldChartExpMap_sub_quasiEuclideanChartUpdate_le
    (g_p : F →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hpos : ∀ v ≠ 0, 0 < g_p v v)
    (hcont : Continuous (fun q : F × F ↦ g_p q.1 q.2))
    {Dφ_inv : E →ₗ[ℝ] F} (hinj : Function.Injective Dφ_inv) (p : M) :
    ∃ r > 0, ∃ K ≥ 0, ∀ τ ∈ Metric.ball (0 : E) r,
      pullbackMetric g_p Dφ_inv
          (manifoldChartExpMap (E := E) p τ - quasiEuclideanChartUpdate (chartAt E p p) τ)
          (manifoldChartExpMap (E := E) p τ - quasiEuclideanChartUpdate (chartAt E p p) τ) ≤
        K * (pullbackMetric g_p Dφ_inv τ τ) ^ 2 :=
  exists_pullbackMetric_sub_quasiEuclideanChartUpdate_le g_p hpos hcont hinj
    (isChartRetraction_manifoldChartExpMap p)

end TauCetiExpBridge

end QuasiEuclideanRetraction

/-! ### 3. Geodesic Second-Order Integral Identity and Erratum Witness (App. A.2) -/

section GeodesicSecondOrderError

/-- The Christoffel symbol quadratic form
$(\Gamma(\vec{\xi})(\vec{v}, \vec{v}))^\lambda =
\sum_{\mu, \nu} \Gamma^\lambda_{\mu\nu}(\vec{\xi}) v^\mu v^\nu$
in $d$-dimensional chart coordinates. -/
def christoffelQuad {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ v : Fin d → ℝ) (idx : Fin d) : ℝ :=
  ∑ μ : Fin d, ∑ ν : Fin d, Γ ξ idx μ ν * v μ * v ν

lemma christoffelQuad_apply {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ v : Fin d → ℝ) (idx : Fin d) :
    christoffelQuad Γ ξ v idx = ∑ μ : Fin d, ∑ ν : Fin d, Γ ξ idx μ ν * v μ * v ν := by rfl

/-- Coordinate velocity $\dot{\xi}^\lambda(t) = \frac{d}{dt}\xi^\lambda(t)$ of a curve
$\vec{\xi} : \mathbb{R} \to \mathbb{R}^d$. -/
@[expose] noncomputable def curveVel {d : ℕ} (ξ : ℝ → (Fin d → ℝ)) (t : ℝ) (idx : Fin d) : ℝ :=
  deriv (fun s ↦ ξ s idx) t

/-- Coordinate acceleration $\ddot{\xi}^\lambda(t) = \frac{d}{dt}\dot{\xi}^\lambda(t)$ of a curve
$\vec{\xi} : \mathbb{R} \to \mathbb{R}^d$. -/
@[expose] noncomputable def curveAcc {d : ℕ} (ξ : ℝ → (Fin d → ℝ)) (t : ℝ) (idx : Fin d) : ℝ :=
  deriv (fun s ↦ curveVel ξ s idx) t

/-- A coordinate curve $\vec{\xi} : \mathbb{R} \to \mathbb{R}^d$ is a chart geodesic on
$[0, 1]$ with respect to Christoffel symbols $\Gamma^\lambda_{\mu\nu}$ if $\vec{\xi}$ and
$\dot{\vec{\xi}}$ are differentiable on $[0, 1]$ and
$\ddot{\xi}^\lambda(t) + \Gamma^\lambda_{\mu\nu}(\vec{\xi}(t))\dot{\xi}^\mu(t)\dot{\xi}^\nu(t) = 0$
for all $t \in [0, 1]$ and all coordinate indices $\lambda$. -/
def IsChartGeodesic {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) : Prop :=
  (∀ idx : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s ↦ ξ s idx) t) ∧
  (∀ idx : Fin d, ∀ t ∈ Icc (0 : ℝ) 1,
    DifferentiableAt ℝ (fun s ↦ curveVel ξ s idx) t) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ idx : Fin d,
    curveAcc ξ t idx + christoffelQuad Γ (ξ t) (curveVel ξ t) idx = 0

lemma isChartGeodesic_iff {d : ℕ} (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ)
    (ξ : ℝ → (Fin d → ℝ)) :
    IsChartGeodesic Γ ξ ↔
      (∀ idx : Fin d, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun s ↦ ξ s idx) t) ∧
      (∀ idx : Fin d, ∀ t ∈ Icc (0 : ℝ) 1,
        DifferentiableAt ℝ (fun s ↦ curveVel ξ s idx) t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ idx : Fin d,
        curveAcc ξ t idx + christoffelQuad Γ (ξ t) (curveVel ξ t) idx = 0 := Iff.rfl

lemma IsChartGeodesic.hasDerivAt_vel {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ} {ξ : ℝ → (Fin d → ℝ)}
    (h : IsChartGeodesic Γ ξ) (idx : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ ξ s idx) (curveVel ξ t idx) t :=
  (h.1 idx t ht).hasDerivAt

lemma IsChartGeodesic.hasDerivAt_acc {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ} {ξ : ℝ → (Fin d → ℝ)}
    (h : IsChartGeodesic Γ ξ) (idx : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ curveVel ξ s idx) (curveAcc ξ t idx) t :=
  (h.2.1 idx t ht).hasDerivAt

lemma IsChartGeodesic.ode_eq {d : ℕ}
    {Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ} {ξ : ℝ → (Fin d → ℝ)}
    (h : IsChartGeodesic Γ ξ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (idx : Fin d) :
    curveAcc ξ t idx + christoffelQuad Γ (ξ t) (curveVel ξ t) idx = 0 :=
  h.2.2 t ht idx

/-- Exact second-order Taylor integral identity for any $C^2$ coordinate curve on $[0, 1]$:
$\xi^\lambda(1) = \xi^\lambda(0) + \dot{\xi}^\lambda(0) +
\int_0^1 (1 - t)\ddot{\xi}^\lambda(t)\,dt$. -/
theorem curve_one_eq_taylor_integral {d : ℕ} (ξ : ℝ → (Fin d → ℝ)) (idx : Fin d)
    (hvel : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ ξ s idx) (curveVel ξ t idx) t)
    (hacc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s ↦ curveVel ξ s idx) (curveAcc ξ t idx) t)
    (hint : IntervalIntegrable (fun t ↦ (1 - t) * curveAcc ξ t idx) MeasureTheory.volume 0 1) :
    ξ 1 idx = ξ 0 idx + curveVel ξ 0 idx +
      ∫ t in (0 : ℝ)..1, (1 - t) * curveAcc ξ t idx := by
  let F : ℝ → ℝ := fun t ↦ ξ t idx + (1 - t) * curveVel ξ t idx
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) * curveAcc ξ t idx) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun s ↦ ξ s idx) (curveVel ξ t idx) t := hvel t ht
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have h3 : HasDerivAt (fun s ↦ (1 - s) * curveVel ξ s idx)
        ((-1) * curveVel ξ t idx + (1 - t) * curveAcc ξ t idx) t := h2.mul (hacc t ht)
    convert h1.add h3 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hF1 : F 1 = ξ 1 idx := by simp [F]
  have hF0 : F 0 = ξ 0 idx + curveVel ξ 0 idx := by simp [F]
  linarith

/-- Second-order error formula for a geodesic $\vec{\xi}$ on $[0, 1]$ in coordinate chart
$(\mathcal{U}, \mathcal{V}, \varphi)$ (**Repaired Eq. (`\label{eqn:quasi_difference_full}`)**):
$\xi^\lambda(1) = \xi^\lambda(0) + \dot{\xi}^\lambda(0) -
\int_0^1 (1 - t)\Gamma^\lambda_{\mu\nu}(\vec{\xi}(t))\dot{\xi}^\mu(t)\dot{\xi}^\nu(t)\,dt$. -/
theorem chartGeodesic_endpoint_eq {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ : ℝ → (Fin d → ℝ))
    (hgeo : IsChartGeodesic Γ ξ) (idx : Fin d)
    (hint : IntervalIntegrable
      (fun t ↦ (1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx)
      MeasureTheory.volume 0 1) :
    ξ 1 idx = ξ 0 idx + curveVel ξ 0 idx -
      ∫ t in (0 : ℝ)..1, (1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx := by
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) 1,
      (1 - t) * curveAcc ξ t idx =
        -((1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hacc_eq : curveAcc ξ t idx = -christoffelQuad Γ (ξ t) (curveVel ξ t) idx := by
      linarith [hgeo.ode_eq ht idx]
    rw [hacc_eq]; ring
  have hint_acc : IntervalIntegrable (fun t ↦ (1 - t) * curveAcc ξ t idx)
      MeasureTheory.volume 0 1 :=
    hint.neg.congr fun t ht ↦ (hcongr t (uIoc_subset_uIcc ht)).symm
  have htaylor := curve_one_eq_taylor_integral ξ idx
    (hgeo.hasDerivAt_vel idx) (hgeo.hasDerivAt_acc idx) hint_acc
  have hint_eq : (∫ t in (0 : ℝ)..1, (1 - t) * curveAcc ξ t idx) =
      -(∫ t in (0 : ℝ)..1, (1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
  linarith

/-- In a coordinate system where the Christoffel symbols vanish along the geodesic (such as
Riemannian normal coordinates centered at $p$), the quasi-Euclidean update
$\vec{\xi}(0) + \dot{\vec{\xi}}(0)$ reproduces the geodesic endpoint $\vec{\xi}(1)$ with zero
error (App. A.2, `ex_supplement.tex` lines 70–71). -/
theorem chartGeodesic_eq_quasiEuclideanChartUpdate_of_christoffel_zero {d : ℕ}
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ : ℝ → (Fin d → ℝ))
    (hgeo : IsChartGeodesic Γ ξ)
    (hΓ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ idx μ ν : Fin d, Γ (ξ t) idx μ ν = 0) :
    ξ 1 = quasiEuclideanChartUpdate (ξ 0) (curveVel ξ 0) := by
  ext idx
  have hquad0 : ∀ t ∈ uIcc (0 : ℝ) 1,
      (1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx = 0 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    simp [christoffelQuad, hΓ0 t ht]
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx)
      MeasureTheory.volume 0 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr
      (fun t ht ↦ (hquad0 t (uIoc_subset_uIcc ht)).symm)
  have hend := chartGeodesic_endpoint_eq Γ ξ hgeo idx hint
  have hint0 : (∫ t in (0 : ℝ)..1, (1 - t) * christoffelQuad Γ (ξ t) (curveVel ξ t) idx) = 0 := by
    rw [intervalIntegral.integral_congr hquad0, intervalIntegral.integral_zero]
  rw [hend, hint0, sub_zero]; rfl

/-- When $\Gamma = 0$, every `IsChartGeodesic 0 ξ` is affine on $[0, 1]$:
$\xi^\lambda(t) = \xi^\lambda(0) + t\,\dot{\xi}^\lambda(0)$ for all $t \in [0, 1]$
(directly witnessing that discontinuous step functions are excluded). -/
lemma isChartGeodesic_zero_eq_affine {d : ℕ} {ξ : ℝ → (Fin d → ℝ)}
    (hgeo : IsChartGeodesic (0 : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) ξ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ idx : Fin d, ξ t idx = ξ 0 idx + t * curveVel ξ 0 idx := by
  intro t ht idx
  have hacc0 : ∀ s ∈ Icc (0 : ℝ) 1, curveAcc ξ s idx = 0 := by
    intro s hs
    simpa [christoffelQuad] using hgeo.ode_eq hs idx
  have hvel_const : ∀ s ∈ Icc (0 : ℝ) 1, curveVel ξ s idx = curveVel ξ 0 idx := by
    intro s hs
    have hsub : uIcc (0 : ℝ) s ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le hs.1]
      exact fun u hu ↦ ⟨hu.1, hu.2.trans hs.2⟩
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) s, HasDerivAt (fun r ↦ curveVel ξ r idx) 0 u := by
      intro u hu
      have hu1 : u ∈ Icc (0 : ℝ) 1 := hsub hu
      simpa [hacc0 u hu1] using hgeo.hasDerivAt_acc idx u hu1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hsub_t : uIcc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := by
    rw [uIcc_of_le ht.1]
    exact fun u hu ↦ ⟨hu.1, hu.2.trans ht.2⟩
  have hderiv_t : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun r ↦ ξ r idx) (curveVel ξ 0 idx) s := by
    intro s hs
    have hs1 : s ∈ Icc (0 : ℝ) 1 := hsub_t hs
    simpa [hvel_const s hs1] using hgeo.hasDerivAt_vel idx s hs1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hftc
  linarith

/-- Rescaling the Christoffel symbols by a scalar $c \in \mathbb{R}$ scales the second-order
quadratic integrand by $c$, illustrating how chart rescaling can make the quadratic term
arbitrarily large or small (App. A.2, `ex_supplement.tex` line 71). -/
lemma christoffelQuad_smul {d : ℕ} (c : ℝ)
    (Γ : (Fin d → ℝ) → Fin d → Fin d → Fin d → ℝ) (ξ v : Fin d → ℝ) (idx : Fin d) :
    christoffelQuad (c • Γ) ξ v idx = c * christoffelQuad Γ ξ v idx := by
  simp only [christoffelQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring

/-- Constant 1D Christoffel symbol $\Gamma^0_{00} = 2$ used to witness the minus sign in the
geodesic second-order integral formula. -/
def logGeodesicChristoffel : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 2

lemma logGeodesicChristoffel_apply (ξ : Fin 1 → ℝ) (idx μ ν : Fin 1) :
    logGeodesicChristoffel ξ idx μ ν = 2 := by rfl

/-- Explicit 1D geodesic curve $\xi(t) = \frac{1}{2}\ln(1 + 2t)$ solving
$\ddot{\xi} + 2\dot{\xi}^2 = 0$ on $[0, 1]$ with $\xi(0) = 0$ and $\dot{\xi}(0) = 1$. -/
noncomputable def logGeodesicCurve (t : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (1 / 2 : ℝ) * Real.log (1 + 2 * t)

lemma logGeodesicCurve_apply (t : ℝ) (idx : Fin 1) :
    logGeodesicCurve t idx = (1 / 2 : ℝ) * Real.log (1 + 2 * t) := by rfl

private lemma hasDerivAt_logGeodesicCurve {t : ℝ} (ht : -1 / 2 < t) (idx : Fin 1) :
    HasDerivAt (fun s ↦ logGeodesicCurve s idx) ((1 + 2 * t)⁻¹) t := by
  have hpos : 0 < 1 + 2 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) (2 * 1) t :=
    ((hasDerivAt_id' t).const_mul 2).const_add 1
  rw [mul_one] at hlin
  have hmul : HasDerivAt (fun s ↦ logGeodesicCurve s idx) ((1 / 2 : ℝ) * (2 / (1 + 2 * t))) t :=
    (hlin.log hpos.ne').const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (2 / (1 + 2 * t)) = (1 + 2 * t)⁻¹ := by ring
  rwa [hval] at hmul

private lemma curveVel_logGeodesicCurve {t : ℝ} (ht : -1 / 2 < t) (idx : Fin 1) :
    curveVel logGeodesicCurve t idx = (1 + 2 * t)⁻¹ :=
  (hasDerivAt_logGeodesicCurve ht idx).deriv

private lemma hasDerivAt_curveVel_logGeodesicCurve {t : ℝ} (ht : -1 / 2 < t) (idx : Fin 1) :
    HasDerivAt (fun s ↦ curveVel logGeodesicCurve s idx) (-2 / (1 + 2 * t) ^ 2) t := by
  have hpos : 0 < 1 + 2 * t := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 2 * s) (2 * 1) t :=
    ((hasDerivAt_id' t).const_mul 2).const_add 1
  rw [mul_one] at hlin
  refine (hlin.inv hpos.ne').congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  exact curveVel_logGeodesicCurve hs idx

/-- The curve $\xi(t) = \frac{1}{2}\ln(1 + 2t)$ is a genuine solution of the 1D geodesic ODE
$\ddot{\xi} + \Gamma \dot{\xi}^2 = 0$ on $[0, 1]$ for $\Gamma = 2$. -/
theorem isChartGeodesic_logGeodesicCurve :
    IsChartGeodesic logGeodesicChristoffel logGeodesicCurve := by
  refine ⟨?_, ?_, ?_⟩
  · intro idx t ht
    exact (hasDerivAt_logGeodesicCurve (by linarith [ht.1] : -1 / 2 < t) idx).differentiableAt
  · intro idx t ht
    exact (hasDerivAt_curveVel_logGeodesicCurve
      (by linarith [ht.1] : -1 / 2 < t) idx).differentiableAt
  · intro t ht idx
    have ht' : -1 / 2 < t := by linarith [ht.1]
    have hacc : curveAcc logGeodesicCurve t idx = -2 / (1 + 2 * t) ^ 2 :=
      (hasDerivAt_curveVel_logGeodesicCurve ht' idx).deriv
    have hvel : curveVel logGeodesicCurve t 0 = (1 + 2 * t)⁻¹ :=
      curveVel_logGeodesicCurve ht' 0
    rw [hacc, christoffelQuad, Fin.sum_univ_one, Fin.sum_univ_one, logGeodesicChristoffel, hvel]
    have hpos : 1 + 2 * t ≠ 0 := by linarith [ht.1]
    field_simp; ring

/-- Counterexample showing that for the 1D geodesic $\xi(t) = \frac{1}{2}\ln(1 + 2t)$ with
$\Gamma = 2$, the printed plus-sign expression
$\xi(0) + \dot{\xi}(0) + \int_0^1 (1 - t)\Gamma\dot{\xi}(t)^2\,dt$ does not equal $\xi(1)$. -/
theorem chartGeodesic_printed_plus_sign_ne :
    logGeodesicCurve 1 0 ≠
      logGeodesicCurve 0 0 + curveVel logGeodesicCurve 0 0 +
        ∫ t in (0 : ℝ)..1,
          (1 - t) * christoffelQuad logGeodesicChristoffel (logGeodesicCurve t)
            (curveVel logGeodesicCurve t) 0 := by
  have hcont_acc : ContinuousOn (fun t : ℝ ↦ (1 - t) * (-2 / (1 + 2 * t) ^ 2)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine (continuousOn_const.sub continuousOn_id).mul ?_
    refine continuousOn_const.div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2) ?_
    intro t ht
    have hpos : 0 < 1 + 2 * t := by linarith [ht.1]
    exact pow_ne_zero 2 hpos.ne'
  have hint : IntervalIntegrable
      (fun t ↦ (1 - t) * christoffelQuad logGeodesicChristoffel (logGeodesicCurve t)
        (curveVel logGeodesicCurve t) 0) MeasureTheory.volume 0 1 := by
    refine hcont_acc.neg.intervalIntegrable.congr ?_
    intro t ht
    have htu : t ∈ Icc (0 : ℝ) 1 := by
      rw [← uIcc_of_le zero_le_one]; exact uIoc_subset_uIcc ht
    have ht' : -1 / 2 < t := by linarith [htu.1]
    dsimp only [Pi.neg_apply]
    rw [christoffelQuad, Fin.sum_univ_one, Fin.sum_univ_one, logGeodesicChristoffel,
      curveVel_logGeodesicCurve ht' 0]
    have hpos : 1 + 2 * t ≠ 0 := by linarith [htu.1]
    field_simp
  have hend := chartGeodesic_endpoint_eq logGeodesicChristoffel logGeodesicCurve
    isChartGeodesic_logGeodesicCurve 0 hint
  have h0 : logGeodesicCurve 0 0 = 0 := by simp [logGeodesicCurve]
  have hv0 : curveVel logGeodesicCurve 0 0 = 1 := by
    simpa using curveVel_logGeodesicCurve (by norm_num : (-1 / 2 : ℝ) < 0) 0
  have h1 : logGeodesicCurve 1 0 = (1 / 2 : ℝ) * Real.log 3 := by norm_num [logGeodesicCurve]
  intro hplus
  have hlog3_eq : Real.log 3 = 2 := by linarith
  have hexp : Real.exp (Real.log 3) = Real.exp 2 := congrArg Real.exp hlog3_eq
  rw [Real.exp_log (by norm_num)] at hexp
  have hexp_gt : 2 + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
  linarith

end GeodesicSecondOrderError

end Papers.arxiv_2501_12678
