module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinh Nguyen, Keith Promislow, Brian Wetton,
   "Quasisteady patterns in interfaces: Folding and Faceting", arXiv:2501.15342v1,
   https://arxiv.org/abs/2501.15342v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.CurveVariation
public import PaperLib.Geometry.Euclidean.SignedDistance.PlanarCurve
public import TauCeti.Analysis.Sobolev.Circle.Algebra
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Core Curve Geometry, Surface Calculus, and Circle Sobolev Spaces

Foundational definitions and calculus for evolving closed planar curves in `arXiv:2501.15342v1`
(*Quasisteady patterns in interfaces: Folding and Faceting* by Vinh Nguyen, Keith Promislow, and
Brian Wetton), formalized under standard Lean axioms on canonical `EuclideanSpace ℝ (Fin 2)`,
`EuclideanGeometry`, `Calculus`, and `TauCeti.CircleSobolev` carriers.

## Main declarations

- `angleTangent`, `angleNormal`: planar trigonometric frame $\tau(\theta), n(\theta)$.
- `surfaceGrad`, `surfaceLaplacian`, `surfaceIntegral`, `curveLength`, `surfaceInner`,
  `surfacePairInner`, `surfaceAntideriv`, `surfaceAntiderivAdj`: arclength-normalized surface
  differential, $L^2(\mathrm{d}\sigma)$, and antiderivative operators.
- `periodJump`, `reconstructedAngle`, `closureConstraint`, `MemCircleSobolevPos`,
  `AdmissibleClosedPair`: closure constraints, circle Sobolev predicate, and admissible class.
- `surfaceHelmholtz`, `extrinsicToIntrinsic`, `extrinsicToIntrinsicAdj`, `unitPerimeterCircle`:
  surface Helmholtz operator $\mathrm{G}$, $\mathcal{M}$, $\mathcal{M}^\dagger$, and circle witness.

## Source correspondence

Section 2 and Section 3.2 of `arXiv:2501.15342v1` (`IA.tex`): `\eqref{e:metric-def}`,
`\eqref{e:curv-def}`, `\eqref{e:tau-n}`, `\eqref{e:trig}`, `\eqref{e:theta-kappa}`,
`\eqref{e:C1}`, `\eqref{e:C2}`, `\eqref{e:cA-def}`, `\eqref{e:Meq}`, and `\eqref{e:D_def}`.

## Formalization Notes

In `arXiv:2501.15342v1` (`IA.tex`, `\eqref{e:curv-def}`), $\kappa := -\nabla_s \tau \cdot n =
-|\nabla_s \tau|$ is followed by stating that a circle has positive curvature; on
`unitPerimeterCircle`, $-\langle \nabla_s \tau, n \rangle = 2\pi > 0$ whereas
$-\|\nabla_s \tau\| = -2\pi < 0$ (`neg_norm_surfaceGrad_tangent_ne_curv_unitPerimeterCircle`).
-/

@[expose] public section

namespace Papers.arxiv_2501_15342

open EuclideanGeometry Filter Function MeasureTheory PaperLib Set TauCeti TauCeti.CircleSobolev
open scoped ContDiff RealInnerProductSpace Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "PairFn" => (ℝ → ℝ) × (ℝ → ℝ)
private lemma ext_fin2 {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i; exacts [h0, h1]
private lemma norm_sq_fin2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma hasDerivAt_fin2 {f : ℝ → E2} {v : E2} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (v 0) t) (h1 : HasDerivAt (fun s ↦ f s 1) (v 1) t) :
    HasDerivAt f v t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]
  intro i; rw [hasFDerivWithinAt_univ]
  have hp : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i ∘L ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.toSpanSingleton ℝ (v i) := by ext; simp
  rw [hp, ← hasDerivAt_iff_hasFDerivAt]; fin_cases i; exacts [h0, h1]
private lemma deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {P : ℝ} (hf : Periodic f P) : Periodic (deriv f) P := fun s ↦ by
  rw [← deriv_comp_add_const f P s, funext hf]
/-! ### 1. Planar trigonometric frame -/
/-- Unit tangent vector $\tau(\theta) = (\cos\theta, \sin\theta) \in \mathbb{R}^2$. -/
noncomputable def angleTangent (θ : ℝ) : E2 := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
lemma angleTangent_def (θ : ℝ) : angleTangent θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := rfl
@[simp, grind =] lemma angleTangent_apply_zero (θ : ℝ) : angleTangent θ 0 = Real.cos θ := rfl
@[simp, grind =] lemma angleTangent_apply_one (θ : ℝ) : angleTangent θ 1 = Real.sin θ := rfl
/-- Outward unit normal vector $n(\theta) = (\sin\theta, -\cos\theta) \in \mathbb{R}^2$. -/
noncomputable def angleNormal (θ : ℝ) : E2 := WithLp.toLp 2 ![Real.sin θ, -Real.cos θ]
lemma angleNormal_def (θ : ℝ) : angleNormal θ = WithLp.toLp 2 ![Real.sin θ, -Real.cos θ] := rfl
@[simp, grind =] lemma angleNormal_apply_zero (θ : ℝ) : angleNormal θ 0 = Real.sin θ := rfl
@[simp, grind =] lemma angleNormal_apply_one (θ : ℝ) : angleNormal θ 1 = -Real.cos θ := rfl
lemma angleNormal_eq_planarOutward90 (θ : ℝ) : angleNormal θ = planarOutward90 (angleTangent θ) :=
  ext_fin2 rfl rfl
@[simp] lemma norm_angleTangent (θ : ℝ) : ‖angleTangent θ‖ = 1 := by
  have hsq : ‖angleTangent θ‖ ^ 2 = 1 := by simp [norm_sq_fin2]
  nlinarith [norm_nonneg (angleTangent θ)]
@[simp] lemma norm_angleNormal (θ : ℝ) : ‖angleNormal θ‖ = 1 := by
  rw [angleNormal_eq_planarOutward90, norm_planarOutward90, norm_angleTangent]
@[simp] lemma inner_angleTangent_angleNormal (θ : ℝ) : ⟪angleTangent θ, angleNormal θ⟫ = 0 := by
  rw [angleNormal_eq_planarOutward90, inner_planarOutward90_self]
@[simp] lemma inner_angleNormal_angleTangent (θ : ℝ) : ⟪angleNormal θ, angleTangent θ⟫ = 0 := by
  rw [angleNormal_eq_planarOutward90, inner_self_planarOutward90]
/-- Orthonormal expansion of any planar vector in $\{\tau(\theta), n(\theta)\}$. -/
theorem angleTangent_decomp (θ : ℝ) (v : E2) :
    ⟪angleTangent θ, v⟫ • angleTangent θ + ⟪angleNormal θ, v⟫ • angleNormal θ = v := by
  rw [angleNormal_eq_planarOutward90]; exact planarOutward90_decomp (norm_angleTangent θ) v
lemma angleTangent_add_two_pi (θ : ℝ) : angleTangent (θ + 2 * Real.pi) = angleTangent θ :=
  ext_fin2 (by simp [Real.cos_add_two_pi]) (by simp [Real.sin_add_two_pi])
lemma angleNormal_add_two_pi (θ : ℝ) : angleNormal (θ + 2 * Real.pi) = angleNormal θ := by
  rw [angleNormal_eq_planarOutward90, angleNormal_eq_planarOutward90, angleTangent_add_two_pi]
lemma periodic_angleTangent : Periodic angleTangent (2 * Real.pi) := angleTangent_add_two_pi
lemma periodic_angleNormal : Periodic angleNormal (2 * Real.pi) := angleNormal_add_two_pi
lemma contDiff_angleTangent {n : WithTop ℕ∞} : ContDiff ℝ n angleTangent :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [Real.contDiff_cos, Real.contDiff_sin])
lemma contDiff_angleNormal {n : WithTop ℕ∞} : ContDiff ℝ n angleNormal := by
  rw [funext angleNormal_eq_planarOutward90]
  exact contDiff_planarOutward90.comp contDiff_angleTangent
/-- Trigonometric derivative $\tau'(\theta) = -n(\theta)$. -/
theorem hasDerivAt_angleTangent (θ : ℝ) : HasDerivAt angleTangent (-angleNormal θ) θ :=
  hasDerivAt_fin2 (Real.hasDerivAt_cos θ) (by simpa using Real.hasDerivAt_sin θ)
lemma deriv_angleTangent (θ : ℝ) : deriv angleTangent θ = -angleNormal θ :=
  (hasDerivAt_angleTangent θ).deriv
/-- Trigonometric derivative $n'(\theta) = \tau(\theta)$. -/
theorem hasDerivAt_angleNormal (θ : ℝ) : HasDerivAt angleNormal (angleTangent θ) θ :=
  hasDerivAt_fin2 (Real.hasDerivAt_sin θ) ((Real.hasDerivAt_cos θ).neg.congr_deriv (neg_neg _))
lemma deriv_angleNormal (θ : ℝ) : deriv angleNormal θ = angleTangent θ :=
  (hasDerivAt_angleNormal θ).deriv
/-- Second trigonometric derivative $\tau''(\theta) = -\tau(\theta)$. -/
theorem deriv_deriv_angleTangent (θ : ℝ) : deriv (deriv angleTangent) θ = -angleTangent θ := by
  rw [funext deriv_angleTangent]; exact (hasDerivAt_angleNormal θ).neg.deriv

/-! ### 2. Surface differential and integral operators -/

section SurfaceOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Arclength-normalized surface gradient $\nabla_s f(s) = g(s)^{-1} f'(s)$. -/
noncomputable def surfaceGrad (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) : E := (g s)⁻¹ • deriv f s
lemma surfaceGrad_def (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) : surfaceGrad g f s = (g s)⁻¹ • deriv f s :=
  rfl
/-- Laplace–Beltrami operator $\Delta_s f(s) = \nabla_s(\nabla_s f)(s)$ along metric $g$. -/
noncomputable def surfaceLaplacian (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) : E :=
  surfaceGrad g (surfaceGrad g f) s
lemma surfaceLaplacian_def (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) :
    surfaceLaplacian g f s = surfaceGrad g (surfaceGrad g f) s := rfl
lemma surfaceLaplacian_eq (g : ℝ → ℝ) (f : ℝ → E) :
    surfaceLaplacian g f = surfaceGrad g (surfaceGrad g f) := rfl
/-- Surface integral $\int_{\mathbb{S}} f\,\mathrm{d}\sigma = \int_0^1 g(s)\,f(s)\,\mathrm{d}s$. -/
noncomputable def surfaceIntegral (g : ℝ → ℝ) (f : ℝ → E) : E := ∫ s in (0 : ℝ)..1, g s • f s
lemma surfaceIntegral_def (g : ℝ → ℝ) (f : ℝ → E) :
    surfaceIntegral g f = ∫ s in (0 : ℝ)..1, g s • f s := rfl
/-- Forward surface antiderivative $\mathrm{D} f(s) = \int_0^s g(u) \cdot f(u)\,\mathrm{d}u$. -/
noncomputable def surfaceAntideriv (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) : E :=
  ∫ u in (0 : ℝ)..s, g u • f u
lemma surfaceAntideriv_def (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) :
    surfaceAntideriv g f s = ∫ u in (0 : ℝ)..s, g u • f u := rfl
/-- Adjoint antiderivative $\mathrm{D}^\dagger f(s) = \int_s^1 g(u) \cdot f(u)\,\mathrm{d}u$. -/
noncomputable def surfaceAntiderivAdj (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) : E :=
  ∫ u in s..(1 : ℝ), g u • f u
lemma surfaceAntiderivAdj_def (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) :
    surfaceAntiderivAdj g f s = ∫ u in s..(1 : ℝ), g u • f u := rfl
@[simp] lemma surfaceGrad_const (g : ℝ → ℝ) (c : E) (s : ℝ) : surfaceGrad g (fun _ ↦ c) s = 0 := by
  simp [surfaceGrad_def]
lemma surfaceGrad_add {f₁ f₂ : ℝ → E} {s : ℝ} (hf₁ : DifferentiableAt ℝ f₁ s)
    (hf₂ : DifferentiableAt ℝ f₂ s) (g : ℝ → ℝ) :
    surfaceGrad g (fun u ↦ f₁ u + f₂ u) s = surfaceGrad g f₁ s + surfaceGrad g f₂ s := by
  change (g s)⁻¹ • deriv (f₁ + f₂) s = _
  rw [surfaceGrad_def, surfaceGrad_def, (hf₁.hasDerivAt.add hf₂.hasDerivAt).deriv, smul_add]
lemma surfaceGrad_sub {f₁ f₂ : ℝ → E} {s : ℝ} (hf₁ : DifferentiableAt ℝ f₁ s)
    (hf₂ : DifferentiableAt ℝ f₂ s) (g : ℝ → ℝ) :
    surfaceGrad g (fun u ↦ f₁ u - f₂ u) s = surfaceGrad g f₁ s - surfaceGrad g f₂ s := by
  change (g s)⁻¹ • deriv (f₁ - f₂) s = _
  rw [surfaceGrad_def, surfaceGrad_def, (hf₁.hasDerivAt.sub hf₂.hasDerivAt).deriv, smul_sub]
lemma surfaceGrad_neg (g : ℝ → ℝ) (f : ℝ → E) (s : ℝ) :
    surfaceGrad g (fun u ↦ -f u) s = -surfaceGrad g f s := by
  change (g s)⁻¹ • deriv (-f) s = -((g s)⁻¹ • deriv f s); rw [deriv.neg, smul_neg]
lemma surfaceGrad_smul_const (g : ℝ → ℝ) (c : ℝ) (f : ℝ → E) (s : ℝ) :
    surfaceGrad g (fun u ↦ c • f u) s = c • surfaceGrad g f s := by
  change (g s)⁻¹ • deriv (c • f) s = _; rw [surfaceGrad_def, deriv_const_smul_field, smul_comm]
lemma surfaceGrad_smul {u : ℝ → ℝ} {f : ℝ → E} {s : ℝ} (hu : DifferentiableAt ℝ u s)
    (hf : DifferentiableAt ℝ f s) (g : ℝ → ℝ) :
    surfaceGrad g (fun t ↦ u t • f t) s = surfaceGrad g u s • f s + u s • surfaceGrad g f s := by
  change (g s)⁻¹ • deriv (u • f) s = _
  rw [surfaceGrad_def, surfaceGrad_def, (hu.hasDerivAt.smul hf.hasDerivAt).deriv, smul_add]
  simp only [smul_smul, smul_eq_mul, mul_comm]; exact add_comm _ _
lemma periodic_surfaceGrad {g : ℝ → ℝ} {f : ℝ → E} {P : ℝ} (hg : Periodic g P)
    (hf : Periodic f P) : Periodic (surfaceGrad g f) P := fun s ↦ by
  simp only [surfaceGrad_def, hg s, deriv_periodic hf s]
lemma periodic_surfaceLaplacian {g : ℝ → ℝ} {f : ℝ → E} {P : ℝ} (hg : Periodic g P)
    (hf : Periodic f P) : Periodic (surfaceLaplacian g f) P :=
  periodic_surfaceGrad hg (periodic_surfaceGrad hg hf)
lemma contDiff_surfaceGrad {n : WithTop ℕ∞} {g : ℝ → ℝ} {f : ℝ → E} (hg : ContDiff ℝ n g)
    (hg_ne : ∀ s, g s ≠ 0) (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (surfaceGrad g f) :=
  (hg.inv hg_ne).smul hf.deriv'
lemma contDiff_surfaceLaplacian {n : WithTop ℕ∞} {g : ℝ → ℝ} {f : ℝ → E}
    (hg : ContDiff ℝ (n + 1) g) (hg_ne : ∀ s, g s ≠ 0) (hf : ContDiff ℝ (n + 2) f) :
    ContDiff ℝ n (surfaceLaplacian g f) :=
  contDiff_surfaceGrad (hg.of_le le_self_add) hg_ne
    (contDiff_surfaceGrad hg hg_ne (by simpa [add_assoc, one_add_one_eq_two] using hf))
/-- The surface integral of $\nabla_s f$ over a closed $1$-periodic curve vanishes. -/
theorem surfaceIntegral_surfaceGrad_eq_zero [CompleteSpace E] {g : ℝ → ℝ} {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (hf_per : Periodic f 1) (hg_ne : ∀ s, g s ≠ 0) :
    surfaceIntegral g (surfaceGrad g f) = 0 := by
  have hc : (fun s ↦ g s • surfaceGrad g f s) = deriv f := funext fun s ↦ by
    rw [surfaceGrad_def, smul_smul, mul_inv_cancel₀ (hg_ne s), one_smul]
  rw [surfaceIntegral_def, hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hf.differentiable one_ne_zero s).hasDerivAt)
    ((hf.continuous_deriv le_rfl).intervalIntegrable 0 1)]
  simpa [sub_eq_zero] using hf_per 0
@[simp, grind =] lemma surfaceAntideriv_zero (g : ℝ → ℝ) (f : ℝ → E) :
    surfaceAntideriv g f 0 = 0 := by simp [surfaceAntideriv_def]
@[simp, grind =] lemma surfaceAntideriv_one (g : ℝ → ℝ) (f : ℝ → E) :
    surfaceAntideriv g f 1 = surfaceIntegral g f := rfl
@[simp, grind =] lemma surfaceAntiderivAdj_one (g : ℝ → ℝ) (f : ℝ → E) :
    surfaceAntiderivAdj g f 1 = 0 := by simp [surfaceAntiderivAdj_def]
@[simp, grind =] lemma surfaceAntiderivAdj_zero (g : ℝ → ℝ) (f : ℝ → E) :
    surfaceAntiderivAdj g f 0 = surfaceIntegral g f := rfl
/-- Identity $\mathrm{D} f(s) + \mathrm{D}^\dagger f(s) = \int_{\mathbb{S}} f\,\mathrm{d}\sigma$. -/
theorem surfaceAntideriv_add_surfaceAntiderivAdj {g : ℝ → ℝ} {f : ℝ → E} (hg : Continuous g)
    (hf : Continuous f) (s : ℝ) :
    surfaceAntideriv g f s + surfaceAntiderivAdj g f s = surfaceIntegral g f :=
  intervalIntegral.integral_add_adjacent_intervals ((hg.smul hf).intervalIntegrable 0 s)
    ((hg.smul hf).intervalIntegrable s 1)
/-- On zero-mean functions, $\mathrm{D}^\dagger f = -\mathrm{D} f$. -/
theorem surfaceAntiderivAdj_eq_neg_of_surfaceIntegral_eq_zero {g : ℝ → ℝ} {f : ℝ → E}
    (hg : Continuous g) (hf : Continuous f) (h0 : surfaceIntegral g f = 0) (s : ℝ) :
    surfaceAntiderivAdj g f s = -surfaceAntideriv g f s :=
  eq_neg_of_add_eq_zero_right <| (surfaceAntideriv_add_surfaceAntiderivAdj hg hf s).trans h0
lemma hasDerivAt_surfaceAntideriv [CompleteSpace E] {g : ℝ → ℝ} {f : ℝ → E} (hg : Continuous g)
    (hf : Continuous f) (s : ℝ) : HasDerivAt (surfaceAntideriv g f) (g s • f s) s :=
  ((hg.smul hf).integral_hasStrictDerivAt 0 s).hasDerivAt
lemma surfaceGrad_surfaceAntideriv [CompleteSpace E] {g : ℝ → ℝ} {f : ℝ → E} (hg : Continuous g)
    (hf : Continuous f) {s : ℝ} (hg_ne : g s ≠ 0) :
    surfaceGrad g (surfaceAntideriv g f) s = f s := by
  rw [surfaceGrad_def, (hasDerivAt_surfaceAntideriv hg hf s).deriv, smul_smul,
    inv_mul_cancel₀ hg_ne, one_smul]
lemma hasDerivAt_surfaceAntiderivAdj [CompleteSpace E] {g : ℝ → ℝ} {f : ℝ → E} (hg : Continuous g)
    (hf : Continuous f) (s : ℝ) : HasDerivAt (surfaceAntiderivAdj g f) (-(g s • f s)) s := by
  have heq : surfaceAntiderivAdj g f = fun t ↦ -∫ u in (1 : ℝ)..t, g u • f u := funext fun t ↦ by
    rw [surfaceAntiderivAdj_def, intervalIntegral.integral_symm 1 t]
  rw [heq]; exact ((hg.smul hf).integral_hasStrictDerivAt 1 s).hasDerivAt.neg
lemma surfaceGrad_surfaceAntiderivAdj [CompleteSpace E] {g : ℝ → ℝ} {f : ℝ → E} (hg : Continuous g)
    (hf : Continuous f) {s : ℝ} (hg_ne : g s ≠ 0) :
    surfaceGrad g (surfaceAntiderivAdj g f) s = -f s := by
  rw [surfaceGrad_def, (hasDerivAt_surfaceAntiderivAdj hg hf s).deriv, smul_neg, smul_smul,
    inv_mul_cancel₀ hg_ne, one_smul]
end SurfaceOperators

lemma surfaceGrad_real_apply (g f : ℝ → ℝ) (s : ℝ) : surfaceGrad g f s = deriv f s / g s := by
  rw [surfaceGrad_def, smul_eq_mul, inv_mul_eq_div]
lemma surfaceGrad_mul {u v : ℝ → ℝ} {s : ℝ} (hu : DifferentiableAt ℝ u s)
    (hv : DifferentiableAt ℝ v s) (g : ℝ → ℝ) :
    surfaceGrad g (fun t ↦ u t * v t) s = surfaceGrad g u s * v s + u s * surfaceGrad g v s := by
  rw [surfaceGrad_real_apply, surfaceGrad_real_apply, surfaceGrad_real_apply]
  change deriv (u * v) s / g s = _; rw [(hu.hasDerivAt.mul hv.hasDerivAt).deriv]; ring
lemma surfaceGrad_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u v : ℝ → F}
    {s : ℝ} (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) (g : ℝ → ℝ) :
    surfaceGrad g (fun t ↦ ⟪u t, v t⟫) s = ⟪surfaceGrad g u s, v s⟫ + ⟪u s, surfaceGrad g v s⟫ := by
  rw [surfaceGrad_real_apply, surfaceGrad_def, surfaceGrad_def,
    (hu.hasDerivAt.inner ℝ hv.hasDerivAt).deriv, div_eq_inv_mul, mul_add,
    ← real_inner_smul_right, ← real_inner_smul_left, add_comm]

private lemma continuous_surfaceGrad {g f : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hg_ne : ∀ s, g s ≠ 0)
    (hf : ContDiff ℝ 1 f) : Continuous (surfaceGrad g f) :=
  (contDiff_surfaceGrad (n := 0) (hg.of_le (by norm_num)) hg_ne (by simpa using hf)).continuous
private lemma continuous_surfaceLaplacian {g f : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_ne : ∀ s, g s ≠ 0) (hf : ContDiff ℝ 2 f) : Continuous (surfaceLaplacian g f) :=
  (contDiff_surfaceLaplacian (n := 0) (by simpa using hg) hg_ne (by simpa using hf)).continuous
private lemma integral_sub_eq_zero {f₁ f₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : (∫ s in (0 : ℝ)..1, (f₁ s - f₂ s)) = 0) :
    (∫ s in (0 : ℝ)..1, f₁ s) = ∫ s in (0 : ℝ)..1, f₂ s := by
  rw [intervalIntegral.integral_sub (hf₁.intervalIntegrable 0 1) (hf₂.intervalIntegrable 0 1),
    sub_eq_zero] at h
  exact h

/-- Total arclength $|\Gamma| = \int_0^1 g(s)\,\mathrm{d}s$ over $[0, 1]$. -/
noncomputable def curveLength (g : ℝ → ℝ) : ℝ := ∫ s in (0 : ℝ)..1, g s
lemma curveLength_def (g : ℝ → ℝ) : curveLength g = ∫ s in (0 : ℝ)..1, g s := rfl
/-- Scalar $L^2(\mathbb{S}, \mathrm{d}\sigma)$ pairing $\int_0^1 u(s) v(s) g(s)\,\mathrm{d}s$. -/
noncomputable def surfaceInner (g u v : ℝ → ℝ) : ℝ := ∫ s in (0 : ℝ)..1, u s * v s * g s
lemma surfaceInner_def (g u v : ℝ → ℝ) :
    surfaceInner g u v = ∫ s in (0 : ℝ)..1, u s * v s * g s := rfl
lemma surfaceInner_comm (g u v : ℝ → ℝ) : surfaceInner g u v = surfaceInner g v u := by
  simp only [surfaceInner_def]; congr 1; ext s; ring
/-- Two-component $L^2(\mathbb{S}, \mathrm{d}\sigma)$ pairing on scalar function pairs. -/
noncomputable def surfacePairInner (g : ℝ → ℝ) (U W : PairFn) : ℝ :=
  ∫ s in (0 : ℝ)..1, (U.1 s * W.1 s + U.2 s * W.2 s) * g s
lemma surfacePairInner_def (g : ℝ → ℝ) (U W : PairFn) :
    surfacePairInner g U W = ∫ s in (0 : ℝ)..1, (U.1 s * W.1 s + U.2 s * W.2 s) * g s := rfl
lemma surfacePairInner_comm (g : ℝ → ℝ) (U W : PairFn) :
    surfacePairInner g U W = surfacePairInner g W U := by
  simp only [surfacePairInner_def]; congr 1; ext s; ring
/-- Integration by parts for $\nabla_s$ in $L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
theorem surfaceInner_surfaceGrad_eq_neg {g u v : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hu_per : Periodic u 1) (hv_per : Periodic v 1) (hg_ne : ∀ s, g s ≠ 0) :
    surfaceInner g (surfaceGrad g u) v = -surfaceInner g u (surfaceGrad g v) := by
  have h1 : (fun s ↦ surfaceGrad g u s * v s * g s) = fun s ↦ deriv u s * v s := funext fun s ↦ by
    rw [surfaceGrad_real_apply]; field_simp [hg_ne s]
  have h2 : (fun s ↦ u s * surfaceGrad g v s * g s) = fun s ↦ u s * deriv v s := funext fun s ↦ by
    rw [surfaceGrad_real_apply]; field_simp [hg_ne s]
  have hi₁ : IntervalIntegrable (fun s ↦ deriv u s * v s) volume 0 1 :=
    ((hu.continuous_deriv le_rfl).mul hv.continuous).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun s ↦ u s * deriv v s) volume 0 1 :=
    (hu.continuous.mul (hv.continuous_deriv le_rfl)).intervalIntegrable 0 1
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦
    (hu.differentiable one_ne_zero s).hasDerivAt.mul
      (hv.differentiable one_ne_zero s).hasDerivAt) (hi₁.add hi₂)
  simp only [Pi.mul_apply, show u 1 = u 0 by simpa using hu_per 0,
    show v 1 = v 0 by simpa using hv_per 0, sub_self, intervalIntegral.integral_add hi₁ hi₂] at hsum
  rw [surfaceInner_def, surfaceInner_def, h1, h2]; linarith
/-- Self-adjointness of $\Delta_s$ in $L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
theorem surfaceInner_surfaceLaplacian_symm {g u v : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0) (hu : ContDiff ℝ 2 u) (hu_per : Periodic u 1)
    (hv : ContDiff ℝ 2 v) (hv_per : Periodic v 1) :
    surfaceInner g (surfaceLaplacian g u) v = surfaceInner g u (surfaceLaplacian g v) := by
  rw [surfaceLaplacian_eq, surfaceInner_surfaceGrad_eq_neg (contDiff_surfaceGrad hg hg_ne hu)
      (hv.of_le (by norm_num)) (periodic_surfaceGrad hg_per hu_per) hv_per hg_ne,
    surfaceInner_surfaceGrad_eq_neg (hu.of_le (by norm_num)) (contDiff_surfaceGrad hg hg_ne hv)
      hu_per (periodic_surfaceGrad hg_per hv_per) hg_ne, neg_neg, ← surfaceLaplacian_eq]
/-- Adjointness $\langle \mathrm{D} u, v \rangle = \langle u, \mathrm{D}^\dagger v \rangle$ in
$L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
theorem surfaceInner_surfaceAntideriv_eq {g u v : ℝ → ℝ} (hg : Continuous g) (hu : Continuous u)
    (hv : Continuous v) :
    surfaceInner g (surfaceAntideriv g u) v = surfaceInner g u (surfaceAntiderivAdj g v) := by
  let U := surfaceAntideriv g u; let V := surfaceAntiderivAdj g v
  have hU (s : ℝ) : HasDerivAt U (g s * u s) s := by
    simpa [U, smul_eq_mul] using hasDerivAt_surfaceAntideriv hg hu s
  have hV (s : ℝ) : HasDerivAt V (-(g s * v s)) s := by
    simpa [V, smul_eq_mul] using hasDerivAt_surfaceAntiderivAdj hg hv s
  have hUc : Continuous U := continuous_iff_continuousAt.mpr fun s ↦ (hU s).continuousAt
  have hVc : Continuous V := continuous_iff_continuousAt.mpr fun s ↦ (hV s).continuousAt
  have hi₁ : IntervalIntegrable (fun s ↦ u s * V s * g s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hi₂ : IntervalIntegrable (fun s ↦ U s * v s * g s) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ by
    convert (hU s).mul (hV s) using 1; ring) (hi₁.sub hi₂)
  simp only [U, V, Pi.mul_apply, surfaceAntiderivAdj_one, surfaceAntideriv_zero, mul_zero, zero_mul,
    sub_self] at hftc
  rw [intervalIntegral.integral_sub hi₁ hi₂, ← surfaceInner_def, ← surfaceInner_def] at hftc
  linarith

/-! ### 3. Planar Frenet bridge -/

section FrenetBridge
variable {γ : ℝ → E2}

/-- Surface gradient of a planar curve $\gamma$ equals `planarCurveTangent γ`. -/
theorem surfaceGrad_curve_eq_planarCurveTangent (γ : ℝ → E2) (s : ℝ) :
    surfaceGrad (planarCurveSpeed γ) γ s = planarCurveTangent γ s := rfl
/-- Second planar Frenet identity: $\nabla_s \tau = -\kappa n$. -/
theorem surfaceGrad_planarCurveTangent_eq (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s, deriv γ s ≠ 0)
    (s : ℝ) : surfaceGrad (planarCurveSpeed γ) (planarCurveTangent γ) s =
      -(planarCurveCurv γ s) • planarCurveNormal γ s := by
  rw [surfaceGrad_def, deriv_planarCurveTangent_eq hγ hreg s, smul_smul]; congr 1
  have hne := (planarCurveSpeed_ne_zero_iff γ s).mpr (hreg s); field_simp [hne]
/-- First planar Frenet identity: $\nabla_s n = \kappa \tau$. -/
theorem surfaceGrad_planarCurveNormal_eq (hγ : ContDiff ℝ 2 γ) (hreg : ∀ s, deriv γ s ≠ 0)
    (s : ℝ) : surfaceGrad (planarCurveSpeed γ) (planarCurveNormal γ) s =
      planarCurveCurv γ s • planarCurveTangent γ s := by
  rw [surfaceGrad_def, deriv_planarCurveNormal_eq hγ hreg s, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ ((planarCurveSpeed_ne_zero_iff γ s).mpr (hreg s)), one_mul]
/-- Signed curvature formula $\kappa = -\langle \nabla_s \tau, n \rangle$. -/
theorem planarCurveCurv_eq_neg_inner_surfaceGrad_tangent (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) (s : ℝ) : planarCurveCurv γ s =
      -⟪surfaceGrad (planarCurveSpeed γ) (planarCurveTangent γ) s, planarCurveNormal γ s⟫ := by
  rw [surfaceGrad_planarCurveTangent_eq hγ hreg s, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_planarCurveNormal (hreg s), one_pow, mul_one, neg_neg]
/-- Norm of $\nabla_s \tau$ equals $|\kappa|$. -/
theorem norm_surfaceGrad_planarCurveTangent_eq_abs (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ s, deriv γ s ≠ 0) (s : ℝ) :
    ‖surfaceGrad (planarCurveSpeed γ) (planarCurveTangent γ) s‖ = |planarCurveCurv γ s| := by
  rw [surfaceGrad_planarCurveTangent_eq hγ hreg s, norm_smul, Real.norm_eq_abs, abs_neg,
    norm_planarCurveNormal (hreg s), mul_one]
lemma hasDerivAt_angleTangent_comp {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun u ↦ angleTangent (θ u)) (-(θ' • angleNormal (θ s))) s := by
  have hd := (hasDerivAt_angleTangent (θ s)).scomp s hθ; rwa [smul_neg] at hd
lemma hasDerivAt_angleNormal_comp {θ : ℝ → ℝ} {θ' s : ℝ} (hθ : HasDerivAt θ θ' s) :
    HasDerivAt (fun u ↦ angleNormal (θ u)) (θ' • angleTangent (θ s)) s :=
  (hasDerivAt_angleNormal (θ s)).scomp s hθ
lemma surfaceGrad_angleTangent_comp {θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) (g : ℝ → ℝ) :
    surfaceGrad g (fun u ↦ angleTangent (θ u)) s = -(surfaceGrad g θ s • angleNormal (θ s)) := by
  rw [surfaceGrad_def, surfaceGrad_def, (hasDerivAt_angleTangent_comp hθ.hasDerivAt).deriv,
    smul_neg, smul_smul, smul_eq_mul]
lemma surfaceGrad_angleNormal_comp {θ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s) (g : ℝ → ℝ) :
    surfaceGrad g (fun u ↦ angleNormal (θ u)) s = surfaceGrad g θ s • angleTangent (θ s) := by
  rw [surfaceGrad_def, surfaceGrad_def, (hasDerivAt_angleNormal_comp hθ.hasDerivAt).deriv,
    smul_smul, smul_eq_mul]
/-- Angle-lift Frenet tangent relation when $\nabla_s \theta(s) = \kappa(s)$. -/
theorem surfaceGrad_angleTangent_of_eq {g θ κ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s)
    (hκ : surfaceGrad g θ s = κ s) :
    surfaceGrad g (fun u ↦ angleTangent (θ u)) s = -(κ s • angleNormal (θ s)) := by
  rw [surfaceGrad_angleTangent_comp hθ g, hκ]
/-- Angle-lift Frenet normal relation when $\nabla_s \theta(s) = \kappa(s)$. -/
theorem surfaceGrad_angleNormal_of_eq {g θ κ : ℝ → ℝ} {s : ℝ} (hθ : DifferentiableAt ℝ θ s)
    (hκ : surfaceGrad g θ s = κ s) :
    surfaceGrad g (fun u ↦ angleNormal (θ u)) s = κ s • angleTangent (θ s) := by
  rw [surfaceGrad_angleNormal_comp hθ g, hκ]
/-- Any differentiable tangent-angle lift $\theta$ with $\tau_\gamma = \tau \circ \theta$ satisfies
$\nabla_s \theta = \kappa$. -/
theorem surfaceGrad_angle_eq_planarCurveCurv {θ : ℝ → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hreg : ∀ u, deriv γ u ≠ 0) (hτ : ∀ u, planarCurveTangent γ u = angleTangent (θ u)) {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) : surfaceGrad (planarCurveSpeed γ) θ s = planarCurveCurv γ s := by
  have hn : planarCurveNormal γ s = angleNormal (θ s) := by
    rw [planarCurveNormal_def, hτ s, angleNormal_eq_planarOutward90]
  have h1 := surfaceGrad_planarCurveTangent_eq hγ hreg s
  rw [funext hτ, surfaceGrad_angleTangent_comp hθ, hn] at h1
  simpa [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] using
    congrArg (fun v ↦ -⟪v, angleNormal (θ s)⟫) h1
end FrenetBridge

/-! ### 4. Closure constraints, circle Sobolev spaces, and extrinsic-intrinsic operators -/

/-- Jump $\llbracket f \rrbracket := f(1) - f(0)$ across $[0, 1]$. -/
def periodJump {E : Type*} [Sub E] (f : ℝ → E) : E := f 1 - f 0
lemma periodJump_def {E : Type*} [Sub E] (f : ℝ → E) : periodJump f = f 1 - f 0 := rfl
lemma periodJump_eq_zero_of_periodic {E : Type*} [AddGroup E] {f : ℝ → E} (hf : Periodic f 1) :
    periodJump f = 0 := by simpa [periodJump_def, sub_eq_zero] using hf 0

/-- Reconstructed tangent angle $\theta(s) = \int_0^s \kappa(u) g(u)\,\mathrm{d}u$. -/
noncomputable def reconstructedAngle (κ g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, κ u * g u
lemma reconstructedAngle_def (κ g : ℝ → ℝ) (s : ℝ) :
    reconstructedAngle κ g s = ∫ u in (0 : ℝ)..s, κ u * g u := rfl
lemma reconstructedAngle_eq_surfaceAntideriv (κ g : ℝ → ℝ) (s : ℝ) :
    reconstructedAngle κ g s = surfaceAntideriv g κ s := by
  simp only [reconstructedAngle_def, surfaceAntideriv_def, smul_eq_mul, mul_comm]
@[simp, grind =] lemma reconstructedAngle_zero (κ g : ℝ → ℝ) : reconstructedAngle κ g 0 = 0 := by
  simp [reconstructedAngle_def]
lemma periodJump_reconstructedAngle (κ g : ℝ → ℝ) :
    periodJump (reconstructedAngle κ g) = surfaceIntegral g κ := by
  rw [periodJump_def, reconstructedAngle_eq_surfaceAntideriv,
    reconstructedAngle_eq_surfaceAntideriv, surfaceAntideriv_one, surfaceAntideriv_zero, sub_zero]
lemma hasDerivAt_reconstructedAngle {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) (s : ℝ) :
    HasDerivAt (reconstructedAngle κ g) (κ s * g s) s := by
  rw [funext (reconstructedAngle_eq_surfaceAntideriv κ g), mul_comm]
  exact hasDerivAt_surfaceAntideriv hg hκ s
lemma surfaceGrad_reconstructedAngle {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g) {s : ℝ}
    (hg_ne : g s ≠ 0) : surfaceGrad g (reconstructedAngle κ g) s = κ s := by
  rw [funext (reconstructedAngle_eq_surfaceAntideriv κ g)]
  exact surfaceGrad_surfaceAntideriv hg hκ hg_ne
lemma reconstructedAngle_add_one {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (s : ℝ) :
    reconstructedAngle κ g (s + 1) = reconstructedAngle κ g s + surfaceIntegral g κ := by
  have hper : Periodic (fun u ↦ κ u * g u) 1 := fun u ↦ by simp [hκ_per u, hg_per u]
  simpa [reconstructedAngle_def, surfaceIntegral_def, smul_eq_mul, mul_comm] using
    hper.intervalIntegral_add_eq_add 0 s (fun a b ↦ (hκ.mul hg).intervalIntegrable a b)

/-- Closure constraint map $\mathcal{C}(\kappa, g) \in \mathbb{R}^2 \times \mathbb{R}$. -/
noncomputable def closureConstraint (κ g : ℝ → ℝ) : E2 × ℝ :=
  (surfaceIntegral g (fun s ↦ angleTangent (reconstructedAngle κ g s)),
   surfaceIntegral g κ - 2 * Real.pi)
lemma closureConstraint_def (κ g : ℝ → ℝ) : closureConstraint κ g =
    (surfaceIntegral g (fun s ↦ angleTangent (reconstructedAngle κ g s)),
     surfaceIntegral g κ - 2 * Real.pi) := rfl
@[simp, grind =] lemma closureConstraint_fst (κ g : ℝ → ℝ) : (closureConstraint κ g).1 =
    surfaceIntegral g (fun s ↦ angleTangent (reconstructedAngle κ g s)) := rfl
@[simp, grind =] lemma closureConstraint_snd (κ g : ℝ → ℝ) :
    (closureConstraint κ g).2 = surfaceIntegral g κ - 2 * Real.pi := rfl
lemma closureConstraint_eq_zero_iff (κ g : ℝ → ℝ) : closureConstraint κ g = (0, 0) ↔
    surfaceIntegral g (fun s ↦ angleTangent (reconstructedAngle κ g s)) = 0 ∧
      surfaceIntegral g κ = 2 * Real.pi := by simp [closureConstraint_def, sub_eq_zero]
lemma periodic_angleTangent_reconstructedAngle {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (h2pi : surfaceIntegral g κ = 2 * Real.pi) :
    Periodic (fun s ↦ angleTangent (reconstructedAngle κ g s)) 1 := fun s ↦ by
  dsimp only; rw [reconstructedAngle_add_one hκ hg hκ_per hg_per s, h2pi, angleTangent_add_two_pi]
lemma periodic_angleNormal_reconstructedAngle {κ g : ℝ → ℝ} (hκ : Continuous κ) (hg : Continuous g)
    (hκ_per : Periodic κ 1) (hg_per : Periodic g 1) (h2pi : surfaceIntegral g κ = 2 * Real.pi) :
    Periodic (fun s ↦ angleNormal (reconstructedAngle κ g s)) 1 := fun s ↦ by
  dsimp only; rw [reconstructedAngle_add_one hκ hg hκ_per hg_per s, h2pi, angleNormal_add_two_pi]

/-- Membership of $f \colon \mathbb{R} \to \mathbb{R}$ in the circle Sobolev space $H^s(\mathbb{S})$
of order $s > 1/2$ on `UnitAddCircle`. -/
def MemCircleSobolevPos (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (hs : 1 / 2 < s) (u : CircleSobolev s ℂ),
    ∀ x : ℝ, toContinuousMap (1 : ℝ) hs u (x : UnitAddCircle) = (f x : ℂ)
lemma memCircleSobolevPos_def (s : ℝ) (f : ℝ → ℝ) :
    MemCircleSobolevPos s f = ∃ (hs : 1 / 2 < s) (u : CircleSobolev s ℂ),
      ∀ x : ℝ, toContinuousMap (1 : ℝ) hs u (x : UnitAddCircle) = (f x : ℂ) := rfl

section CircleSobolevAPI
variable {s t : ℝ} {f g : ℝ → ℝ}

lemma MemCircleSobolevPos.order_gt (hf : MemCircleSobolevPos s f) : 1 / 2 < s := hf.1
/-- Every $f$ satisfying `MemCircleSobolevPos s f` is $1$-periodic. -/
theorem MemCircleSobolevPos.periodic (hf : MemCircleSobolevPos s f) : Periodic f 1 := by
  obtain ⟨hs, u, hu⟩ := hf; intro x; apply Complex.ofReal_injective
  rw [← hu (x + 1), ← hu x, AddCircle.coe_add_period]
/-- Sobolev embedding into $C^0$: every $f$ satisfying `MemCircleSobolevPos s f` is continuous. -/
theorem MemCircleSobolevPos.continuous (hf : MemCircleSobolevPos s f) : Continuous f := by
  obtain ⟨hs, u, hu⟩ := hf
  have hre : f = fun x : ℝ ↦ (toContinuousMap (1 : ℝ) hs u (x : UnitAddCircle)).re :=
    funext fun x ↦ by rw [hu x, Complex.ofReal_re]
  rw [hre]; exact Complex.continuous_re.comp
    ((toContinuousMap (1 : ℝ) hs u).continuous.comp (AddCircle.continuous_mk' 1))
/-- Monotonicity of `MemCircleSobolevPos` for $1 / 2 < s \le t$. -/
theorem MemCircleSobolevPos.mono (hs : 1 / 2 < s) (hst : s ≤ t) (hf : MemCircleSobolevPos t f) :
    MemCircleSobolevPos s f := by
  obtain ⟨_, u, hu⟩ := hf; refine ⟨hs, inclusion hst u, fun x ↦ ?_⟩
  rw [toContinuousMap_inclusion (1 : ℝ) hs hst u]; exact hu x
lemma MemCircleSobolevPos.const (hs : 1 / 2 < s) (c : ℝ) : MemCircleSobolevPos s (fun _ ↦ c) :=
  ⟨hs, single 0 (c : ℂ), fun _ ↦ by simp [toContinuousMap_single]⟩
lemma MemCircleSobolevPos.add (hf : MemCircleSobolevPos s f) (hg : MemCircleSobolevPos s g) :
    MemCircleSobolevPos s (fun x ↦ f x + g x) := by
  obtain ⟨hs, u, hu⟩ := hf; obtain ⟨_, v, hv⟩ := hg; exact ⟨hs, u + v, fun x ↦ by simp [hu x, hv x]⟩
lemma MemCircleSobolevPos.neg (hf : MemCircleSobolevPos s f) :
    MemCircleSobolevPos s (fun x ↦ -f x) := by
  obtain ⟨hs, u, hu⟩ := hf; exact ⟨hs, -u, fun x ↦ by simp [hu x]⟩
lemma MemCircleSobolevPos.sub (hf : MemCircleSobolevPos s f) (hg : MemCircleSobolevPos s g) :
    MemCircleSobolevPos s (fun x ↦ f x - g x) := by
  obtain ⟨hs, u, hu⟩ := hf; obtain ⟨_, v, hv⟩ := hg; exact ⟨hs, u - v, fun x ↦ by simp [hu x, hv x]⟩
lemma MemCircleSobolevPos.smul (c : ℝ) (hf : MemCircleSobolevPos s f) :
    MemCircleSobolevPos s (fun x ↦ c * f x) := by
  obtain ⟨hs, u, hu⟩ := hf; exact ⟨hs, (c : ℂ) • u, fun x ↦ by simp [hu x]⟩
/-- Banach algebra closure of `MemCircleSobolevPos s` ($s > 1 / 2$) under pointwise product. -/
theorem MemCircleSobolevPos.mul (hf : MemCircleSobolevPos s f) (hg : MemCircleSobolevPos s g) :
    MemCircleSobolevPos s (fun x ↦ f x * g x) := by
  obtain ⟨hs, u, hu⟩ := hf; obtain ⟨_, v, hv⟩ := hg
  refine ⟨hs, convolution hs (ContinuousLinearMap.mul ℂ ℂ) u v, fun x ↦ ?_⟩
  rw [toContinuousMap_convolution_apply (1 : ℝ) hs _ u v, ContinuousLinearMap.mul_apply',
    hu x, hv x, Complex.ofReal_mul]
/-- Characterization of $H^{s+1}(\mathbb{S})$ ($s > 1 / 2$) via classical differentiability. -/
theorem memCircleSobolevPos_add_one_iff (hs : 1 / 2 < s) :
    MemCircleSobolevPos (s + 1) f ↔
      Differentiable ℝ f ∧ MemCircleSobolevPos s f ∧ MemCircleSobolevPos s (deriv f) := by
  constructor
  · intro hf1
    have hf_s : MemCircleSobolevPos s f := hf1.mono hs (by linarith)
    obtain ⟨_, u, hu⟩ := hf1; let v := derivative (1 : ℝ) le_rfl u
    have hdu (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (f y : ℂ))
        (toContinuousMap (1 : ℝ) hs v (x : UnitAddCircle)) x := by
      simpa [hu] using hasDerivAt_toContinuousMap (1 : ℝ) hs le_rfl u x
    have hdf (x : ℝ) : HasDerivAt f (toContinuousMap (1 : ℝ) hs v (x : UnitAddCircle)).re x :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hdu x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ Complex.ofReal_re (f y))
    have hdiff : Differentiable ℝ f := fun x ↦ (hdf x).differentiableAt
    exact ⟨hdiff, hf_s, hs, v, fun x ↦
      (hdu x).unique (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hdiff x).hasDerivAt)⟩
  · rintro ⟨hdiff, ⟨_, a, ha⟩, ⟨_, b, hb⟩⟩
    let F := toContinuousMap (1 : ℝ) hs a; let G := toContinuousMap (1 : ℝ) hs b
    have hFG (x : ℝ) : HasDerivAt (fun y : ℝ ↦ F (y : UnitAddCircle))
        (G (x : UnitAddCircle)) x := by
      change HasDerivAt (fun y : ℝ ↦ toContinuousMap (1 : ℝ) hs a (y : UnitAddCircle))
        (toContinuousMap (1 : ℝ) hs b (x : UnitAddCircle)) x
      simp_rw [ha, hb]; exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hdiff x).hasDerivAt
    obtain ⟨a₁, ha₁F, hda₁⟩ := exists_toContinuousMap_eq_and_derivative_eq (1 : ℝ) F G hFG
    have ha₁c (n : ℤ) : a₁.coeff n = a.coeff n := by
      rw [← fourierCoeff_toContinuousMap (1 : ℝ) (by norm_num) a₁ n, ha₁F,
        fourierCoeff_toContinuousMap (1 : ℝ) hs a n]
    have hbc (n : ℤ) : b.coeff n = (2 * Real.pi * Complex.I * n / (1 : ℝ) : ℂ) • a.coeff n := by
      have h1 := congrArg (fun w : CircleSobolev 0 ℂ ↦ w.coeff n) hda₁
      rwa [coeff_derivative, ofContinuousMap_toContinuousMap, coeff_inclusion, ha₁c n, eq_comm]
        at h1
    obtain ⟨c, hca, -⟩ := exists_inclusion_eq_and_derivative_eq (1 : ℝ) a b hbc
    refine ⟨by linarith, c, fun x ↦ ?_⟩
    have hinc := toContinuousMap_inclusion (1 : ℝ) hs (show s ≤ s + 1 by linarith) c
    rw [hca] at hinc; exact (DFunLike.congr_fun hinc (x : UnitAddCircle)).symm.trans (ha x)

private lemma memCircleSobolevPos_of_contDiff_one (hf : ContDiff ℝ 1 f) (hper : Periodic f 1) :
    MemCircleSobolevPos 1 f := by
  have hperC : Periodic (fun x ↦ Complex.ofReal (f x)) 1 := fun x ↦ by dsimp only; rw [hper x]
  have hdperC : Periodic (fun x ↦ Complex.ofReal (deriv f x)) 1 := fun x ↦ by
    dsimp only; rw [deriv_periodic hper x]
  let F : C(UnitAddCircle, ℂ) :=
    ⟨hperC.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hf.continuous)⟩
  let G : C(UnitAddCircle, ℂ) := ⟨hdperC.lift, continuous_coinduced_dom.mpr
    (Complex.continuous_ofReal.comp (hf.continuous_deriv le_rfl))⟩
  have hFG (x : ℝ) : HasDerivAt (fun y : ℝ ↦ F (y : UnitAddCircle))
      (G (x : UnitAddCircle)) x := by
    change HasDerivAt (fun y : ℝ ↦ hperC.lift (y : UnitAddCircle))
      (hdperC.lift (x : UnitAddCircle)) x
    simp_rw [hperC.lift_coe, hdperC.lift_coe]
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x
      (hf.differentiable one_ne_zero x).hasDerivAt
  obtain ⟨a₁, ha₁, -⟩ := exists_toContinuousMap_eq_and_derivative_eq (1 : ℝ) F G hFG
  exact ⟨by norm_num, a₁, fun x ↦
    (DFunLike.congr_fun ha₁ (x : UnitAddCircle)).trans (hperC.lift_coe x)⟩

lemma MemCircleSobolevPos.contDiff_of_nat (hs : 1 / 2 < s) :
    ∀ (k : ℕ) {h : ℝ → ℝ}, MemCircleSobolevPos (s + k) h → ContDiff ℝ k h
  | 0, _, hh => contDiff_zero.mpr hh.continuous
  | k + 1, h, hh => by
    have hh' : MemCircleSobolevPos ((s + k) + 1) h := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hh
    obtain ⟨hdiff, _, hdh⟩ :=
      (memCircleSobolevPos_add_one_iff (show 1 / 2 < s + k by linarith)).mp hh'
    exact contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, MemCircleSobolevPos.contDiff_of_nat hs k hdh⟩

/-- Smooth $1$-periodic functions belong to `MemCircleSobolevPos s` for every $s > 1 / 2$. -/
theorem MemCircleSobolevPos.of_contDiff_top (hf : ContDiff ℝ ⊤ f) (hper : Periodic f 1)
    (hs : 1 / 2 < s) : MemCircleSobolevPos s f := by
  have hnat : ∀ (k : ℕ) {h : ℝ → ℝ}, ContDiff ℝ ⊤ h → Periodic h 1 →
      MemCircleSobolevPos (k + 1 : ℝ) h := by
    intro k; induction k with
    | zero => intro h hh hp; simpa using memCircleSobolevPos_of_contDiff_one (hh.of_le le_top) hp
    | succ k ih =>
      intro h hh hp
      have hstep := (memCircleSobolevPos_add_one_iff (show (1 : ℝ) / 2 < k + 1 by linarith)).mpr
        ⟨hh.differentiable (by simp), ih hh hp, ih hh.deriv' (deriv_periodic hp)⟩
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using hstep
  exact (hnat ⌈s⌉₊ hf hper).mono hs (by linarith [Nat.le_ceil s])
end CircleSobolevAPI

/-- Admissible closed-curve pair $U = (\kappa, g) \in \mathcal{A}$. -/
def AdmissibleClosedPair (κ g : ℝ → ℝ) : Prop :=
  MemCircleSobolevPos 2 κ ∧ MemCircleSobolevPos 2 g ∧ (∀ s, 0 < g s) ∧
    closureConstraint κ g = (0, 0)
lemma admissibleClosedPair_def (κ g : ℝ → ℝ) : AdmissibleClosedPair κ g =
    (MemCircleSobolevPos 2 κ ∧ MemCircleSobolevPos 2 g ∧ (∀ s, 0 < g s) ∧
      closureConstraint κ g = (0, 0)) := rfl
/-- Surface Helmholtz operator $\mathrm{G} w = -\Delta_s w - \kappa^2 w$. -/
noncomputable def surfaceHelmholtz (κ g w : ℝ → ℝ) (s : ℝ) : ℝ :=
  -surfaceLaplacian g w s - κ s ^ 2 * w s
lemma surfaceHelmholtz_def (κ g w : ℝ → ℝ) (s : ℝ) :
    surfaceHelmholtz κ g w s = -surfaceLaplacian g w s - κ s ^ 2 * w s := rfl
/-- Self-adjointness of `surfaceHelmholtz` in $L^2(\mathbb{S}, \mathrm{d}\sigma)$. -/
theorem surfaceInner_surfaceHelmholtz_symm {κ g u v : ℝ → ℝ} (hκ : Continuous κ)
    (hg : ContDiff ℝ 1 g) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0) (hu : ContDiff ℝ 2 u)
    (hu_per : Periodic u 1) (hv : ContDiff ℝ 2 v) (hv_per : Periodic v 1) :
    surfaceInner g (surfaceHelmholtz κ g u) v = surfaceInner g u (surfaceHelmholtz κ g v) := by
  have hlu := continuous_surfaceLaplacian hg hg_ne hu
  have hlv := continuous_surfaceLaplacian hg hg_ne hv
  have hgc := hg.continuous; have huc := hu.continuous; have hvc := hv.continuous
  have hl := surfaceInner_surfaceLaplacian_symm hg hg_per hg_ne hu hu_per hv hv_per
  simp only [surfaceHelmholtz_def, surfaceInner_def] at hl ⊢
  refine integral_sub_eq_zero (by fun_prop) (by fun_prop) ?_
  have hc : (fun s ↦ (-surfaceLaplacian g u s - κ s ^ 2 * u s) * v s * g s -
      u s * (-surfaceLaplacian g v s - κ s ^ 2 * v s) * g s) =
      fun s ↦ u s * surfaceLaplacian g v s * g s - surfaceLaplacian g u s * v s * g s := by
    ext s; ring
  rw [hc, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1), hl, sub_self]
/-- Extrinsic-to-intrinsic velocity operator $\mathcal{M}(\mathbb{V}^n, \mathbb{V}^\tau)$. -/
noncomputable def extrinsicToIntrinsic (κ g : ℝ → ℝ) (V : PairFn) : PairFn :=
  (fun s ↦ surfaceHelmholtz κ g V.1 s + surfaceGrad g κ s * V.2 s,
   fun s ↦ g s * κ s * V.1 s + g s * surfaceGrad g V.2 s)
lemma extrinsicToIntrinsic_def (κ g : ℝ → ℝ) (V : PairFn) : extrinsicToIntrinsic κ g V =
    (fun s ↦ surfaceHelmholtz κ g V.1 s + surfaceGrad g κ s * V.2 s,
     fun s ↦ g s * κ s * V.1 s + g s * surfaceGrad g V.2 s) := rfl
@[simp, grind =] lemma extrinsicToIntrinsic_fst_apply (κ g : ℝ → ℝ) (V : PairFn) (s : ℝ) :
    (extrinsicToIntrinsic κ g V).1 s = surfaceHelmholtz κ g V.1 s + surfaceGrad g κ s * V.2 s := rfl
@[simp, grind =] lemma extrinsicToIntrinsic_snd_apply (κ g : ℝ → ℝ) (V : PairFn) (s : ℝ) :
    (extrinsicToIntrinsic κ g V).2 s = g s * κ s * V.1 s + g s * surfaceGrad g V.2 s := rfl
/-- Formal $L^2(\mathbb{S}, \mathrm{d}\sigma)$ adjoint $\mathcal{M}^\dagger(w_\kappa, w_g)$. -/
noncomputable def extrinsicToIntrinsicAdj (κ g : ℝ → ℝ) (W : PairFn) : PairFn :=
  (fun s ↦ surfaceHelmholtz κ g W.1 s + g s * κ s * W.2 s,
   fun s ↦ surfaceGrad g κ s * W.1 s - surfaceGrad g (fun u ↦ g u * W.2 u) s)
lemma extrinsicToIntrinsicAdj_def (κ g : ℝ → ℝ) (W : PairFn) : extrinsicToIntrinsicAdj κ g W =
    (fun s ↦ surfaceHelmholtz κ g W.1 s + g s * κ s * W.2 s,
     fun s ↦ surfaceGrad g κ s * W.1 s - surfaceGrad g (fun u ↦ g u * W.2 u) s) := rfl
@[simp, grind =] lemma extrinsicToIntrinsicAdj_fst_apply (κ g : ℝ → ℝ) (W : PairFn) (s : ℝ) :
    (extrinsicToIntrinsicAdj κ g W).1 s = surfaceHelmholtz κ g W.1 s + g s * κ s * W.2 s := rfl
@[simp, grind =] lemma extrinsicToIntrinsicAdj_snd_apply (κ g : ℝ → ℝ) (W : PairFn) (s : ℝ) :
    (extrinsicToIntrinsicAdj κ g W).2 s =
      surfaceGrad g κ s * W.1 s - surfaceGrad g (fun u ↦ g u * W.2 u) s := rfl

/-- $L^2(\mathbb{S}, \mathrm{d}\sigma)$ adjointness
$\langle \mathcal{M} V, W \rangle = \langle V, \mathcal{M}^\dagger W \rangle$. -/
theorem surfacePairInner_extrinsicToIntrinsic_eq {κ g : ℝ → ℝ} {V W : PairFn}
    (hκ : ContDiff ℝ 1 κ) (hg : ContDiff ℝ 1 g) (hg_per : Periodic g 1) (hg_ne : ∀ s, g s ≠ 0)
    (hV1 : ContDiff ℝ 2 V.1) (hV1_per : Periodic V.1 1)
    (hV2 : ContDiff ℝ 1 V.2) (hV2_per : Periodic V.2 1)
    (hW1 : ContDiff ℝ 2 W.1) (hW1_per : Periodic W.1 1)
    (hW2 : ContDiff ℝ 1 W.2) (hW2_per : Periodic W.2 1) :
    surfacePairInner g (extrinsicToIntrinsic κ g V) W =
      surfacePairInner g V (extrinsicToIntrinsicAdj κ g W) := by
  have hκc := hκ.continuous; have hgc := hg.continuous
  have hV1c := hV1.continuous; have hV2c := hV2.continuous
  have hW1c := hW1.continuous; have hW2c := hW2.continuous
  have hgk := continuous_surfaceGrad hg hg_ne hκ
  have hgV2 := continuous_surfaceGrad hg hg_ne hV2
  have hgW2_cd : ContDiff ℝ 1 (fun u ↦ g u * W.2 u) := hg.mul hW2
  have hgW2_per : Periodic (fun u ↦ g u * W.2 u) 1 := fun u ↦ by simp [hg_per u, hW2_per u]
  have hggW2 := continuous_surfaceGrad hg hg_ne hgW2_cd
  have hHV1 : Continuous (surfaceHelmholtz κ g V.1) :=
    (continuous_surfaceLaplacian hg hg_ne hV1).neg.sub ((hκc.pow 2).mul hV1c)
  have hHW1 : Continuous (surfaceHelmholtz κ g W.1) :=
    (continuous_surfaceLaplacian hg hg_ne hW1).neg.sub ((hκc.pow 2).mul hW1c)
  have hG := surfaceInner_surfaceHelmholtz_symm hκc hg hg_per hg_ne hV1 hV1_per hW1 hW1_per
  have hibp := surfaceInner_surfaceGrad_eq_neg hV2 hgW2_cd hV2_per hgW2_per hg_ne
  have ci {φ : ℝ → ℝ} (hφ : Continuous φ) : IntervalIntegrable φ volume 0 1 :=
    hφ.intervalIntegrable 0 1
  simp only [surfacePairInner_def, surfaceInner_def, extrinsicToIntrinsic_fst_apply,
    extrinsicToIntrinsic_snd_apply, extrinsicToIntrinsicAdj_fst_apply,
    extrinsicToIntrinsicAdj_snd_apply] at hG hibp ⊢
  refine integral_sub_eq_zero (by fun_prop) (by fun_prop) ?_
  have hc : (fun s ↦
      ((surfaceHelmholtz κ g V.1 s + surfaceGrad g κ s * V.2 s) * W.1 s +
          (g s * κ s * V.1 s + g s * surfaceGrad g V.2 s) * W.2 s) * g s -
        (V.1 s * (surfaceHelmholtz κ g W.1 s + g s * κ s * W.2 s) +
          V.2 s * (surfaceGrad g κ s * W.1 s - surfaceGrad g (fun u ↦ g u * W.2 u) s)) * g s) =
      fun s ↦ (surfaceHelmholtz κ g V.1 s * W.1 s * g s -
          V.1 s * surfaceHelmholtz κ g W.1 s * g s) +
        (surfaceGrad g V.2 s * (g s * W.2 s) * g s +
          V.2 s * surfaceGrad g (fun u ↦ g u * W.2 u) s * g s) := by ext s; ring
  rw [hc, intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_sub (ci (by fun_prop)) (ci (by fun_prop)),
    intervalIntegral.integral_add (ci (by fun_prop)) (ci (by fun_prop))]
  linarith

/-! ### 5. Unit-perimeter circle witness -/

/-- Counterclockwise circle $\gamma_\circ(s) =
\bigl((2\pi)^{-1}\sin(2\pi s), -(2\pi)^{-1}\cos(2\pi s)\bigr)$ of unit circumference. -/
noncomputable def unitPerimeterCircle (s : ℝ) : E2 :=
  WithLp.toLp 2 ![(2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s),
    -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * s)]
lemma unitPerimeterCircle_def (s : ℝ) : unitPerimeterCircle s =
    WithLp.toLp 2 ![(2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s),
      -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * s)] := rfl
@[simp, grind =] lemma unitPerimeterCircle_apply_zero (s : ℝ) :
    unitPerimeterCircle s 0 = (2 * Real.pi)⁻¹ * Real.sin (2 * Real.pi * s) := rfl
@[simp, grind =] lemma unitPerimeterCircle_apply_one (s : ℝ) :
    unitPerimeterCircle s 1 = -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * s) := rfl
lemma periodic_unitPerimeterCircle : Periodic unitPerimeterCircle 1 := fun s ↦ by
  refine ext_fin2 ?_ ?_ <;> simp [mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
lemma contDiff_unitPerimeterCircle {n : WithTop ℕ∞} : ContDiff ℝ n unitPerimeterCircle := by
  have hlin : ContDiff ℝ n (fun s : ℝ ↦ 2 * Real.pi * s) := contDiff_const.mul contDiff_id
  refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul (Real.contDiff_sin.comp hlin)
  · exact contDiff_const.mul (Real.contDiff_cos.comp hlin)
lemma hasDerivAt_unitPerimeterCircle (s : ℝ) :
    HasDerivAt unitPerimeterCircle (angleTangent (2 * Real.pi * s)) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  refine hasDerivAt_fin2 ((((Real.hasDerivAt_sin _).comp s hlin).const_mul _).congr_deriv ?_)
    ((((Real.hasDerivAt_cos _).comp s hlin).const_mul _).congr_deriv ?_) <;>
    · simp only [angleTangent_apply_zero, angleTangent_apply_one]; field_simp [Real.two_pi_pos.ne']
@[simp] lemma deriv_unitPerimeterCircle (s : ℝ) :
    deriv unitPerimeterCircle s = angleTangent (2 * Real.pi * s) :=
  (hasDerivAt_unitPerimeterCircle s).deriv
@[simp] lemma planarCurveSpeed_unitPerimeterCircle (s : ℝ) :
    planarCurveSpeed unitPerimeterCircle s = 1 := by simp [planarCurveSpeed_def]
@[simp] lemma planarCurveTangent_unitPerimeterCircle (s : ℝ) :
    planarCurveTangent unitPerimeterCircle s = angleTangent (2 * Real.pi * s) := by
  simp [planarCurveTangent_def]
@[simp] lemma planarCurveNormal_unitPerimeterCircle (s : ℝ) :
    planarCurveNormal unitPerimeterCircle s = angleNormal (2 * Real.pi * s) := by
  rw [planarCurveNormal_def, planarCurveTangent_unitPerimeterCircle, angleNormal_eq_planarOutward90]
@[simp] lemma planarCurveCurv_unitPerimeterCircle (s : ℝ) :
    planarCurveCurv unitPerimeterCircle s = 2 * Real.pi := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * u) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hdN : deriv (planarCurveNormal unitPerimeterCircle) s =
      (2 * Real.pi) • angleTangent (2 * Real.pi * s) := by
    rw [funext planarCurveNormal_unitPerimeterCircle]
    exact (hasDerivAt_angleNormal_comp hlin).deriv
  simp [planarCurveCurv_def, hdN, real_inner_smul_left]

/-- `unitPerimeterCircle` is a regular simple closed curve of period $1$. -/
theorem isRegularSimpleClosedCurve_unitPerimeterCircle :
    Calculus.IsRegularSimpleClosedCurve unitPerimeterCircle 1 := by
  rw [Calculus.isRegularSimpleClosedCurve_def]
  refine ⟨zero_lt_one, periodic_unitPerimeterCircle, contDiff_unitPerimeterCircle, ?_,
    fun s ↦ ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hpi : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero Real.two_pi_pos.ne'
    have hcos1 : Real.cos (2 * Real.pi * s₁ - 2 * Real.pi * s₂) = 1 := by
      rw [Real.cos_sub, mul_left_cancel₀ (neg_ne_zero.mpr hpi) (congrArg (· 1) heq),
        mul_left_cancel₀ hpi (congrArg (· 0) heq)]
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * s₂)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).mp hcos1
    have hks : (k : ℝ) = s₁ - s₂ := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hk0 : k = 0 := by
      have h1 : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hs₁.1, hs₂.2] : (-1 : ℝ) < k)
      have h2 : k < (1 : ℤ) := by exact_mod_cast (by linarith [hs₁.2, hs₂.1] : (k : ℝ) < 1)
      omega
    rw [hk0, Int.cast_zero] at hks; linarith
  · rw [deriv_unitPerimeterCircle]; exact norm_ne_zero_iff.mp (by simp)

/-- The intrinsic pair $(\kappa, g) = (2\pi, 1)$ of `unitPerimeterCircle` belongs to
`AdmissibleClosedPair`. -/
theorem admissibleClosedPair_unitPerimeterCircle :
    AdmissibleClosedPair (fun _ ↦ 2 * Real.pi) (fun _ ↦ 1) := by
  refine ⟨MemCircleSobolevPos.const (by norm_num) (2 * Real.pi),
    MemCircleSobolevPos.const (by norm_num) 1, fun _ ↦ zero_lt_one, ?_⟩
  rw [closureConstraint_eq_zero_iff]
  have hθ : reconstructedAngle (fun _ ↦ 2 * Real.pi) (fun _ ↦ 1) = fun s ↦ 2 * Real.pi * s := by
    ext s; simp [reconstructedAngle_def]; ring
  refine ⟨?_, by simp [surfaceIntegral_def]⟩
  have hgrad : (fun s ↦ angleTangent (2 * Real.pi * s)) =
      surfaceGrad (fun _ ↦ 1) unitPerimeterCircle := by ext s; simp [surfaceGrad_def]
  rw [hθ, hgrad]
  exact surfaceIntegral_surfaceGrad_eq_zero contDiff_unitPerimeterCircle
    periodic_unitPerimeterCircle (fun _ ↦ one_ne_zero)

/-- On `unitPerimeterCircle`, $-\|\nabla_s \tau(s)\| = -2\pi \ne 2\pi = \kappa(s)$. -/
theorem neg_norm_surfaceGrad_tangent_ne_curv_unitPerimeterCircle (s : ℝ) :
    -‖surfaceGrad (planarCurveSpeed unitPerimeterCircle)
        (planarCurveTangent unitPerimeterCircle) s‖ ≠
      planarCurveCurv unitPerimeterCircle s := by
  rw [norm_surfaceGrad_planarCurveTangent_eq_abs contDiff_unitPerimeterCircle
      isRegularSimpleClosedCurve_unitPerimeterCircle.deriv_ne_zero s,
    planarCurveCurv_unitPerimeterCircle, abs_of_pos Real.two_pi_pos]
  linarith [Real.two_pi_pos]

end Papers.arxiv_2501_15342
