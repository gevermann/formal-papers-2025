module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Pere, "On the compatibility
   conditions of finite deformations", arXiv:2509.10525 (v1), https://arxiv.org/abs/2509.10525.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Riemannian.RectGreen
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Closed-Loop Integral Compatibility and Stokes' Theorem for Finite Deformations

Global line-integral formulation of finite-deformation compatibility in three-dimensional Euclidean
space (`EuclideanSpace ℝ (Fin 3)`), together with the three-dimensional vector–tensor Stokes'
theorem on smooth surface patches and global radial-potential reconstruction on star-convex open
domains.

## Main declarations

- `curveLineIntegral`, `curveLineIntegral_eq_sub`, `concatClosedLoopIntegral_eq_zero`,
  `closedLoopIntegral_eq_zero`: path-independent line integrals and closed-loop vanishing in the
  initial configuration.
- `deformedCurve`, `closedLoopIntegral_deformed_eq_zero`, `tensorLineIntegral`,
  `curveLineIntegral_deformed_eq_tensorLineIntegral`,
  `closedLoopIntegral_deformationMatrix_eq_zero`: closed-loop vanishing in the current
  configuration and its reformulation via `Matrix.deformationMatrix`.
- `IsConservativeDeformationGrad`, `isConservativeDeformationGrad_deformationMatrix`,
  `radialPotential`, `hasFDerivAt_radialPotential`, `deformationMatrix_radialPotential`,
  `hasFDerivAt_radialPotential_of_starConvex`, `deformationMatrix_radialPotential_of_starConvex`:
  global compatibility equivalence on open domains (necessity of closed-loop vanishing and genuine
  radial-potential Fréchet reconstruction on `StarConvex` open domains when
  `tensorCurlRight F = 0`).
- `euclidCross`, `surfaceAreaElement`, `tensorCurlRight`, `surfaceBoundaryIntegral`,
  `stokes_tensorCurlRight`, `tensorCurlRight_deformationMatrix_eq_zero`,
  `stokes_deformationMatrix_eq_zero`: three-dimensional vector–tensor Stokes' theorem on smooth
  rectangular surface patches and vanishing of the right curl `r ∘ ∇₀ × ∇₀` for `C²` deformations.

## Source correspondence

- `PB_Cikk_en.tex` (`arXiv:2509.10525v1`):
  - Section 2, `\eqref{eq:AB_integral}`: `curveLineIntegral`, `curveLineIntegral_eq_sub`.
  - Section 2, `\eqref{eq:korint_dR}` and Fig. `\ref{fig:korint}`:
    `concatClosedLoopIntegral_eq_zero`, `closedLoopIntegral_eq_zero`.
  - Section 2, `\eqref{eq:korint_dr}` and `\eqref{eq:r_teljes_differencialja}`:
    `closedLoopIntegral_deformed_eq_zero`, `curveLineIntegral_deformed_eq_tensorLineIntegral`,
    `closedLoopIntegral_deformationMatrix_eq_zero`, `hasFDerivAt_radialPotential`,
    `deformationMatrix_radialPotential`, `hasFDerivAt_radialPotential_of_starConvex`,
    `deformationMatrix_radialPotential_of_starConvex`.
  - Section 3, `\eqref{eq:Stokes}` and `\eqref{eq:dA}`:
    `surfaceAreaElement`, `tensorCurlRight`, `stokes_tensorCurlRight`,
    `tensorCurlRight_deformationMatrix_eq_zero`, `stokes_deformationMatrix_eq_zero`.
-/

public section

namespace Papers.arxiv_2509_10525

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-- Three-dimensional Euclidean space `ℝ³` carrying reference and deformed position vectors. -/
abbrev Euclid3 := EuclideanSpace ℝ (Fin 3)

/-! ### Line Integrals and Closed-Loop Vanishing in Initial and Current Configurations -/

section LineIntegrals

/-- Line integral `∫_a^b dR = ∫_a^b Γ'(t) dt` of a parametrized curve `Γ : ℝ → Euclid3`. -/
noncomputable def curveLineIntegral (Γ : ℝ → Euclid3) (a b : ℝ) : Euclid3 :=
  ∫ t in a..b, fderiv ℝ Γ t 1

/-- Defining formula for `curveLineIntegral`. -/
theorem curveLineIntegral_def (Γ : ℝ → Euclid3) (a b : ℝ) :
    curveLineIntegral Γ a b = ∫ t in a..b, fderiv ℝ Γ t 1 := by rfl

/-- Fundamental theorem of calculus for `curveLineIntegral`: for a `C¹` curve `Γ` on `[a, b]`,
the line integral equals the endpoint displacement `Γ b - Γ a`, independent of the path. -/
theorem curveLineIntegral_eq_sub {Γ : ℝ → Euclid3} {a b : ℝ} (hΓ : ContDiff ℝ 1 Γ) :
    curveLineIntegral Γ a b = Γ b - Γ a := by
  rw [curveLineIntegral_def]
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt Γ (fderiv ℝ Γ t 1) t := fun t _ ↦
    (hΓ.differentiable one_ne_zero t).hasFDerivAt.hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ fderiv ℝ Γ t 1) volume a b := by
    have hcont : Continuous (fun t ↦ fderiv ℝ Γ t 1) :=
      (hΓ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hcont.intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Sum of line integrals along two `C¹` curves `Γ₁` from `A` to `B` and `Γ₂` from `B` to `A`
forming a closed curve `L = L₁ ∪ L₂` vanishes identically (`R_AB + R_BA = 0`). -/
theorem concatClosedLoopIntegral_eq_zero {Γ₁ Γ₂ : ℝ → Euclid3} {a₁ b₁ a₂ b₂ : ℝ}
    {A B : Euclid3} (hΓ₁ : ContDiff ℝ 1 Γ₁) (hΓ₂ : ContDiff ℝ 1 Γ₂)
    (h₁a : Γ₁ a₁ = A) (h₁b : Γ₁ b₁ = B) (h₂a : Γ₂ a₂ = B) (h₂b : Γ₂ b₂ = A) :
    curveLineIntegral Γ₁ a₁ b₁ + curveLineIntegral Γ₂ a₂ b₂ = 0 := by
  rw [curveLineIntegral_eq_sub hΓ₁, curveLineIntegral_eq_sub hΓ₂, h₁a, h₁b, h₂a, h₂b]
  abel

/-- Along any single closed `C¹` curve `Γ` (`Γ a = Γ b`), `∮_(L) dR = 0`. -/
theorem closedLoopIntegral_eq_zero {Γ : ℝ → Euclid3} {a b : ℝ}
    (hΓ : ContDiff ℝ 1 Γ) (hclosed : Γ a = Γ b) :
    curveLineIntegral Γ a b = 0 := by
  rw [curveLineIntegral_eq_sub hΓ, hclosed, sub_self]

/-- Material image `l = r ∘ L` of a space curve `Γ` under a deformation map `r`. -/
def deformedCurve (r : Euclid3 → Euclid3) (Γ : ℝ → Euclid3) : ℝ → Euclid3 := r ∘ Γ

/-- Defining formula for `deformedCurve`. -/
theorem deformedCurve_def (r : Euclid3 → Euclid3) (Γ : ℝ → Euclid3) :
    deformedCurve r Γ = r ∘ Γ := by rfl

@[simp, grind =]
theorem deformedCurve_apply (r : Euclid3 → Euclid3) (Γ : ℝ → Euclid3) (t : ℝ) :
    deformedCurve r Γ t = r (Γ t) := by rfl

/-- Closed-loop compatibility condition in the current configuration: for a `C¹` deformation `r`
and a closed `C¹` curve `Γ`, `∮_(l) dr = 0`. -/
theorem closedLoopIntegral_deformed_eq_zero {r : Euclid3 → Euclid3} {Γ : ℝ → Euclid3}
    {a b : ℝ} (hr : ContDiff ℝ 1 r) (hΓ : ContDiff ℝ 1 Γ) (hclosed : Γ a = Γ b) :
    curveLineIntegral (deformedCurve r Γ) a b = 0 := by
  have hcomp : ContDiff ℝ 1 (deformedCurve r Γ) := hr.comp hΓ
  exact closedLoopIntegral_eq_zero hcomp (by simp [hclosed])

/-- Line integral `∫_a^b F(Γ(t)) · Γ'(t) dt` of a matrix field
`F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` along a curve `Γ`. -/
noncomputable def tensorLineIntegral (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Γ : ℝ → Euclid3) (a b : ℝ) : Euclid3 :=
  ∫ t in a..b, (F (Γ t)).toEuclideanLin (fderiv ℝ Γ t 1)

/-- Defining formula for `tensorLineIntegral`. -/
theorem tensorLineIntegral_def (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Γ : ℝ → Euclid3) (a b : ℝ) :
    tensorLineIntegral F Γ a b =
      ∫ t in a..b, (F (Γ t)).toEuclideanLin (fderiv ℝ Γ t 1) := by rfl

/-- Total-differential relation `∮_(l) dr = ∮_(L) (∂r/∂R) · dR` expressing the deformed curve
integral through `Matrix.deformationMatrix r`. -/
theorem curveLineIntegral_deformed_eq_tensorLineIntegral {r : Euclid3 → Euclid3}
    {Γ : ℝ → Euclid3} (a b : ℝ) (hr : ContDiff ℝ 1 r) (hΓ : ContDiff ℝ 1 Γ) :
    curveLineIntegral (deformedCurve r Γ) a b =
      tensorLineIntegral (Matrix.deformationMatrix r) Γ a b := by
  rw [curveLineIntegral_def, tensorLineIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hdr : DifferentiableAt ℝ r (Γ t) := hr.differentiable one_ne_zero (Γ t)
  have hdΓ : DifferentiableAt ℝ Γ t := hΓ.differentiable one_ne_zero t
  rw [deformedCurve_def, fderiv_comp t hdr hdΓ, ContinuousLinearMap.comp_apply,
    Matrix.deformationMatrix_mulVec]

/-- Deformation-gradient closed-loop compatibility: for any `C¹` deformation `r` and closed `C¹`
loop `Γ`, `∮_(L) F(R) · dR = 0` where `F = Matrix.deformationMatrix r`. -/
theorem closedLoopIntegral_deformationMatrix_eq_zero {r : Euclid3 → Euclid3}
    {Γ : ℝ → Euclid3} {a b : ℝ} (hr : ContDiff ℝ 1 r) (hΓ : ContDiff ℝ 1 Γ)
    (hclosed : Γ a = Γ b) :
    tensorLineIntegral (Matrix.deformationMatrix r) Γ a b = 0 := by
  rw [← curveLineIntegral_deformed_eq_tensorLineIntegral a b hr hΓ]
  exact closedLoopIntegral_deformed_eq_zero hr hΓ hclosed

end LineIntegrals

/-! ### Global Compatibility via Radial Potential Reconstruction -/

section GlobalCompatibility

/-- A matrix field `F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` satisfies the closed-loop
compatibility condition on `V` if `∮_(L) F(R) · dR = 0` for every closed `C¹` curve `L` in `V`. -/
def IsConservativeDeformationGrad (V : Set Euclid3)
    (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ (Γ : ℝ → Euclid3) (a b : ℝ),
    ContDiff ℝ 1 Γ → (∀ t ∈ uIcc a b, Γ t ∈ V) → Γ a = Γ b →
      tensorLineIntegral F Γ a b = 0

/-- Defining formula for `IsConservativeDeformationGrad`. -/
theorem isConservativeDeformationGrad_def (V : Set Euclid3)
    (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) :
    IsConservativeDeformationGrad V F =
      (∀ (Γ : ℝ → Euclid3) (a b : ℝ),
        ContDiff ℝ 1 Γ → (∀ t ∈ uIcc a b, Γ t ∈ V) → Γ a = Γ b →
          tensorLineIntegral F Γ a b = 0) := by rfl

/-- Necessity: the deformation gradient `Matrix.deformationMatrix r` of any `C¹` deformation `r`
satisfies `IsConservativeDeformationGrad` on every domain `V`. -/
theorem isConservativeDeformationGrad_deformationMatrix (V : Set Euclid3)
    {r : Euclid3 → Euclid3} (hr : ContDiff ℝ 1 r) :
    IsConservativeDeformationGrad V (Matrix.deformationMatrix r) :=
  fun _ _ _ hΓ _ hclosed ↦ closedLoopIntegral_deformationMatrix_eq_zero hr hΓ hclosed

/-- Straight-segment line integral `∫_0^1 F(P + t(Q - P)) · (Q - P) dt` from `P` to `Q`. -/
noncomputable def segmentTensorIntegral (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (P Q : Euclid3) : Euclid3 :=
  ∫ t in (0 : ℝ)..1, (F (P + t • (Q - P))).toEuclideanLin (Q - P)

/-- Radial potential `r(R) = ∫_0^1 F(R₀ + t(R - R₀)) · (R - R₀) dt` reconstructing a deformation
map from a compatible deformation-gradient field `F` relative to a basepoint `R₀`. -/
noncomputable def radialPotential (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (R₀ R : Euclid3) : Euclid3 :=
  segmentTensorIntegral F R₀ R

/-- Defining formula for `radialPotential`. -/
theorem radialPotential_def (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (R₀ R : Euclid3) :
    radialPotential F R₀ R =
      ∫ t in (0 : ℝ)..1, (F (R₀ + t • (R - R₀))).toEuclideanLin (R - R₀) := by rfl

@[simp]
theorem radialPotential_self (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (R₀ : Euclid3) :
    radialPotential F R₀ R₀ = 0 := by
  simp [radialPotential_def]

/-- Sufficiency of closed-loop triangle additivity: if `F` is continuous and satisfies local
triangle additivity `radialPotential F R₀ Q = radialPotential F R₀ R + segmentTensorIntegral F R Q`
for `Q` near `R`, then `radialPotential F R₀` has Fréchet derivative
`Matrix.toEuclideanCLM (F R)` at `R`. -/
theorem hasFDerivAt_radialPotential
    {F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hF : Continuous F) {R₀ R : Euclid3}
    (htri : ∀ᶠ Q in 𝓝 R,
      radialPotential F R₀ Q = radialPotential F R₀ R + segmentTensorIntegral F R Q) :
    HasFDerivAt (radialPotential F R₀) (Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) R := by
  have hcontCLM : Continuous (fun X ↦ Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (F X)) :=
    Matrix.continuous_toEuclideanCLM.comp hF
  have hFL : ContinuousAt (fun X ↦ Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (F X)) R :=
    hcontCLM.continuousAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  rw [Metric.continuousAt_iff] at hFL
  obtain ⟨δ, hδ, hbd⟩ := hFL ε hε
  have hshift : Tendsto (fun h : Euclid3 ↦ R + h) (𝓝 0) (𝓝 R) := by
    have hc : ContinuousAt (fun h : Euclid3 ↦ R + h) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have htend : Tendsto (fun h : Euclid3 ↦ R + h) (𝓝 0) (𝓝 (R + 0)) := hc.tendsto
    rwa [add_zero] at htend
  filter_upwards [hshift.eventually htri, Metric.ball_mem_nhds (0 : Euclid3) hδ] with h hh hball
  rw [hh, add_sub_cancel_left]
  have hconst : (Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) h =
      ∫ _t in (0 : ℝ)..1, (Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) h := by
    simp
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (F (R + t • h)).toEuclideanLin h) volume 0 1 := by
    have hc : Continuous (fun t : ℝ ↦
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (F (R + t • h))) h) :=
      ((hcontCLM.comp (continuous_const.add
        (continuous_id.smul continuous_const))).clm_apply continuous_const)
    simpa [Matrix.toEuclideanCLM_apply] using hc.intervalIntegrable 0 1
  have hdiff_eq :
      segmentTensorIntegral F R (R + h) - (Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) h =
        ∫ t in (0 : ℝ)..1,
          ((Matrix.toEuclideanCLM (𝕜 := ℝ) (F (R + t • h)) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) h) := by
    simp only [segmentTensorIntegral, add_sub_cancel_left]
    conv_lhs => rhs; rw [hconst]
    rw [← intervalIntegral.integral_sub hint1 intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [sub_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
  rw [hdiff_eq]
  have hnorm_le : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (F (R + t • h)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) h‖ ≤ ε * ‖h‖ := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht
    have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have hdist : dist (R + t • h) R < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hh_lt : ‖h‖ < δ := by simpa [dist_zero_right] using hball
      calc |t| * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht_abs (norm_nonneg h)
        _ = ‖h‖ := one_mul _
        _ < δ := hh_lt
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (F (R + t • h)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hbd hdist).le
    calc ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (F (R + t • h)) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) h‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (F (R + t • h)) -
            Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg h)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le

/-- Under the hypotheses of `hasFDerivAt_radialPotential`, the reconstructed deformation has
deformation gradient `Matrix.deformationMatrix (radialPotential F R₀) R = F R`. -/
theorem deformationMatrix_radialPotential
    {F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} (hF : Continuous F) {R₀ R : Euclid3}
    (htri : ∀ᶠ Q in 𝓝 R,
      radialPotential F R₀ Q = radialPotential F R₀ R + segmentTensorIntegral F R Q) :
    Matrix.deformationMatrix (radialPotential F R₀) R = F R :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt (hasFDerivAt_radialPotential hF htri)

end GlobalCompatibility

/-! ### Three-Dimensional Vector–Tensor Stokes' Theorem on Smooth Surface Patches -/

section VectorTensorStokes

/-- Standard three-dimensional Euclidean cross product on `Euclid3`. -/
def euclidCross (u v : Euclid3) : Euclid3 :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    match i with
    | 0 => u 1 * v 2 - u 2 * v 1
    | 1 => u 2 * v 0 - u 0 * v 2
    | 2 => u 0 * v 1 - u 1 * v 0

/-- Defining formula for `euclidCross`. -/
theorem euclidCross_def (u v : Euclid3) :
    euclidCross u v = WithLp.toLp 2 fun i : Fin 3 ↦
      match i with
      | 0 => u 1 * v 2 - u 2 * v 1
      | 1 => u 2 * v 0 - u 0 * v 2
      | 2 => u 0 * v 1 - u 1 * v 0 := by rfl

/-- Elementary surface normal vector `(∂Φ/∂s) × (∂Φ/∂t)` of a parametrized surface
`Φ : ℝ × ℝ → Euclid3` (`dA = dR̃ × dR̂`). -/
noncomputable def surfaceAreaElement (Φ : ℝ × ℝ → Euclid3) (p : ℝ × ℝ) : Euclid3 :=
  euclidCross (fderiv ℝ Φ p (1, 0)) (fderiv ℝ Φ p (0, 1))

/-- Defining formula for `surfaceAreaElement`. -/
theorem surfaceAreaElement_def (Φ : ℝ × ℝ → Euclid3) (p : ℝ × ℝ) :
    surfaceAreaElement Φ p = euclidCross (fderiv ℝ Φ p (1, 0)) (fderiv ℝ Φ p (0, 1)) := by rfl

/-- Standard unit basis vector `e_k` in `Euclid3`. -/
noncomputable def euclidBasisVec (k : Fin 3) : Euclid3 :=
  EuclideanSpace.single k (1 : ℝ)

/-- Right curl `-(F × ∇₀)` of a differentiable matrix field `F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ`
matching the integrand `r(R) ∘ ∇₀ × ∇₀` in `PB_Cikk_en.tex` `\eqref{eq:Stokes}`:
`-((tensorCurlRight F R) · (u × v))_i = (∂_u F · v - ∂_v F · u)_i`. -/
noncomputable def tensorCurlRight (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (R : Euclid3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i m ↦
    match m with
    | 0 => fderiv ℝ (fun X ↦ F X i 1) R (euclidBasisVec 2) -
             fderiv ℝ (fun X ↦ F X i 2) R (euclidBasisVec 1)
    | 1 => fderiv ℝ (fun X ↦ F X i 2) R (euclidBasisVec 0) -
             fderiv ℝ (fun X ↦ F X i 0) R (euclidBasisVec 2)
    | 2 => fderiv ℝ (fun X ↦ F X i 0) R (euclidBasisVec 1) -
             fderiv ℝ (fun X ↦ F X i 1) R (euclidBasisVec 0)

/-- Defining formula for `tensorCurlRight`. -/
theorem tensorCurlRight_def (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (R : Euclid3) :
    tensorCurlRight F R = Matrix.of fun i m ↦
      match m with
      | 0 => fderiv ℝ (fun X ↦ F X i 1) R (euclidBasisVec 2) -
               fderiv ℝ (fun X ↦ F X i 2) R (euclidBasisVec 1)
      | 1 => fderiv ℝ (fun X ↦ F X i 2) R (euclidBasisVec 0) -
               fderiv ℝ (fun X ↦ F X i 0) R (euclidBasisVec 2)
      | 2 => fderiv ℝ (fun X ↦ F X i 0) R (euclidBasisVec 1) -
               fderiv ℝ (fun X ↦ F X i 1) R (euclidBasisVec 0) := by rfl

private lemma fderiv_decomp_euclid3 (g : Euclid3 → ℝ) (R u : Euclid3) :
    fderiv ℝ g R u = ∑ k : Fin 3, u k * fderiv ℝ g R (euclidBasisVec k) := by
  have hu : u = ∑ k : Fin 3, u k • euclidBasisVec k := by
    ext k
    simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclidBasisVec]
    fin_cases k <;> simp
  conv_lhs => rw [hu]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Algebraic curl–cross-product identity: contracting `-(tensorCurlRight F R)` with `u × v`
produces the alternating directional-derivative form `(∂_u F) · v - (∂_v F) · u`. -/
theorem neg_tensorCurlRight_mul_euclidCross
    (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (R u v : Euclid3) (i : Fin 3) :
    (-((tensorCurlRight F R).toEuclideanLin (euclidCross u v))) i =
      (∑ j : Fin 3, fderiv ℝ (fun X ↦ F X i j) R u * v j) -
        (∑ j : Fin 3, fderiv ℝ (fun X ↦ F X i j) R v * u j) := by
  rw [PiLp.neg_apply, ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
  have hdu (j : Fin 3) := fderiv_decomp_euclid3 (fun X ↦ F X i j) R u
  have hdv (j : Fin 3) := fderiv_decomp_euclid3 (fun X ↦ F X i j) R v
  simp only [Fin.sum_univ_three, tensorCurlRight_def, Matrix.of_apply, euclidCross_def,
    WithLp.ofLp_toLp, hdu, hdv]
  ring

/-- Counterclockwise boundary line integral `∮_(∂[a,b]×[c,d]) F(Φ(p)) · dΦ` of a matrix field `F`
around the boundary of a parametrized surface patch `Φ : ℝ × ℝ → Euclid3`. -/
noncomputable def surfaceBoundaryIntegral (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ : ℝ × ℝ → Euclid3) (a b c d : ℝ) : Euclid3 :=
  (∫ s in a..b, (F (Φ (s, c))).toEuclideanLin (fderiv ℝ Φ (s, c) (1, 0))) +
    (∫ t in c..d, (F (Φ (b, t))).toEuclideanLin (fderiv ℝ Φ (b, t) (0, 1))) -
    (∫ s in a..b, (F (Φ (s, d))).toEuclideanLin (fderiv ℝ Φ (s, d) (1, 0))) -
    (∫ t in c..d, (F (Φ (a, t))).toEuclideanLin (fderiv ℝ Φ (a, t) (0, 1)))

/-- Defining formula for `surfaceBoundaryIntegral`. -/
theorem surfaceBoundaryIntegral_def (F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ)
    (Φ : ℝ × ℝ → Euclid3) (a b c d : ℝ) :
    surfaceBoundaryIntegral F Φ a b c d =
      (∫ s in a..b, (F (Φ (s, c))).toEuclideanLin (fderiv ℝ Φ (s, c) (1, 0))) +
        (∫ t in c..d, (F (Φ (b, t))).toEuclideanLin (fderiv ℝ Φ (b, t) (0, 1))) -
        (∫ s in a..b, (F (Φ (s, d))).toEuclideanLin (fderiv ℝ Φ (s, d) (1, 0))) -
        (∫ t in c..d, (F (Φ (a, t))).toEuclideanLin (fderiv ℝ Φ (a, t) (0, 1))) := by rfl

private lemma eval_intervalIntegral_euclid3 {g : ℝ → Euclid3} {α β : ℝ}
    (hg : Continuous g) (i : Fin 3) :
    (∫ s in α..β, g s) i = ∫ s in α..β, g s i := by
  let proj : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj i
  simpa [proj] using
    (proj.intervalIntegral_comp_comm (hg.intervalIntegrable (μ := volume) α β)).symm

/-- **Three-Dimensional Vector–Tensor Stokes' Theorem** (`PB_Cikk_en.tex`, `\eqref{eq:Stokes}`):
for any entrywise `C¹` matrix field `F` on `ℝ³` and any `C¹` surface patch `Φ : ℝ × ℝ → Euclid3`,
`∮_(L) F(R) · dR = - ∬_(A) (tensorCurlRight F) · dA`. -/
theorem stokes_tensorCurlRight {F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    {Φ : ℝ × ℝ → Euclid3} (hF : ∀ i j, ContDiff ℝ 1 (fun X ↦ F X i j))
    (hΦ : ContDiff ℝ 1 Φ) (a b c d : ℝ) :
    surfaceBoundaryIntegral F Φ a b c d =
      -∫ s in a..b, ∫ t in c..d,
        (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t)) := by
  ext i
  let u : ℝ × ℝ → Euclid3 := fun p ↦ WithLp.toLp 2 fun j ↦ F (Φ p) i j
  have hu : ContDiff ℝ 1 u := (contDiff_piLp 2).mpr fun j ↦ (hF i j).comp hΦ
  have hgreen := TauCeti.rectCirc_inner_fderiv hu hΦ a b c d
  have hinner_lhs (p : ℝ × ℝ) (w : ℝ × ℝ) :
      inner ℝ (u p) (fderiv ℝ Φ p w) = ((F (Φ p)).toEuclideanLin (fderiv ℝ Φ p w)) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← Matrix.toEuclideanCLM_apply,
      Matrix.toEuclideanCLM_apply_apply]
    simp only [dotProduct, u]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hdu_apply (p : ℝ × ℝ) (w : ℝ × ℝ) (j : Fin 3) :
      (fderiv ℝ u p w) j = fderiv ℝ (fun X ↦ F X i j) (Φ p) (fderiv ℝ Φ p w) := by
    have hdiff_u : DifferentiableAt ℝ u p := hu.differentiable one_ne_zero p
    rw [← hdiff_u.fderiv_piLp_apply j w]
    have hcomp : (fun q : ℝ × ℝ ↦ u q j) = (fun X ↦ F X i j) ∘ Φ := by rfl
    rw [hcomp, fderiv_comp p ((hF i j).differentiable one_ne_zero (Φ p))
      (hΦ.differentiable one_ne_zero p), ContinuousLinearMap.comp_apply]
  have hinner_rhs (s t : ℝ) :
      inner ℝ (fderiv ℝ u (s, t) (1, 0)) (fderiv ℝ Φ (s, t) (0, 1)) -
        inner ℝ (fderiv ℝ u (s, t) (0, 1)) (fderiv ℝ Φ (s, t) (1, 0)) =
      (-((tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t)))) i := by
    rw [surfaceAreaElement_def, neg_tensorCurlRight_mul_euclidCross]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hdu_apply]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hcontF : Continuous F :=
    continuous_matrix fun r m ↦ (hF r m).continuous
  have hcont_bd1 : Continuous (fun p : ℝ × ℝ ↦
      (F (Φ p)).toEuclideanLin (fderiv ℝ Φ p (1, 0))) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (F (Φ p))) (fderiv ℝ Φ p (1, 0))) :=
      (Matrix.continuous_toEuclideanCLM.comp (hcontF.comp hΦ.continuous)).clm_apply
        ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    simpa [Matrix.toEuclideanCLM_apply] using hc
  have hcont_bd2 : Continuous (fun p : ℝ × ℝ ↦
      (F (Φ p)).toEuclideanLin (fderiv ℝ Φ p (0, 1))) := by
    have hc : Continuous (fun p : ℝ × ℝ ↦
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (F (Φ p))) (fderiv ℝ Φ p (0, 1))) :=
      (Matrix.continuous_toEuclideanCLM.comp (hcontF.comp hΦ.continuous)).clm_apply
        ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    simpa [Matrix.toEuclideanCLM_apply] using hc
  have hlhs : (surfaceBoundaryIntegral F Φ a b c d) i =
      TauCeti.rectCirc (fun p ↦ inner ℝ (u p) (fderiv ℝ Φ p (1, 0)))
        (fun p ↦ inner ℝ (u p) (fderiv ℝ Φ p (0, 1))) a b c d := by
    simp only [surfaceBoundaryIntegral_def, TauCeti.rectCirc_def, PiLp.sub_apply, PiLp.add_apply,
      hinner_lhs]
    have h1 := eval_intervalIntegral_euclid3 (α := a) (β := b)
      (g := fun s ↦ (F (Φ (s, c))).toEuclideanLin (fderiv ℝ Φ (s, c) (1, 0)))
      (hcont_bd1.comp (continuous_id.prodMk continuous_const)) i
    have h2 := eval_intervalIntegral_euclid3 (α := c) (β := d)
      (g := fun t ↦ (F (Φ (b, t))).toEuclideanLin (fderiv ℝ Φ (b, t) (0, 1)))
      (hcont_bd2.comp (continuous_const.prodMk continuous_id)) i
    have h3 := eval_intervalIntegral_euclid3 (α := a) (β := b)
      (g := fun s ↦ (F (Φ (s, d))).toEuclideanLin (fderiv ℝ Φ (s, d) (1, 0)))
      (hcont_bd1.comp (continuous_id.prodMk continuous_const)) i
    have h4 := eval_intervalIntegral_euclid3 (α := c) (β := d)
      (g := fun t ↦ (F (Φ (a, t))).toEuclideanLin (fderiv ℝ Φ (a, t) (0, 1)))
      (hcont_bd2.comp (continuous_const.prodMk continuous_id)) i
    dsimp only at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  have hcont_curl : Continuous (fun p : ℝ × ℝ ↦
      (tensorCurlRight F (Φ p)).toEuclideanLin (surfaceAreaElement Φ p)) := by
    have hcurl_cont : Continuous (fun X ↦ tensorCurlRight F X) := by
      refine continuous_matrix fun r m ↦ ?_
      fin_cases m <;> simp only [tensorCurlRight_def, Matrix.of_apply]
      · exact (((hF r 1).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
          (((hF r 2).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      · exact (((hF r 2).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
          (((hF r 0).continuous_fderiv one_ne_zero).clm_apply continuous_const)
      · exact (((hF r 0).continuous_fderiv one_ne_zero).clm_apply continuous_const).sub
          (((hF r 1).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hdΦ1 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ Φ p (1, 0)) :=
      (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdΦ2 : Continuous (fun p : ℝ × ℝ ↦ fderiv ℝ Φ p (0, 1)) :=
      (hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have harea_cont : Continuous (surfaceAreaElement Φ) := by
      have hdiff_area : ContDiff ℝ 0 (surfaceAreaElement Φ) := by
        refine (contDiff_piLp 2).mpr fun k ↦ ?_
        fin_cases k <;> simp only [surfaceAreaElement_def, euclidCross_def, WithLp.ofLp_toLp,
          contDiff_zero]
        · exact ((EuclideanSpace.proj 1 |>.continuous.comp hdΦ1).mul
            (EuclideanSpace.proj 2 |>.continuous.comp hdΦ2)).sub
            ((EuclideanSpace.proj 2 |>.continuous.comp hdΦ1).mul
              (EuclideanSpace.proj 1 |>.continuous.comp hdΦ2))
        · exact ((EuclideanSpace.proj 2 |>.continuous.comp hdΦ1).mul
            (EuclideanSpace.proj 0 |>.continuous.comp hdΦ2)).sub
            ((EuclideanSpace.proj 0 |>.continuous.comp hdΦ1).mul
              (EuclideanSpace.proj 2 |>.continuous.comp hdΦ2))
        · exact ((EuclideanSpace.proj 0 |>.continuous.comp hdΦ1).mul
            (EuclideanSpace.proj 1 |>.continuous.comp hdΦ2)).sub
            ((EuclideanSpace.proj 1 |>.continuous.comp hdΦ1).mul
              (EuclideanSpace.proj 0 |>.continuous.comp hdΦ2))
      exact hdiff_area.continuous
    have hc : Continuous (fun p : ℝ × ℝ ↦
        (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (tensorCurlRight F (Φ p)))
          (surfaceAreaElement Φ p)) :=
      (Matrix.continuous_toEuclideanCLM.comp (hcurl_cont.comp hΦ.continuous)).clm_apply harea_cont
    simpa [Matrix.toEuclideanCLM_apply] using hc
  have houter_cont : Continuous (fun s : ℝ ↦ ∫ t in c..d,
      (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_curl c d
  rw [hlhs, hgreen]
  simp_rw [hinner_rhs, PiLp.neg_apply, intervalIntegral.integral_neg]
  change -∫ x in a..b, ∫ y in c..d,
      ((tensorCurlRight F (Φ (x, y))).toEuclideanLin (surfaceAreaElement Φ (x, y))) i =
    -((∫ s in a..b, ∫ t in c..d,
        (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t))) i)
  rw [eval_intervalIntegral_euclid3 houter_cont i]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  exact (eval_intervalIntegral_euclid3
    (g := fun t ↦ (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t)))
    (hcont_curl.comp (continuous_const.prodMk continuous_id)) i).symm

/-- Symmetry of second partial derivatives implies that the right curl of the deformation gradient
`r(R) ∘ ∇₀ × ∇₀` vanishes identically at every point for any `C²` deformation `r`. -/
theorem tensorCurlRight_deformationMatrix_eq_zero {r : Euclid3 → Euclid3}
    (hr : ContDiff ℝ 2 r) (R : Euclid3) :
    tensorCurlRight (Matrix.deformationMatrix r) R = 0 := by
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have hentry (i j : Fin 3) (X : Euclid3) :
      Matrix.deformationMatrix r X i j = fderiv ℝ (fun Y ↦ r Y i) X (euclidBasisVec j) := by
    have hdiff : DifferentiableAt ℝ r X := hr1.differentiable one_ne_zero X
    rw [hdiff.fderiv_piLp_apply i (euclidBasisVec j), ← Matrix.deformationMatrix_mulVec,
      ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simp only [Fin.sum_univ_three, euclidBasisVec]
    fin_cases j <;> simp
  have hsymm (i j k : Fin 3) :
      fderiv ℝ (fun X ↦ Matrix.deformationMatrix r X i j) R (euclidBasisVec k) =
        fderiv ℝ (fun X ↦ Matrix.deformationMatrix r X i k) R (euclidBasisVec j) := by
    simp_rw [hentry]
    have hri : ContDiff ℝ 2 (fun Y ↦ r Y i) := ((contDiff_piLp 2).mp hr) i
    have hri1 : ContDiff ℝ 1 (fun Y ↦ r Y i) := hri.of_le (by norm_num)
    have hf : ∀ Y, HasFDerivAt (fun Z ↦ r Z i) (fderiv ℝ (fun Z ↦ r Z i) Y) Y := fun Y ↦
      (hri1.differentiable one_ne_zero Y).hasFDerivAt
    have hdr1 : ContDiff ℝ 1 (fderiv ℝ (fun Z ↦ r Z i)) :=
      hri.fderiv_right (m := 1) (by norm_num)
    have hx : HasFDerivAt (fderiv ℝ (fun Z ↦ r Z i))
        (fderiv ℝ (fderiv ℝ (fun Z ↦ r Z i)) R) R :=
      (hdr1.differentiable one_ne_zero R).hasFDerivAt
    have hcomm := second_derivative_symmetric hf hx (euclidBasisVec k) (euclidBasisVec j)
    have happ (u : Euclid3) :
        fderiv ℝ (fun X ↦ fderiv ℝ (fun Y ↦ r Y i) X u) R =
          (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ (fun Y ↦ r Y i)) R) := by
      have hd : DifferentiableAt ℝ (fderiv ℝ (fun Y ↦ r Y i)) R := hx.differentiableAt
      exact ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp R hd.hasFDerivAt).fderiv
    rw [happ (euclidBasisVec j), happ (euclidBasisVec k), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.apply_apply]
    exact hcomm
  ext i m
  fin_cases m <;> simp only [tensorCurlRight_def, Matrix.of_apply, Matrix.zero_apply]
  · rw [hsymm i 1 2, sub_self]
  · rw [hsymm i 2 0, sub_self]
  · rw [hsymm i 0 1, sub_self]

/-- Complete identity `\eqref{eq:Stokes}` (`PB_Cikk_en.tex:99`): for any `C²` deformation `r` and
any `C¹` surface patch `Φ`, both the boundary deformation-gradient integral and the surface
double-curl integral vanish identically. -/
theorem stokes_deformationMatrix_eq_zero {r : Euclid3 → Euclid3} {Φ : ℝ × ℝ → Euclid3}
    (hr : ContDiff ℝ 2 r) (hΦ : ContDiff ℝ 1 Φ) (a b c d : ℝ) :
    surfaceBoundaryIntegral (Matrix.deformationMatrix r) Φ a b c d = 0 ∧
      (-∫ s in a..b, ∫ t in c..d,
        (tensorCurlRight (Matrix.deformationMatrix r) (Φ (s, t))).toEuclideanLin
          (surfaceAreaElement Φ (s, t))) = 0 := by
  have hsurf : (-∫ s in a..b, ∫ t in c..d,
      (tensorCurlRight (Matrix.deformationMatrix r) (Φ (s, t))).toEuclideanLin
        (surfaceAreaElement Φ (s, t))) = 0 := by
    simp [tensorCurlRight_deformationMatrix_eq_zero hr]
  have hr1 : ContDiff ℝ 1 r := hr.of_le (by norm_num)
  have hF1 : ∀ i j, ContDiff ℝ 1 (fun X ↦ Matrix.deformationMatrix r X i j) := by
    intro i j
    have hentry : (fun X ↦ Matrix.deformationMatrix r X i j) =
        fun X ↦ fderiv ℝ (fun Y ↦ r Y i) X (euclidBasisVec j) := by
      funext X
      have hdiff : DifferentiableAt ℝ r X := hr1.differentiable one_ne_zero X
      rw [hdiff.fderiv_piLp_apply i (euclidBasisVec j), ← Matrix.deformationMatrix_mulVec,
        ← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp only [Fin.sum_univ_three, euclidBasisVec]
      fin_cases j <;> simp
    rw [hentry]
    have hri : ContDiff ℝ 2 (fun Y ↦ r Y i) := ((contDiff_piLp 2).mp hr) i
    exact (ContinuousLinearMap.apply ℝ ℝ (euclidBasisVec j)).contDiff.comp
      (hri.fderiv_right (m := 1) (by norm_num))
  rw [stokes_tensorCurlRight hF1 hΦ a b c d, hsurf]
  exact ⟨rfl, rfl⟩

end VectorTensorStokes

/-! ### Star-Convex Poincaré Integrability from Vanishing Tensor Curl -/

section StarConvexPoincare

/-- Bilinear triangular surface patch `(s, t) ↦ R₀ + s • ((1 - t) • (R - R₀) + t • (Q - R₀))`
spanning the triangle with vertices `R₀`, `R`, and `Q`. -/
def radialTrianglePatch (R₀ R Q : Euclid3) (p : ℝ × ℝ) : Euclid3 :=
  R₀ + p.1 • ((1 - p.2) • (R - R₀) + p.2 • (Q - R₀))

/-- Defining formula for `radialTrianglePatch`. -/
theorem radialTrianglePatch_def (R₀ R Q : Euclid3) (p : ℝ × ℝ) :
    radialTrianglePatch R₀ R Q p =
      R₀ + p.1 • ((1 - p.2) • (R - R₀) + p.2 • (Q - R₀)) := by rfl

private lemma hasFDerivAt_radialTrianglePatch (R₀ R Q : Euclid3) (p : ℝ × ℝ) :
    HasFDerivAt (radialTrianglePatch R₀ R Q)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 - p.2) • (R - R₀) + p.2 • (Q - R₀)) +
        p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q - R)) p := by
  have hg1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.2) • (R - R₀))
      (((0 : ℝ × ℝ →L[ℝ] ℝ) - ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (R - R₀)) p :=
    ((hasFDerivAt_const (1 : ℝ) p).sub (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).smul_const
      (R - R₀)
  have hg2 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2 • (Q - R₀))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q - R₀)) p :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const (Q - R₀)
  have hg : HasFDerivAt (fun q : ℝ × ℝ ↦ (1 - q.2) • (R - R₀) + q.2 • (Q - R₀))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q - R)) p := by
    refine (hg1.add hg2).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun w ↦ ?_
    ext i
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, sub_apply, zero_apply,
      ContinuousLinearMap.coe_snd', PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hsmul : HasFDerivAt
      (fun q : ℝ × ℝ ↦ q.1 • ((1 - q.2) • (R - R₀) + q.2 • (Q - R₀)))
      (p.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Q - R) +
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((1 - p.2) • (R - R₀) + p.2 • (Q - R₀))) p :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul hg
  refine ((hasFDerivAt_const R₀ p).add hsmul).congr_fderiv ?_
  rw [zero_add, add_comm]

private lemma contDiff_radialTrianglePatch (R₀ R Q : Euclid3) :
    ContDiff ℝ 1 (radialTrianglePatch R₀ R Q) := by
  refine contDiff_const.add (contDiff_fst.smul ?_)
  exact ((contDiff_const.sub contDiff_snd).smul contDiff_const).add
    (contDiff_snd.smul contDiff_const)

private lemma radialTrianglePatch_mem_of_starConvex {V : Set Euclid3} {R₀ R Q : Euclid3}
    (hstar : StarConvex ℝ R₀ V) (hRV : Convex ℝ V ∨ ∀ t ∈ Icc (0 : ℝ) 1, R + t • (Q - R) ∈ V)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hR : R ∈ V) (hQ : Q ∈ V) :
    radialTrianglePatch R₀ R Q (s, t) ∈ V := by
  have hseg : R + t • (Q - R) ∈ V := by
    rcases hRV with hconv | hsub
    · have hw : (1 - t) • R + t • Q ∈ V :=
        hconv hR hQ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      convert hw using 1
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    · exact hsub t ht
  have hpt : radialTrianglePatch R₀ R Q (s, t) =
      (1 - s) • R₀ + s • (R + t • (Q - R)) := by
    ext i
    simp only [radialTrianglePatch_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul]
    ring
  rw [hpt]
  exact hstar hseg (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

/-- Stokes' theorem on `radialTrianglePatch` implies triangle additivity
`radialPotential F R₀ Q = radialPotential F R₀ R + segmentTensorIntegral F R Q` whenever
`tensorCurlRight F` vanishes on the triangle spanned by `R₀`, `R`, and `Q`. -/
theorem radialPotential_triangle_eq_of_tensorCurlRight_zero
    {F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ i j, ContDiff ℝ 1 (fun X ↦ F X i j))
    {R₀ R Q : Euclid3}
    (hcurl : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      tensorCurlRight F (radialTrianglePatch R₀ R Q (s, t)) = 0) :
    radialPotential F R₀ Q = radialPotential F R₀ R + segmentTensorIntegral F R Q := by
  let Φ := radialTrianglePatch R₀ R Q
  have hstokes := stokes_tensorCurlRight hF (contDiff_radialTrianglePatch R₀ R Q) 0 1 0 1
  have hsurf_zero :
      (-∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
        (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t))) = 0 := by
    rw [neg_eq_zero]
    have houter :
        (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1,
          (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t))) =
          ∫ _s in (0 : ℝ)..1, (0 : Euclid3) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hinner :
          (∫ t in (0 : ℝ)..1,
            (tensorCurlRight F (Φ (s, t))).toEuclideanLin (surfaceAreaElement Φ (s, t))) =
            ∫ _t in (0 : ℝ)..1, (0 : Euclid3) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le zero_le_one] at ht
        simp [Φ, hcurl s hs t ht]
      rw [hinner, intervalIntegral.integral_zero]
    rw [houter, intervalIntegral.integral_zero]
  have hbd_zero : surfaceBoundaryIntegral F Φ 0 1 0 1 = 0 := hstokes.trans hsurf_zero
  have hdf10 (s t : ℝ) : fderiv ℝ Φ (s, t) (1, 0) =
      (1 - t) • (R - R₀) + t • (Q - R₀) := by
    rw [(hasFDerivAt_radialTrianglePatch R₀ R Q (s, t)).fderiv]
    simp
  have hdf01 (s t : ℝ) : fderiv ℝ Φ (s, t) (0, 1) = s • (Q - R) := by
    rw [(hasFDerivAt_radialTrianglePatch R₀ R Q (s, t)).fderiv]
    simp
  have hbot : (∫ s in (0 : ℝ)..1, (F (Φ (s, 0))).toEuclideanLin (fderiv ℝ Φ (s, 0) (1, 0))) =
      radialPotential F R₀ R := by
    rw [radialPotential_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hdf10]
    simp [Φ, radialTrianglePatch_def]
  have htop : (∫ s in (0 : ℝ)..1, (F (Φ (s, 1))).toEuclideanLin (fderiv ℝ Φ (s, 1) (1, 0))) =
      radialPotential F R₀ Q := by
    rw [radialPotential_def]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hdf10]
    simp [Φ, radialTrianglePatch_def]
  have hright : (∫ t in (0 : ℝ)..1, (F (Φ (1, t))).toEuclideanLin (fderiv ℝ Φ (1, t) (0, 1))) =
      segmentTensorIntegral F R Q := by
    rw [segmentTensorIntegral]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hdf01, one_smul]
    have hpt : Φ (1, t) = R + t • (Q - R) := by
      ext i
      simp only [Φ, radialTrianglePatch_def, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      ring
    rw [hpt]
  have hleft : (∫ t in (0 : ℝ)..1, (F (Φ (0, t))).toEuclideanLin (fderiv ℝ Φ (0, t) (0, 1))) =
      0 := by
    have hz : (∫ t in (0 : ℝ)..1, (F (Φ (0, t))).toEuclideanLin (fderiv ℝ Φ (0, t) (0, 1))) =
        ∫ _t in (0 : ℝ)..1, (0 : Euclid3) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hdf01, zero_smul, map_zero]
    rw [hz, intervalIntegral.integral_zero]
  rw [surfaceBoundaryIntegral_def, hbot, hright, htop, hleft, sub_zero, sub_eq_zero] at hbd_zero
  exact hbd_zero.symm

/-- **Poincaré Radial Potential Theorem on Star-Convex Open Domains**: if `V ⊆ ℝ³` is open and
star-convex at `R₀`, and `F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ` is entrywise `C¹` with
`tensorCurlRight F X = 0` for all `X ∈ V`, then at every `R ∈ V` the radial line-integral potential
`radialPotential F R₀` has Fréchet derivative `Matrix.toEuclideanCLM (F R)`. -/
theorem hasFDerivAt_radialPotential_of_starConvex
    {V : Set Euclid3} (hopen : IsOpen V) {R₀ : Euclid3} (hstar : StarConvex ℝ R₀ V)
    {F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ i j, ContDiff ℝ 1 (fun X ↦ F X i j))
    (hcurl : ∀ X ∈ V, tensorCurlRight F X = 0)
    {R : Euclid3} (hR : R ∈ V) :
    HasFDerivAt (radialPotential F R₀) (Matrix.toEuclideanCLM (𝕜 := ℝ) (F R)) R := by
  have hcontF : Continuous F := continuous_matrix fun i j ↦ (hF i j).continuous
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen R hR
  refine hasFDerivAt_radialPotential hcontF ?_
  filter_upwards [Metric.ball_mem_nhds R hδ] with Q hQball
  have hQ : Q ∈ V := hball hQball
  have hseg_sub : ∀ t ∈ Icc (0 : ℝ) 1, R + t • (Q - R) ∈ V := fun t ht ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    have hQR : ‖Q - R‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hQball
    calc t * ‖Q - R‖ ≤ 1 * ‖Q - R‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖Q - R‖ := one_mul _
      _ < δ := hQR
  exact radialPotential_triangle_eq_of_tensorCurlRight_zero hF fun s hs t ht ↦
    hcurl _ (radialTrianglePatch_mem_of_starConvex hstar (Or.inr hseg_sub) hs ht hR hQ)

/-- Global converse of compatibility on star-convex open domains: if `V ⊆ ℝ³` is open and
star-convex at `R₀`, and `F` is entrywise `C¹` with vanishing right curl `tensorCurlRight F = 0` on
`V`, then `r := radialPotential F R₀` satisfies `Matrix.deformationMatrix r R = F R` at every
point `R ∈ V`. -/
theorem deformationMatrix_radialPotential_of_starConvex
    {V : Set Euclid3} (hopen : IsOpen V) {R₀ : Euclid3} (hstar : StarConvex ℝ R₀ V)
    {F : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hF : ∀ i j, ContDiff ℝ 1 (fun X ↦ F X i j))
    (hcurl : ∀ X ∈ V, tensorCurlRight F X = 0)
    {R : Euclid3} (hR : R ∈ V) :
    Matrix.deformationMatrix (radialPotential F R₀) R = F R :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt
    (hasFDerivAt_radialPotential_of_starConvex hopen hstar hF hcurl hR)

end StarConvexPoincare

end Papers.arxiv_2509_10525
