module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Remizov, "A Note on the Legendre
   Transformation", arXiv:2512.22943 (v3), https://arxiv.org/abs/2512.22943v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Geometry.Contact.Contactomorphism
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Contact Geometry of the 1-Jet Space, Legendrian Lifts, and Contact Transformations

Formalization of the 1-jet space `J¹ = ℝ × ℝ × ℝ` with coordinates `(x, y, p)` and canonical
contact form `dy - p dx` bridged to `TauCeti.standardContactForm` (`dz - x dy`) for Alexey
Remizov, *A Note on the Legendre Transformation* (`arXiv:2512.22943v3`), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2512_22943.jetToStd`, `Papers.arxiv_2512_22943.jetContactForm`,
  `Papers.arxiv_2512_22943.jetContactFormOn`,
  `Papers.arxiv_2512_22943.isContactForm_jetContactForm`: 1-jet contact form and open-subset
  restrictions.
- `Papers.arxiv_2512_22943.legendrianLift`, `Papers.arxiv_2512_22943.legendrianLift_comp`,
  `Papers.arxiv_2512_22943.semicubicParabola_lift_eq`, `Papers.arxiv_2512_22943.angleLift`:
  Legendrian 1-graphs, reparametrization invariance, cusp slope continuation, and bounded angle
  lifts.
- `Papers.arxiv_2512_22943.legendreTransformJ1`,
  `Papers.arxiv_2512_22943.mpullback_legendreTransformJ1_jetContactForm`,
  `Papers.arxiv_2512_22943.isContactomorphism_legendreTransformJ1`: the Legendre involution on
  `J¹` and contact-form anti-invariance `P dX - dY = -(p dx - dy)`.
- `Papers.arxiv_2512_22943.isContactomorphism_opens_iff_pde`,
  `Papers.arxiv_2512_22943.isContactomorphism_opens_iff_compatibility_and_quotient`,
  `Papers.arxiv_2512_22943.isContactomorphism_opens_preserves_tangency`,
  `Papers.arxiv_2512_22943.isContactomorphism_opens_iff_preserves_graph_legendrianLift`:
  PDE compatibility and curve-tangency characterizations of local contactomorphisms on `J¹`.

## Source correspondence

- `arXiv:2512.22943v3` (`Legendre.tex`):
  - Section 2.1, Eq. `\eqref{E13}`, Fig. 2 `\label{ris06-4}` & Remark 1 (lines 140–185):
    `legendrianLift`, `legendrianLift_horizontal`, `legendrianLift_swap_vertical`,
    `tendsto_legendrianLift_of_slope_limit`, `semicubicParabola_lift_eq`, `legendrianLift_comp`,
    `angleLift`.
  - Section 2.2, Eq. `\eqref{E14}` & Lemma 1(3) on `J¹` (lines 188–194, 259–260, 411–415):
    `legendreTransformJ1`, `legendreTransformJ1_involutive`,
    `mpullback_legendreTransformJ1_jetContactForm`, `isContactomorphism_legendreTransformJ1`.
  - Section 3, curve-tangency definition & Eq. `\eqref{APP5-000}`–`\eqref{APP5-7}` (lines 522–551):
    `planarCurvesTangentAt`, `isContactomorphism_opens_maps_legendrianLift`,
    `isContactomorphism_opens_preserves_tangency`,
    `isContactomorphism_opens_iff_preserves_graph_legendrianLift`,
    `isContactomorphism_opens_iff_pde`, `isContactomorphism_opens_pde_compatibility`,
    `isContactomorphism_opens_iff_compatibility_and_quotient`,
    `isContactomorphism_opens_H_unique`, `legendreTransformJ1_pde_compatibility`.

## Formalization Notes

None in these subsections.
-/

public section

noncomputable section

open Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2512_22943

/-! ### 1-Jet Space `J¹ = ℝ × ℝ × ℝ` and Contact Form `dy - p dx` -/

private def jetToStdCLE : (ℝ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℝ) where
  toFun q := (q.2.2, q.1, q.2.1)
  invFun r := (r.2.1, r.2.2, r.1)
  left_inv q := by rcases q with ⟨x, y, p⟩; rfl
  right_inv r := by rcases r with ⟨p, x, y⟩; rfl
  map_add' q₁ q₂ := by rcases q₁ with ⟨x₁, y₁, p₁⟩; rcases q₂ with ⟨x₂, y₂, p₂⟩; rfl
  map_smul' c q := by rcases q with ⟨x, y, p⟩; rfl
  continuous_toFun := continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
  continuous_invFun := continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)

/-- Diffeomorphism `(x, y, p) ↦ (p, x, y)` identifying `J¹` with `TauCeti.standardContactForm`. -/
def jetToStd : (ℝ × ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ × ℝ) := jetToStdCLE.toDiffeomorph

/-- Explicit coordinate formula for `jetToStd`. -/
theorem jetToStd_def : ⇑jetToStd = fun q : ℝ × ℝ × ℝ ↦ (q.2.2, q.1, q.2.1) := by rfl

/-- Evaluation of `jetToStd` at `(x, y, p)`. -/
@[simp, grind =]
theorem jetToStd_apply (q : ℝ × ℝ × ℝ) : jetToStd q = (q.2.2, q.1, q.2.1) := by rfl

/-- Evaluation of `jetToStd.symm` at `(p, x, y)`. -/
@[simp, grind =]
theorem jetToStd_symm_apply (r : ℝ × ℝ × ℝ) : jetToStd.symm r = (r.2.1, r.2.2, r.1) := by rfl

/-- Differential of `jetToStd` at any point `q`. -/
theorem mfderiv_jetToStd (q : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) jetToStd q v =
      ((v.2.2, v.1, v.2.1) : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (jetToStd q)) := by
  have hfun : (jetToStd : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) = jetToStdCLE := rfl
  rw [hfun, jetToStdCLE.mfderiv_eq]; rfl

/-- Canonical contact 1-form `dy - p dx` on `J¹ = ℝ × ℝ × ℝ`. -/
def jetContactForm : TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ℝ 1 :=
  TauCeti.SmoothForm.mpullback jetToStd jetToStd.contMDiff TauCeti.standardContactForm

/-- Unapplied definition of `jetContactForm`. -/
theorem jetContactForm_def :
    jetContactForm = TauCeti.SmoothForm.mpullback
      jetToStd jetToStd.contMDiff TauCeti.standardContactForm := by rfl

/-- Evaluation of `jetContactForm` on a tangent vector `v` at `(x, y, p)` gives `dy - p dx`. -/
@[simp]
theorem jetContactForm_apply (q : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    jetContactForm.1 q ![v] = v.2.1 - q.2.2 * v.1 := by
  rw [jetContactForm_def, TauCeti.SmoothForm.mpullback_apply]
  have hv : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) jetToStd q (![v] i)) =
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) jetToStd q v] := by
    ext i; fin_cases i; rfl
  rw [hv, TauCeti.standardContactForm_apply, mfderiv_jetToStd, jetToStd_apply]

/-- `jetContactForm` is a contact form on `ℝ × ℝ × ℝ`. -/
theorem isContactForm_jetContactForm : jetContactForm.IsContactForm :=
  (jetToStd.isContactForm_mpullback_iff TauCeti.standardContactForm).mpr
    TauCeti.isContactForm_standardContactForm

/-- A tangent vector `v` at `(x, y, p)` lies in `ker (dy - p dx)` iff `v.2.1 = p * v.1`. -/
theorem mem_kerDistribution_jetContactForm {q : ℝ × ℝ × ℝ}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q} :
    v ∈ jetContactForm.kerDistribution q ↔ v.2.1 = q.2.2 * v.1 := by
  rw [TauCeti.SmoothForm.mem_kerDistribution, jetContactForm_apply, sub_eq_zero]

/-- Restriction of `jetContactForm` to an open subset `U ⊆ ℝ × ℝ × ℝ`. -/
def jetContactFormOn (U : Opens (ℝ × ℝ × ℝ)) :
    TauCeti.SmoothForm 𝓘(ℝ, ℝ × ℝ × ℝ) U ℝ 1 :=
  TauCeti.SmoothForm.mpullback (Subtype.val : U → ℝ × ℝ × ℝ) contMDiff_subtype_val jetContactForm

/-- Unapplied definition of `jetContactFormOn`. -/
theorem jetContactFormOn_def (U : Opens (ℝ × ℝ × ℝ)) :
    jetContactFormOn U = TauCeti.SmoothForm.mpullback
      (Subtype.val : U → ℝ × ℝ × ℝ) contMDiff_subtype_val jetContactForm := by rfl

/-- Evaluation of `jetContactFormOn U` on a tangent vector `v` at `q : U`. -/
@[simp]
theorem jetContactFormOn_apply (U : Opens (ℝ × ℝ × ℝ)) (q : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    (jetContactFormOn U).1 q ![v] = v.2.1 - q.1.2.2 * v.1 := by
  rw [jetContactFormOn_def, TauCeti.SmoothForm.mpullback_apply]
  have hv : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Subtype.val : U → ℝ × ℝ × ℝ) q (![v] i)) =
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Subtype.val : U → ℝ × ℝ × ℝ) q v] := by
    ext i; fin_cases i; rfl
  rw [hv, TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    jetContactForm_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

/-- `jetContactFormOn U` is a contact form on every open subset `U ⊆ ℝ × ℝ × ℝ`. -/
theorem isContactForm_jetContactFormOn (U : Opens (ℝ × ℝ × ℝ)) :
    (jetContactFormOn U).IsContactForm :=
  isContactForm_jetContactForm.mpullback (Subtype.val : U → ℝ × ℝ × ℝ) contMDiff_subtype_val
    fun x ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) x).bijective

/-- A tangent vector `v` at `q : U` lies in `ker (jetContactFormOn U)` iff
`v.2.1 = q.1.2.2 * v.1`. -/
theorem mem_kerDistribution_jetContactFormOn {U : Opens (ℝ × ℝ × ℝ)} {q : U}
    {v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q} :
    v ∈ (jetContactFormOn U).kerDistribution q ↔ v.2.1 = q.1.2.2 * v.1 := by
  rw [TauCeti.SmoothForm.mem_kerDistribution, jetContactFormOn_apply, sub_eq_zero]

/-! ### Section 2.1: Legendrian Lift and Angle Lift of Planar Curves -/

/-- The Legendrian lift (`1`-graph) of a planar curve `t ↦ (φ t, ψ t)` into `J¹ = ℝ × ℝ × ℝ`. -/
def legendrianLift (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ := (φ t, ψ t, deriv ψ t / deriv φ t)

/-- Unapplied definition of `legendrianLift`. -/
theorem legendrianLift_def (φ ψ : ℝ → ℝ) :
    legendrianLift φ ψ = fun t ↦ (φ t, ψ t, deriv ψ t / deriv φ t) := by rfl

/-- Evaluation of `legendrianLift` at parameter `t`. -/
theorem legendrianLift_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    legendrianLift φ ψ t = (φ t, ψ t, deriv ψ t / deriv φ t) := by rfl

/-- First (`x`) coordinate of `legendrianLift`. -/
@[simp, grind =]
theorem legendrianLift_fst (φ ψ : ℝ → ℝ) (t : ℝ) : (legendrianLift φ ψ t).1 = φ t := by rfl

/-- Second (`y`) coordinate of `legendrianLift`. -/
@[simp, grind =]
theorem legendrianLift_snd_fst (φ ψ : ℝ → ℝ) (t : ℝ) :
    (legendrianLift φ ψ t).2.1 = ψ t := by rfl

/-- Third (`p`) coordinate of `legendrianLift`. -/
@[simp, grind =]
theorem legendrianLift_snd_snd (φ ψ : ℝ → ℝ) (t : ℝ) :
    (legendrianLift φ ψ t).2.2 = deriv ψ t / deriv φ t := by rfl

/-- A curve `γ : ℝ → ℝ × ℝ × ℝ` differentiable at `t` is horizontal iff `y'(t) = p(t) * x'(t)`. -/
theorem deriv_mem_kerDistribution_jetContactForm_iff {γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) :
    (deriv γ t : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) ∈
        jetContactForm.kerDistribution (γ t) ↔
      deriv (fun s ↦ (γ s).2.1) t = (γ t).2.2 * deriv (fun s ↦ (γ s).1) t := by
  have hx : deriv (fun s ↦ (γ s).1) t = (deriv γ t).1 :=
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp t hγ.hasFDerivAt).hasDerivAt.deriv
  have hy : deriv (fun s ↦ (γ s).2.1) t = (deriv γ t).2.1 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp t hγ.hasFDerivAt).hasDerivAt.deriv
  rw [mem_kerDistribution_jetContactForm, hx, hy]; rfl

/-- Where `φ, ψ` are `C²` and `φ'(t) ≠ 0`, `legendrianLift φ ψ` is tangent to
`ker (dy - p dx)`. -/
theorem legendrianLift_horizontal {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) (hψ : ContDiffAt ℝ 2 ψ t) (hφ' : deriv φ t ≠ 0) :
    (deriv (legendrianLift φ ψ) t :
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (legendrianLift φ ψ t)) ∈
      jetContactForm.kerDistribution (legendrianLift φ ψ t) := by
  have hdφ' : DifferentiableAt ℝ (deriv φ) t :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdψ' : DifferentiableAt ℝ (deriv ψ) t :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff : DifferentiableAt ℝ (legendrianLift φ ψ) t :=
    (hφ.differentiableAt (by norm_num)).prodMk
      ((hψ.differentiableAt (by norm_num)).prodMk (hdψ'.div hdφ' hφ'))
  rw [deriv_mem_kerDistribution_jetContactForm_iff hdiff]
  exact (div_mul_cancel₀ _ hφ').symm

private lemma legendrianLift_eq_zero_of_deriv_snd_eq_zero {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : deriv φ t = 0) :
    legendrianLift ψ φ t = (ψ t, φ t, 0) := by
  simp [legendrianLift_apply, hφ]

/-- At a regular vertical tangent (`φ'(t) = 0`, `ψ'(t) ≠ 0`), swapping axes yields the horizontal
1-jet `(ψ t, φ t, 0)` with nonvanishing planar derivative `(ψ'(t), 0) ≠ (0, 0)`. -/
theorem legendrianLift_swap_vertical {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hψ : DifferentiableAt ℝ ψ t)
    (hφ' : deriv φ t = 0) (hψ' : deriv ψ t ≠ 0) :
    legendrianLift ψ φ t = (ψ t, φ t, 0) ∧
      HasDerivAt (fun s ↦ (ψ s, φ s)) (deriv ψ t, 0) t ∧
      (deriv ψ t, (0 : ℝ)) ≠ (0, 0) := by
  have hφ0 : HasDerivAt φ 0 t := hφ' ▸ hφ.hasDerivAt
  exact ⟨legendrianLift_eq_zero_of_deriv_snd_eq_zero hφ',
    hψ.hasDerivAt.prodMk hφ0,
    fun h ↦ hψ' (Prod.mk.inj h).1⟩

/-- Under `C²` regularity with `φ'(t) = 0` and `ψ'(t) ≠ 0`, the swapped lift is horizontal. -/
theorem legendrianLift_swap_vertical_horizontal {φ ψ : ℝ → ℝ} {t : ℝ}
    (hφ : ContDiffAt ℝ 2 φ t) (hψ : ContDiffAt ℝ 2 ψ t)
    (hφ' : deriv φ t = 0) (hψ' : deriv ψ t ≠ 0) :
    legendrianLift ψ φ t = (ψ t, φ t, 0) ∧
      (deriv (legendrianLift ψ φ) t :
          TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (legendrianLift ψ φ t)) ∈
        jetContactForm.kerDistribution (legendrianLift ψ φ t) :=
  ⟨legendrianLift_eq_zero_of_deriv_snd_eq_zero hφ', legendrianLift_horizontal hψ hφ hψ'⟩

/-- Slope-limit continuation: if `φ, ψ` are continuous at `t₀` and `ψ'/φ' → p₀`, then
`legendrianLift φ ψ → (φ t₀, ψ t₀, p₀)` along `𝓝[≠] t₀`. -/
theorem tendsto_legendrianLift_of_slope_limit {φ ψ : ℝ → ℝ} {t₀ p₀ : ℝ}
    (hφ : ContinuousAt φ t₀) (hψ : ContinuousAt ψ t₀)
    (hslope : Tendsto (fun t ↦ deriv ψ t / deriv φ t) (𝓝[≠] t₀) (𝓝 p₀)) :
    Tendsto (legendrianLift φ ψ) (𝓝[≠] t₀) (𝓝 (φ t₀, ψ t₀, p₀)) :=
  (hφ.mono_left nhdsWithin_le_nhds).prodMk_nhds
    ((hψ.mono_left nhdsWithin_le_nhds).prodMk_nhds hslope)

/-- Semicubic parabola `(t², t³)`: `legendrianLift` equals `(t², t³, 3t/2)` for `t ≠ 0` and
converges to `(0, 0, 0)` as `t → 0` (`t ≠ 0`). -/
theorem semicubicParabola_lift_eq :
    (∀ t : ℝ, t ≠ 0 →
      legendrianLift (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ s ^ 3) t =
        (t ^ 2, t ^ 3, (3 / 2 : ℝ) * t)) ∧
      Tendsto (legendrianLift (fun s : ℝ ↦ s ^ 2) (fun s : ℝ ↦ s ^ 3))
        (𝓝[≠] 0) (𝓝 (0, 0, 0)) := by
  have hd2 (t : ℝ) : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by simp
  have hd3 (t : ℝ) : deriv (fun s : ℝ ↦ s ^ 3) t = 3 * t ^ 2 := by simp
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [legendrianLift_apply, hd2, hd3]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    field_simp
  · have h0 : ContinuousAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t) 0 :=
      continuousAt_const.mul continuousAt_id
    have hcont : Tendsto (fun t : ℝ ↦ (3 / 2 : ℝ) * t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
    have hslope : Tendsto (fun t : ℝ ↦ deriv (fun s : ℝ ↦ s ^ 3) t /
        deriv (fun s : ℝ ↦ s ^ 2) t) (𝓝[≠] 0) (𝓝 0) := by
      refine hcont.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [hd2, hd3]; field_simp
    simpa using tendsto_legendrianLift_of_slope_limit
      (continuous_pow 2).continuousAt (continuous_pow 3).continuousAt hslope

/-- The smooth extension `t ↦ (t², t³, 3t/2)` of the semicubic parabola's lift is horizontal
everywhere, including at the cusp `t = 0`. -/
theorem semicubicParabola_extension_horizontal (t : ℝ) :
    (deriv (fun s : ℝ ↦ (s ^ 2, s ^ 3, (3 / 2 : ℝ) * s)) t :
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (t ^ 2, t ^ 3, (3 / 2 : ℝ) * t)) ∈
      jetContactForm.kerDistribution (t ^ 2, t ^ 3, (3 / 2 : ℝ) * t) := by
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ (s ^ 2, s ^ 3, (3 / 2 : ℝ) * s)) t :=
    (differentiableAt_pow 2).prodMk
      ((differentiableAt_pow 3).prodMk (differentiableAt_id.const_mul (3 / 2 : ℝ)))
  rw [deriv_mem_kerDistribution_jetContactForm_iff hd]
  have hx : deriv (fun s : ℝ ↦ s ^ 2) t = 2 * t := by simp
  have hy : deriv (fun s : ℝ ↦ s ^ 3) t = 3 * t ^ 2 := by simp
  change deriv (fun s : ℝ ↦ s ^ 3) t = ((3 / 2 : ℝ) * t) * deriv (fun s : ℝ ↦ s ^ 2) t
  rw [hx, hy]; ring

/-- Reparametrization invariance of the Legendrian lift under a regular parameter change. -/
theorem legendrianLift_comp {φ ψ τ : ℝ → ℝ} {s v : ℝ}
    (hφ : DifferentiableAt ℝ φ (τ s)) (hψ : DifferentiableAt ℝ ψ (τ s))
    (hτ : HasDerivAt τ v s) (hv : v ≠ 0) :
    legendrianLift (φ ∘ τ) (ψ ∘ τ) s = legendrianLift φ ψ (τ s) := by
  have hdφ : deriv (φ ∘ τ) s = deriv φ (τ s) * v := (hφ.hasDerivAt.comp s hτ).deriv
  have hdψ : deriv (ψ ∘ τ) s = deriv ψ (τ s) * v := (hψ.hasDerivAt.comp s hτ).deriv
  rw [legendrianLift_apply, legendrianLift_apply, Function.comp_apply, Function.comp_apply,
    hdφ, hdψ, mul_div_mul_right _ _ hv]

/-- Angle lift `(φ t, ψ t, arctan (ψ'(t) / φ'(t)))` using bounded direction `θ = arctan p`. -/
def angleLift (φ ψ : ℝ → ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (φ t, ψ t, Real.arctan (deriv ψ t / deriv φ t))

/-- Unapplied definition of `angleLift`. -/
theorem angleLift_def (φ ψ : ℝ → ℝ) :
    angleLift φ ψ = fun t ↦ (φ t, ψ t, Real.arctan (deriv ψ t / deriv φ t)) := by rfl

/-- Evaluation of `angleLift` at parameter `t`. -/
theorem angleLift_apply (φ ψ : ℝ → ℝ) (t : ℝ) :
    angleLift φ ψ t = (φ t, ψ t, Real.arctan (deriv ψ t / deriv φ t)) := by rfl

/-- First (`x`) coordinate of `angleLift`. -/
@[simp, grind =]
theorem angleLift_fst (φ ψ : ℝ → ℝ) (t : ℝ) : (angleLift φ ψ t).1 = φ t := by rfl

/-- Second (`y`) coordinate of `angleLift`. -/
@[simp, grind =]
theorem angleLift_snd_fst (φ ψ : ℝ → ℝ) (t : ℝ) : (angleLift φ ψ t).2.1 = ψ t := by rfl

/-- Third (`θ`) coordinate of `angleLift`. -/
@[simp, grind =]
theorem angleLift_snd_snd (φ ψ : ℝ → ℝ) (t : ℝ) :
    (angleLift φ ψ t).2.2 = Real.arctan (deriv ψ t / deriv φ t) := by rfl

/-- The third coordinate of `angleLift` is bounded strictly by `π / 2` in absolute value. -/
theorem abs_angleLift_snd_snd_lt_pi_div_two (φ ψ : ℝ → ℝ) (t : ℝ) :
    |(angleLift φ ψ t).2.2| < Real.pi / 2 :=
  Real.abs_arctan_lt_pi_div_two _

/-! ### Section 2.2: Legendre Transformation on `J¹` -/

private def legendreTransformJ1Equiv : (ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ) where
  toFun q := (q.2.2, q.1 * q.2.2 - q.2.1, q.1)
  invFun q := (q.2.2, q.1 * q.2.2 - q.2.1, q.1)
  left_inv q := by rcases q with ⟨x, y, p⟩; ext <;> dsimp; ring
  right_inv q := by rcases q with ⟨x, y, p⟩; ext <;> dsimp; ring

private theorem contMDiff_legendreTransformJ1Fun :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun q : ℝ × ℝ × ℝ ↦ (q.2.2, q.1 * q.2.2 - q.2.1, q.1)) :=
  (contDiff_snd.snd.prodMk
    (((contDiff_fst.mul contDiff_snd.snd).sub contDiff_snd.fst).prodMk contDiff_fst)).contMDiff

/-- The Legendre transformation `Λ : J¹ → J¹` sending `(x, y, p) ↦ (p, x * p - y, x)`. -/
def legendreTransformJ1 : (ℝ × ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ × ℝ) where
  toEquiv := legendreTransformJ1Equiv
  contMDiff_toFun := contMDiff_legendreTransformJ1Fun
  contMDiff_invFun := contMDiff_legendreTransformJ1Fun

/-- Unapplied coordinate formula for `legendreTransformJ1`. -/
theorem legendreTransformJ1_def :
    ⇑legendreTransformJ1 = fun q : ℝ × ℝ × ℝ ↦ (q.2.2, q.1 * q.2.2 - q.2.1, q.1) := by rfl

/-- Evaluation of `legendreTransformJ1` at `q = (x, y, p)`. -/
@[simp, grind =]
theorem legendreTransformJ1_apply (q : ℝ × ℝ × ℝ) :
    legendreTransformJ1 q = (q.2.2, q.1 * q.2.2 - q.2.1, q.1) := by rfl

/-- The Legendre transformation is its own inverse diffeomorphism. -/
@[simp, grind =]
theorem legendreTransformJ1_symm : legendreTransformJ1.symm = legendreTransformJ1 :=
  Diffeomorph.ext fun _ ↦ rfl

/-- Involutivity of `legendreTransformJ1` on `J¹`. -/
theorem legendreTransformJ1_involutive (q : ℝ × ℝ × ℝ) :
    legendreTransformJ1 (legendreTransformJ1 q) = q := by
  simp only [legendreTransformJ1_apply]; rcases q with ⟨x, y, p⟩; ext <;> dsimp; ring

/-- Coordinate relations of `legendreTransformJ1`: `x = P`, `p = X`, `y + Y = xp = XP`. -/
theorem legendreTransformJ1_coord_rels (q : ℝ × ℝ × ℝ) :
    q.1 = (legendreTransformJ1 q).2.2 ∧
      q.2.2 = (legendreTransformJ1 q).1 ∧
      q.2.1 + (legendreTransformJ1 q).2.1 = q.1 * q.2.2 ∧
      q.1 * q.2.2 = (legendreTransformJ1 q).1 * (legendreTransformJ1 q).2.2 := by
  simp only [legendreTransformJ1_apply, true_and]
  constructor <;> ring

private lemma hasFDerivAt_j1_p (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ r.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
  hasFDerivAt_snd.snd

private lemma hasFDerivAt_j1_xp_sub_y (q : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ r.1 * r.2.2 - r.2.1)
      ((q.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        q.2.2 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q :=
  (hasFDerivAt_fst.mul hasFDerivAt_snd.snd).sub hasFDerivAt_snd.fst

/-- Differential of `legendreTransformJ1` at `q = (x, y, p)` applied to `v = (dx, dy, dp)`. -/
theorem mfderiv_legendreTransformJ1 (q : ℝ × ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) legendreTransformJ1 q v =
      ((v.2.2, q.1 * v.2.2 + q.2.2 * v.1 - v.2.1, v.1) :
        TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) (legendreTransformJ1 q)) := by
  have hf := (hasFDerivAt_j1_p q).prodMk ((hasFDerivAt_j1_xp_sub_y q).prodMk hasFDerivAt_fst)
  rw [mfderiv_eq_fderiv, legendreTransformJ1_def, hf.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, sub_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  rfl

/-- Pullback of `dy - p dx` along `legendreTransformJ1` equals `-(dy - p dx)`. -/
theorem mpullback_legendreTransformJ1_jetContactForm :
    TauCeti.SmoothForm.mpullback legendreTransformJ1 legendreTransformJ1.contMDiff
        jetContactForm =
      -jetContactForm := by
  apply Subtype.ext; funext q; ext u
  have hu : u = ![u 0] := by ext i; fin_cases i; rfl
  rw [hu, TauCeti.SmoothForm.mpullback_apply, TauCeti.SmoothForm.neg_toRoughForm, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply]
  have harg : (fun i : Fin 1 ↦
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) legendreTransformJ1 q (![u 0] i)) =
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) legendreTransformJ1 q (u 0)] := by
    ext i; fin_cases i; rfl
  rw [harg, jetContactForm_apply, jetContactForm_apply, mfderiv_legendreTransformJ1,
    legendreTransformJ1_apply]
  dsimp; ring

/-- The Legendre transformation `Λ : J¹ → J¹` is a contactomorphism of `(J¹, dy - p dx)`. -/
theorem isContactomorphism_legendreTransformJ1 :
    legendreTransformJ1.IsContactomorphism jetContactForm jetContactForm := by
  rw [Diffeomorph.isContactomorphism_def, mpullback_legendreTransformJ1_jetContactForm,
    TauCeti.SmoothForm.kerDistribution_neg]

/-! ### Section 3: Contact Transformation PDE Criterion (`\eqref{APP5-000}`–`\eqref{APP5-7}`) -/

/-- Partial derivative along `x` (`(1, 0, 0)`) of `f : ℝ × ℝ × ℝ → ℝ`. -/
def coordDerivX (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f q (1, 0, 0)

/-- Partial derivative along `y` (`(0, 1, 0)`) of `f : ℝ × ℝ × ℝ → ℝ`. -/
def coordDerivY (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f q (0, 1, 0)

/-- Partial derivative along `p` (`(0, 0, 1)`) of `f : ℝ × ℝ × ℝ → ℝ`. -/
def coordDerivP (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f q (0, 0, 1)

/-- Unapplied definition of `coordDerivX`. -/
theorem coordDerivX_def (f : ℝ × ℝ × ℝ → ℝ) :
    coordDerivX f = fun q ↦ fderiv ℝ f q (1, 0, 0) := by rfl

/-- Unapplied definition of `coordDerivY`. -/
theorem coordDerivY_def (f : ℝ × ℝ × ℝ → ℝ) :
    coordDerivY f = fun q ↦ fderiv ℝ f q (0, 1, 0) := by rfl

/-- Unapplied definition of `coordDerivP`. -/
theorem coordDerivP_def (f : ℝ × ℝ × ℝ → ℝ) :
    coordDerivP f = fun q ↦ fderiv ℝ f q (0, 0, 1) := by rfl

/-- Evaluation of `coordDerivX` at `q`. -/
@[simp, grind =]
theorem coordDerivX_apply (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    coordDerivX f q = fderiv ℝ f q (1, 0, 0) := by rfl

/-- Evaluation of `coordDerivY` at `q`. -/
@[simp, grind =]
theorem coordDerivY_apply (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    coordDerivY f q = fderiv ℝ f q (0, 1, 0) := by rfl

/-- Evaluation of `coordDerivP` at `q`. -/
@[simp, grind =]
theorem coordDerivP_apply (f : ℝ × ℝ × ℝ → ℝ) (q : ℝ × ℝ × ℝ) :
    coordDerivP f q = fderiv ℝ f q (0, 0, 1) := by rfl

/-- Canonical identification of `TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q` (`q : U`) with `ℝ × ℝ × ℝ`. -/
def jetTangentEquiv {U : Opens (ℝ × ℝ × ℝ)} (q : U) :
    TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q ≃L[ℝ] (ℝ × ℝ × ℝ) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) q).trans
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (q : ℝ × ℝ × ℝ))

/-- Unapplied definition of `jetTangentEquiv`. -/
theorem jetTangentEquiv_def {U : Opens (ℝ × ℝ × ℝ)} (q : U) :
    jetTangentEquiv q =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) q).trans
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (q : ℝ × ℝ × ℝ)) := by rfl

/-- Forward application of `jetTangentEquiv` preserves underlying coordinates. -/
theorem jetTangentEquiv_apply {U : Opens (ℝ × ℝ × ℝ)} (q : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    jetTangentEquiv q v = v := by
  rw [jetTangentEquiv_def, ContinuousLinearEquiv.trans_apply,
    NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

/-- Inverse application of `jetTangentEquiv` preserves underlying coordinates. -/
theorem jetTangentEquiv_symm_apply {U : Opens (ℝ × ℝ × ℝ)} (q : U) (w : ℝ × ℝ × ℝ) :
    ((jetTangentEquiv q).symm w : ℝ × ℝ × ℝ) = w :=
  (jetTangentEquiv_apply q ((jetTangentEquiv q).symm w)).symm.trans
    ((jetTangentEquiv q).apply_symm_apply w)

/-- First coordinate of `(jetTangentEquiv q).symm w`. -/
@[simp]
theorem jetTangentEquiv_symm_fst {U : Opens (ℝ × ℝ × ℝ)} (q : U) (w : ℝ × ℝ × ℝ) :
    ((jetTangentEquiv q).symm w).1 = w.1 :=
  congrArg Prod.fst (jetTangentEquiv_symm_apply q w)

/-- Second coordinate of `(jetTangentEquiv q).symm w`. -/
@[simp]
theorem jetTangentEquiv_symm_snd_fst {U : Opens (ℝ × ℝ × ℝ)} (q : U) (w : ℝ × ℝ × ℝ) :
    ((jetTangentEquiv q).symm w).2.1 = w.2.1 :=
  congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (jetTangentEquiv_symm_apply q w)

/-- Third coordinate of `(jetTangentEquiv q).symm w`. -/
@[simp]
theorem jetTangentEquiv_symm_snd_snd {U : Opens (ℝ × ℝ × ℝ)} (q : U) (w : ℝ × ℝ × ℝ) :
    ((jetTangentEquiv q).symm w).2.2 = w.2.2 :=
  congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (jetTangentEquiv_symm_apply q w)

/-- Partial derivative along `x` (`(1, 0, 0)`) of `f : U → ℝ` on open `U ⊆ J¹`. -/
def jetPartialX {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) (q : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (1, 0, 0))

/-- Partial derivative along `y` (`(0, 1, 0)`) of `f : U → ℝ` on open `U ⊆ J¹`. -/
def jetPartialY {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) (q : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (0, 1, 0))

/-- Partial derivative along `p` (`(0, 0, 1)`) of `f : U → ℝ` on open `U ⊆ J¹`. -/
def jetPartialP {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) (q : U) : ℝ :=
  mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (0, 0, 1))

/-- Unapplied definition of `jetPartialX`. -/
theorem jetPartialX_def {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) :
    jetPartialX f = fun q ↦
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (1, 0, 0)) := by rfl

/-- Unapplied definition of `jetPartialY`. -/
theorem jetPartialY_def {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) :
    jetPartialY f = fun q ↦
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (0, 1, 0)) := by rfl

/-- Unapplied definition of `jetPartialP`. -/
theorem jetPartialP_def {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) :
    jetPartialP f = fun q ↦
      mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (0, 0, 1)) := by rfl

/-- Evaluation of `jetPartialX` at `q : U`. -/
theorem jetPartialX_apply {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) (q : U) :
    jetPartialX f q = mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (1, 0, 0)) := by rfl

/-- Evaluation of `jetPartialY` at `q : U`. -/
theorem jetPartialY_apply {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) (q : U) :
    jetPartialY f q = mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (0, 1, 0)) := by rfl

/-- Evaluation of `jetPartialP` at `q : U`. -/
theorem jetPartialP_apply {U : Opens (ℝ × ℝ × ℝ)} (f : U → ℝ) (q : U) :
    jetPartialP f q = mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) f q ((jetTangentEquiv q).symm (0, 0, 1)) := by rfl

private lemma mvfderiv_comp_subtype_val_tangent {U : Opens (ℝ × ℝ × ℝ)} (g : ℝ × ℝ × ℝ → ℝ)
    (q : U) (w : ℝ × ℝ × ℝ) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : U ↦ g x.1) q ((jetTangentEquiv q).symm w) =
      fderiv ℝ g q.1 w := by
  rw [mvfderiv_apply_eq_mfderiv_apply]
  have h := TauCeti.Manifold.mfderiv_comp_subtype_val_apply
    (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ × ℝ × ℝ)) (f := g) ((jetTangentEquiv q).symm w)
  change (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) (g ∘ Subtype.val) q
    ((jetTangentEquiv q).symm w) : ℝ) = fderiv ℝ g q.1 w
  rw [h, mfderiv_eq_fderiv]
  change fderiv ℝ g q.1 ((jetTangentEquiv q).symm w : ℝ × ℝ × ℝ) = fderiv ℝ g q.1 w
  rw [jetTangentEquiv_symm_apply]

/-- Restriction of `g : ℝ × ℝ × ℝ → ℝ` to `U` has `jetPartialX` equal to `coordDerivX g`. -/
@[simp]
theorem jetPartialX_comp_subtype_val {U : Opens (ℝ × ℝ × ℝ)} (g : ℝ × ℝ × ℝ → ℝ) (q : U) :
    jetPartialX (fun x : U ↦ g x.1) q = coordDerivX g q.1 :=
  mvfderiv_comp_subtype_val_tangent g q (1, 0, 0)

/-- Restriction of `g : ℝ × ℝ × ℝ → ℝ` to `U` has `jetPartialY` equal to `coordDerivY g`. -/
@[simp]
theorem jetPartialY_comp_subtype_val {U : Opens (ℝ × ℝ × ℝ)} (g : ℝ × ℝ × ℝ → ℝ) (q : U) :
    jetPartialY (fun x : U ↦ g x.1) q = coordDerivY g q.1 :=
  mvfderiv_comp_subtype_val_tangent g q (0, 1, 0)

/-- Restriction of `g : ℝ × ℝ × ℝ → ℝ` to `U` has `jetPartialP` equal to `coordDerivP g`. -/
@[simp]
theorem jetPartialP_comp_subtype_val {U : Opens (ℝ × ℝ × ℝ)} (g : ℝ × ℝ × ℝ → ℝ) (q : U) :
    jetPartialP (fun x : U ↦ g x.1) q = coordDerivP g q.1 :=
  mvfderiv_comp_subtype_val_tangent g q (0, 0, 1)

private lemma tangentSpace_decomp {U : Opens (ℝ × ℝ × ℝ)} {q : U}
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    v = v.1 • ((jetTangentEquiv q).symm (1, 0, 0)) +
      v.2.1 • ((jetTangentEquiv q).symm (0, 1, 0)) +
      v.2.2 • ((jetTangentEquiv q).symm (0, 0, 1)) := by
  apply (jetTangentEquiv q).injective
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, jetTangentEquiv_apply]
  ext <;> simp

private lemma mvfderiv_fst_comp_val {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : U ↦ (Φ x).1.1) q v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q v).1 := by
  have hΦval : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Subtype.val ∘ Φ) q :=
    (contMDiff_subtype_val.comp Φ.contMDiff).mdifferentiable (by simp) q
  have hcomp : (fun x : U ↦ (Φ x).1.1) =
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ∘ (Subtype.val ∘ Φ) := rfl
  rw [hcomp, ContinuousLinearMap.mvfderiv_comp_apply _ hΦval,
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := Φ)]
  rfl

private lemma mvfderiv_snd_fst_comp_val {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q : U)
    (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : U ↦ (Φ x).1.2.1) q v =
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q v).2.1 := by
  have hΦval : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (Subtype.val ∘ Φ) q :=
    (contMDiff_subtype_val.comp Φ.contMDiff).mdifferentiable (by simp) q
  let π : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hcomp : (fun x : U ↦ (Φ x).1.2.1) = π ∘ (Subtype.val ∘ Φ) := rfl
  rw [hcomp, ContinuousLinearMap.mvfderiv_comp_apply _ hΦval,
    mvfderiv_apply_eq_mfderiv_apply, TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := Φ)]
  rfl

private lemma jetContactFormOn_mfderiv_expand {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V)
    (q : U) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q) :
    (jetContactFormOn V).1 (Φ q) ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q v] =
      v.1 * ((jetPartialX (fun x ↦ (Φ x).1.2.1) q +
          q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) -
          (Φ q).1.2.2 * (jetPartialX (fun x ↦ (Φ x).1.1) q +
          q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q)) +
        (v.2.1 - q.1.2.2 * v.1) * (jetPartialY (fun x ↦ (Φ x).1.2.1) q -
          (Φ q).1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) +
        v.2.2 * (jetPartialP (fun x ↦ (Φ x).1.2.1) q -
          (Φ q).1.2.2 * jetPartialP (fun x ↦ (Φ x).1.1) q) := by
  let DF := mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : U ↦ (Φ x).1.1) q
  let DG := mvfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x : U ↦ (Φ x).1.2.1) q
  rw [jetContactFormOn_apply, ← mvfderiv_fst_comp_val, ← mvfderiv_snd_fst_comp_val]
  change DG v - (Φ q).1.2.2 * DF v = _
  conv_lhs => rw [tangentSpace_decomp v]
  simp only [map_add, map_smul, smul_eq_mul, jetPartialX_apply, jetPartialY_apply,
    jetPartialP_apply]
  ring

private lemma multiplier_ne_zero_of_pde {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q : U)
    (hp : (Φ q).1.2.2 * jetPartialP (fun x ↦ (Φ x).1.1) q =
      jetPartialP (fun x ↦ (Φ x).1.2.1) q)
    (hxy : (Φ q).1.2.2 * (jetPartialX (fun x ↦ (Φ x).1.1) q +
        q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) =
      jetPartialX (fun x ↦ (Φ x).1.2.1) q + q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) :
    jetPartialY (fun x ↦ (Φ x).1.2.1) q -
        (Φ q).1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q ≠ 0 := by
  obtain ⟨w, hw⟩ := (Φ.isInvertible_mfderiv (by simp) (x := q)).surjective
    ((jetTangentEquiv (Φ q)).symm (0, 1, 0))
  have hval : (jetContactFormOn V).1 (Φ q)
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q w] = 1 := by
    rw [hw, jetContactFormOn_apply]
    simp
  rw [jetContactFormOn_mfderiv_expand, ← hp, ← hxy, sub_self, mul_zero, zero_add,
    sub_self, mul_zero, add_zero] at hval
  intro hz
  rw [hz, mul_zero] at hval
  norm_num at hval

/-- Characterization of contactomorphisms `Φ : U ≃ₘ V` between open subsets of `J¹` via
the PDE system `H * F_p = G_p` and `H * (F_x + p F_y) = G_x + p G_y`. -/
theorem isContactomorphism_opens_iff_pde
    {U V : Opens (ℝ × ℝ × ℝ)} (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) :
    Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V) ↔
      ∀ q : U,
        (Φ q).1.2.2 * jetPartialP (fun x ↦ (Φ x).1.1) q =
          jetPartialP (fun x ↦ (Φ x).1.2.1) q ∧
        (Φ q).1.2.2 *
            (jetPartialX (fun x ↦ (Φ x).1.1) q +
              q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) =
          jetPartialX (fun x ↦ (Φ x).1.2.1) q +
            q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q := by
  rw [Diffeomorph.isContactomorphism_iff]
  constructor
  · intro h q
    let u₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := (jetTangentEquiv q).symm (1, q.1.2.2, 0)
    let u₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := (jetTangentEquiv q).symm (0, 0, 1)
    have h₁ := (h q u₁).mpr (by rw [mem_kerDistribution_jetContactFormOn]; simp [u₁])
    have h₂ := (h q u₂).mpr (by rw [mem_kerDistribution_jetContactFormOn]; simp [u₂])
    rw [TauCeti.SmoothForm.mem_kerDistribution, jetContactFormOn_mfderiv_expand] at h₁ h₂
    have h₁' : (jetPartialX (fun x ↦ (Φ x).1.2.1) q +
          q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) -
        (Φ q).1.2.2 * (jetPartialX (fun x ↦ (Φ x).1.1) q +
          q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) = 0 := by simpa [u₁] using h₁
    have h₂' : jetPartialP (fun x ↦ (Φ x).1.2.1) q -
        (Φ q).1.2.2 * jetPartialP (fun x ↦ (Φ x).1.1) q = 0 := by simpa [u₂] using h₂
    exact ⟨(sub_eq_zero.mp h₂').symm, (sub_eq_zero.mp h₁').symm⟩
  · intro h q v
    obtain ⟨hp, hxy⟩ := h q
    have hmul_ne := multiplier_ne_zero_of_pde Φ q hp hxy
    rw [TauCeti.SmoothForm.mem_kerDistribution, mem_kerDistribution_jetContactFormOn,
      jetContactFormOn_mfderiv_expand, ← hp, ← hxy, sub_self, mul_zero, zero_add,
      sub_self, mul_zero, add_zero, mul_eq_zero, or_iff_left hmul_ne, sub_eq_zero]

/-- Necessary first-order PDE compatibility condition for a contactomorphism on `U ⊆ J¹`. -/
theorem isContactomorphism_opens_pde_compatibility
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V)) (q : U) :
    jetPartialP (fun x ↦ (Φ x).1.1) q *
        (jetPartialX (fun x ↦ (Φ x).1.2.1) q + q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) =
      jetPartialP (fun x ↦ (Φ x).1.2.1) q *
        (jetPartialX (fun x ↦ (Φ x).1.1) q + q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) := by
  obtain ⟨hp, hxy⟩ := (isContactomorphism_opens_iff_pde Φ).mp hΦ q
  rw [← hp, ← hxy]
  ring

/-- Nondegeneracy `(F_p, F_x + p F_y) ≠ (0, 0)` for a contactomorphism on `U ⊆ J¹`. -/
theorem isContactomorphism_opens_denom_ne_zero
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V)) (q : U) :
    jetPartialP (fun x ↦ (Φ x).1.1) q ≠ 0 ∨
      jetPartialX (fun x ↦ (Φ x).1.1) q + q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q ≠ 0 := by
  by_contra hzero
  push Not at hzero
  obtain ⟨hFp, hFxy⟩ := hzero
  obtain ⟨hp, hxy⟩ := (isContactomorphism_opens_iff_pde Φ).mp hΦ q
  have hGp : jetPartialP (fun x ↦ (Φ x).1.2.1) q = 0 := by rw [← hp, hFp, mul_zero]
  have hGxy : jetPartialX (fun x ↦ (Φ x).1.2.1) q +
      q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q = 0 := by rw [← hxy, hFxy, mul_zero]
  let D := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q
  let u₁ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := (jetTangentEquiv q).symm (1, q.1.2.2, 0)
  let u₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) q := (jetTangentEquiv q).symm (0, 0, 1)
  have hu₁ : u₁ = (jetTangentEquiv q).symm (1, 0, 0) +
      q.1.2.2 • (jetTangentEquiv q).symm (0, 1, 0) := by
    apply (jetTangentEquiv q).injective
    simp only [u₁, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    ext <;> simp
  have hDu₁_fst : (D u₁).1 = 0 := by
    rw [← mvfderiv_fst_comp_val, hu₁, map_add, map_smul, smul_eq_mul]; exact hFxy
  have hDu₁_snd : (D u₁).2.1 = 0 := by
    rw [← mvfderiv_snd_fst_comp_val, hu₁, map_add, map_smul, smul_eq_mul]; exact hGxy
  have hDu₂_fst : (D u₂).1 = 0 := by rw [← mvfderiv_fst_comp_val]; exact hFp
  have hDu₂_snd : (D u₂).2.1 = 0 := by rw [← mvfderiv_snd_fst_comp_val]; exact hGp
  let c₁ : ℝ := (D u₁).2.2
  let c₂ : ℝ := (D u₂).2.2
  have hinj := (Φ.isInvertible_mfderiv (by simp) (x := q)).injective
  have hcomb : D (c₂ • u₁ - c₁ • u₂) = 0 := by
    apply (jetTangentEquiv (Φ q)).injective
    rw [map_sub, map_smul, map_smul, map_zero, map_sub, map_smul, map_smul]
    ext
    · simp only [Prod.fst_sub, Prod.smul_fst, Prod.fst_zero, smul_eq_mul]
      rw [jetTangentEquiv_apply, jetTangentEquiv_apply, hDu₁_fst, hDu₂_fst]; ring
    · simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_snd, Prod.smul_fst,
        Prod.snd_zero, Prod.fst_zero, smul_eq_mul]
      rw [jetTangentEquiv_apply, jetTangentEquiv_apply, hDu₁_snd, hDu₂_snd]; ring
    · simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_zero, smul_eq_mul]
      rw [jetTangentEquiv_apply, jetTangentEquiv_apply]; change c₂ * c₁ - c₁ * c₂ = 0; ring
  have hlin_vec := congrArg (jetTangentEquiv q) (hinj (hcomb.trans (map_zero D).symm))
  rw [map_sub, map_smul, map_smul, map_zero] at hlin_vec
  have hc₂_zero : c₂ = 0 := by simpa [u₁, u₂] using congrArg Prod.fst hlin_vec
  have hDu₂ : D u₂ = 0 := by
    apply (jetTangentEquiv (Φ q)).injective; rw [map_zero]
    ext
    · simp only [Prod.fst_zero]; rw [jetTangentEquiv_apply, hDu₂_fst]
    · simp only [Prod.snd_zero, Prod.fst_zero]; rw [jetTangentEquiv_apply, hDu₂_snd]
    · simp only [Prod.snd_zero]; rw [jetTangentEquiv_apply]; exact hc₂_zero
  have hu₂_vec :=
    congrArg (fun x ↦ (jetTangentEquiv q x).2.2) (hinj (hDu₂.trans (map_zero D).symm))
  simp [u₂] at hu₂_vec

/-- The contact conformal multiplier `G_y - H * F_y` never vanishes for a contactomorphism. -/
theorem isContactomorphism_opens_multiplier_ne_zero
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V)) (q : U) :
    jetPartialY (fun x ↦ (Φ x).1.2.1) q -
        (Φ q).1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q ≠ 0 := by
  obtain ⟨hp, hxy⟩ := (isContactomorphism_opens_iff_pde Φ).mp hΦ q
  exact multiplier_ne_zero_of_pde Φ q hp hxy

/-- Uniqueness of the third component `H q` from the contact PDE system. -/
theorem isContactomorphism_opens_H_unique
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V))
    (q : U) {h' : ℝ}
    (hh'p : h' * jetPartialP (fun x ↦ (Φ x).1.1) q = jetPartialP (fun x ↦ (Φ x).1.2.1) q)
    (hh'xy : h' * (jetPartialX (fun x ↦ (Φ x).1.1) q +
        q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) =
      jetPartialX (fun x ↦ (Φ x).1.2.1) q +
        q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) :
    h' = (Φ q).1.2.2 := by
  obtain ⟨hp, hxy⟩ := (isContactomorphism_opens_iff_pde Φ).mp hΦ q
  rcases isContactomorphism_opens_denom_ne_zero hΦ q with hFp | hFxy
  · exact mul_right_cancel₀ hFp (hh'p.trans hp.symm)
  · exact mul_right_cancel₀ hFxy (hh'xy.trans hxy.symm)

/-- Quotient formulas for `H q` whenever `F_x + p F_y ≠ 0` or `F_p ≠ 0`. -/
theorem isContactomorphism_opens_H_eq_of_ne_zero
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V)) (q : U) :
    (jetPartialX (fun x ↦ (Φ x).1.1) q + q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q ≠ 0 →
      (Φ q).1.2.2 =
        (jetPartialX (fun x ↦ (Φ x).1.2.1) q +
            q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) /
          (jetPartialX (fun x ↦ (Φ x).1.1) q +
            q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q)) ∧
    (jetPartialP (fun x ↦ (Φ x).1.1) q ≠ 0 →
      (Φ q).1.2.2 =
        jetPartialP (fun x ↦ (Φ x).1.2.1) q / jetPartialP (fun x ↦ (Φ x).1.1) q) := by
  obtain ⟨hp, hxy⟩ := (isContactomorphism_opens_iff_pde Φ).mp hΦ q
  exact ⟨fun hne ↦ eq_div_of_mul_eq hne hxy, fun hne ↦ eq_div_of_mul_eq hne hp⟩

/-- Necessary and sufficient PDE characterization of a contactomorphism `Φ : U ≃ₘ V` on `J¹` via
the compatibility identity `F_p (G_x + p G_y) = G_p (F_x + p F_y)` together with the nondegenerate
quotient determination of `H`. -/
theorem isContactomorphism_opens_iff_compatibility_and_quotient
    {U V : Opens (ℝ × ℝ × ℝ)} (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) :
    Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V) ↔
      ∀ q : U,
        jetPartialP (fun x ↦ (Φ x).1.1) q *
            (jetPartialX (fun x ↦ (Φ x).1.2.1) q +
              q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) =
          jetPartialP (fun x ↦ (Φ x).1.2.1) q *
            (jetPartialX (fun x ↦ (Φ x).1.1) q +
              q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q) ∧
          ((jetPartialX (fun x ↦ (Φ x).1.1) q +
              q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q ≠ 0 ∧
            (Φ q).1.2.2 =
              (jetPartialX (fun x ↦ (Φ x).1.2.1) q +
                  q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q) /
                (jetPartialX (fun x ↦ (Φ x).1.1) q +
                  q.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q)) ∨
            (jetPartialP (fun x ↦ (Φ x).1.1) q ≠ 0 ∧
              (Φ q).1.2.2 =
                jetPartialP (fun x ↦ (Φ x).1.2.1) q /
                  jetPartialP (fun x ↦ (Φ x).1.1) q)) := by
  constructor
  · intro hΦ q
    refine ⟨isContactomorphism_opens_pde_compatibility hΦ q, ?_⟩
    obtain ⟨hHxy, hHp⟩ := isContactomorphism_opens_H_eq_of_ne_zero hΦ q
    rcases isContactomorphism_opens_denom_ne_zero hΦ q with hFp | hFxy
    · exact Or.inr ⟨hFp, hHp hFp⟩
    · exact Or.inl ⟨hFxy, hHxy hFxy⟩
  · intro h
    rw [isContactomorphism_opens_iff_pde]
    intro q
    obtain ⟨hcomp, hquot⟩ := h q
    rcases hquot with ⟨hFxy, hH⟩ | ⟨hFp, hH⟩
    · refine ⟨?_, by rw [hH, div_mul_cancel₀ _ hFxy]⟩
      rw [hH, div_mul_eq_mul_div, mul_comm _ (jetPartialP (fun x ↦ (Φ x).1.1) q),
        hcomp, mul_div_cancel_right₀ _ hFxy]
    · refine ⟨by rw [hH, div_mul_cancel₀ _ hFp], ?_⟩
      rw [hH, div_mul_eq_mul_div, ← hcomp, mul_div_cancel_left₀ _ hFp]

/-- Explicit verification that `legendreTransformJ1` satisfies the contact PDE compatibility
identity globally. -/
theorem legendreTransformJ1_pde_compatibility (q : ℝ × ℝ × ℝ) :
    coordDerivP (fun r ↦ (legendreTransformJ1 r).1) q *
        (coordDerivX (fun r ↦ (legendreTransformJ1 r).2.1) q +
          q.2.2 * coordDerivY (fun r ↦ (legendreTransformJ1 r).2.1) q) =
      coordDerivP (fun r ↦ (legendreTransformJ1 r).2.1) q *
        (coordDerivX (fun r ↦ (legendreTransformJ1 r).1) q +
          q.2.2 * coordDerivY (fun r ↦ (legendreTransformJ1 r).1) q) := by
  have hF : (fun r : ℝ × ℝ × ℝ ↦ (legendreTransformJ1 r).1) = fun r ↦ r.2.2 := by
    funext r; simp
  have hG : (fun r : ℝ × ℝ × ℝ ↦ (legendreTransformJ1 r).2.1) =
      fun r ↦ r.1 * r.2.2 - r.2.1 := by funext r; simp
  rw [hF, hG]
  simp only [coordDerivX_apply, coordDerivY_apply, coordDerivP_apply,
    (hasFDerivAt_j1_p q).fderiv, (hasFDerivAt_j1_xp_sub_y q).fderiv,
    sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-! ### Curve-Tangency and Legendrian 1-Graph Characterizations of Contact Transformations -/

/-- Two planar curves `(φ₁, ψ₁)` at `t₁` and `(φ₂, ψ₂)` at `t₂` are tangent when they pass through
the same planar point and have equal tangent slopes `ψ₁'(t₁)/φ₁'(t₁) = ψ₂'(t₂)/φ₂'(t₂)`. -/
def planarCurvesTangentAt (φ₁ ψ₁ : ℝ → ℝ) (t₁ : ℝ) (φ₂ ψ₂ : ℝ → ℝ) (t₂ : ℝ) : Prop :=
  φ₁ t₁ = φ₂ t₂ ∧ ψ₁ t₁ = ψ₂ t₂ ∧ deriv ψ₁ t₁ / deriv φ₁ t₁ = deriv ψ₂ t₂ / deriv φ₂ t₂

/-- Definitional unfolding of `planarCurvesTangentAt`. -/
theorem planarCurvesTangentAt_def (φ₁ ψ₁ : ℝ → ℝ) (t₁ : ℝ) (φ₂ ψ₂ : ℝ → ℝ) (t₂ : ℝ) :
    planarCurvesTangentAt φ₁ ψ₁ t₁ φ₂ ψ₂ t₂ =
      (φ₁ t₁ = φ₂ t₂ ∧ ψ₁ t₁ = ψ₂ t₂ ∧
        deriv ψ₁ t₁ / deriv φ₁ t₁ = deriv ψ₂ t₂ / deriv φ₂ t₂) := by rfl

/-- Two planar curves with nonvanishing `x`-derivatives are tangent iff their Legendrian lifts
coincide at the parameters of contact. -/
@[simp]
theorem planarCurvesTangentAt_iff_legendrianLift_eq
    (φ₁ ψ₁ : ℝ → ℝ) (t₁ : ℝ) (φ₂ ψ₂ : ℝ → ℝ) (t₂ : ℝ) :
    planarCurvesTangentAt φ₁ ψ₁ t₁ φ₂ ψ₂ t₂ ↔
      legendrianLift φ₁ ψ₁ t₁ = legendrianLift φ₂ ψ₂ t₂ := by
  simp [planarCurvesTangentAt, legendrianLift_apply, Prod.ext_iff]

private def extendJetMap {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q₀ : U) (r : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Φ ((extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q₀).symm r)).1

private lemma extendJetMap_of_mem {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q₀ : U) {r : ℝ × ℝ × ℝ} (hr : r ∈ U) :
    extendJetMap Φ q₀ r = (Φ ⟨r, hr⟩).1 := by
  have hrt : r ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q₀).target := by
    rwa [U.extChartAt_opens_target q₀]
  have hsymm : ((extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q₀).symm r : U) = ⟨r, hr⟩ := by
    apply Subtype.ext
    have hrinv := (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q₀).right_inv hrt
    simpa [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def] using hrinv
  dsimp only [extendJetMap]
  rw [hsymm]

private lemma contDiffAt_extendJetMap {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q₀ q : U) :
    ContDiffAt ℝ ∞ (extendJetMap Φ q₀) q.1 := by
  have hmd : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun x : U ↦ (Φ x).1) q :=
    (contMDiff_subtype_val.comp Φ.contMDiff).contMDiffAt
  rw [TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm] at hmd
  have hq : extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q q = q.1 := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
  rw [hq] at hmd
  refine hmd.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds q.2] with r hr
  change extendJetMap Φ q₀ r = extendJetMap Φ q r
  rw [extendJetMap_of_mem Φ q₀ hr, extendJetMap_of_mem Φ q hr]

private lemma deriv_comp_jet_curve {g : ℝ × ℝ × ℝ → ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    {t₀ dx dy dp : ℝ} (hg : DifferentiableAt ℝ g (γ t₀))
    (hγ : HasDerivAt γ (dx, dy, dp) t₀) :
    HasDerivAt (fun t ↦ g (γ t))
      (dx * coordDerivX g (γ t₀) + dy * coordDerivY g (γ t₀) + dp * coordDerivP g (γ t₀)) t₀ := by
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt t₀ hγ
  have hvec : ((dx, dy, dp) : ℝ × ℝ × ℝ) =
      dx • (1, 0, 0) + dy • (0, 1, 0) + dp • (0, 0, 1) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul, coordDerivX_apply, coordDerivY_apply,
    coordDerivP_apply]

private lemma hasDerivAt_opens_along_curve {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) {γ : ℝ → ℝ × ℝ × ℝ} {c : ℝ → U}
    {t₀ dx dy dp : ℝ} (hc : ∀ᶠ t in 𝓝 t₀, (c t).1 = γ t)
    (hγ : HasDerivAt γ (dx, dy, dp) t₀) :
    HasDerivAt (fun t ↦ (Φ (c t)).1.1)
        (dx * jetPartialX (fun x ↦ (Φ x).1.1) (c t₀) +
          dy * jetPartialY (fun x ↦ (Φ x).1.1) (c t₀) +
          dp * jetPartialP (fun x ↦ (Φ x).1.1) (c t₀)) t₀ ∧
      HasDerivAt (fun t ↦ (Φ (c t)).1.2.1)
        (dx * jetPartialX (fun x ↦ (Φ x).1.2.1) (c t₀) +
          dy * jetPartialY (fun x ↦ (Φ x).1.2.1) (c t₀) +
          dp * jetPartialP (fun x ↦ (Φ x).1.2.1) (c t₀)) t₀ := by
  let q₀ : U := c t₀
  let F : ℝ × ℝ × ℝ → ℝ := fun r ↦ (extendJetMap Φ q₀ r).1
  let G : ℝ × ℝ × ℝ → ℝ := fun r ↦ (extendJetMap Φ q₀ r).2.1
  have hc0 : (c t₀).1 = γ t₀ := hc.self_of_nhds
  have hd : DifferentiableAt ℝ (extendJetMap Φ q₀) (γ t₀) :=
    hc0 ▸ (contDiffAt_extendJetMap Φ q₀ (c t₀)).differentiableAt (by simp)
  have hdF : DifferentiableAt ℝ F (γ t₀) := hd.fst
  have hdG : DifferentiableAt ℝ G (γ t₀) := hd.snd.fst
  have heqF : (fun t ↦ F (γ t)) =ᶠ[𝓝 t₀] fun t ↦ (Φ (c t)).1.1 := by
    filter_upwards [hc] with t ht
    dsimp only [F]
    rw [← ht, extendJetMap_of_mem Φ q₀ (c t).2]
  have heqG : (fun t ↦ G (γ t)) =ᶠ[𝓝 t₀] fun t ↦ (Φ (c t)).1.2.1 := by
    filter_upwards [hc] with t ht
    dsimp only [G]
    rw [← ht, extendJetMap_of_mem Φ q₀ (c t).2]
  have hF_sub : (fun x : U ↦ (Φ x).1.1) = fun x : U ↦ F x.1 := by
    funext x; dsimp only [F]; rw [extendJetMap_of_mem Φ q₀ x.2]
  have hG_sub : (fun x : U ↦ (Φ x).1.2.1) = fun x : U ↦ G x.1 := by
    funext x; dsimp only [G]; rw [extendJetMap_of_mem Φ q₀ x.2]
  have h1 := (deriv_comp_jet_curve hdF hγ).congr_of_eventuallyEq heqF.symm
  have h2 := (deriv_comp_jet_curve hdG hγ).congr_of_eventuallyEq heqG.symm
  rw [← hc0] at h1 h2
  have hFX : jetPartialX (fun x ↦ (Φ x).1.1) (c t₀) = coordDerivX F (c t₀).1 := by
    rw [hF_sub, jetPartialX_comp_subtype_val]
  have hFY : jetPartialY (fun x ↦ (Φ x).1.1) (c t₀) = coordDerivY F (c t₀).1 := by
    rw [hF_sub, jetPartialY_comp_subtype_val]
  have hFP : jetPartialP (fun x ↦ (Φ x).1.1) (c t₀) = coordDerivP F (c t₀).1 := by
    rw [hF_sub, jetPartialP_comp_subtype_val]
  have hGX : jetPartialX (fun x ↦ (Φ x).1.2.1) (c t₀) = coordDerivX G (c t₀).1 := by
    rw [hG_sub, jetPartialX_comp_subtype_val]
  have hGY : jetPartialY (fun x ↦ (Φ x).1.2.1) (c t₀) = coordDerivY G (c t₀).1 := by
    rw [hG_sub, jetPartialY_comp_subtype_val]
  have hGP : jetPartialP (fun x ↦ (Φ x).1.2.1) (c t₀) = coordDerivP G (c t₀).1 := by
    rw [hG_sub, jetPartialP_comp_subtype_val]
  rw [hFX, hFY, hFP, hGX, hGY, hGP]
  exact ⟨h1, h2⟩

/-- A contactomorphism `Φ : U ≃ₘ V` maps the Legendrian lift of any `C²` planar curve `(φ, ψ)`
with `φ'(t₀) ≠ 0` to a curve whose planar projection `(X, Y)` satisfies `Y'(t₀) = P(t₀) X'(t₀)`,
and hence `legendrianLift X Y t₀ = (Φ (c t₀)).1` wherever `X'(t₀) ≠ 0`. -/
theorem isContactomorphism_opens_maps_legendrianLift
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V))
    {φ ψ : ℝ → ℝ} {t₀ : ℝ} {c : ℝ → U}
    (hφ : ContDiffAt ℝ 2 φ t₀) (hψ : ContDiffAt ℝ 2 ψ t₀) (hφ' : deriv φ t₀ ≠ 0)
    (hc : ∀ᶠ t in 𝓝 t₀, (c t).1 = legendrianLift φ ψ t) :
    deriv (fun t ↦ (Φ (c t)).1.2.1) t₀ =
        (Φ (c t₀)).1.2.2 * deriv (fun t ↦ (Φ (c t)).1.1) t₀ ∧
      (deriv (fun t ↦ (Φ (c t)).1.1) t₀ ≠ 0 →
        legendrianLift (fun t ↦ (Φ (c t)).1.1) (fun t ↦ (Φ (c t)).1.2.1) t₀ = (Φ (c t₀)).1) := by
  have hdφ' : DifferentiableAt ℝ (deriv φ) t₀ :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdψ' : DifferentiableAt ℝ (deriv ψ) t₀ :=
    (hψ.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hγ : HasDerivAt (legendrianLift φ ψ)
      (deriv φ t₀, deriv ψ t₀, deriv (fun s ↦ deriv ψ s / deriv φ s) t₀) t₀ :=
    (hφ.differentiableAt (by norm_num)).hasDerivAt.prodMk
      ((hψ.differentiableAt (by norm_num)).hasDerivAt.prodMk (hdψ'.div hdφ' hφ').hasDerivAt)
  obtain ⟨hdX, hdY⟩ := hasDerivAt_opens_along_curve Φ hc hγ
  obtain ⟨hp, hxy⟩ := (isContactomorphism_opens_iff_pde Φ).mp hΦ (c t₀)
  have hc0 : (c t₀).1 = legendrianLift φ ψ t₀ := hc.self_of_nhds
  have hp0 : deriv ψ t₀ = (c t₀).1.2.2 * deriv φ t₀ := by
    rw [hc0, legendrianLift_snd_snd, div_mul_cancel₀ _ hφ']
  have hrel : deriv (fun t ↦ (Φ (c t)).1.2.1) t₀ =
      (Φ (c t₀)).1.2.2 * deriv (fun t ↦ (Φ (c t)).1.1) t₀ := by
    rw [hdX.deriv, hdY.deriv, hp0]
    linear_combination deriv φ t₀ * hxy.symm +
      deriv (fun s ↦ deriv ψ s / deriv φ s) t₀ * hp.symm
  refine ⟨hrel, fun hX' ↦ ?_⟩
  rw [legendrianLift_apply, hrel, mul_div_cancel_right₀ _ hX']

/-- Every contactomorphism `Φ : U ≃ₘ V` transforms tangent `C²` planar curves into tangent planar
curves wherever the projected `X`-derivatives do not vanish. -/
theorem isContactomorphism_opens_preserves_tangency
    {U V : Opens (ℝ × ℝ × ℝ)} {Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V}
    (hΦ : Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V))
    {φ₁ ψ₁ φ₂ ψ₂ : ℝ → ℝ} {t₁ t₂ : ℝ} {c₁ c₂ : ℝ → U}
    (hφ₁ : ContDiffAt ℝ 2 φ₁ t₁) (hψ₁ : ContDiffAt ℝ 2 ψ₁ t₁) (hφ₁' : deriv φ₁ t₁ ≠ 0)
    (hφ₂ : ContDiffAt ℝ 2 φ₂ t₂) (hψ₂ : ContDiffAt ℝ 2 ψ₂ t₂) (hφ₂' : deriv φ₂ t₂ ≠ 0)
    (hc₁ : ∀ᶠ t in 𝓝 t₁, (c₁ t).1 = legendrianLift φ₁ ψ₁ t)
    (hc₂ : ∀ᶠ t in 𝓝 t₂, (c₂ t).1 = legendrianLift φ₂ ψ₂ t)
    (htang : planarCurvesTangentAt φ₁ ψ₁ t₁ φ₂ ψ₂ t₂)
    (hX₁ : deriv (fun t ↦ (Φ (c₁ t)).1.1) t₁ ≠ 0)
    (hX₂ : deriv (fun t ↦ (Φ (c₂ t)).1.1) t₂ ≠ 0) :
    planarCurvesTangentAt
      (fun t ↦ (Φ (c₁ t)).1.1) (fun t ↦ (Φ (c₁ t)).1.2.1) t₁
      (fun t ↦ (Φ (c₂ t)).1.1) (fun t ↦ (Φ (c₂ t)).1.2.1) t₂ := by
  rw [planarCurvesTangentAt_iff_legendrianLift_eq] at htang ⊢
  have h1 := (isContactomorphism_opens_maps_legendrianLift hΦ hφ₁ hψ₁ hφ₁' hc₁).2 hX₁
  have h2 := (isContactomorphism_opens_maps_legendrianLift hΦ hφ₂ hψ₂ hφ₂' hc₂).2 hX₂
  have hc12 : c₁ t₁ = c₂ t₂ :=
    Subtype.ext (hc₁.self_of_nhds.trans (htang.trans hc₂.self_of_nhds.symm))
  rw [h1, h2, hc12]

private lemma pde_of_linear_pencil {A B C D H : ℝ}
    (hAB : B ≠ 0 ∨ A ≠ 0)
    (hpen : ∀ k : ℝ, A + k * B ≠ 0 → C + k * D = H * (A + k * B)) :
    H * B = D ∧ H * A = C := by
  rcases eq_or_ne B 0 with hB | hB
  · have hA : A ≠ 0 := hAB.resolve_left (not_not.mpr hB)
    have h0 := hpen 0 (by simpa [hB] using hA)
    have h1 := hpen 1 (by simpa [hB] using hA)
    exact ⟨by linarith, by linarith⟩
  · by_cases hA : A = 0
    · have h1 := hpen 1 (by simpa [hA] using hB)
      have h2 := hpen 2 (by simp [hA, hB])
      exact ⟨by linarith, by linarith⟩
    · by_cases hAB1 : A + B = 0
      · have h2ne : A + 2 * B ≠ 0 := fun h2 ↦ hB (by linarith)
        have h0 := hpen 0 (by simpa using hA)
        have h2 := hpen 2 h2ne
        exact ⟨by linarith, by linarith⟩
      · have h0 := hpen 0 (by simpa using hA)
        have h1 := hpen 1 (by simpa using hAB1)
        exact ⟨by linarith, by linarith⟩

private lemma exists_denom_ne_zero_near {U V : Opens (ℝ × ℝ × ℝ)}
    (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) (q : U) {ε : ℝ} (hε : 0 < ε) :
    ∃ q' : U, dist q'.1 q.1 < ε ∧
      (jetPartialP (fun x ↦ (Φ x).1.1) q' ≠ 0 ∨
        jetPartialX (fun x ↦ (Φ x).1.1) q' +
          q'.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q' ≠ 0) := by
  obtain ⟨rU, hrU_pos, hrU_sub⟩ := Metric.isOpen_iff.mp U.isOpen q.1 q.2
  let ρ : ℝ := min ε rU
  have hρ : 0 < ρ := lt_min hε hrU_pos
  by_contra hnone
  push Not at hnone
  let F : ℝ × ℝ × ℝ → ℝ := fun r ↦ (extendJetMap Φ q r).1
  have hF_sub : (fun x : U ↦ (Φ x).1.1) = fun x : U ↦ F x.1 := by
    funext x; dsimp only [F]; rw [extendJetMap_of_mem Φ q x.2]
  have hball_U : ∀ r : ℝ × ℝ × ℝ, dist r q.1 < ρ → r ∈ U :=
    fun r hr ↦ hrU_sub (lt_of_lt_of_le hr (min_le_right ε rU))
  have hball_diff : ∀ r : ℝ × ℝ × ℝ, dist r q.1 < ρ → DifferentiableAt ℝ F r := fun r hr ↦
    ((contDiffAt_extendJetMap Φ q ⟨r, hball_U r hr⟩).differentiableAt (by simp)).fst
  have hB0 : ∀ r : ℝ × ℝ × ℝ, dist r q.1 < ρ → coordDerivP F r = 0 := fun r hr ↦ by
    have h1 := (hnone ⟨r, hball_U r hr⟩ (lt_of_lt_of_le hr (min_le_left ε rU))).1
    rwa [hF_sub, jetPartialP_comp_subtype_val] at h1
  have hA0 : ∀ r : ℝ × ℝ × ℝ, dist r q.1 < ρ →
      coordDerivX F r + r.2.2 * coordDerivY F r = 0 := fun r hr ↦ by
    have h2 := (hnone ⟨r, hball_U r hr⟩ (lt_of_lt_of_le hr (min_le_left ε rU))).2
    rwa [hF_sub, jetPartialX_comp_subtype_val, jetPartialY_comp_subtype_val] at h2
  let δ : ℝ := ρ / 4
  have hδ_def : δ = ρ / 4 := rfl
  have hδ : 0 < δ := by positivity
  have hconst_p : ∀ x y : ℝ, |x - q.1.1| < δ → |y - q.1.2.1| < δ →
      F (x, y, q.1.2.2 + δ) = F (x, y, q.1.2.2) := fun x y hx hy ↦ by
    let s : Set ℝ := Set.Ioo (q.1.2.2 - δ) (q.1.2.2 + 2 * δ)
    have hs_ball : ∀ p ∈ s, dist (x, y, p) q.1 < ρ := fun p hp ↦ by
      rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
      simp only [Real.dist_eq]
      refine ⟨lt_trans hx (by linarith), lt_trans hy (by linarith), ?_⟩
      rw [abs_lt]
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hline : ∀ p ∈ s, HasDerivAt (fun t ↦ F (x, y, t)) 0 p := fun p hp ↦ by
      have hdF := (hball_diff (x, y, p) (hs_ball p hp)).hasFDerivAt
      have hlp : HasDerivAt (fun t : ℝ ↦ (x, y, t)) (0, 0, 1) p :=
        (hasDerivAt_const p x).prodMk ((hasDerivAt_const p y).prodMk (hasDerivAt_id p))
      have hc := hdF.comp_hasDerivAt p hlp
      have hz : (fderiv ℝ F (x, y, p)) (0, 0, 1) = 0 := hB0 (x, y, p) (hs_ball p hp)
      exact hc.congr_deriv hz
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun p hp ↦ (hline p hp).differentiableAt.differentiableWithinAt)
      (fun p hp ↦ (hline p hp).deriv)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hshift_ball : dist (q.1.1, q.1.2.1, q.1.2.2 + δ) q.1 < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    simp only [Real.dist_eq, sub_self, abs_zero, add_sub_cancel_left, abs_of_pos hδ]
    exact ⟨hρ, hρ, by linarith⟩
  have hdirX : ∀ p : ℝ, dist (q.1.1, q.1.2.1, p) q.1 < ρ →
      deriv (fun x ↦ F (x, q.1.2.1, p)) q.1.1 = coordDerivX F (q.1.1, q.1.2.1, p) :=
    fun p hp ↦ by
      have hdF := (hball_diff (q.1.1, q.1.2.1, p) hp).hasFDerivAt
      have hl : HasDerivAt (fun x : ℝ ↦ (x, q.1.2.1, p)) (1, 0, 0) q.1.1 :=
        (hasDerivAt_id q.1.1).prodMk
          ((hasDerivAt_const q.1.1 q.1.2.1).prodMk (hasDerivAt_const q.1.1 p))
      exact (hdF.comp_hasDerivAt q.1.1 hl).deriv
  have hdirY : ∀ p : ℝ, dist (q.1.1, q.1.2.1, p) q.1 < ρ →
      deriv (fun y ↦ F (q.1.1, y, p)) q.1.2.1 = coordDerivY F (q.1.1, q.1.2.1, p) :=
    fun p hp ↦ by
      have hdF := (hball_diff (q.1.1, q.1.2.1, p) hp).hasFDerivAt
      have hl : HasDerivAt (fun y : ℝ ↦ (q.1.1, y, p)) (0, 1, 0) q.1.2.1 :=
        (hasDerivAt_const q.1.2.1 q.1.1).prodMk
          ((hasDerivAt_id q.1.2.1).prodMk (hasDerivAt_const q.1.2.1 p))
      exact (hdF.comp_hasDerivAt q.1.2.1 hl).deriv
  have hevX : (fun x ↦ F (x, q.1.2.1, q.1.2.2 + δ)) =ᶠ[𝓝 q.1.1]
      fun x ↦ F (x, q.1.2.1, q.1.2.2) := by
    filter_upwards [Metric.ball_mem_nhds q.1.1 hδ] with x hx
    exact hconst_p x q.1.2.1 (by simpa [Real.dist_eq] using hx) (by simp [hδ])
  have hevY : (fun y ↦ F (q.1.1, y, q.1.2.2 + δ)) =ᶠ[𝓝 q.1.2.1]
      fun y ↦ F (q.1.1, y, q.1.2.2) := by
    filter_upwards [Metric.ball_mem_nhds q.1.2.1 hδ] with y hy
    exact hconst_p q.1.1 y (by simp [hδ]) (by simpa [Real.dist_eq] using hy)
  have hq_eta : (q.1.1, q.1.2.1, q.1.2.2) = q.1 := by rcases q with ⟨⟨x, y, p⟩, hq⟩; rfl
  have hq_ball : dist (q.1.1, q.1.2.1, q.1.2.2) q.1 < ρ := by rw [hq_eta, dist_self]; exact hρ
  have hFX_eq : coordDerivX F (q.1.1, q.1.2.1, q.1.2.2 + δ) = coordDerivX F q.1 := by
    rw [← hdirX _ hshift_ball, hevX.deriv_eq, hdirX _ hq_ball, hq_eta]
  have hFY_eq : coordDerivY F (q.1.1, q.1.2.1, q.1.2.2 + δ) = coordDerivY F q.1 := by
    rw [← hdirY _ hshift_ball, hevY.deriv_eq, hdirY _ hq_ball, hq_eta]
  have hAq := hA0 q.1 (by rw [dist_self]; exact hρ)
  have hAshift := hA0 (q.1.1, q.1.2.1, q.1.2.2 + δ) hshift_ball
  rw [hFX_eq, hFY_eq] at hAshift
  dsimp only at hAshift
  have hFY0 : coordDerivY F q.1 = 0 := by
    have hmul : δ * coordDerivY F q.1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hδ)
  rw [hFY0, mul_zero, add_zero] at hAq
  have hFX0 : coordDerivX F q.1 = 0 := hAq
  have hFP0 : coordDerivP F q.1 = 0 := hB0 q.1 (by rw [dist_self]; exact hρ)
  obtain ⟨w, hw⟩ := (Φ.isInvertible_mfderiv (by simp) (x := q)).surjective
    ((jetTangentEquiv (Φ q)).symm (1, 0, 0))
  have hw1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q w).1 = 1 := by
    rw [hw]; simp
  have hw0 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ q w).1 = 0 := by
    rw [← mvfderiv_fst_comp_val, tangentSpace_decomp w]
    simp only [map_add, map_smul, smul_eq_mul, ← jetPartialX_apply, ← jetPartialY_apply,
      ← jetPartialP_apply, hF_sub, jetPartialX_comp_subtype_val, jetPartialY_comp_subtype_val,
      jetPartialP_comp_subtype_val, hFX0, hFY0, hFP0, mul_zero, add_zero]
  linarith

/-- Curve-geometric characterization of contact transformations: a diffeomorphism `Φ : U ≃ₘ V`
between open subsets of `J¹` is a contactomorphism if and only if it maps the Legendrian 1-graph
of every `C²` function `y = f(x)` to the Legendrian lift of its planar projection wherever the
projected `X`-derivative is nonzero. -/
theorem isContactomorphism_opens_iff_preserves_graph_legendrianLift
    {U V : Opens (ℝ × ℝ × ℝ)} (Φ : U ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ V) :
    Φ.IsContactomorphism (jetContactFormOn U) (jetContactFormOn V) ↔
      ∀ (f : ℝ → ℝ) (x₀ : ℝ) (c : ℝ → U),
        ContDiffAt ℝ 2 f x₀ →
        (∀ᶠ x in 𝓝 x₀, (c x).1 = legendrianLift id f x) →
        deriv (fun x ↦ (Φ (c x)).1.1) x₀ ≠ 0 →
        legendrianLift (fun x ↦ (Φ (c x)).1.1) (fun x ↦ (Φ (c x)).1.2.1) x₀ = (Φ (c x₀)).1 := by
  constructor
  · intro hΦ f x₀ c hf hc hX'
    exact (isContactomorphism_opens_maps_legendrianLift hΦ contDiffAt_id hf
      (by simp) hc).2 hX'
  · intro hpres
    rw [isContactomorphism_opens_iff_pde]
    have h_at_nondeg : ∀ q' : U,
        (jetPartialP (fun x ↦ (Φ x).1.1) q' ≠ 0 ∨
          jetPartialX (fun x ↦ (Φ x).1.1) q' +
            q'.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q' ≠ 0) →
        (Φ q').1.2.2 * jetPartialP (fun x ↦ (Φ x).1.1) q' =
            jetPartialP (fun x ↦ (Φ x).1.2.1) q' ∧
          (Φ q').1.2.2 *
              (jetPartialX (fun x ↦ (Φ x).1.1) q' +
                q'.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q') =
            jetPartialX (fun x ↦ (Φ x).1.2.1) q' +
              q'.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q' := by
      intro q' hnondeg
      refine pde_of_linear_pencil hnondeg fun k hk ↦ ?_
      let x₀ : ℝ := q'.1.1
      let y₀ : ℝ := q'.1.2.1
      let p₀ : ℝ := q'.1.2.2
      let fk : ℝ → ℝ := fun x ↦ y₀ + p₀ * (x - x₀) + (k / 2) * (x - x₀) ^ 2
      have hfk_cd : ContDiffAt ℝ 2 fk x₀ := by
        refine (contDiffAt_const.add
          (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))).add
            (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow 2))
      have hfk_deriv : ∀ x : ℝ, deriv fk x = p₀ + k * (x - x₀) := fun x ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
        have hd : HasDerivAt fk (0 + p₀ * 1 + (k / 2) * ((2 : ℝ) * (x - x₀) ^ (2 - 1) * 1)) x :=
          ((hasDerivAt_const x y₀).add (h1.const_mul p₀)).add ((h1.pow 2).const_mul (k / 2))
        rw [hd.deriv]; ring
      have hlift_eq : legendrianLift id fk = fun x ↦ (x, fk x, p₀ + k * (x - x₀)) := by
        funext x; rw [legendrianLift_apply, deriv_id, div_one, hfk_deriv]; rfl
      have hlift_x0 : legendrianLift id fk x₀ = q'.1 := by
        rw [hlift_eq]; dsimp only [fk, x₀, y₀, p₀]
        rcases q' with ⟨⟨x, y, p⟩, hq'⟩; ext <;> dsimp <;> ring
      have hlift_cont : Continuous (legendrianLift id fk) := by
        rw [hlift_eq]
        refine continuous_id.prodMk ?_
        refine ((continuous_const.add
          (continuous_const.mul (continuous_id.sub continuous_const))).add
            (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))).prodMk
              (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      let ck : ℝ → U := fun x ↦ (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q').symm (legendrianLift id fk x)
      have hck_mem : ∀ {x : ℝ}, legendrianLift id fk x ∈ U → (ck x).1 = legendrianLift id fk x :=
        fun {x} hx ↦ by
          have hxt : legendrianLift id fk x ∈ (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q').target := by
            rwa [U.extChartAt_opens_target q']
          have hrinv := (extChartAt 𝓘(ℝ, ℝ × ℝ × ℝ) q').right_inv hxt
          simpa [ck, extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
            using hrinv
      have hck_x0 : ck x₀ = q' :=
        Subtype.ext ((hck_mem (hlift_x0.symm ▸ q'.2)).trans hlift_x0)
      have hck_ev : ∀ᶠ x in 𝓝 x₀, (ck x).1 = legendrianLift id fk x := by
        filter_upwards [hlift_cont.continuousAt.eventually (hlift_x0.symm ▸ U.isOpen.mem_nhds q'.2)]
          with x hx
        exact hck_mem hx
      have hγ_deriv : HasDerivAt (legendrianLift id fk) (1, p₀, k) x₀ := by
        rw [hlift_eq]
        have h1 : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
        have hdf0 : HasDerivAt fk p₀ x₀ := by
          have hd := ((hasDerivAt_const x₀ y₀).add (h1.const_mul p₀)).add
            ((h1.pow 2).const_mul (k / 2))
          exact hd.congr_deriv (by ring)
        have hdp0 : HasDerivAt (fun x ↦ p₀ + k * (x - x₀)) k x₀ :=
          ((hasDerivAt_const x₀ p₀).add (h1.const_mul k)).congr_deriv (by ring)
        exact (hasDerivAt_id x₀).prodMk (hdf0.prodMk hdp0)
      obtain ⟨hdX, hdY⟩ := hasDerivAt_opens_along_curve Φ hck_ev hγ_deriv
      rw [hck_x0] at hdX hdY
      have hdX_val : deriv (fun x ↦ (Φ (ck x)).1.1) x₀ =
          (jetPartialX (fun x ↦ (Φ x).1.1) q' + q'.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) q') +
            k * jetPartialP (fun x ↦ (Φ x).1.1) q' := by
        rw [hdX.deriv]; dsimp only [p₀]; ring
      have hdY_val : deriv (fun x ↦ (Φ (ck x)).1.2.1) x₀ =
          (jetPartialX (fun x ↦ (Φ x).1.2.1) q' +
              q'.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) q') +
            k * jetPartialP (fun x ↦ (Φ x).1.2.1) q' := by
        rw [hdY.deriv]; dsimp only [p₀]; ring
      have hX_ne : deriv (fun x ↦ (Φ (ck x)).1.1) x₀ ≠ 0 := by rwa [hdX_val]
      have hres := congrArg (fun r ↦ r.2.2) (hpres fk x₀ ck hfk_cd hck_ev hX_ne)
      rw [legendrianLift_snd_snd, hck_x0] at hres
      have hmul := (div_eq_iff hX_ne).mp hres
      rw [hdY_val, hdX_val] at hmul
      linarith
    intro q
    let F : ℝ × ℝ × ℝ → ℝ := fun r ↦ (extendJetMap Φ q r).1
    let G : ℝ × ℝ × ℝ → ℝ := fun r ↦ (extendJetMap Φ q r).2.1
    let H : ℝ × ℝ × ℝ → ℝ := fun r ↦ (extendJetMap Φ q r).2.2
    have hF_sub : (fun x : U ↦ (Φ x).1.1) = fun x : U ↦ F x.1 := by
      funext x; dsimp only [F]; rw [extendJetMap_of_mem Φ q x.2]
    have hG_sub : (fun x : U ↦ (Φ x).1.2.1) = fun x : U ↦ G x.1 := by
      funext x; dsimp only [G]; rw [extendJetMap_of_mem Φ q x.2]
    have hchoose : ∀ n : ℕ, ∃ qn : U, dist qn.1 q.1 < 1 / ((n : ℝ) + 1) ∧
        ((Φ qn).1.2.2 * jetPartialP (fun x ↦ (Φ x).1.1) qn =
            jetPartialP (fun x ↦ (Φ x).1.2.1) qn ∧
          (Φ qn).1.2.2 *
              (jetPartialX (fun x ↦ (Φ x).1.1) qn +
                qn.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.1) qn) =
            jetPartialX (fun x ↦ (Φ x).1.2.1) qn +
              qn.1.2.2 * jetPartialY (fun x ↦ (Φ x).1.2.1) qn) := fun n ↦ by
      have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) :=
        one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      obtain ⟨qn, hdist, hnd⟩ := exists_denom_ne_zero_near Φ q hn_pos
      exact ⟨qn, hdist, h_at_nondeg qn hnd⟩
    choose seq hseq_dist hseq_pde using hchoose
    have hseq_tendsto : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 q.1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ lt_trans (hseq_dist n) ?_⟩
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 :=
        add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
      have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      exact (one_div_lt hε hn1_pos).mp (lt_trans hN (by linarith))
    have hcd := contDiffAt_extendJetMap Φ q q
    have hcdF : ContDiffAt ℝ ∞ F q.1 := contDiffAt_fst.comp q.1 hcd
    have hcdG : ContDiffAt ℝ ∞ G q.1 := contDiffAt_snd.fst.comp q.1 hcd
    have hcontH : ContinuousAt H q.1 := (contDiffAt_snd.snd.comp q.1 hcd).continuousAt
    have hcontFX : ContinuousAt (coordDerivX F) q.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0, 0)).continuous.continuousAt.comp
        (hcdF.continuousAt_fderiv (by simp))
    have hcontFY : ContinuousAt (coordDerivY F) q.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1, 0)).continuous.continuousAt.comp
        (hcdF.continuousAt_fderiv (by simp))
    have hcontFP : ContinuousAt (coordDerivP F) q.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).continuous.continuousAt.comp
        (hcdF.continuousAt_fderiv (by simp))
    have hcontGX : ContinuousAt (coordDerivX G) q.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (1, 0, 0)).continuous.continuousAt.comp
        (hcdG.continuousAt_fderiv (by simp))
    have hcontGY : ContinuousAt (coordDerivY G) q.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 1, 0)).continuous.continuousAt.comp
        (hcdG.continuousAt_fderiv (by simp))
    have hcontGP : ContinuousAt (coordDerivP G) q.1 :=
      (ContinuousLinearMap.apply ℝ ℝ (0, 0, 1)).continuous.continuousAt.comp
        (hcdG.continuousAt_fderiv (by simp))
    have hH_val : ∀ x : U, (Φ x).1.2.2 = H x.1 := fun x ↦ by
      dsimp only [H]; rw [extendJetMap_of_mem Φ q x.2]
    rw [hH_val q, hF_sub, hG_sub, jetPartialX_comp_subtype_val, jetPartialY_comp_subtype_val,
      jetPartialP_comp_subtype_val, jetPartialX_comp_subtype_val, jetPartialY_comp_subtype_val,
      jetPartialP_comp_subtype_val]
    have hp_seq : ∀ n, H (seq n).1 * coordDerivP F (seq n).1 = coordDerivP G (seq n).1 := fun n ↦ by
      have hp1 := (hseq_pde n).1
      rwa [hH_val (seq n), hF_sub, hG_sub, jetPartialP_comp_subtype_val,
        jetPartialP_comp_subtype_val] at hp1
    have hxy_seq : ∀ n, H (seq n).1 *
        (coordDerivX F (seq n).1 + (seq n).1.2.2 * coordDerivY F (seq n).1) =
        coordDerivX G (seq n).1 + (seq n).1.2.2 * coordDerivY G (seq n).1 := fun n ↦ by
      have hp2 := (hseq_pde n).2
      rwa [hH_val (seq n), hF_sub, hG_sub, jetPartialX_comp_subtype_val,
        jetPartialY_comp_subtype_val, jetPartialX_comp_subtype_val,
        jetPartialY_comp_subtype_val] at hp2
    have hcontP : ContinuousAt (fun r : ℝ × ℝ × ℝ ↦ r.2.2) q.1 := continuous_snd.snd.continuousAt
    refine ⟨tendsto_nhds_unique ((hcontH.mul hcontFP).tendsto.comp hseq_tendsto)
        ((hcontGP.tendsto.comp hseq_tendsto).congr fun n ↦ (hp_seq n).symm),
      tendsto_nhds_unique
        ((hcontH.mul (hcontFX.add (hcontP.mul hcontFY))).tendsto.comp hseq_tendsto)
        (((hcontGX.add (hcontP.mul hcontGY)).tendsto.comp hseq_tendsto).congr
          fun n ↦ (hxy_seq n).symm)⟩

end Papers.arxiv_2512_22943

end
