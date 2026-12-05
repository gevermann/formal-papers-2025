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

public import PaperLib.Geometry.HyperbolicPolyhedra.Horosphere
public import PaperLib.Geometry.Lorentzian.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lorentz--Minkowski Spacetime and Future Light Cone (`arXiv:2508.13852`)

Canonical Lorentz--Minkowski metric `g = -dt² + ⟪·, ·⟫_E` on `ℝ × E`, signature `(dim E, 1)`,
flatness of its Levi-Civita connection, future light cone `Λ⁺`, and defining potential
`F(t, x) = -t² + ‖x‖²` (Sections 2.1 and 4 of `arXiv:2508.13852v1`).

## Main declarations

- `minkowskiTimeVec`, `minkowskiLightConeF`, `minkowskiBilinCLM`, `futureLightCone`,
  `futureLightCone_eq_positiveLightCone`, `minkowskiLightConeF_eq_lorentzForm`.
- `minkowskiMetric`, `signature_minkowskiMetric`, `isLorentzianMetric_minkowskiMetric`,
  `leviCivitaConnection_minkowskiMetric_apply`, `leviCivitaConnection_minkowskiMetric_const`,
  `curvatureTensor_minkowskiMetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Module Set
  TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section TimeVec
variable (E : Type*) [Zero E]

/-- The canonical unit timelike vector `e₁ = (1, 0)` in `ℝ × E`. -/
def minkowskiTimeVec : ℝ × E := (1, 0)

/-- Unfolding lemma for `minkowskiTimeVec`. -/
lemma minkowskiTimeVec_def : minkowskiTimeVec E = (1, 0) := by rfl

/-- First coordinate of `minkowskiTimeVec`. -/
@[simp, grind =]
lemma minkowskiTimeVec_fst : (minkowskiTimeVec E).1 = 1 := by rfl

/-- Second coordinate of `minkowskiTimeVec`. -/
@[simp, grind =]
lemma minkowskiTimeVec_snd : (minkowskiTimeVec E).2 = 0 := by rfl

end TimeVec

section LightConeF
variable (E : Type*) [NormedAddCommGroup E]

/-- Defining potential `F(t, x) = -t² + ‖x‖²` for the Minkowski light cone. -/
def minkowskiLightConeF (p : ℝ × E) : ℝ := -p.1 ^ 2 + ‖p.2‖ ^ 2

/-- Unfolding lemma for `minkowskiLightConeF`. -/
lemma minkowskiLightConeF_def (p : ℝ × E) :
    minkowskiLightConeF E p = -p.1 ^ 2 + ‖p.2‖ ^ 2 := by rfl

/-- Pointwise evaluation of `minkowskiLightConeF`. -/
@[simp, grind =]
lemma minkowskiLightConeF_apply (p : ℝ × E) :
    minkowskiLightConeF E p = -p.1 ^ 2 + ‖p.2‖ ^ 2 := by rfl

end LightConeF

section MinkowskiForm
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuous bilinear Minkowski form `(u, v) ↦ ⟪u.2, v.2⟫_ℝ - u.1 * v.1` on `ℝ × E`. -/
def minkowskiBilinCLM : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ where
  toFun u := TauCeti.lorentzForm u
  map_add' := TauCeti.lorentzForm.map_add'
  map_smul' c u := by simp
  cont := TauCeti.lorentzForm.cont

/-- Unfolding lemma for `minkowskiBilinCLM`. -/
lemma minkowskiBilinCLM_def (u v : ℝ × E) :
    minkowskiBilinCLM E u v = TauCeti.lorentzForm u v := by rfl

/-- Pointwise evaluation of `minkowskiBilinCLM`. -/
@[simp, grind =]
lemma minkowskiBilinCLM_apply (u v : ℝ × E) :
    minkowskiBilinCLM E u v = ⟪u.2, v.2⟫_ℝ - u.1 * v.1 := by
  rw [minkowskiBilinCLM_def, TauCeti.lorentzForm_apply]

/-- Equality between `minkowskiBilinCLM` and `TauCeti.lorentzForm`. -/
lemma minkowskiBilinCLM_eq_lorentzForm (u v : ℝ × E) :
    minkowskiBilinCLM E u v = TauCeti.lorentzForm u v := by rfl

/-- Symmetry of `(minkowskiBilinCLM E).toBilinForm`. -/
theorem isSymm_minkowskiBilinCLM : (minkowskiBilinCLM E).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp [real_inner_comm, mul_comm]⟩

/-- Nondegeneracy of `(minkowskiBilinCLM E).toBilinForm`. -/
theorem nondegenerate_minkowskiBilinCLM : (minkowskiBilinCLM E).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : ℝ × E, (∀ v, (minkowskiBilinCLM E).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    have hv := hu (-u.1, u.2)
    simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiBilinCLM_apply,
      real_inner_self_eq_norm_sq, mul_neg, sub_neg_eq_add] at hv
    have h1 : u.1 * u.1 = 0 := by nlinarith [sq_nonneg ‖u.2‖]
    have h2 : ‖u.2‖ ^ 2 = 0 := by nlinarith [mul_self_nonneg u.1]
    exact Prod.ext (mul_self_eq_zero.mp h1) (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(isSymm_minkowskiBilinCLM E).eq]; exact hv u⟩

/-- `minkowskiTimeVec E` is unit timelike: `g(e₁, e₁) = -1`. -/
@[grind =]
lemma minkowskiBilinCLM_minkowskiTimeVec_self :
    minkowskiBilinCLM E (minkowskiTimeVec E) (minkowskiTimeVec E) = -1 := by
  simp [minkowskiTimeVec_def]

/-- The future light cone `Λ⁺ = {p ∈ ℝ × E | lorentzForm p p = 0 ∧ 0 < p.1}`. -/
def futureLightCone : Set (ℝ × E) :=
  {p | TauCeti.lorentzForm p p = 0 ∧ 0 < p.1}

/-- Unfolding lemma for `futureLightCone`. -/
lemma futureLightCone_def :
    futureLightCone E = {p | TauCeti.lorentzForm p p = 0 ∧ 0 < p.1} := by rfl

/-- Membership characterization for `futureLightCone`. -/
@[simp, grind =]
lemma mem_futureLightCone {p : ℝ × E} :
    p ∈ futureLightCone E ↔ TauCeti.lorentzForm p p = 0 ∧ 0 < p.1 := by exact Iff.rfl

/-- Agreement between `futureLightCone E` and `TauCeti.Hyperboloid.positiveLightCone E`. -/
theorem futureLightCone_eq_positiveLightCone :
    futureLightCone E = TauCeti.Hyperboloid.positiveLightCone E := by
  ext p
  rw [mem_futureLightCone, TauCeti.Hyperboloid.mem_positiveLightCone, TauCeti.lorentzForm_self,
    neg_eq_zero, and_comm]

/-- `minkowskiLightConeF E p` equals `TauCeti.lorentzForm p p`. -/
theorem minkowskiLightConeF_eq_lorentzForm (p : ℝ × E) :
    minkowskiLightConeF E p = TauCeti.lorentzForm p p := by
  rw [minkowskiLightConeF_def, TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq, sq]; ring

/-- Constant Lorentzian Minkowski metric `g = -dt² + ⟪·, ·⟫_E` on `ℝ × E`. -/
def minkowskiMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × E)) (M := ℝ × E) where
  toContMDiffSection :=
    ⟨fun _ ↦ minkowskiBilinCLM E, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (I := 𝓘(ℝ, ℝ × E)) (F₁ := ℝ × E) (V := TangentSpace 𝓘(ℝ, ℝ × E))
        (F₂ := (ℝ × E) →L[ℝ] ℝ)
        (W := fun x : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) x →L[ℝ] ℝ)
        (c := fun _ ↦ minkowskiBilinCLM E) fun a x _ hx₂ ↦ ?_
      refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, ℝ × E) x →L[ℝ] ℝ :=
        (minkowskiBilinCLM E ∘SL (1 : (ℝ × E) →L[ℝ] (ℝ × E))) u
      change ((trivializationAt ((ℝ × E) →L[ℝ] ℝ)
          (fun y : ℝ × E ↦ TangentSpace 𝓘(ℝ, ℝ × E) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only
      rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := isSymm_minkowskiBilinCLM E
  nondegenerate _ := nondegenerate_minkowskiBilinCLM E

/-- Pointwise evaluation of `minkowskiMetric`. -/
@[simp, grind =]
lemma minkowskiMetric_apply (x : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) x) :
    minkowskiMetric E x u v = minkowskiBilinCLM E u v := by rfl

section MinkowskiMetricFD

variable [FiniteDimensional ℝ E]

/-- The Minkowski metric on `ℝ × E` has signature `(finrank ℝ E, 1)` everywhere. -/
@[simp, grind =]
theorem signature_minkowskiMetric (x : ℝ × E) :
    (minkowskiMetric E).signature x = (Module.finrank ℝ E, 1) := by
  let Q : _root_.QuadraticForm ℝ (ℝ × E) := (minkowskiBilinCLM E).toBilinForm.toQuadraticMap
  let Q₁ : _root_.QuadraticForm ℝ ℝ := (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.toQuadraticMap
  let Q₂ : _root_.QuadraticForm ℝ E := (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).toBilinForm.toQuadraticMap
  have hQ : Q = Q₁.prod Q₂ := by
    ext ⟨t, v⟩
    simp only [Q, Q₁, Q₂, QuadraticMap.prod_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      ContinuousLinearMap.toBilinForm_apply, minkowskiBilinCLM_apply,
      neg_apply, ContinuousLinearMap.mul_apply']
    rw [innerSL_apply_apply ℝ]; ring
  have hq1_pos : _root_.sigPos Q₁ = 0 :=
    (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero Q₁).mp fun t ↦ by
      change -(t * t) ≤ 0; nlinarith [mul_self_nonneg t]
  have hq1_nd : Q₁.Nondegenerate :=
    (show (-ContinuousLinearMap.mul ℝ ℝ).toBilinForm.Nondegenerate from
      ⟨fun u hu ↦ by simpa using hu 1, fun w hw ↦ by simpa using hw 1⟩).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun u v ↦ by simp [mul_comm]⟩)
  have hq1_sum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₁ hq1_nd
  rw [Module.finrank_self, hq1_pos, zero_add] at hq1_sum
  have hq2_posdef : Q₂.PosDef := fun v hv ↦ by
    simpa [Q₂, LinearMap.BilinMap.toQuadraticMap_apply, ContinuousLinearMap.toBilinForm_apply,
      innerSL_apply_apply ℝ, real_inner_self_eq_norm_sq] using real_inner_self_pos.mpr hv
  have hq2_neg : _root_.sigNeg Q₂ = 0 :=
    (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q₂).mp hq2_posdef |>.1
  have hq2_nd : Q₂.Nondegenerate :=
    (show (innerSL ℝ (E := E)).toBilinForm.Nondegenerate from
      ⟨fun u hu ↦ inner_self_eq_zero.mp (hu u),
        fun w hw ↦ inner_self_eq_zero.mp (hw w)⟩).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp ⟨fun u v ↦ real_inner_comm _ _⟩)
  have hq2_sum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₂ hq2_nd
  rw [hq2_neg, add_zero] at hq2_sum
  have hq_fst : _root_.sigPos ((minkowskiMetric E x).toBilinForm.toQuadraticMap) =
      _root_.sigPos Q := by rfl
  have hq_snd : _root_.sigNeg ((minkowskiMetric E x).toBilinForm.toQuadraticMap) =
      _root_.sigNeg Q := by rfl
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, hq_fst, hQ, QuadraticForm.sigPos_prod,
      hq1_pos, hq2_sum, zero_add]
  · rw [ContMDiffNondegenerateMetric.signature_snd, hq_snd, hQ, QuadraticForm.sigNeg_prod,
      hq1_sum, hq2_neg, add_zero]

/-- `minkowskiMetric E` is a smooth Lorentzian metric of spatial dimension `finrank ℝ E`. -/
theorem isLorentzianMetric_minkowskiMetric :
    IsLorentzianMetric (Module.finrank ℝ E) (minkowskiMetric E) :=
  (isLorentzianMetric_iff _ _).mpr (signature_minkowskiMetric E)

/-- The Levi-Civita connection of `minkowskiMetric E` on a differentiable vector field is the
ordinary Fréchet derivative. -/
theorem leviCivitaConnection_minkowskiMetric_apply
    {Y : Π x : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) x} {x : ℝ × E}
    (hY : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent
      (fun y ↦ TotalSpace.mk' (ℝ × E) y (Y y)) x)
    (v : TangentSpace 𝓘(ℝ, ℝ × E) x) :
    (minkowskiMetric E).leviCivitaConnection Y x v =
      (NormedSpace.fromTangentSpace x).symm
        (fderiv ℝ (fun y : ℝ × E ↦ NormedSpace.fromTangentSpace y (Y y)) x
          (NormedSpace.fromTangentSpace x v)) := by
  let g := minkowskiMetric E
  let v₀ : ℝ × E := NormedSpace.fromTangentSpace x v
  let X : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y := fun _ ↦ v₀
  let Yf : ℝ × E → ℝ × E := fun y ↦ NormedSpace.fromTangentSpace y (Y y)
  have hYf_eq : Yf = Y := funext fun y ↦ NormedSpace.fromTangentSpace_apply y (Y y)
  have hv₀_eq : v₀ = v := NormedSpace.fromTangentSpace_apply x v
  have hX : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent
      (fun y ↦ TotalSpace.mk' (ℝ × E) y (X y)) x :=
    ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2 contDiff_const).mdifferentiableAt
      (by simp)
  have hfY : DifferentiableAt ℝ Y x :=
    (mdifferentiableAt_vectorSpace_iff_differentiableAt (E := ℝ × E)).mp hY
  have hfYf : DifferentiableAt ℝ Yf x := hYf_eq ▸ hfY
  have hmdYf : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) Yf x :=
    mdifferentiableAt_iff_differentiableAt.mpr hfYf
  have hZ : ∀ w : ℝ × E,
      minkowskiBilinCLM E (NormedSpace.fromTangentSpace x (g.leviCivitaConnection Y x v)) w =
        minkowskiBilinCLM E (fderiv ℝ Yf x v₀) w := by
    intro w
    let Z : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y := fun _ ↦ w
    have hZd : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent
        (fun y ↦ TotalSpace.mk' (ℝ × E) y (Z y)) x :=
      ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
        contDiff_const).mdifferentiableAt (by simp)
    have hkos := g.two_apply_leviCivitaConnection_eq_koszul hX hY hZd
    rw [ContMDiffNondegenerateMetric.koszul_apply] at hkos
    have hmv1 : mvfderiv 𝓘(ℝ, ℝ × E) (fun y ↦ g y (Y y) (Z y)) x (X x) =
        minkowskiBilinCLM E (fderiv ℝ Yf x v₀) w := by
      have hf : (fun y ↦ g y (Y y) (Z y)) = ((minkowskiBilinCLM E).flip w) ∘ Yf :=
        funext fun y ↦ by
          change minkowskiBilinCLM E (Y y) w = minkowskiBilinCLM E (Yf y) w
          rw [hYf_eq]
      rw [hf, ContinuousLinearMap.mvfderiv_comp_apply ((minkowskiBilinCLM E).flip w) hmdYf,
        ContinuousLinearMap.flip_apply, TauCeti.mvfderiv_eq_fderiv_apply]
    have hmv2 : mvfderiv 𝓘(ℝ, ℝ × E) (fun y ↦ g y (Z y) (X y)) x (Y x) = 0 := by
      have hc : (fun y ↦ g y (Z y) (X y)) = fun _ ↦ minkowskiBilinCLM E w v₀ := rfl
      rw [hc, mvfderiv_const, zero_apply]
    have hmv3 : mvfderiv 𝓘(ℝ, ℝ × E) (fun y ↦ g y (X y) (Y y)) x (Z x) =
        minkowskiBilinCLM E v₀ (fderiv ℝ Yf x w) := by
      have hf : (fun y ↦ g y (X y) (Y y)) = (minkowskiBilinCLM E v₀) ∘ Yf :=
        funext fun y ↦ by
          change minkowskiBilinCLM E (X y) (Y y) = minkowskiBilinCLM E v₀ (Yf y)
          rw [hYf_eq]
      rw [hf, ContinuousLinearMap.mvfderiv_comp_apply (minkowskiBilinCLM E v₀) hmdYf,
        TauCeti.mvfderiv_eq_fderiv_apply]
    have hbr1 : mlieBracket 𝓘(ℝ, ℝ × E) X Y x =
        (NormedSpace.fromTangentSpace x).symm (fderiv ℝ Yf x v₀) := by
      rw [show X = fun _ ↦ v₀ from rfl, mlieBracket_const_left_model_space v₀ Y x, hYf_eq]; rfl
    have hbr2 : mlieBracket 𝓘(ℝ, ℝ × E) X Z x = 0 := by
      rw [show X = fun _ ↦ v₀ from rfl, show Z = fun _ ↦ w from rfl]
      exact mlieBracket_const_model_space v₀ w x
    have hbr3 : mlieBracket 𝓘(ℝ, ℝ × E) Y Z x =
        -((NormedSpace.fromTangentSpace x).symm (fderiv ℝ Yf x w)) := by
      rw [show Z = fun _ ↦ w from rfl, mlieBracket_const_right_model_space Y w x, hYf_eq]; rfl
    rw [hmv1, hmv2, hmv3, hbr1, hbr2, hbr3] at hkos
    have hx_eq : X x = v := hv₀_eq
    rw [hx_eq] at hkos
    have hsec (a b : TangentSpace 𝓘(ℝ, ℝ × E) x) :
        g.toContMDiffSection x a b =
          minkowskiBilinCLM E (NormedSpace.fromTangentSpace x a)
            (NormedSpace.fromTangentSpace x b) := rfl
    have hfs (u : ℝ × E) :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm u) = u := rfl
    simp only [hsec] at hkos
    simp only [map_zero, zero_apply, map_neg, neg_apply, hfs] at hkos
    have hz_eq : NormedSpace.fromTangentSpace x (Z x) = w := rfl
    have hv_eq : NormedSpace.fromTangentSpace x v = v₀ := rfl
    have hsym : minkowskiBilinCLM E (fderiv ℝ Yf x w) v₀ =
        minkowskiBilinCLM E v₀ (fderiv ℝ Yf x w) :=
      (isSymm_minkowskiBilinCLM E).eq (fderiv ℝ Yf x w) v₀
    rw [hz_eq, hv_eq, hsym] at hkos
    linarith
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (g.leviCivitaConnection Y x v - (NormedSpace.fromTangentSpace x).symm
      (fderiv ℝ Yf x v₀)) w = 0
  rw [map_sub, sub_apply, minkowskiMetric_apply, minkowskiMetric_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  have hZw := hZ (NormedSpace.fromTangentSpace x w)
  change minkowskiBilinCLM E (NormedSpace.fromTangentSpace x (g.leviCivitaConnection Y x v))
      (NormedSpace.fromTangentSpace x w) -
    minkowskiBilinCLM E (fderiv ℝ Yf x v₀) (NormedSpace.fromTangentSpace x w) = 0
  rw [hZw, sub_self]

/-- Constant vector fields on `ℝ × E` are parallel for `minkowskiMetric E`. -/
@[simp]
theorem leviCivitaConnection_minkowskiMetric_const (a : ℝ × E) (x : ℝ × E)
    (v : TangentSpace 𝓘(ℝ, ℝ × E) x) :
    (minkowskiMetric E).leviCivitaConnection (fun _ ↦ a) x v = 0 := by
  let A : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y := fun _ ↦ a
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent
      (fun y ↦ TotalSpace.mk' (ℝ × E) y (A y)) x :=
    ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
      contDiff_const).mdifferentiableAt (by simp)
  rw [show (fun y : ℝ × E ↦ (a : TangentSpace 𝓘(ℝ, ℝ × E) y)) = A from rfl,
    leviCivitaConnection_minkowskiMetric_apply E hA v]
  have hconst : (fun y : ℝ × E ↦ NormedSpace.fromTangentSpace y (A y)) = fun _ ↦ a :=
    funext fun y ↦ NormedSpace.fromTangentSpace_apply y (A y)
  simp [hconst]

/-- Smoothness instance for the Levi-Civita connection of `minkowskiMetric E`. -/
scoped instance instContMDiffCovariantDerivativeMinkowskiMetric :
    (minkowskiMetric E).leviCivitaConnection.ContMDiffCovariantDerivative ∞ :=
  (minkowskiMetric E).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl

/-- `minkowskiMetric E` is flat: its Levi-Civita curvature tensor vanishes identically. -/
@[simp]
theorem curvatureTensor_minkowskiMetric (x : ℝ × E) :
    (minkowskiMetric E).leviCivitaConnection.curvatureTensor x = 0 := by
  let X (a : ℝ × E) : Π y : ℝ × E, TangentSpace 𝓘(ℝ, ℝ × E) y := fun _ ↦ a
  have hX (a : ℝ × E) : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E).tangent ∞
      (fun y ↦ TotalSpace.mk' (ℝ × E) y (X a y)) :=
    (contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2 contDiff_const
  have hX₀ (v : TangentSpace 𝓘(ℝ, ℝ × E) x) : X (NormedSpace.fromTangentSpace x v) x = v := rfl
  have hpar (a : ℝ × E) : (minkowskiMetric E).leviCivitaConnection (X a) = 0 := by
    funext y
    refine ContinuousLinearMap.ext fun w ↦ leviCivitaConnection_minkowskiMetric_const E a y w
  have h0 : (fun y : ℝ × E ↦ (0 : TangentSpace 𝓘(ℝ, ℝ × E) y)) = X 0 := rfl
  ext u v w
  rw [← hX₀ u, ← hX₀ v, ← hX₀ w,
    (minkowskiMetric E).leviCivitaConnection.curvatureTensor_apply x (hX _) (hX _) (hX _),
    curvatureOperator_apply]
  simp only [hpar, Pi.zero_apply, zero_apply]
  rw [h0, hpar]
  simp

end MinkowskiMetricFD

end MinkowskiForm

end Papers.arxiv_2508_13852

end
