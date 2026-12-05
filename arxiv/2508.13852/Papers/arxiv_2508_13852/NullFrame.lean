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

public import Papers.arxiv_2508_13852.GRWNullcone
public import Papers.arxiv_2508_13852.LorentzMinkowski
public import Papers.arxiv_2508_13852.SpacelikeImmersion

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Normal Null Frames Along Submanifolds Factoring Through Nullcones (`arXiv:2508.13852`)

Timelike and spacelike coordinate functions `u = π_I ∘ ψ`, `φ = π_F ∘ ψ`, tangential projection
`tanProj_grwUnitTimeField`, and future-pointing normal null frames
`{ξ, η}` for GRW nullcones (Proposition 2.2) and Lorentz--Minkowski
light cones (Corollary 2.3).

## Main declarations

- `timelikeCoord`, `spacelikeCoord`, `tanProj_grwUnitTimeField`,
  `grwWarpedMetric_norPart_grwUnitTimeField`, `contMDiff_tanPart_grwUnitTimeField`,
  `contMDiff_norPart_grwUnitTimeField`.
- `grwNullXi`, `grwUnitTimelikeNu`, `grwNullEta`, `grwNullEta_eq`, `prop_null_frame`.
- `minkowskiNullXi`, `minkowskiNullEta`, `coro_prop_null_frame`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Module Set TauCeti TauCeti.Manifold
  TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2508_13852

section NullFrame

section Coords

variable {S F : Type*}

/-- Timelike coordinate function `u = π_I ∘ ψ : S → ℝ` of a submanifold `ψ : S → U × F`. -/
def timelikeCoord (U : Opens ℝ) (ψ : S → U × F) (p : S) : ℝ := (ψ p).1.1

/-- Unfolding lemma for `timelikeCoord`. -/
lemma timelikeCoord_def (U : Opens ℝ) (ψ : S → U × F) (p : S) :
    timelikeCoord U ψ p = (ψ p).1.1 := by rfl

/-- Spacelike coordinate function `φ = π_F ∘ ψ : S → F` of a submanifold `ψ : S → U × F`. -/
def spacelikeCoord (U : Opens ℝ) (ψ : S → U × F) (p : S) : F := (ψ p).2

/-- Unfolding lemma for `spacelikeCoord`. -/
lemma spacelikeCoord_def (U : Opens ℝ) (ψ : S → U × F) (p : S) :
    spacelikeCoord U ψ p = (ψ p).2 := by rfl

end Coords

section GRWNullFrame

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [FiniteDimensional ℝ EF] [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- **Tangential projection of `∂_t` (`eq:toppartialt`)**: `(∂_t)^⊤ = -∇u`. -/
theorem tanProj_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F} (hψ : MDifferentiable I_S (𝓘(ℝ, ℝ).prod JF) ψ) (p : S) :
    tanProj I_S (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ p
        (grwUnitTimeField (JF := JF) U F (ψ p)) =
      -mgradient I_S (timelikeCoord U ψ) p := by
  symm; rw [eq_tanProj_iff]; intro v
  rw [inner_neg_left, inner_mgradient, grwWarpedMetric_apply,
    tangentSpaceProdEquiv_grwUnitTimeField, fromTangentSpace_openRealUnitField]
  simp only [map_zero, zero_apply, mul_zero, add_zero, one_mul]
  have hsub_fst : MDiffAt (Subtype.val ∘ Prod.fst : U × F → ℝ) (ψ p) :=
    ((contMDiff_subtype_val (n := ∞) (ψ p).1).mdifferentiableAt (by simp)).comp (ψ p)
      mdifferentiableAt_fst
  let w := mfderiv I_S (𝓘(ℝ, ℝ).prod JF) ψ p v
  have hfst : mvfderiv (𝓘(ℝ, ℝ).prod JF) (Subtype.val ∘ Prod.fst : U × F → ℝ) (ψ p) w =
      mvfderiv 𝓘(ℝ, ℝ) (Subtype.val : U → ℝ) (ψ p).1
        (TauCeti.Manifold.tangentSpaceProdEquiv (ψ p) w).1 := by
    rw [TauCeti.mvfderiv_comp_fst_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply]
  rw [show timelikeCoord U ψ = (Subtype.val ∘ Prod.fst : U × F → ℝ) ∘ ψ from rfl,
    mvfderiv_comp_apply p hsub_fst (hψ p) v]
  change -(mvfderiv (𝓘(ℝ, ℝ).prod JF) (Subtype.val ∘ Prod.fst : U × F → ℝ) (ψ p) w) = _
  rw [hfst, mvfderiv_openReal_eq_mul_timeDeriv,
    show (Subtype.val : U → ℝ) = id ∘ Subtype.val from rfl,
    timeDeriv_comp_subtypeVal U differentiableAt_id, deriv_id', mul_one]

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [FiniteDimensional ℝ EF] [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Squared norm of the normal part `(∂_t)^⊥`: `g_grw((∂_t)^⊥, (∂_t)^⊥) = -(1 + ‖∇u‖²)`. -/
theorem grwWarpedMetric_norPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (p : S) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    g_grw (ψ p)
        (norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p)))
        (norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p))) =
      -(1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2) := by
  intro g_grw
  have hsplit := apply_eq_inner_tanProj_add_apply_norPart hψ p
    (grwUnitTimeField (JF := JF) U F (ψ p)) (grwUnitTimeField (JF := JF) U F (ψ p))
  rw [grwWarpedMetric_grwUnitTimeField_self,
    tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable p,
    inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq] at hsplit
  linarith

omit [FiniteDimensional ℝ EF] [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Smoothness of the tangential part `(∂_t)^⊤` along a spacelike isometric immersion `ψ`. -/
theorem contMDiff_tanPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    ContMDiff I_S (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p ↦ TotalSpace.mk' (ℝ × EF) (ψ p)
        (tanPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p)))) := fun p ↦ by
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have htim : timelikeCoord U ψ = Subtype.val ∘ Prod.fst ∘ ψ :=
    funext fun _ ↦ timelikeCoord_def _ _ _
  have hgrad := contMDiff_neg_mgradient (n := ∞)
    ((contMDiff_subtype_val (n := ∞).comp (contMDiff_fst.comp hψ.contMDiff)).of_le (by simp))
  rw [← htim] at hgrad
  refine (contMDiffAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p)
    (hgrad p)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
  dsimp only; rw [tanPart_def, tanProj_grwUnitTimeField I_S U hf hf_pos gF hψ.mdifferentiable q]

omit [FiniteDimensional ℝ EF] [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Smoothness of the normal part `(∂_t)^⊥` along a spacelike isometric immersion `ψ`. -/
theorem contMDiff_norPart_grwUnitTimeField (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    ContMDiff I_S (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p ↦ TotalSpace.mk' (ℝ × EF) (ψ p)
        (norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p)))) := fun p ↦
  (contMDiffAt_add_along I_S
    ((contMDiff_grwUnitTimeField (JF := JF) U (ψ p)).comp p (hψ.contMDiff p))
    (contMDiffAt_neg_along I_S
      (contMDiff_tanPart_grwUnitTimeField I_S U hf hf_pos gF hψ p))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q ↦ by simp only [norPart_def, sub_eq_add_neg])

/-- The canonical null vector field `ξ = (1 / 2) ∇̄F ∘ ψ` along `ψ : S → U × F`. -/
def grwNullXi (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ)
    (ψ : S → U × F) (p : S) : TangentSpace (𝓘(ℝ, ℝ).prod JF) (ψ p) :=
  halfGradNullcone (JF := JF) U f t₀ r (ψ p)

omit [TopologicalSpace S] [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Unfolding lemma for `grwNullXi`. -/
lemma grwNullXi_def (U : Opens ℝ) (f : ℝ → ℝ) (t₀ : ℝ) (r : F → ℝ)
    (ψ : S → U × F) (p : S) :
    grwNullXi (JF := JF) U f t₀ r ψ p = halfGradNullcone (JF := JF) U f t₀ r (ψ p) := by rfl

/-- Future-pointing unit timelike normal field `ν = (∂_t)^⊥ / √(1 + ‖∇u‖²)` along `ψ`. -/
def grwUnitTimelikeNu (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (ψ : S → U × F) (p : S) : TangentSpace (𝓘(ℝ, ℝ).prod JF) (ψ p) :=
  let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
  (Real.sqrt (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2))⁻¹ •
    norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p))

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [FiniteDimensional ℝ EF] [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Unfolding lemma for `grwUnitTimelikeNu`. -/
lemma grwUnitTimelikeNu_def (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (ψ : S → U × F) (p : S) :
    grwUnitTimelikeNu I_S U hf hf_pos gF ψ p =
      (Real.sqrt (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2))⁻¹ •
        norPart I_S (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ p
          (grwUnitTimeField (JF := JF) U F (ψ p)) := by rfl

/-- Conjugate future-pointing null normal vector field
`η = -(1 / (2 ⟨ξ, ν⟩²)) ξ - (1 / ⟨ξ, ν⟩) ν` along `ψ`. -/
def grwNullEta (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (t₀ : ℝ) (r : F → ℝ) (ψ : S → U × F) (p : S) :
    TangentSpace (𝓘(ℝ, ℝ).prod JF) (ψ p) :=
  let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF;
  let xi := grwNullXi (JF := JF) U f t₀ r ψ p;
  let nu := grwUnitTimelikeNu I_S U hf hf_pos gF ψ p;
  -(2 * g_grw (ψ p) xi nu ^ 2)⁻¹ • xi - (g_grw (ψ p) xi nu)⁻¹ • nu

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Unfolding lemma for `grwNullEta`. -/
lemma grwNullEta_def (U : Opens ℝ)
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (t₀ : ℝ) (r : F → ℝ) (ψ : S → U × F) (p : S) :
    grwNullEta I_S U hf hf_pos gF t₀ r ψ p =
      let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF;
      let xi := grwNullXi (JF := JF) U f t₀ r ψ p;
      let nu := grwUnitTimelikeNu I_S U hf hf_pos gF ψ p;
      -(2 * g_grw (ψ p) xi nu ^ 2)⁻¹ • xi - (g_grw (ψ p) xi nu)⁻¹ • nu := by rfl

omit [IsManifold I_S ∞ S] [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma tanProj_grwNullXi_eq_zero (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {ψ : S → U × F}
    (hψ_diff : MDifferentiable I_S (𝓘(ℝ, ℝ).prod JF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ r)
    (hgF : ∀ y u w, gF.inner y u w = inner ℝ u w)
    (hr : ∀ q, MDifferentiableAt JF 𝓘(ℝ) r (spacelikeCoord U ψ q)) (p : S) :
    tanProj I_S (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ p
      (grwNullXi (JF := JF) U f t₀ r ψ p) = 0 := by
  have hpot_diff := mdifferentiableAt_nullconePotential hf hf_pos ht₀ (hr p)
  rw [tanProj_eq_zero_iff]; intro v
  rw [grwNullXi_def, grwWarpedMetric_halfGradNullcone_eq_half_mvfderiv U hf hf_pos gF ht₀
      (hgF (ψ p).2) (hr p), ← mvfderiv_comp_apply p hpot_diff (hψ_diff p) v,
    show (nullconePotential f t₀ r ∘ ψ) = fun _ ↦ (0 : ℝ) from
      funext fun q ↦ (mem_grwFutureNullcone.mp (hcone q)).1,
    mvfderiv_const, zero_apply, mul_zero]

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
/-- Explicit formula for `grwNullEta` (Proposition 2.2, L289):
`η = -(f(u)² (1 + ‖∇u‖²) / (2 conformalTime²)) ξ + (f(u) / conformalTime) ∂_t^⊥`. -/
theorem grwNullEta_eq (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ q, ψ q ∈ grwFutureNullcone U f t₀ r)
    (hgF : ∀ y u w, gF.inner y u w = inner ℝ u w)
    (hr : ∀ q, MDifferentiableAt JF 𝓘(ℝ) r (spacelikeCoord U ψ q)) (p : S) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let u := timelikeCoord U ψ p
    let ctime := conformalTime f t₀ u
    grwNullEta I_S U hf hf_pos gF t₀ r ψ p =
      -((f u ^ 2 * (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2)) / (2 * ctime ^ 2)) •
          grwNullXi (JF := JF) U f t₀ r ψ p +
        (f u / ctime) • norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p)) := by
  intro g_grw u ctime
  have hctime_pos := conformalTime_pos_of_mem_opens (continuousOn_of_contMDiff_subtypeVal hf)
    hf_pos ht₀ (mem_grwFutureNullcone.mp (hcone p)).2
  have hf_ne : f u ≠ 0 := (hf_pos (ψ p).1).ne'
  have hs_pos : 0 < Real.sqrt (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hxi_nor := tanProj_grwNullXi_eq_zero I_S U hf hf_pos gF ht₀ hψ.mdifferentiable hcone hgF hr p
  have hxi_dt : g_grw (ψ p) (grwNullXi (JF := JF) U f t₀ r ψ p)
      (norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p))) = -grwPhi f t₀ u := by
    rw [apply_norPart_eq_of_tanProj_eq_zero p hxi_nor, grwNullXi_def,
      grwWarpedMetric_halfGradNullcone_grwUnitTimeField]; rfl
  have hxi_nu : g_grw (ψ p) (grwNullXi (JF := JF) U f t₀ r ψ p)
      (grwUnitTimelikeNu I_S U hf hf_pos gF ψ p) =
      -(ctime / (f u * Real.sqrt (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2))) := by
    rw [grwUnitTimelikeNu_def, map_smul, smul_eq_mul, hxi_dt, grwPhi_def]
    field_simp [hf_ne, hs_pos.ne']; rfl
  rw [grwNullEta_def, sub_eq_add_neg, hxi_nu, grwUnitTimelikeNu_def, smul_smul, ← neg_smul]
  congr 1
  · congr 1
    rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hf_ne, hctime_pos.ne']
  · congr 1; field_simp [hf_ne, hctime_pos.ne', hs_pos.ne']

/-- **Proposition 2.2**: Every spacelike submanifold `ψ : S → U × F`
factoring through `grwFutureNullcone U f t₀ r` carries a globally defined smooth future-pointing
normal null frame `{ξ, η}` satisfying `g(ξ, ξ) = 0`, `g(η, η) = 0`, `g(ξ, η) = -1`,
`g(ξ, ∂_t) < 0`, `g(η, ∂_t) < 0`, and both fields orthogonal to `dψ(TS)`. -/
theorem prop_null_frame (U : Opens ℝ) [PreconnectedSpace U]
    {f : ℝ → ℝ} (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (f ∘ Subtype.val : U → ℝ))
    (hf_pos : ∀ s : U, 0 < f s.1)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) {r : F → ℝ} {ψ : S → U × F}
    (hψ : IsSpacelikeIsometricImmersion I_S
      (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) ψ)
    (hcone : ∀ p, ψ p ∈ grwFutureNullcone U f t₀ r)
    (hgF : ∀ y u w, gF.inner y u w = inner ℝ u w)
    (hr : ∀ p, ContMDiffAt JF 𝓘(ℝ) ∞ r (spacelikeCoord U ψ p))
    (heik : ∀ p, ‖mgradient JF r (spacelikeCoord U ψ p)‖ = 1) :
    let g_grw := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    let xi := grwNullXi (JF := JF) U f t₀ r ψ
    let eta := grwNullEta I_S U hf hf_pos gF t₀ r ψ
    ContMDiff I_S (𝓘(ℝ, ℝ).prod JF).tangent ∞
        (fun p ↦ TotalSpace.mk' (ℝ × EF) (ψ p) (xi p)) ∧
      ContMDiff I_S (𝓘(ℝ, ℝ).prod JF).tangent ∞
        (fun p ↦ TotalSpace.mk' (ℝ × EF) (ψ p) (eta p)) ∧
      (∀ p, tanProj I_S g_grw ψ p (xi p) = 0) ∧
      (∀ p, tanProj I_S g_grw ψ p (eta p) = 0) ∧
      (∀ p, g_grw (ψ p) (xi p) (xi p) = 0) ∧
      (∀ p, g_grw (ψ p) (eta p) (eta p) = 0) ∧
      (∀ p, g_grw (ψ p) (xi p) (eta p) = -1) ∧
      (∀ p, g_grw (ψ p) (xi p) (grwUnitTimeField (JF := JF) U F (ψ p)) < 0) ∧
      (∀ p, g_grw (ψ p) (eta p) (grwUnitTimeField (JF := JF) U F (ψ p)) < 0) := by
  intro g_grw xi eta
  have : IsManifold JF (∞ + 1) F := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  have hfc := continuousOn_of_contMDiff_subtypeVal hf
  have hr_diff : ∀ q, MDifferentiableAt JF 𝓘(ℝ) r (spacelikeCoord U ψ q) :=
    fun q ↦ (hr q).mdifferentiableAt (by simp)
  have hxi_nor : ∀ p, tanProj I_S g_grw ψ p (xi p) = 0 :=
    tanProj_grwNullXi_eq_zero I_S U hf hf_pos gF ht₀ hψ.mdifferentiable hcone hgF hr_diff
  have hctime_smooth : ContMDiff I_S 𝓘(ℝ) ∞ (fun p ↦ conformalTime f t₀ (timelikeCoord U ψ p)) :=
    (contMDiff_conformalTime_subtypeVal hf hf_pos ht₀).comp (contMDiff_fst.comp hψ.contMDiff)
  have hf_smooth : ContMDiff I_S 𝓘(ℝ) ∞ (fun p ↦ f (timelikeCoord U ψ p)) :=
    hf.comp (contMDiff_fst.comp hψ.contMDiff)
  have hf_ne : ∀ p, f (timelikeCoord U ψ p) ≠ 0 := fun p ↦ (hf_pos (ψ p).1).ne'
  have hxi_smooth : ContMDiff I_S (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p ↦ TotalSpace.mk' (ℝ × EF) (ψ p) (xi p)) := fun p ↦ by
    have hdt := (contMDiff_grwUnitTimeField (JF := JF) U (ψ p)).comp p (hψ.contMDiff p)
    have hmg := (contMDiffAt_prodVectorField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ)) _)
      (contMDiffAt_mgradient (n := ∞) ((hr p).of_le (by simp)))).comp p (hψ.contMDiff p)
    have hphi : ContMDiff I_S 𝓘(ℝ) ∞ (fun q ↦ grwPhi f t₀ (timelikeCoord U ψ q)) := by
      simp only [grwPhi_def]; exact (hf_smooth.inv₀ hf_ne).mul hctime_smooth
    have hr_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun q ↦ r (spacelikeCoord U ψ q)) :=
      fun q ↦ (hr q).comp q (contMDiffAt_snd.comp q (hψ.contMDiff q))
    have hco := (hr_sm.div₀ (hf_smooth.pow 2) fun q ↦ pow_ne_zero 2 (hf_ne q)) p
    exact (contMDiffAt_add_along I_S (contMDiffAt_smul_along I_S (hphi p) hdt)
      (contMDiffAt_smul_along I_S hco hmg)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        simp only [xi, grwNullXi_def, halfGradNullcone_def, timelikeCoord_def, spacelikeCoord_def,
          Pi.div_apply]
        rfl)
  have hgrad_sm : ContMDiff I_S 𝓘(ℝ) ∞ (fun p ↦ ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2) :=
    contMDiff_norm_sq_mgradient (n := ∞)
      ((contMDiff_subtype_val (n := ∞).comp (contMDiff_fst.comp hψ.contMDiff)).of_le (by simp))
  have hnor_sm := contMDiff_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ
  have hcpos : ∀ q, 0 < conformalTime f t₀ (timelikeCoord U ψ q) := fun q ↦
    conformalTime_pos_of_mem_opens hfc hf_pos ht₀ (mem_grwFutureNullcone.mp (hcone q)).2
  have heta_smooth : ContMDiff I_S (𝓘(ℝ, ℝ).prod JF).tangent ∞
      (fun p ↦ TotalSpace.mk' (ℝ × EF) (ψ p) (eta p)) := fun p ↦ by
    have h1 := ((((hf_smooth.pow 2).mul ((contMDiff_const (c := (1 : ℝ))).add hgrad_sm)).div₀
      ((contMDiff_const (c := (2 : ℝ))).mul (hctime_smooth.pow 2))
      fun q ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hcpos q).ne')).neg) p
    have h2 := (hf_smooth.div₀ hctime_smooth fun q ↦ (hcpos q).ne') p
    exact (contMDiffAt_add_along I_S (contMDiffAt_smul_along I_S h1 (hxi_smooth p))
      (contMDiffAt_smul_along I_S h2 (hnor_sm p))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Pi.neg_apply, Pi.div_apply, Pi.mul_apply, Pi.add_apply]
        exact congrArg (TotalSpace.mk' (ℝ × EF) (ψ q))
          (grwNullEta_eq I_S U hf hf_pos gF ht₀ hψ hcone hgF hr_diff q))
  have heta_nor : ∀ p, tanProj I_S g_grw ψ p (eta p) = 0 := fun p ↦ by
    change tanProj I_S g_grw ψ p (grwNullEta I_S U hf hf_pos gF t₀ r ψ p) = 0
    rw [grwNullEta_eq I_S U hf hf_pos gF ht₀ hψ hcone hgF hr_diff p, map_add, map_smul, map_smul,
      hxi_nor p, tanProj_norPart hψ, smul_zero, smul_zero, add_zero]
  have hxi_null : ∀ p, g_grw (ψ p) (xi p) (xi p) = 0 := fun p ↦
    grwWarpedMetric_halfGradNullcone_self_eq_zero U hf hf_pos gF (hcone p) (hgF (ψ p).2) (heik p)
  have hnu_unit : ∀ p, g_grw (ψ p) (grwUnitTimelikeNu I_S U hf hf_pos gF ψ p)
      (grwUnitTimelikeNu I_S U hf hf_pos gF ψ p) = -1 := fun p ↦ by
    dsimp only [g_grw]
    simp only [grwUnitTimelikeNu_def, map_smul, smul_apply, smul_eq_mul]
    rw [grwWarpedMetric_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ p]
    have hs : 0 < 1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2 := by positivity
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hs.le]
    field_simp [hs.ne']
  have hxi_nu_ne : ∀ p, g_grw (ψ p) (xi p) (grwUnitTimelikeNu I_S U hf hf_pos gF ψ p) ≠ 0 :=
    fun p ↦ by
    rw [grwUnitTimelikeNu_def, map_smul, smul_eq_mul,
      apply_norPart_eq_of_tanProj_eq_zero p (hxi_nor p)]
    change (Real.sqrt (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2))⁻¹ *
      g_grw (ψ p) (halfGradNullcone (JF := JF) U f t₀ r (ψ p))
        (grwUnitTimeField (JF := JF) U F (ψ p)) ≠ 0
    exact (mul_neg_of_pos_of_neg (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
      (grwWarpedMetric_halfGradNullcone_grwUnitTimeField_neg U hf hf_pos gF ht₀ (hcone p))).ne
  have heta_null : ∀ p, g_grw (ψ p) (eta p) (eta p) = 0 := fun p ↦ by
    change g_grw (ψ p) (grwNullEta I_S U hf hf_pos gF t₀ r ψ p)
      (grwNullEta I_S U hf hf_pos gF t₀ r ψ p) = 0
    rw [grwNullEta_def]; dsimp only [g_grw]
    set g0 := grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF
    set x0 := grwNullXi (JF := JF) U f t₀ r ψ p
    set n0 := grwUnitTimelikeNu I_S U hf hf_pos gF ψ p
    rw [sub_eq_add_neg]
    simp only [map_add, add_apply, map_smul, smul_apply, map_neg, neg_apply, smul_eq_mul]
    rw [show g0 (ψ p) x0 x0 = 0 from hxi_null p,
      show g0 (ψ p) n0 n0 = -1 from hnu_unit p,
      g0.apply_comm (ψ p) n0 x0]
    have hc : g0 (ψ p) x0 n0 ≠ 0 := hxi_nu_ne p
    field_simp [hc]; ring
  have hxi_eta : ∀ p, g_grw (ψ p) (xi p) (eta p) = -1 := fun p ↦ by
    change g_grw (ψ p) (grwNullXi (JF := JF) U f t₀ r ψ p)
      (grwNullEta I_S U hf hf_pos gF t₀ r ψ p) = -1
    rw [grwNullEta_def]; dsimp only [g_grw]
    rw [map_sub, map_smul, map_smul,
      show (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) (ψ p)
        (grwNullXi (JF := JF) U f t₀ r ψ p) (grwNullXi (JF := JF) U f t₀ r ψ p) = 0 from
        hxi_null p,
      smul_zero, zero_sub, smul_eq_mul]
    have hc : (grwWarpedMetric U (f ∘ Subtype.val) hf hf_pos gF) (ψ p)
        (grwNullXi (JF := JF) U f t₀ r ψ p) (grwUnitTimelikeNu I_S U hf hf_pos gF ψ p) ≠ 0 :=
      hxi_nu_ne p
    field_simp [hc]
  have hxi_fut : ∀ p, g_grw (ψ p) (xi p) (grwUnitTimeField (JF := JF) U F (ψ p)) < 0 :=
    fun p ↦ grwWarpedMetric_halfGradNullcone_grwUnitTimeField_neg U hf hf_pos gF ht₀ (hcone p)
  have heta_fut : ∀ p, g_grw (ψ p) (eta p) (grwUnitTimeField (JF := JF) U F (ψ p)) < 0 := by
    intro p
    change g_grw (ψ p) (grwNullEta I_S U hf hf_pos gF t₀ r ψ p)
      (grwUnitTimeField (JF := JF) U F (ψ p)) < 0
    have hnor_dt : g_grw (ψ p) (norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p)))
        (grwUnitTimeField (JF := JF) U F (ψ p)) =
        -(1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2) := by
      have h1 := apply_eq_inner_tanProj_add_apply_norPart hψ p
        (norPart I_S g_grw ψ p (grwUnitTimeField (JF := JF) U F (ψ p)))
        (grwUnitTimeField (JF := JF) U F (ψ p))
      rw [tanProj_norPart hψ, inner_zero_left, zero_add, norPart_norPart hψ] at h1
      rw [h1]; exact grwWarpedMetric_norPart_grwUnitTimeField I_S U hf hf_pos gF hψ p
    dsimp only [g_grw] at hnor_dt ⊢
    rw [grwNullEta_eq I_S U hf hf_pos gF ht₀ hψ hcone hgF hr_diff p, map_add,
      add_apply, map_smul, smul_apply, map_smul, smul_apply, grwNullXi_def,
      grwWarpedMetric_halfGradNullcone_grwUnitTimeField, hnor_dt, grwPhi_def,
      show (ψ p).1.1 = timelikeCoord U ψ p from rfl]
    have hct := hcpos p; have hfp := hf_pos (ψ p).1
    have hnorm : 0 < 1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2 := by positivity
    rw [show -((f (timelikeCoord U ψ p) ^ 2 * (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2)) /
          (2 * conformalTime f t₀ (timelikeCoord U ψ p) ^ 2)) •
          -((f (timelikeCoord U ψ p))⁻¹ * conformalTime f t₀ (timelikeCoord U ψ p)) +
        (f (timelikeCoord U ψ p) / conformalTime f t₀ (timelikeCoord U ψ p)) •
          -(1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2) =
        -(f (timelikeCoord U ψ p) * (1 + ‖mgradient I_S (timelikeCoord U ψ) p‖ ^ 2) /
          (2 * conformalTime f t₀ (timelikeCoord U ψ p))) from by
      simp only [smul_eq_mul]; field_simp [hct.ne', hfp.ne']; ring]
    exact neg_lt_zero.mpr (div_pos (mul_pos hfp hnorm) (mul_pos two_pos hct))
  exact ⟨hxi_smooth, heta_smooth, hxi_nor, heta_nor, hxi_null, heta_null, hxi_eta,
    hxi_fut, heta_fut⟩

end GRWNullFrame

section MinkowskiNullFrame

variable
  {E_S : Type*} [NormedAddCommGroup E_S] [NormedSpace ℝ E_S] [FiniteDimensional ℝ E_S]
  {H_S : Type*} [TopologicalSpace H_S] (I_S : ModelWithCorners ℝ E_S H_S)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H_S S] [IsManifold I_S ∞ S]
  [RiemannianBundle (fun q : S ↦ TangentSpace I_S q)]
  [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Null normal field `ξ = ψ` along a spacelike submanifold `ψ : S → Λ⁺ ⊂ ℝ × E`. -/
def minkowskiNullXi (ψ : S → ℝ × E) (p : S) : TangentSpace 𝓘(ℝ, ℝ × E) (ψ p) :=
  (NormedSpace.fromTangentSpace (ψ p)).symm (ψ p)

omit [TopologicalSpace S] in
/-- Unfolding lemma for `minkowskiNullXi`. -/
lemma minkowskiNullXi_def (ψ : S → ℝ × E) (p : S) :
    minkowskiNullXi ψ p = (NormedSpace.fromTangentSpace (ψ p)).symm (ψ p) := by rfl

/-- Conjugate null normal field `η = -((1 + ‖∇u‖²) / (2 u²)) ψ + u⁻¹ e₁^⊥` along
`ψ : S → Λ⁺ ⊂ ℝ × E`, where `u = -⟨ψ, e₁⟩`. -/
def minkowskiNullEta (ψ : S → ℝ × E) (p : S) : TangentSpace 𝓘(ℝ, ℝ × E) (ψ p) :=
  let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E);
  -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) •
      (NormedSpace.fromTangentSpace (ψ p)).symm (ψ p) +
    (u p)⁻¹ • norPart I_S (minkowskiMetric E) ψ p
      ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E))

omit [IsContMDiffRiemannianBundle I_S ∞ E_S (fun q : S ↦ TangentSpace I_S q)] in
/-- Unfolding lemma for `minkowskiNullEta`. -/
lemma minkowskiNullEta_def (ψ : S → ℝ × E) (p : S) :
    minkowskiNullEta I_S ψ p =
      let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E);
      -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) •
          (NormedSpace.fromTangentSpace (ψ p)).symm (ψ p) +
        (u p)⁻¹ • norPart I_S (minkowskiMetric E) ψ p
          ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) := by rfl

/-- **Corollary 2.3**: For a spacelike isometric immersion
`ψ : S → futureLightCone E` into Lorentz--Minkowski spacetime `ℝ × E`, with `u = -⟨ψ, e₁⟩`,
`ξ = ψ` and `η = -((1 + ‖∇u‖²) / (2 u²)) ψ + u⁻¹ e₁^⊥` form a smooth future-pointing normal null
frame satisfying `⟨ξ, ξ⟩ = ⟨η, η⟩ = 0`, `⟨ξ, η⟩ = -1`, `⟨ξ, e₁⟩ < 0`, and `⟨η, e₁⟩ < 0`. -/
theorem coro_prop_null_frame {ψ : S → ℝ × E}
    (hψ : IsSpacelikeIsometricImmersion I_S (minkowskiMetric E) ψ)
    (hcone : ∀ p, ψ p ∈ futureLightCone E) :
    let xi := minkowskiNullXi ψ
    let eta := minkowskiNullEta I_S ψ
    ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞ (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (xi p)) ∧
      ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞ (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (eta p)) ∧
      (∀ p, tanProj I_S (minkowskiMetric E) ψ p (xi p) = 0) ∧
      (∀ p, tanProj I_S (minkowskiMetric E) ψ p (eta p) = 0) ∧
      (∀ p, minkowskiMetric E (ψ p) (xi p) (xi p) = 0) ∧
      (∀ p, minkowskiMetric E (ψ p) (eta p) (eta p) = 0) ∧
      (∀ p, minkowskiMetric E (ψ p) (xi p) (eta p) = -1) ∧
      (∀ p, minkowskiMetric E (ψ p) (xi p)
        ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) < 0) ∧
      (∀ p, minkowskiMetric E (ψ p) (eta p)
        ((NormedSpace.fromTangentSpace (ψ p)).symm (minkowskiTimeVec E)) < 0) := by
  intro xi eta
  have : IsManifold I_S (∞ + 1) S := IsManifold.of_le (n := ∞) (by simp)
  let g := minkowskiMetric E
  let e1 (y : ℝ × E) : TangentSpace 𝓘(ℝ, ℝ × E) y :=
    (NormedSpace.fromTangentSpace y).symm (minkowskiTimeVec E)
  let u : S → ℝ := fun q ↦ -minkowskiBilinCLM E (ψ q) (minkowskiTimeVec E)
  have hu_eq : ∀ q, u q = (ψ q).1 := fun q ↦ by
    simp [u, minkowskiBilinCLM_apply, minkowskiTimeVec_def]
  have hu_pos : ∀ q, 0 < u q := fun q ↦ hu_eq q ▸ ((mem_futureLightCone E).mp (hcone q)).2
  have hu_smooth : ContMDiff I_S 𝓘(ℝ) ∞ u := by
    rw [show u = fun q ↦ (ψ q).1 from funext hu_eq]
    exact contDiff_fst.contMDiff.comp hψ.contMDiff
  have hxi_smooth : ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
      (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (xi p)) :=
    ((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2 contDiff_id).comp hψ.contMDiff
  have hxi_nor : ∀ p, tanProj I_S g ψ p (xi p) = 0 := fun p ↦ by
    rw [tanProj_eq_zero_iff]; intro v
    have hconst : (fun q ↦ minkowskiBilinCLM E (ψ q) (ψ q)) = fun _ ↦ (0 : ℝ) := funext fun q ↦ by
      rw [minkowskiBilinCLM_eq_lorentzForm]; exact ((mem_futureLightCone E).mp (hcone q)).1
    have hd := ((minkowskiBilinCLM E).isBoundedBilinearMap.hasFDerivAt (ψ p, ψ p)).comp (ψ p)
      (f := fun x : ℝ × E ↦ (x, x)) ((hasFDerivAt_id (ψ p)).prodMk (hasFDerivAt_id (ψ p)))
    have hmv : mvfderiv I_S (fun q ↦ minkowskiBilinCLM E (ψ q) (ψ q)) p v = 0 := by
      rw [hconst, mvfderiv_const, zero_apply]
    let w : ℝ × E := NormedSpace.fromTangentSpace (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
    change mvfderiv I_S (((fun x : (ℝ × E) × (ℝ × E) ↦ minkowskiBilinCLM E x.1 x.2) ∘
      fun x ↦ (x, x)) ∘ ψ) p v = 0 at hmv
    rw [mvfderiv_comp_apply p hd.differentiableAt.mdifferentiableAt (hψ.mdifferentiableAt p) v,
      mvfderiv_eq_fderiv, hd.fderiv] at hmv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply] at hmv
    change minkowskiBilinCLM E (ψ p) w + minkowskiBilinCLM E w (ψ p) = 0 at hmv
    have hs := (isSymm_minkowskiBilinCLM E).eq w (ψ p)
    simp only [ContinuousLinearMap.toBilinForm_apply] at hs
    rw [hs] at hmv
    dsimp only [g, xi]
    rw [minkowskiMetric_apply, minkowskiNullXi_def]
    change minkowskiBilinCLM E (ψ p) w = 0
    linarith
  have htan_e1 : ∀ p, tanProj I_S g ψ p (e1 (ψ p)) = -mgradient I_S u p := fun p ↦ by
    symm; rw [eq_tanProj_iff]; intro v; rw [inner_neg_left, inner_mgradient]
    let hlin : ℝ × E →L[ℝ] ℝ := -(minkowskiBilinCLM E).flip (minkowskiTimeVec E)
    rw [show u = (fun y : ℝ × E ↦ hlin y) ∘ ψ from funext fun q ↦ by simp [u, hlin],
      mvfderiv_comp_apply p hlin.differentiableAt.mdifferentiableAt (hψ.mdifferentiableAt p) v,
      mvfderiv_eq_fderiv, hlin.fderiv]
    let w : ℝ × E := NormedSpace.fromTangentSpace (ψ p) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
    have h1 : -((hlin.comp (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap)
        (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)) = -w.1 := by
      change -(hlin w) = _
      simp [hlin, ContinuousLinearMap.flip_apply, minkowskiTimeVec_def]
    have h2 : g (ψ p) (e1 (ψ p)) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v) = -w.1 := by
      rw [minkowskiMetric_apply]
      change minkowskiBilinCLM E (minkowskiTimeVec E) w = _
      simp [minkowskiTimeVec_def]
    change -((hlin.comp (NormedSpace.fromTangentSpace (ψ p)).toContinuousLinearMap)
        (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)) =
      g (ψ p) (e1 (ψ p)) (mfderiv I_S 𝓘(ℝ, ℝ × E) ψ p v)
    rw [h1, h2]
  have hnor_e1 : ∀ p, g (ψ p) (norPart I_S g ψ p (e1 (ψ p))) (norPart I_S g ψ p (e1 (ψ p))) =
      -(1 + ‖mgradient I_S u p‖ ^ 2) := fun p ↦ by
    have he1_val : g (ψ p) (e1 (ψ p)) (e1 (ψ p)) = -1 := by
      rw [minkowskiMetric_apply]
      change minkowskiBilinCLM E (minkowskiTimeVec E) (minkowskiTimeVec E) = -1
      exact minkowskiBilinCLM_minkowskiTimeVec_self E
    have hsplit := apply_eq_inner_tanProj_add_apply_norPart hψ p (e1 (ψ p)) (e1 (ψ p))
    rw [he1_val, htan_e1 p, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq] at hsplit
    linarith
  have heta_smooth : ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
      (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (eta p)) := by
    have htan_sm : ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
        (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (tanPart I_S g ψ p (e1 (ψ p)))) := fun p ↦
      (contMDiffAt_mfderiv_along I_S (hψ.contMDiffAt (by simp) p)
        (contMDiff_neg_mgradient (n := ∞) (hu_smooth.of_le (by simp)) p)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [tanPart_def, htan_e1 q])
    have he1_sm : ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
        (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (e1 (ψ p))) := fun p ↦
      (((contMDiff_vectorSpace_iff_contDiff (E := ℝ × E) (n := ∞)).2
        contDiff_const).comp hψ.contMDiff) p
    have hnor_sm : ContMDiff I_S (𝓘(ℝ, ℝ × E)).tangent ∞
        (fun p ↦ TotalSpace.mk' (ℝ × E) (ψ p) (norPart I_S g ψ p (e1 (ψ p)))) := fun p ↦
      (contMDiffAt_add_along I_S (he1_sm p)
          (contMDiffAt_neg_along I_S (htan_sm p))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp only [norPart_def, sub_eq_add_neg])
    intro p
    have hc1 := ((((contMDiff_const (c := (1 : ℝ))).add
      (contMDiff_norm_sq_mgradient (n := ∞) (hu_smooth.of_le (by simp)))).div₀
      ((contMDiff_const (c := (2 : ℝ))).mul (hu_smooth.pow 2))
      fun q ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hu_pos q).ne')).neg) p
    have hc2 := (hu_smooth.inv₀ fun q ↦ (hu_pos q).ne') p
    exact (contMDiffAt_add_along I_S (contMDiffAt_smul_along I_S hc1 (hxi_smooth p))
      (contMDiffAt_smul_along I_S hc2 (hnor_sm p))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        simp only [eta, minkowskiNullEta_def, Pi.div_apply, Pi.mul_apply, Pi.add_apply]; rfl)
  have heta_nor : ∀ p, tanProj I_S g ψ p (eta p) = 0 := fun p ↦ by
    change tanProj I_S g ψ p (minkowskiNullEta I_S ψ p) = 0
    have hxi0 := hxi_nor p
    simp only [xi, minkowskiNullXi_def] at hxi0
    rw [minkowskiNullEta_def]; dsimp only
    rw [map_add, map_smul, map_smul, hxi0, tanProj_norPart hψ, smul_zero, smul_zero, add_zero]
  have hxi_null : ∀ p, g (ψ p) (xi p) (xi p) = 0 := fun p ↦ by
    dsimp only [g, xi]
    rw [minkowskiMetric_apply, minkowskiNullXi_def]
    change minkowskiBilinCLM E (ψ p) (ψ p) = 0
    rw [minkowskiBilinCLM_eq_lorentzForm]
    exact ((mem_futureLightCone E).mp (hcone p)).1
  have hxi_e1 : ∀ p, g (ψ p) (xi p) (e1 (ψ p)) = -u p := fun p ↦ by
    dsimp only [g, xi, e1]
    rw [minkowskiMetric_apply, minkowskiNullXi_def]
    change minkowskiBilinCLM E (ψ p) (minkowskiTimeVec E) = -(-minkowskiBilinCLM E (ψ p)
      (minkowskiTimeVec E))
    ring
  have hxi_nore1 : ∀ p, g (ψ p) (xi p) (norPart I_S g ψ p (e1 (ψ p))) = -u p :=
    fun p ↦ by rw [apply_norPart_eq_of_tanProj_eq_zero p (hxi_nor p), hxi_e1 p]
  have heta_null : ∀ p, g (ψ p) (eta p) (eta p) = 0 := fun p ↦ by
    change g (ψ p) (minkowskiNullEta I_S ψ p) (minkowskiNullEta I_S ψ p) = 0
    have hn1 : g (ψ p) ((NormedSpace.fromTangentSpace (ψ p)).symm (ψ p))
        ((NormedSpace.fromTangentSpace (ψ p)).symm (ψ p)) = 0 := hxi_null p
    have hn2 : g (ψ p) ((NormedSpace.fromTangentSpace (ψ p)).symm (ψ p))
        (norPart I_S g ψ p (e1 (ψ p))) = -u p := hxi_nore1 p
    rw [minkowskiNullEta_def]; dsimp only
    simp only [map_add, add_apply, map_smul, smul_apply]
    change _ = 0
    have hn2' : g (ψ p) (norPart I_S (minkowskiMetric E) ψ p (e1 (ψ p)))
        ((NormedSpace.fromTangentSpace (ψ p)).symm (ψ p)) = -u p := by
      rw [g.apply_comm]; exact hn2
    rw [hn1, hn2, hn2', hnor_e1 p]
    change _ = 0
    have hup := (hu_pos p).ne'
    simp only [smul_eq_mul]; change _ = 0
    have hu_rew : -((minkowskiBilinCLM E (ψ p)) (minkowskiTimeVec E)) = u p := rfl
    rw [hu_rew]
    field_simp [hup]; ring
  have hxi_eta : ∀ p, g (ψ p) (xi p) (eta p) = -1 := fun p ↦ by
    change g (ψ p) (xi p) (minkowskiNullEta I_S ψ p) = -1
    rw [minkowskiNullEta_def]; dsimp only
    rw [map_add, map_smul, map_smul,
      show g (ψ p) (xi p) ((NormedSpace.fromTangentSpace (ψ p)).symm (ψ p)) = 0 from hxi_null p,
      show g (ψ p) (xi p) (norPart I_S g ψ p (e1 (ψ p))) = -u p from hxi_nore1 p,
      smul_zero, zero_add, smul_eq_mul, mul_neg, inv_mul_cancel₀ (hu_pos p).ne']
  have hxi_fut : ∀ p, g (ψ p) (xi p) (e1 (ψ p)) < 0 := fun p ↦
    hxi_e1 p ▸ neg_lt_zero.mpr (hu_pos p)
  have heta_fut : ∀ p, g (ψ p) (eta p) (e1 (ψ p)) < 0 := fun p ↦ by
    change g (ψ p) (minkowskiNullEta I_S ψ p) (e1 (ψ p)) < 0
    have h1 : g (ψ p) (norPart I_S g ψ p (e1 (ψ p))) (e1 (ψ p)) =
        -(1 + ‖mgradient I_S u p‖ ^ 2) := by
      have h := apply_eq_inner_tanProj_add_apply_norPart hψ p
        (norPart I_S g ψ p (e1 (ψ p))) (e1 (ψ p))
      rw [tanProj_norPart hψ, inner_zero_left, zero_add, norPart_norPart hψ, hnor_e1 p] at h
      exact h
    rw [minkowskiNullEta_def]; dsimp only
    rw [map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply,
      show g (ψ p) ((NormedSpace.fromTangentSpace (ψ p)).symm (ψ p)) (e1 (ψ p)) = -u p from
        hxi_e1 p,
      h1]
    rw [show -((1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p ^ 2)) • -u p +
        (u p)⁻¹ • -(1 + ‖mgradient I_S u p‖ ^ 2) =
        -(1 + ‖mgradient I_S u p‖ ^ 2) / (2 * u p) from by
      simp only [smul_eq_mul]; field_simp [(hu_pos p).ne']; ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (mul_pos two_pos (hu_pos p))
  exact ⟨hxi_smooth, heta_smooth, hxi_nor, heta_nor, hxi_null, heta_null, hxi_eta,
    hxi_fut, heta_fut⟩

end MinkowskiNullFrame

end NullFrame

end Papers.arxiv_2508_13852

end
