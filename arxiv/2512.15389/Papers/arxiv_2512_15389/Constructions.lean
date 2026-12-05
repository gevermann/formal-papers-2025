module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fraser Aidan Kelvin Sanders, "Contact
   geometry in infinite dimensions", arXiv:2512.15389, https://arxiv.org/abs/2512.15389.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2512_15389.ContactManifolds
public import Papers.arxiv_2512_15389.Defs
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Examples and Constructions of Infinite-Dimensional Contact Manifolds

This module formalizes the Banach-manifold constructions and examples of Fraser A.K. Sanders,
*Contact geometry in infinite dimensions* (`arXiv:2512.15389`):

- Contact forms on trivial line and circle bundles `ℝ × M` and `S¹ × M` over a weakly symplectic
  manifold `(M, dθ)`, together with their horizontal/vertical distributions and Reeb vector fields.
- The canonical contact structure on the first jet bundle `ℝ × T'M` of a Banach manifold `M`.
- Canonical weakly contact forms on model spaces `ℝ × E × F` induced by a dual pairing, specialized
  to `ℝ × E × E'` for a Banach space `E`, to `ℝ × Lᵖ(X, μ) × Lᵠ(X, μ)` for Hölder-conjugate
  exponents `1 < p, q < ∞`, and proving strong non-degeneracy for `p = q = 2` via Riesz
  representation.
- Dual pairings between vector bundles and the induced canonical contact structure.
- Regular level sets of contact type in a weakly symplectic Banach manifold.

All results are proved under standard Lean axioms without `sorry`.
-/

public section

noncomputable section

open Module Submodule MeasureTheory TauCeti
open scoped Manifold Topology ENNReal ContDiff

namespace Papers.arxiv_2512_15389

/-! ### Contact Manifolds via Products `ℝ × M` and `S¹ × M` -/

section ProductBundles

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section GenericOneManifold

variable {C : Type*} [TopologicalSpace C] [ChartedSpace ℝ C] [IsManifold 𝓘(ℝ) ∞ C]

/-- Shared product 1-form `π₁* α + π₂* θ` on `C × M` for a 1-manifold `C` with closed coordinate
1-form `α`. -/
private def oneManifoldProdContactForm (α : SmoothForm 𝓘(ℝ) C ℝ 1) (θ : SmoothForm I M ℝ 1) :
    SmoothForm (𝓘(ℝ).prod I) (C × M) ℝ 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst α +
    SmoothForm.mpullback Prod.snd contMDiff_snd θ

private theorem oneManifoldProdContactForm_apply (α : SmoothForm 𝓘(ℝ) C ℝ 1)
    (e₁ : (c : C) → TangentSpace 𝓘(ℝ) c ≃L[ℝ] ℝ)
    (hα : ∀ (c : C) (u : TangentSpace 𝓘(ℝ) c), α.1 c ![u] = e₁ c u)
    (θ : SmoothForm I M ℝ 1) (p : C × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (oneManifoldProdContactForm α θ).1 p ![v] =
      e₁ p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
        θ.1 p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] := by
  simp only [oneManifoldProdContactForm, SmoothForm.add_toRoughForm, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, SmoothForm.mpullback_fst_apply,
    SmoothForm.mpullback_snd_apply]
  have h1 : (fun i : Fin 1 ↦ (Manifold.tangentSpaceProdEquiv p (![v] i)).1) =
      ![(Manifold.tangentSpaceProdEquiv p v).1] := funext fun i ↦ by fin_cases i; rfl
  have h2 : (fun i : Fin 1 ↦ (Manifold.tangentSpaceProdEquiv p (![v] i)).2) =
      ![(Manifold.tangentSpaceProdEquiv p v).2] := funext fun i ↦ by fin_cases i; rfl
  rw [h1, h2, hα]

private theorem mextDerivₗ_oneManifoldProdContactForm {α : SmoothForm 𝓘(ℝ) C ℝ 1}
    (hα_closed : α.IsClosed) (θ : SmoothForm I M ℝ 1) :
    mextDerivₗ (𝓘(ℝ).prod I) 1 (oneManifoldProdContactForm α θ) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (mextDerivₗ I 1 θ) := by
  have h0 : mextDerivₗ 𝓘(ℝ) 1 α = 0 :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 hα_closed
  rw [oneManifoldProdContactForm, map_add, SmoothForm.mextDerivₗ_mpullback,
    SmoothForm.mextDerivₗ_mpullback, h0, map_zero, zero_add]

private theorem eval₂_mextDerivₗ_oneManifoldProdContactForm {α : SmoothForm 𝓘(ℝ) C ℝ 1}
    (hα_closed : α.IsClosed) (θ : SmoothForm I M ℝ 1) (p : C × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (mextDerivₗ (𝓘(ℝ).prod I) 1 (oneManifoldProdContactForm α θ)).eval₂ p v w =
      (mextDerivₗ I 1 θ).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
        (Manifold.tangentSpaceProdEquiv p w).2 := by
  rw [mextDerivₗ_oneManifoldProdContactForm hα_closed, SmoothForm.eval₂_mpullback_snd]

private theorem mem_verticalDist_oneManifoldProdContactForm {α : SmoothForm 𝓘(ℝ) C ℝ 1}
    (hα_closed : α.IsClosed) {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) {p : C × M}
    {v : TangentSpace (𝓘(ℝ).prod I) p} :
    v ∈ verticalDist (oneManifoldProdContactForm α θ) p ↔
      (Manifold.tangentSpaceProdEquiv p v).2 = 0 := by
  rw [mem_verticalDist]
  constructor
  · intro hv
    refine (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hθ) p.2 _ fun u ↦ ?_
    have h := hv ((Manifold.tangentSpaceProdEquiv p).symm (0, u))
    rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_mextDerivₗ_oneManifoldProdContactForm hα_closed,
      ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  · intro hv w
    rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_mextDerivₗ_oneManifoldProdContactForm hα_closed, hv, SmoothBundleForm.eval₂_zero_left]

private theorem isWeaklyContactForm_oneManifoldProd {α : SmoothForm 𝓘(ℝ) C ℝ 1}
    (e₁ : (c : C) → TangentSpace 𝓘(ℝ) c ≃L[ℝ] ℝ)
    (hα : ∀ (c : C) (u : TangentSpace 𝓘(ℝ) c), α.1 c ![u] = e₁ c u)
    (hα_closed : α.IsClosed) {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) :
    IsWeaklyContactForm (oneManifoldProdContactForm α θ) where
  degenerate := by
    rw [isPointwiseDegenerate_iff]
    intro p
    let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p
    let v0 : TangentSpace (𝓘(ℝ).prod I) p := e.symm ((e₁ p.1).symm 1, 0)
    refine ⟨v0, ?_, fun w ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun u ↦ e₁ p.1 (e u).1) h0
      simp only [v0, e, ContinuousLinearEquiv.apply_symm_apply, map_zero, Prod.fst_zero] at h1
      exact one_ne_zero h1
    · rw [eval₂_mextDerivₗ_oneManifoldProdContactForm hα_closed]
      change (mextDerivₗ I 1 θ).eval₂ p.2 (e v0).2 (e w).2 = 0
      rw [show (e v0).2 = 0 by simp [v0], SmoothBundleForm.eval₂_zero_left]
  isContactForm := by
    rw [SmoothForm.isContactForm_iff]
    intro p
    let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p
    let v0 : TangentSpace (𝓘(ℝ).prod I) p := e.symm ((e₁ p.1).symm 1, 0)
    refine ⟨⟨v0, ?_⟩, fun v hv hvw ↦ ?_⟩
    · rw [oneManifoldProdContactForm_apply α e₁ hα]
      change e₁ p.1 (e v0).1 + θ.1 p.2 ![(e v0).2] ≠ 0
      simp only [v0, ContinuousLinearEquiv.apply_symm_apply]
      rw [(θ.1 p.2).map_coord_zero (0 : Fin 1) rfl, add_zero]
      exact one_ne_zero
    · rw [oneManifoldProdContactForm_apply α e₁ hα] at hv
      have h2 : (e v).2 = 0 :=
        (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hθ) p.2 (e v).2 fun u ↦ by
          let w := e.symm ((e₁ p.1).symm (-θ.1 p.2 ![u]), u)
          have hw : (oneManifoldProdContactForm α θ).1 p ![w] = 0 := by
            rw [oneManifoldProdContactForm_apply α e₁ hα]
            change e₁ p.1 (e w).1 + θ.1 p.2 ![(e w).2] = 0
            simp [w]
          have h := hvw w hw
          rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
            eval₂_mextDerivₗ_oneManifoldProdContactForm hα_closed] at h
          change (mextDerivₗ I 1 θ).eval₂ p.2 (e v).2 (e w).2 = 0 at h
          rwa [show (e w).2 = u by simp [w]] at h
      have h1 : (e v).1 = 0 := by
        have h2' : (Manifold.tangentSpaceProdEquiv p v).2 = 0 := h2
        rw [h2', (θ.1 p.2).map_coord_zero (0 : Fin 1) rfl, add_zero] at hv
        exact (e₁ p.1).map_eq_zero_iff.1 hv
      exact e.injective (by rw [map_zero]; exact Prod.ext h1 h2)

/-- Infinite-dimensional characterization of `reebVectorField` on `C × M` without any
`[FiniteDimensional]` assumption. -/
private theorem reebVectorField_oneManifoldProd {α : SmoothForm 𝓘(ℝ) C ℝ 1}
    (e₁ : (c : C) → TangentSpace 𝓘(ℝ) c ≃L[ℝ] ℝ)
    (hα : ∀ (c : C) (u : TangentSpace 𝓘(ℝ) c), α.1 c ![u] = e₁ c u)
    (hα_closed : α.IsClosed) {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) (p : C × M) :
    reebVectorField (oneManifoldProdContactForm α θ) p =
      (Manifold.tangentSpaceProdEquiv p).symm ((e₁ p.1).symm 1, 0) := by
  set η := oneManifoldProdContactForm α θ
  let e := Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := I) p
  let v0 : TangentSpace (𝓘(ℝ).prod I) p := e.symm ((e₁ p.1).symm 1, 0)
  have hη : IsWeaklyContactForm η := isWeaklyContactForm_oneManifoldProd e₁ hα hα_closed hθ
  have hv0_eval : η.1 p ![v0] = 1 := by
    rw [oneManifoldProdContactForm_apply α e₁ hα]
    change e₁ p.1 (e v0).1 + θ.1 p.2 ![(e v0).2] = 1
    simp only [v0, ContinuousLinearEquiv.apply_symm_apply]
    rw [(θ.1 p.2).map_coord_zero (0 : Fin 1) rfl, add_zero]
  have hv0_ker : ∀ w : TangentSpace (𝓘(ℝ).prod I) p, mextDeriv η.1 p ![v0, w] = 0 := fun w ↦ by
    rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
      eval₂_mextDerivₗ_oneManifoldProdContactForm hα_closed]
    change (mextDerivₗ I 1 θ).eval₂ p.2 (e v0).2 (e w).2 = 0
    rw [show (e v0).2 = 0 by simp [v0], SmoothBundleForm.eval₂_zero_left]
  exact (hη.eq_reebVectorField_iff.2 ⟨hv0_eval, hv0_ker⟩).symm

end GenericOneManifold

/-- The canonical 1-form `η = π₁* dz + π₂* θ` on `ℝ × M` associated to a 1-form `θ` on `M`. -/
def realProdContactForm (θ : SmoothForm I M ℝ 1) : SmoothForm (𝓘(ℝ).prod I) (ℝ × M) ℝ 1 :=
  oneManifoldProdContactForm SmoothForm.realLineCoordForm θ

@[simp]
theorem realProdContactForm_apply (θ : SmoothForm I M ℝ 1) (p : ℝ × M)
    (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (realProdContactForm θ).1 p ![v] =
      NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
        θ.1 p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] :=
  oneManifoldProdContactForm_apply _ (fun z ↦ NormedSpace.fromTangentSpace z)
    (fun _ _ ↦ SmoothForm.realLineCoordForm_apply _ _) θ p v

/-- The exterior derivative of `dz + θ` on `ℝ × M` is the pullback `π₂* (dθ)`. -/
theorem mextDerivₗ_realProdContactForm (θ : SmoothForm I M ℝ 1) :
    mextDerivₗ (𝓘(ℝ).prod I) 1 (realProdContactForm θ) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (mextDerivₗ I 1 θ) :=
  mextDerivₗ_oneManifoldProdContactForm SmoothForm.isClosed_realLineCoordForm θ

theorem eval₂_mextDerivₗ_realProdContactForm (θ : SmoothForm I M ℝ 1) (p : ℝ × M)
    (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (mextDerivₗ (𝓘(ℝ).prod I) 1 (realProdContactForm θ)).eval₂ p v w =
      (mextDerivₗ I 1 θ).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
        (Manifold.tangentSpaceProdEquiv p w).2 :=
  eval₂_mextDerivₗ_oneManifoldProdContactForm SmoothForm.isClosed_realLineCoordForm θ p v w

/-- The horizontal distribution of `dz + θ` on `ℝ × M` consists of pairs `(ζ, v)` with
`ζ + θ(v) = 0`. -/
theorem mem_horizontalDist_realProdContactForm {θ : SmoothForm I M ℝ 1} {p : ℝ × M}
    {v : TangentSpace (𝓘(ℝ).prod I) p} :
    v ∈ horizontalDist (realProdContactForm θ) p ↔
      NormedSpace.fromTangentSpace p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
        θ.1 p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] = 0 := by
  rw [mem_horizontalDist, realProdContactForm_apply]

/-- When `dθ` is weakly non-degenerate, the vertical distribution of `dz + θ` on `ℝ × M` consists
of vectors `(ζ, 0)` tangent to the `ℝ`-factor. -/
theorem mem_verticalDist_realProdContactForm {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) {p : ℝ × M}
    {v : TangentSpace (𝓘(ℝ).prod I) p} :
    v ∈ verticalDist (realProdContactForm θ) p ↔
      (Manifold.tangentSpaceProdEquiv p v).2 = 0 :=
  mem_verticalDist_oneManifoldProdContactForm SmoothForm.isClosed_realLineCoordForm hθ

/-- On `ℝ × M`, if `(M, dθ)` is weakly symplectic, then `dz + θ` is a weakly contact form. -/
theorem isWeaklyContactForm_realProd {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) :
    IsWeaklyContactForm (realProdContactForm θ) :=
  isWeaklyContactForm_oneManifoldProd (fun z ↦ NormedSpace.fromTangentSpace z)
    (fun _ _ ↦ SmoothForm.realLineCoordForm_apply _ _) SmoothForm.isClosed_realLineCoordForm hθ

/-- The Reeb vector field of `dz + θ` on `ℝ × M` is `∂/∂z = (1, 0)`. -/
theorem reebVectorField_realProdContactForm {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) (p : ℝ × M) :
    reebVectorField (realProdContactForm θ) p =
      (Manifold.tangentSpaceProdEquiv p).symm
        ((NormedSpace.fromTangentSpace p.1).symm 1, 0) :=
  reebVectorField_oneManifoldProd (fun z ↦ NormedSpace.fromTangentSpace z)
    (fun _ _ ↦ SmoothForm.realLineCoordForm_apply _ _) SmoothForm.isClosed_realLineCoordForm hθ p

/-- Canonical identification `TangentSpace 𝓘(ℝ) x ≃L[ℝ] ℝ` on `AddCircle r`. -/
def addCircleTangentEquiv (r : ℝ) [Fact (0 < r)] (x : AddCircle r) :
    TangentSpace 𝓘(ℝ) x ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.refl ℝ ℝ

/-- The canonical 1-form `η = π₁* dθ_circle + π₂* θ` on `S¹ × M = AddCircle r × M`, where
`AddCircle.timeForm r` is the canonical closed nowhere-vanishing 1-form on `AddCircle r`. -/
def circleProdContactForm (r : ℝ) [Fact (0 < r)] (θ : SmoothForm I M ℝ 1) :
    SmoothForm (𝓘(ℝ).prod I) (AddCircle r × M) ℝ 1 :=
  oneManifoldProdContactForm (AddCircle.timeForm r) θ

@[simp]
theorem circleProdContactForm_apply (r : ℝ) [Fact (0 < r)] (θ : SmoothForm I M ℝ 1)
    (p : AddCircle r × M) (v : TangentSpace (𝓘(ℝ).prod I) p) :
    (circleProdContactForm r θ).1 p ![v] =
      addCircleTangentEquiv r p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
        θ.1 p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] :=
  oneManifoldProdContactForm_apply _ (addCircleTangentEquiv r)
    (fun _ _ ↦ AddCircle.timeForm_apply r _ _) θ p v

/-- The exterior derivative of `circleProdContactForm r θ` is the pullback `π₂* (dθ)`. -/
theorem mextDerivₗ_circleProdContactForm (r : ℝ) [Fact (0 < r)] (θ : SmoothForm I M ℝ 1) :
    mextDerivₗ (𝓘(ℝ).prod I) 1 (circleProdContactForm r θ) =
      SmoothForm.mpullback Prod.snd contMDiff_snd (mextDerivₗ I 1 θ) :=
  mextDerivₗ_oneManifoldProdContactForm (AddCircle.isClosed_timeForm r) θ

theorem eval₂_mextDerivₗ_circleProdContactForm (r : ℝ) [Fact (0 < r)] (θ : SmoothForm I M ℝ 1)
    (p : AddCircle r × M) (v w : TangentSpace (𝓘(ℝ).prod I) p) :
    (mextDerivₗ (𝓘(ℝ).prod I) 1 (circleProdContactForm r θ)).eval₂ p v w =
      (mextDerivₗ I 1 θ).eval₂ p.2 (Manifold.tangentSpaceProdEquiv p v).2
        (Manifold.tangentSpaceProdEquiv p w).2 :=
  eval₂_mextDerivₗ_oneManifoldProdContactForm (AddCircle.isClosed_timeForm r) θ p v w

/-- The horizontal distribution of `circleProdContactForm r θ` on `AddCircle r × M`. -/
theorem mem_horizontalDist_circleProdContactForm {r : ℝ} [Fact (0 < r)] {θ : SmoothForm I M ℝ 1}
    {p : AddCircle r × M} {v : TangentSpace (𝓘(ℝ).prod I) p} :
    v ∈ horizontalDist (circleProdContactForm r θ) p ↔
      addCircleTangentEquiv r p.1 (Manifold.tangentSpaceProdEquiv p v).1 +
        θ.1 p.2 ![(Manifold.tangentSpaceProdEquiv p v).2] = 0 := by
  rw [mem_horizontalDist, circleProdContactForm_apply]

/-- When `dθ` is weakly non-degenerate, the vertical distribution of `circleProdContactForm r θ`
consists of vectors `(ζ, 0)` tangent to the circle factor. -/
theorem mem_verticalDist_circleProdContactForm {r : ℝ} [Fact (0 < r)] {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) {p : AddCircle r × M}
    {v : TangentSpace (𝓘(ℝ).prod I) p} :
    v ∈ verticalDist (circleProdContactForm r θ) p ↔
      (Manifold.tangentSpaceProdEquiv p v).2 = 0 :=
  mem_verticalDist_oneManifoldProdContactForm (AddCircle.isClosed_timeForm r) hθ

/-- On `S¹ × M = AddCircle r × M`, if `(M, dθ)` is weakly symplectic, then
`circleProdContactForm r θ` is a weakly contact form. -/
theorem isWeaklyContactForm_circleProd {r : ℝ} [Fact (0 < r)] {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) :
    IsWeaklyContactForm (circleProdContactForm r θ) :=
  isWeaklyContactForm_oneManifoldProd (addCircleTangentEquiv r)
    (fun _ _ ↦ AddCircle.timeForm_apply r _ _) (AddCircle.isClosed_timeForm r) hθ

/-- The Reeb vector field of `circleProdContactForm r θ` on `AddCircle r × M` is `(1, 0)`. -/
theorem reebVectorField_circleProdContactForm {r : ℝ} [Fact (0 < r)] {θ : SmoothForm I M ℝ 1}
    (hθ : SmoothTwoForm.IsNondegenerate (mextDerivₗ I 1 θ)) (p : AddCircle r × M) :
    reebVectorField (circleProdContactForm r θ) p =
      (Manifold.tangentSpaceProdEquiv p).symm
        ((addCircleTangentEquiv r p.1).symm 1, 0) :=
  reebVectorField_oneManifoldProd (addCircleTangentEquiv r)
    (fun _ _ ↦ AddCircle.timeForm_apply r _ _) (AddCircle.isClosed_timeForm r) hθ p

end ProductBundles

/-! ### First Jet Bundle of a Banach Manifold -/

section JetBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exterior derivative of the canonical Liouville 1-form on the cotangent bundle `T'M` is
weakly non-degenerate (since `symplecticForm I M = -mextDerivₗ ... (liouvilleForm I M)`). -/
theorem isNondegenerate_mextDerivₗ_liouvilleForm :
    SmoothTwoForm.IsNondegenerate
      (mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (CotangentBundle.liouvilleForm I M)) := by
  have hsymp : (CotangentBundle.symplecticForm I M).IsNondegenerate :=
    (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hneg : (-CotangentBundle.symplecticForm I M).IsNondegenerate := hsymp.neg
  rwa [CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, neg_neg] at hneg

/-- The canonical contact form `dz + θ` on the first jet bundle `ℝ × T'M` of a Banach manifold `M`
is a weakly contact form. -/
theorem isWeaklyContactForm_jetBundle :
    IsWeaklyContactForm (realProdContactForm (CotangentBundle.liouvilleForm I M)) :=
  isWeaklyContactForm_realProd isNondegenerate_mextDerivₗ_liouvilleForm

end JetBundle

/-! ### Dual Pairings, Model Banach Spaces, and `Lᵖ × Lᵠ` Contact Forms -/

section DualPairing

/-- A fibrewise continuous bilinear pairing `h` between vector bundles `E` and `F` over a base `M`
is a **dual pairing** when `h x` is non-degenerate in both slots at every `x : M`. -/
structure IsDualPairing {M : Type*} {E F : M → Type*}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
    [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] [∀ x, TopologicalSpace (F x)]
    (h : (x : M) → E x →L[ℝ] F x →L[ℝ] ℝ) : Prop where
  nondegenerate_left : ∀ x : M, ∀ v : E x, (∀ w : F x, h x v w = 0) → v = 0
  nondegenerate_right : ∀ x : M, ∀ w : F x, (∀ v : E x, h x v w = 0) → w = 0

/-- Non-degeneracy predicate for a single continuous bilinear pairing `B : E →L[ℝ] F →L[ℝ] ℝ`. -/
structure IsNondegeneratePairing {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) : Prop where
  nondegenerate_left : ∀ v : E, (∀ w : F, B v w = 0) → v = 0
  nondegenerate_right : ∀ w : F, (∀ v : E, B v w = 0) → w = 0

/-- Every non-degenerate bilinear pairing `B : E →L[ℝ] F →L[ℝ] ℝ` lifts to a constant dual pairing
between the trivial vector bundles `M × E` and `M × F` over any base `M`. -/
theorem IsNondegeneratePairing.toDualPairing {M E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {B : E →L[ℝ] F →L[ℝ] ℝ} (hB : IsNondegeneratePairing B) :
    IsDualPairing (M := M) (E := fun _ ↦ E) (F := fun _ ↦ F) (fun _ ↦ B) where
  nondegenerate_left _ := hB.nondegenerate_left
  nondegenerate_right _ := hB.nondegenerate_right

/-- Fibrewise evaluation pairing `(v, φ) ↦ φ v` between `T_x M` and `T'_x M`, constructed as a
continuous bilinear map via the local trivialization of the tangent bundle. -/
def tangentCotangentPairing {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (x : M) :
    TangentSpace I x →L[ℝ] StrongDual ℝ (TangentSpace I x) →L[ℝ] ℝ :=
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
  let eDual : StrongDual ℝ E ≃L[ℝ] StrongDual ℝ (TangentSpace I x) :=
    ContinuousLinearEquiv.arrowCongr e.symm (ContinuousLinearEquiv.refl ℝ ℝ)
  let eDoubleDual : (StrongDual ℝ E →L[ℝ] ℝ) ≃L[ℝ] (StrongDual ℝ (TangentSpace I x) →L[ℝ] ℝ) :=
    ContinuousLinearEquiv.arrowCongr eDual (ContinuousLinearEquiv.refl ℝ ℝ)
  (eDoubleDual : _ →L[ℝ] _).comp
    ((ContinuousLinearMap.apply ℝ ℝ (E' := E)).comp (e : TangentSpace I x →L[ℝ] E))

@[simp]
theorem tangentCotangentPairing_apply {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (x : M)
    (v : TangentSpace I x) (φ : StrongDual ℝ (TangentSpace I x)) :
    tangentCotangentPairing (I := I) x v φ = φ v := by
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt E (TangentSpace I) x)
  change φ (e.symm (e v)) = φ v
  rw [e.symm_apply_apply]

/-- Definition 4.5 (canonical bundle example): The fibrewise evaluation pairing between the
tangent bundle `TM` and the continuous cotangent bundle `T'M` of a normed-modelled smooth manifold
`M` is a dual pairing (by Hahn–Banach on each fibre). -/
theorem isDualPairing_tangent_cotangent {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    IsDualPairing (M := M) (E := fun x ↦ TangentSpace I x)
      (F := fun x ↦ StrongDual ℝ (TangentSpace I x))
      (tangentCotangentPairing (I := I)) where
  nondegenerate_left x v hv := by
    let e : TangentSpace I x ≃L[ℝ] E :=
      (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (mem_baseSet_trivializationAt E (TangentSpace I) x)
    apply e.injective
    rw [map_zero]
    by_contra hev
    obtain ⟨ψ, -, hψ⟩ := exists_dual_vector ℝ (e v) (norm_ne_zero_iff.2 hev)
    have h0 : ψ (e v) = 0 := by
      simpa [tangentCotangentPairing_apply] using hv (ψ.comp (e : TangentSpace I x →L[ℝ] E))
    rw [h0] at hψ
    exact hev (norm_eq_zero.1 hψ.symm)
  nondegenerate_right x φ hφ := by
    ext v
    simpa [tangentCotangentPairing_apply] using hφ v

section ModelPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous linear map assigning `(x, ξ) ∈ E × F` to the 1-form `(x̂, ξ̂) ↦ B x̂ ξ`. -/
private def dualPairingLiouvilleCLM (B : E →L[ℝ] F →L[ℝ] ℝ) :
    (E × F) →L[ℝ] ((E × F) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E × F) (F := ℝ) (0 : Fin 1)
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ (E × F) E ℝ).flip (ContinuousLinearMap.fst ℝ E F)).comp
      (B.flip.comp (ContinuousLinearMap.snd ℝ E F)))

private theorem dualPairingLiouvilleCLM_apply (B : E →L[ℝ] F →L[ℝ] ℝ) (p v : E × F) :
    dualPairingLiouvilleCLM B p ![v] = B v.1 p.2 := by
  simp [dualPairingLiouvilleCLM]

/-- The canonical 1-form `θ_{(x, ξ)}(x̂, ξ̂) = B x̂ ξ` on `E × F` induced by a continuous bilinear
pairing `B : E →L[ℝ] F →L[ℝ] ℝ`. -/
def dualPairingLiouvilleForm (B : E →L[ℝ] F →L[ℝ] ℝ) :
    SmoothForm 𝓘(ℝ, E × F) (E × F) ℝ 1 :=
  let φ : RoughForm 𝓘(ℝ, E × F) (E × F) ℝ 1 := fun p ↦ dualPairingLiouvilleCLM B p
  ⟨φ, (IsSmoothForm.of_contDiffWithinAt_inChartAt_self (φ := φ) fun p ↦ by
    rw [RoughForm.inChartAt_modelSpace]
    exact (dualPairingLiouvilleCLM B).contDiff.contDiffWithinAt).mem_smoothBundleForms⟩

@[simp]
theorem dualPairingLiouvilleForm_apply (B : E →L[ℝ] F →L[ℝ] ℝ) (p : E × F)
    (v : TangentSpace 𝓘(ℝ, E × F) p) :
    (dualPairingLiouvilleForm B).1 p ![v] =
      B (NormedSpace.fromTangentSpace p v).1 p.2 :=
  dualPairingLiouvilleCLM_apply B p (NormedSpace.fromTangentSpace p v)

/-- The exterior derivative of `dualPairingLiouvilleForm B` evaluates as
`dθ((x₁, ξ₁), (x₂, ξ₂)) = B x₂ ξ₁ - B x₁ ξ₂`. -/
theorem eval₂_mextDerivₗ_dualPairingLiouvilleForm (B : E →L[ℝ] F →L[ℝ] ℝ) (p : E × F)
    (v w : TangentSpace 𝓘(ℝ, E × F) p) :
    (mextDerivₗ 𝓘(ℝ, E × F) 1 (dualPairingLiouvilleForm B)).eval₂ p v w =
      B (NormedSpace.fromTangentSpace p w).1 (NormedSpace.fromTangentSpace p v).2 -
        B (NormedSpace.fromTangentSpace p v).1 (NormedSpace.fromTangentSpace p w).2 := by
  rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
  let φ : RoughForm 𝓘(ℝ, E × F) (E × F) ℝ 1 := fun q ↦ dualPairingLiouvilleCLM B q
  let v' : E × F := NormedSpace.fromTangentSpace p v
  let w' : E × F := NormedSpace.fromTangentSpace p w
  change mextDeriv φ p ![v, w] = B w'.1 v'.2 - B v'.1 w'.2
  rw [mextDeriv_eq_extDeriv]
  change extDeriv (⇑(dualPairingLiouvilleCLM B)) p ![v', w'] = B w'.1 v'.2 - B v'.1 w'.2
  rw [ContinuousLinearMap.extDeriv_eq, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
  have h1 : (fun _ : Fin 1 ↦ w') = ![w'] := funext fun i ↦ by fin_cases i; rfl
  have h2 : (fun _ : Fin 1 ↦ v') = ![v'] := funext fun i ↦ by fin_cases i; rfl
  rw [h1, h2, dualPairingLiouvilleCLM_apply, dualPairingLiouvilleCLM_apply]

/-- For a non-degenerate continuous bilinear pairing `B : E →L[ℝ] F →L[ℝ] ℝ`, the exterior
derivative of `dualPairingLiouvilleForm B` is weakly symplectic on `E × F`. -/
theorem isSymplectic_mextDerivₗ_dualPairingLiouvilleForm {B : E →L[ℝ] F →L[ℝ] ℝ}
    (hB : IsNondegeneratePairing B) :
    SmoothTwoForm.IsSymplectic (mextDerivₗ 𝓘(ℝ, E × F) 1 (dualPairingLiouvilleForm B)) where
  isClosed := SmoothForm.isClosed_mextDerivₗ _
  isNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro p v hv
    let v' : E × F := NormedSpace.fromTangentSpace p v
    have hv1 : v'.1 = 0 := hB.nondegenerate_left v'.1 fun y ↦ by
      have h := hv ((NormedSpace.fromTangentSpace p).symm (0, y))
      rw [eval₂_mextDerivₗ_dualPairingLiouvilleForm] at h
      simpa [v'] using h
    have hv2 : v'.2 = 0 := hB.nondegenerate_right v'.2 fun x ↦ by
      have h := hv ((NormedSpace.fromTangentSpace p).symm (x, 0))
      rw [eval₂_mextDerivₗ_dualPairingLiouvilleForm] at h
      simpa [v'] using h
    exact (NormedSpace.fromTangentSpace p).injective (by
      rw [map_zero]; exact Prod.ext hv1 hv2)

/-- The canonical contact form `dz + θ` on `ℝ × (E × F)` induced by a dual pairing `B`. -/
def dualPairingContactForm (B : E →L[ℝ] F →L[ℝ] ℝ) :
    SmoothForm (𝓘(ℝ).prod 𝓘(ℝ, E × F)) (ℝ × E × F) ℝ 1 :=
  realProdContactForm (dualPairingLiouvilleForm B)

/-- For a non-degenerate continuous bilinear pairing `B : E →L[ℝ] F →L[ℝ] ℝ`,
`dualPairingContactForm B` is a weakly contact form on `ℝ × E × F`. -/
theorem isWeaklyContactForm_dualPairingContactForm {B : E →L[ℝ] F →L[ℝ] ℝ}
    (hB : IsNondegeneratePairing B) :
    IsWeaklyContactForm (dualPairingContactForm B) :=
  isWeaklyContactForm_realProd
    (isSymplectic_mextDerivₗ_dualPairingLiouvilleForm hB).isNondegenerate

/-- Model-space linear map sending `(z, x, ξ)` to `(ẑ, x̂, ξ̂) ↦ B x̂ ξ`. -/
private def modelPairingCLM (B : E →L[ℝ] F →L[ℝ] ℝ) :
    (ℝ × E × F) →L[ℝ] ((ℝ × E × F) [⋀^Fin 1]→L[ℝ] ℝ) :=
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℝ × E × F) (F := ℝ) (0 : Fin 1)
  e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((ContinuousLinearMap.compL ℝ (ℝ × E × F) E ℝ).flip
      ((ContinuousLinearMap.fst ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ (E × F)))).comp
      (B.flip.comp
        ((ContinuousLinearMap.snd ℝ E F).comp (ContinuousLinearMap.snd ℝ ℝ (E × F)))))

private theorem modelPairingCLM_apply (B : E →L[ℝ] F →L[ℝ] ℝ) (p v : ℝ × E × F) :
    modelPairingCLM B p ![v] = B v.2.1 p.2.2 := by
  simp [modelPairingCLM]

private def modelDzAlt : (ℝ × E × F) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × E × F) ℝ 0
    (ContinuousLinearMap.fst ℝ ℝ (E × F))

/-- The canonical 1-form `η_{(z, x, ξ)}(ẑ, x̂, ξ̂) = ẑ + B x̂ ξ` on the normed model space
`ℝ × E × F`. -/
def modelPairingContactForm (B : E →L[ℝ] F →L[ℝ] ℝ) :
    SmoothForm 𝓘(ℝ, ℝ × E × F) (ℝ × E × F) ℝ 1 :=
  let φ : RoughForm 𝓘(ℝ, ℝ × E × F) (ℝ × E × F) ℝ 1 := fun p ↦ modelPairingCLM B p
  SmoothForm.const (modelDzAlt (E := E) (F := F)) +
    ⟨φ, (IsSmoothForm.of_contDiffWithinAt_inChartAt_self (φ := φ) fun p ↦ by
      rw [RoughForm.inChartAt_modelSpace]
      exact (modelPairingCLM B).contDiff.contDiffWithinAt).mem_smoothBundleForms⟩

@[simp]
theorem modelPairingContactForm_apply (B : E →L[ℝ] F →L[ℝ] ℝ) (p : ℝ × E × F)
    (v : TangentSpace 𝓘(ℝ, ℝ × E × F) p) :
    (modelPairingContactForm B).1 p ![v] =
      (NormedSpace.fromTangentSpace p v).1 +
        B (NormedSpace.fromTangentSpace p v).2.1 p.2.2 := by
  change (SmoothForm.const (modelDzAlt (E := E) (F := F))).1 p ![v] +
      modelPairingCLM B p ![NormedSpace.fromTangentSpace p v] = _
  rw [SmoothForm.const_toRoughForm, modelPairingCLM_apply]
  simp [modelDzAlt]

theorem eval₂_mextDerivₗ_modelPairingContactForm (B : E →L[ℝ] F →L[ℝ] ℝ) (p : ℝ × E × F)
    (v w : TangentSpace 𝓘(ℝ, ℝ × E × F) p) :
    (mextDerivₗ 𝓘(ℝ, ℝ × E × F) 1 (modelPairingContactForm B)).eval₂ p v w =
      B (NormedSpace.fromTangentSpace p w).2.1 (NormedSpace.fromTangentSpace p v).2.2 -
        B (NormedSpace.fromTangentSpace p v).2.1 (NormedSpace.fromTangentSpace p w).2.2 := by
  have hconst : mextDerivₗ 𝓘(ℝ, ℝ × E × F) 1
      (SmoothForm.const (modelDzAlt (E := E) (F := F))) = 0 :=
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (SmoothForm.isClosed_const _)
  rw [modelPairingContactForm, map_add, hconst, zero_add, SmoothBundleForm.eval₂_apply,
    mextDerivₗ_apply]
  let φ : RoughForm 𝓘(ℝ, ℝ × E × F) (ℝ × E × F) ℝ 1 := fun q ↦ modelPairingCLM B q
  let v' : ℝ × E × F := NormedSpace.fromTangentSpace p v
  let w' : ℝ × E × F := NormedSpace.fromTangentSpace p w
  change mextDeriv φ p ![v, w] = B w'.2.1 v'.2.2 - B v'.2.1 w'.2.2
  rw [mextDeriv_eq_extDeriv]
  change extDeriv (⇑(modelPairingCLM B)) p ![v', w'] = B w'.2.1 v'.2.2 - B v'.2.1 w'.2.2
  rw [ContinuousLinearMap.extDeriv_eq, ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair]
  have h1 : (fun _ : Fin 1 ↦ w') = ![w'] := funext fun i ↦ by fin_cases i; rfl
  have h2 : (fun _ : Fin 1 ↦ v') = ![v'] := funext fun i ↦ by fin_cases i; rfl
  rw [h1, h2, modelPairingCLM_apply, modelPairingCLM_apply]

/-- For a non-degenerate pairing `B : E →L[ℝ] F →L[ℝ] ℝ`, `modelPairingContactForm B` is a weakly
contact form on `ℝ × E × F`. -/
theorem isWeaklyContactForm_modelPairingContactForm {B : E →L[ℝ] F →L[ℝ] ℝ}
    (hB : IsNondegeneratePairing B) :
    IsWeaklyContactForm (modelPairingContactForm B) where
  degenerate := by
    rw [isPointwiseDegenerate_iff]
    intro p
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ × E × F) p
    refine ⟨e.symm (1, 0, 0), ?_, fun w ↦ ?_⟩
    · intro h0
      have h1 := congrArg (fun u ↦ (e u).1) h0
      simp [e] at h1
    · rw [eval₂_mextDerivₗ_modelPairingContactForm]
      simp [e]
  isContactForm := by
    rw [SmoothForm.isContactForm_iff]
    intro p
    let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ × E × F) p
    refine ⟨⟨e.symm (1, 0, 0), ?_⟩, fun v hv hvw ↦ ?_⟩
    · rw [modelPairingContactForm_apply]
      simp [e]
    · rw [modelPairingContactForm_apply] at hv
      have hvx : (e v).2.1 = 0 := hB.nondegenerate_left (e v).2.1 fun y ↦ by
        let w : TangentSpace 𝓘(ℝ, ℝ × E × F) p := e.symm (0, 0, y)
        have hw : (modelPairingContactForm B).1 p ![w] = 0 := by
          rw [modelPairingContactForm_apply]
          simp [w, e]
        have h := hvw w hw
        rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
          eval₂_mextDerivₗ_modelPairingContactForm] at h
        simpa [w, e] using h
      have hvy : (e v).2.2 = 0 := hB.nondegenerate_right (e v).2.2 fun x ↦ by
        let w : TangentSpace 𝓘(ℝ, ℝ × E × F) p := e.symm (-B x p.2.2, x, 0)
        have hw : (modelPairingContactForm B).1 p ![w] = 0 := by
          rw [modelPairingContactForm_apply]
          simp [w, e]
        have h := hvw w hw
        rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply,
          eval₂_mextDerivₗ_modelPairingContactForm] at h
        simpa [w, e] using h
      have hvz : (e v).1 = 0 := by
        have hvx' : (NormedSpace.fromTangentSpace p v).2.1 = 0 := hvx
        rw [hvx', map_zero, zero_apply, add_zero] at hv
        exact hv
      exact e.injective (by rw [map_zero]; exact Prod.ext hvz (Prod.ext hvx hvy))

end ModelPairing

/-! #### Model Space `ℝ × E × E'` for a Banach Space `E` -/

section BanachSpaceExample

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical contact form `η_{(z, x, φ)}(ẑ, x̂, φ̂) = ẑ + φ(x̂)` on `ℝ × E × E'`. -/
def banachContactForm :
    SmoothForm 𝓘(ℝ, ℝ × E × StrongDual ℝ E) (ℝ × E × StrongDual ℝ E) ℝ 1 :=
  modelPairingContactForm (ContinuousLinearMap.apply ℝ ℝ (E' := E))

@[simp]
theorem banachContactForm_apply (p : ℝ × E × StrongDual ℝ E)
    (v : TangentSpace 𝓘(ℝ, ℝ × E × StrongDual ℝ E) p) :
    (banachContactForm E).1 p ![v] =
      (NormedSpace.fromTangentSpace p v).1 +
        p.2.2 (NormedSpace.fromTangentSpace p v).2.1 := by
  simp [banachContactForm]

/-- The canonical 1-form on `ℝ × E × E'` is a weakly contact form (using Hahn–Banach for weak
non-degeneracy). -/
theorem ex44_banach_contact : IsWeaklyContactForm (banachContactForm E) := by
  refine isWeaklyContactForm_modelPairingContactForm ⟨?_, ?_⟩
  · intro x hx
    by_contra hx0
    obtain ⟨φ, -, hφ⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.2 hx0)
    have h0 : φ x = 0 := hx φ
    rw [h0] at hφ
    exact hx0 (norm_eq_zero.1 hφ.symm)
  · intro φ hφ
    ext x
    exact hφ x

end BanachSpaceExample

/-! #### Concrete `Lᵖ × Lᵠ` Contact Form and Strong Non-Degeneracy on `L² × L²` -/

section LpExample

variable {X : Type*} [MeasurableSpace X]

private theorem holderConjugate_toReal {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    p.toReal.HolderConjugate q.toReal := by
  have h1_lt : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hp_top hp1
    simpa using this
  rw [Real.holderConjugate_iff]
  refine ⟨h1_lt, ?_⟩
  have hinv := congrArg ENNReal.toReal hpq.inv_add_inv_eq_one
  have hq0 : q ≠ 0 := by
    intro hq
    have h := hpq.inv_add_inv_eq_one
    rw [hq, ENNReal.inv_zero, add_top] at h
    exact ENNReal.top_ne_one h
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.2 (zero_lt_one.trans hp1).ne')
      (ENNReal.inv_ne_top.2 hq0),
    ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at hinv
  exact hinv

private theorem integrable_mul_lp {μ : Measure X} {p q : ℝ≥0∞} [p.HolderConjugate q]
    (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

/-- The continuous bilinear pairing `(f, g) ↦ ∫ x, f x * g x ∂μ` between `Lᵖ(X, μ)` and
`Lᵠ(X, μ)` for Hölder-conjugate exponents `1 < p < ∞` and `q`. -/
def lpPairing (μ : Measure X) (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    Lp ℝ p μ →L[ℝ] Lp ℝ q μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    ({ toFun := fun (f : Lp ℝ p μ) ↦
        ({ toFun := fun (g : Lp ℝ q μ) ↦ ∫ x, f x * g x ∂μ
           map_add' := fun g₁ g₂ ↦ by
             have hadd : (fun x ↦ f x * (g₁ + g₂ : Lp ℝ q μ) x) =ᵐ[μ]
                 fun x ↦ f x * g₁ x + f x * g₂ x := by
               filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
               rw [hx, Pi.add_apply, mul_add]
             rw [integral_congr_ae hadd,
               integral_add (integrable_mul_lp f g₁) (integrable_mul_lp f g₂)]
           map_smul' := fun c g ↦ by
             have hsmul : (fun x ↦ f x * (c • g : Lp ℝ q μ) x) =ᵐ[μ]
                 fun x ↦ c * (f x * g x) := by
               filter_upwards [Lp.coeFn_smul c g] with x hx
               simp [hx, mul_left_comm]
             rw [integral_congr_ae hsmul, integral_const_mul, RingHom.id_apply, smul_eq_mul] } :
          Lp ℝ q μ →ₗ[ℝ] ℝ)
       map_add' := fun f₁ f₂ ↦ by
         ext g
         have hadd : (fun x ↦ (f₁ + f₂ : Lp ℝ p μ) x * g x) =ᵐ[μ]
             fun x ↦ f₁ x * g x + f₂ x * g x := by
           filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
           rw [hx, Pi.add_apply, add_mul]
         change ∫ x, (f₁ + f₂ : Lp ℝ p μ) x * g x ∂μ =
           (∫ x, f₁ x * g x ∂μ) + ∫ x, f₂ x * g x ∂μ
         rw [integral_congr_ae hadd,
           integral_add (integrable_mul_lp f₁ g) (integrable_mul_lp f₂ g)]
       map_smul' := fun c f ↦ by
         ext g
         have hsmul : (fun x ↦ (c • f : Lp ℝ p μ) x * g x) =ᵐ[μ]
             fun x ↦ c * (f x * g x) := by
           filter_upwards [Lp.coeFn_smul c f] with x hx
           simp [hx, mul_assoc]
         change ∫ x, (c • f : Lp ℝ p μ) x * g x ∂μ = c * ∫ x, f x * g x ∂μ
         rw [integral_congr_ae hsmul, integral_const_mul] } :
      Lp ℝ p μ →ₗ[ℝ] Lp ℝ q μ →ₗ[ℝ] ℝ)
    1
    (fun f g ↦ by
      change ‖∫ x, f x * g x ∂μ‖ ≤ 1 * ‖f‖ * ‖g‖
      have hpqR : p.toReal.HolderConjugate q.toReal := holderConjugate_toReal hpq hp1 hp_top
      have hq_top : q ≠ ⊤ := by
        intro hq
        have h := hpq.inv_add_inv_eq_one
        rw [hq] at h
        exact hp1.ne' (by simpa using h)
      have hf_norm : MemLp (fun x ↦ |f x|) (ENNReal.ofReal p.toReal) μ := by
        rw [ENNReal.ofReal_toReal hp_top]
        exact (Lp.memLp f).norm
      have hg_norm : MemLp (fun x ↦ |g x|) (ENNReal.ofReal q.toReal) μ := by
        rw [ENNReal.ofReal_toReal hq_top]
        exact (Lp.memLp g).norm
      have hle := integral_mul_le_Lp_mul_Lq_of_nonneg hpqR
        (Filter.Eventually.of_forall fun x ↦ abs_nonneg (f x))
        (Filter.Eventually.of_forall fun x ↦ abs_nonneg (g x)) hf_norm hg_norm
      have h1 : ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, |f x| * |g x| ∂μ := by
        calc ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ x, |f x| * |g x| ∂μ := by simp [Real.norm_eq_abs]
      have hnorm_eq : ∀ {r : ℝ≥0∞} (hr0 : 0 < r.toReal) (hr_top : r ≠ ⊤)
          (h : Lp ℝ r μ), (∫ x, |h x| ^ r.toReal ∂μ) ^ (1 / r.toReal) = ‖h‖ := by
        intro r hr0 hr_top h
        have hr_ne0 : r ≠ 0 := by
          intro hr
          rw [hr, ENNReal.toReal_zero] at hr0
          exact lt_irrefl 0 hr0
        rw [Lp.norm_def,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 hr_top (Lp.aestronglyMeasurable h),
          ← ENNReal.toReal_rpow]
        congr 1
        have hint : Integrable (fun x ↦ |h x| ^ r.toReal) μ := by
          simpa [Real.norm_eq_abs] using (Lp.memLp h).integrable_norm_rpow hr_ne0 hr_top
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hint.aestronglyMeasurable]
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le]
      rw [one_mul, ← hnorm_eq hpqR.pos hp_top f, ← hnorm_eq hpqR.symm.pos hq_top g]
      exact h1.trans hle)

@[simp]
theorem lpPairing_apply (μ : Measure X) (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p μ) (g : Lp ℝ q μ) :
    lpPairing μ p q hp1 hp_top f g = ∫ x, f x * g x ∂μ := (rfl)

/-- Weak non-degeneracy of the `Lᵖ × Lᵠ` integral pairing on any measure space `(X, μ)`:
testing `f ∈ Lᵖ` against `u(x) = sgn(f(x)) |f(x)|^(p - 1) ∈ Lᵠ` gives `∫ |f|^p = 0`. -/
private theorem lpPairing_left_nondegenerate {μ : Measure X} {p q : ℝ≥0∞}
    [p.HolderConjugate q] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (f : Lp ℝ p μ) (hf : ∀ g : Lp ℝ q μ, ∫ x, f x * g x ∂μ = 0) :
    f = 0 := by
  have hpR : 1 < p.toReal := by
    have := ENNReal.toReal_strict_mono hp_top hp1
    simpa using this
  let φ : ℝ → ℝ := fun t ↦ if 0 ≤ t then |t| ^ (p.toReal - 1) else -(|t| ^ (p.toReal - 1))
  let u : X → ℝ := fun x ↦ φ (f x)
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (continuous_abs.measurable.pow_const _)
      (continuous_abs.measurable.pow_const _).neg
  have hu_meas : AEStronglyMeasurable u μ :=
    (hφ_meas.comp_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable).aestronglyMeasurable
  have hu_norm : ∀ x, ‖u x‖ = ‖f x‖ ^ (p.toReal - 1) := fun x ↦ by
    by_cases hx : 0 ≤ f x <;>
      simp [u, φ, hx, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hu_memLp : MemLp u q μ := by
    have hle : eLpNorm u q μ ≤ eLpNorm f p μ ^ (p.toReal - 1) :=
      TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one hp_top hu_meas
        (Filter.Eventually.of_forall fun x ↦ (hu_norm x).le)
    exact lt_of_le_of_lt hle (ENNReal.rpow_lt_top_of_nonneg (by linarith) (Lp.eLpNorm_lt_top f).ne)
  let g : Lp ℝ q μ := hu_memLp.toLp u
  have hprod : (fun x ↦ f x * g x) =ᵐ[μ] fun x ↦ |f x| ^ p.toReal := by
    filter_upwards [hu_memLp.coeFn_toLp] with x hx
    rw [hx]
    have hmul : f x * u x = |f x| * |f x| ^ (p.toReal - 1) := by
      by_cases hfx : 0 ≤ f x
      · simp [u, φ, hfx, abs_of_nonneg hfx]
      · push Not at hfx
        simp [u, φ, not_le.2 hfx, abs_of_neg hfx]
    rw [hmul]
    by_cases hfx0 : f x = 0
    · simp [hfx0, Real.zero_rpow (by linarith : p.toReal ≠ 0)]
    · have habs : 0 < |f x| := abs_pos.2 hfx0
      rw [← Real.rpow_one_add' habs.le (by linarith)]
      ring_nf
  have hint : Integrable (fun x ↦ |f x| ^ p.toReal) μ :=
    (integrable_mul_lp f g).congr hprod
  have hzero : ∫ x, |f x| ^ p.toReal ∂μ = 0 := by
    rw [← integral_congr_ae hprod]
    exact hf g
  have hae : (fun x ↦ |f x| ^ p.toReal) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _) hint).1 hzero
  rw [Lp.ext_iff]
  filter_upwards [hae, Lp.coeFn_zero ℝ p μ] with x hx h0
  rw [h0]
  have hpx : |f x| ^ p.toReal = 0 := hx
  rw [Real.rpow_eq_zero (abs_nonneg _) (by linarith)] at hpx
  exact abs_eq_zero.1 hpx

/-- The pairing `lpPairing` is non-degenerate in both slots. -/
theorem isNondegeneratePairing_lpPairing (μ : Measure X) (p q : ℝ≥0∞) [hpq : p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    IsNondegeneratePairing (lpPairing μ p q hp1 hp_top) where
  nondegenerate_left f hf := lpPairing_left_nondegenerate hp1 hp_top f hf
  nondegenerate_right g hg := by
    have hq_top : q ≠ ⊤ := by
      intro hq
      have h := hpq.inv_add_inv_eq_one
      rw [hq] at h
      exact hp1.ne' (by simpa using h)
    have hq1 : 1 < q := by
      have hpqR := holderConjugate_toReal hpq hp1 hp_top
      have h1 : 1 < q.toReal := (Real.holderConjugate_iff.1 hpqR.symm).1
      have := (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < q.toReal)).2 h1
      rwa [ENNReal.ofReal_one, ENNReal.ofReal_toReal hq_top] at this
    have : q.HolderConjugate p := hpq.symm
    exact lpPairing_left_nondegenerate hq1 hq_top g fun f ↦ by
      simpa [mul_comm] using hg f

/-- The canonical contact form `η_{(z, f, g)}(ẑ, f̂, ĝ) = ẑ + ∫ f̂ g dμ` on
`ℝ × Lᵖ(X, μ) × Lᵠ(X, μ)`. -/
def lpContactForm (μ : Measure X) (p q : ℝ≥0∞) [p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    SmoothForm 𝓘(ℝ, ℝ × Lp ℝ p μ × Lp ℝ q μ) (ℝ × Lp ℝ p μ × Lp ℝ q μ) ℝ 1 :=
  modelPairingContactForm (lpPairing μ p q hp1 hp_top)

@[simp]
theorem lpContactForm_apply (μ : Measure X) (p q : ℝ≥0∞) [p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    (x : ℝ × Lp ℝ p μ × Lp ℝ q μ)
    (v : TangentSpace 𝓘(ℝ, ℝ × Lp ℝ p μ × Lp ℝ q μ) x) :
    (lpContactForm μ p q hp1 hp_top).1 x ![v] =
      (NormedSpace.fromTangentSpace x v).1 +
        ∫ a, (NormedSpace.fromTangentSpace x v).2.1 a * x.2.2 a ∂μ := by
  simp [lpContactForm]

/-- For Hölder-conjugate exponents `1 < p, q < ∞`, `lpContactForm` is a weakly contact form on
`ℝ × Lᵖ(X, μ) × Lᵠ(X, μ)`. -/
theorem ex44_Lp_Lq_contact (μ : Measure X) (p q : ℝ≥0∞) [p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    IsWeaklyContactForm (lpContactForm μ p q hp1 hp_top) :=
  isWeaklyContactForm_modelPairingContactForm (isNondegeneratePairing_lpPairing μ p q hp1 hp_top)

/-- For `p = q = 2`, the pairing `lpPairing μ 2 2` equals the `L²` inner product `innerSL ℝ`. -/
private theorem lpPairing_two_eq_innerSL (μ : Measure X) :
    lpPairing μ 2 2 (by norm_num) (by simp) = innerSL ℝ (E := Lp ℝ 2 μ) := by
  ext f g
  rw [lpPairing_apply, innerSL_apply_apply, L2.inner_def]
  congr 1
  ext a
  simp [mul_comm]

/-- For any real Hilbert space `E`, the restricted flat map of `dη` on `ℋ_p` for the canonical
inner-product pairing `innerSL ℝ` on `ℝ × E × E` is bijective by Riesz representation. -/
private theorem bijective_restrictFlat_hilbertPairing {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p : ℝ × E × E) :
    Function.Bijective
      (restrictFlat
        (mextDerivₗ 𝓘(ℝ, ℝ × E × E) 1 (modelPairingContactForm (innerSL ℝ (E := E))))
        (horizontalDist (modelPairingContactForm (innerSL ℝ (E := E)))) p) := by
  set B : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  set η := modelPairingContactForm B
  set dη := mextDerivₗ 𝓘(ℝ, ℝ × E × E) 1 η
  have hB : IsNondegeneratePairing B :=
    ⟨fun f hf ↦ inner_self_eq_zero.1 (hf f), fun g hg ↦ inner_self_eq_zero.1 (hg g)⟩
  have hweak := isWeaklyContactForm_modelPairingContactForm hB
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ × E × E) p
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : v.1 = 0 :=
      (SmoothForm.isContactForm_iff.1 hweak.isContactForm p).2 v.1
        (mem_horizontalDist.1 v.2) fun w hw ↦ by
          have h := ContinuousLinearMap.ext_iff.1 hv ⟨w, mem_horizontalDist.2 hw⟩
          simpa [restrictFlat_apply, SmoothBundleForm.eval₂_apply, dη, mextDerivₗ_apply] using h
    exact Subtype.ext h0
  · intro φ
    let liftL : (E × E) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × E × E) p :=
      e.symm.toContinuousLinearMap.comp
        ((-(B.flip p.2.2).comp (ContinuousLinearMap.fst ℝ E E)).prod
          (ContinuousLinearMap.id ℝ (E × E)))
    have hlift_mem : ∀ q : E × E, liftL q ∈ horizontalDist η p := fun q ↦ by
      rw [mem_horizontalDist, modelPairingContactForm_apply]
      simp [liftL, e]
    let lift : (E × E) →L[ℝ] horizontalDist η p :=
      liftL.codRestrict (horizontalDist η p) hlift_mem
    let φ₁ : StrongDual ℝ E := φ.comp (lift.comp (ContinuousLinearMap.inl ℝ E E))
    let φ₂ : StrongDual ℝ E := φ.comp (lift.comp (ContinuousLinearMap.inr ℝ E E))
    let g₁ : E := (InnerProductSpace.toDual ℝ E).symm φ₁
    let f₁ : E := -((InnerProductSpace.toDual ℝ E).symm φ₂)
    refine ⟨lift (f₁, g₁), ?_⟩
    ext w
    rw [restrictFlat_apply]
    have hw_eq : w = lift ((e w.1).2.1, (e w.1).2.2) := by
      apply Subtype.ext
      apply e.injective
      have hmem := mem_horizontalDist.1 w.2
      rw [modelPairingContactForm_apply] at hmem
      change e w.1 = (-B (e w.1).2.1 p.2.2, (e w.1).2.1, (e w.1).2.2)
      refine Prod.ext ?_ (Prod.ext rfl rfl)
      linarith
    have heval :
        dη.eval₂ p (lift (f₁, g₁)).1 w.1 =
          inner ℝ (e w.1).2.1 g₁ - inner ℝ f₁ (e w.1).2.2 := by
      rw [eval₂_mextDerivₗ_modelPairingContactForm]
      simp [lift, liftL, e, B]
      rfl
    rw [heval, real_inner_comm g₁ (e w.1).2.1, InnerProductSpace.toDual_symm_apply,
      inner_neg_left, InnerProductSpace.toDual_symm_apply, sub_neg_eq_add]
    conv_rhs => rw [hw_eq]
    have hdecomp : ((e w.1).2.1, (e w.1).2.2) =
        ContinuousLinearMap.inl ℝ E E (e w.1).2.1 +
        ContinuousLinearMap.inr ℝ E E (e w.1).2.2 := by
      ext <;> simp
    rw [hdecomp, map_add, map_add]
    rfl

/-- For `p = q = 2`, the restricted flat map of `dη` on `ℋ_p` is bijective at every point `p`
by the Riesz representation theorem on `L²(X, μ)`. -/
theorem ex44_L2_bijective_restrictFlat (μ : Measure X)
    (p : ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ) :
    Function.Bijective
      (restrictFlat
        (mextDerivₗ 𝓘(ℝ, ℝ × Lp ℝ 2 μ × Lp ℝ 2 μ) 1 (lpContactForm μ 2 2 (by norm_num) (by simp)))
        (horizontalDist (lpContactForm μ 2 2 (by norm_num) (by simp))) p) := by
  have hform : lpContactForm μ 2 2 (by norm_num) (by simp) =
      modelPairingContactForm (innerSL ℝ (E := Lp ℝ 2 μ)) := by
    rw [lpContactForm, lpPairing_two_eq_innerSL]
  rw [hform]
  exact bijective_restrictFlat_hilbertPairing p

/-- Example 4.4 / Definition 4.5: The `Lᵖ × Lᵠ` Hölder pairing lifts to a dual pairing between the
trivial bundles `M × Lᵖ(X, μ)` and `M × Lᵠ(X, μ)` over any base `M`. -/
theorem ex44_Lp_Lq_dualPairing (M : Type*) (μ : Measure X) (p q : ℝ≥0∞) [p.HolderConjugate q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    IsDualPairing (M := M) (E := fun _ ↦ Lp ℝ p μ) (F := fun _ ↦ Lp ℝ q μ)
      (fun _ ↦ lpPairing μ p q hp1 hp_top) :=
  (isNondegeneratePairing_lpPairing μ p q hp1 hp_top).toDualPairing

/-- Example 4.4 (strong contact case `p = q = 2`): The canonical contact form on
`ℝ × L²(X, μ) × L²(X, μ)` is a strongly contact form. -/
theorem ex44_L2_isStronglyContactForm (μ : Measure X) :
    IsStronglyContactForm (lpContactForm μ 2 2 (by norm_num) (by simp)) where
  toIsWeaklyContactForm := ex44_Lp_Lq_contact μ 2 2 (by norm_num) (by simp)
  stronglyNondegenerate := (stronglyNondegenerateOn_iff _ _).2 (ex44_L2_bijective_restrictFlat μ)

end LpExample

end DualPairing

/-! ### Regular Level Sets of Contact Type -/

section ContactTypeLevelSet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Let `(M, σ)` be a weakly symplectic Banach manifold, `H : M → ℝ` a smooth Hamiltonian, and
`ι : N → M` a smooth immersion onto a regular level set `H⁻¹(c)` (`T_x N = ker dH_x` with
`dH_x ≠ 0`). Suppose `Y` is a smooth vector field transverse to `N` with `d(ι_Y σ) = f σ` for
some function `f` nowhere zero on `range ι`, and `X_H` is a Hamiltonian vector field satisfying
`ι_{X_H} σ = dH`. Then `η = ι* (ι_Y σ)` is a weakly contact form on `N`. -/
theorem isWeaklyContactForm_levelSet_contactType
    (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (H : M → ℝ) (ι : N → M) (hι : ContMDiff J I ∞ ι)
    (hι_inj : ∀ s : N, Function.Injective (mfderiv J I ι s))
    (hH_reg : ∀ s : N, mvfderiv I H (ι s) ≠ 0)
    (h_reg : ∀ s : N,
      LinearMap.range (mfderiv J I ι s).toLinearMap =
        LinearMap.ker (mvfderiv I H (ι s)).toLinearMap)
    (Y : (x : M) → TangentSpace I x) (hY : ContMDiff I I.tangent ∞ (T% Y))
    (hY_trans : ∀ s : N,
      IsCompl (LinearMap.range (mfderiv J I ι s).toLinearMap) (ℝ ∙ Y (ι s)))
    (f : M → ℝ) (hf : ∀ s : N, f (ι s) ≠ 0)
    (hdY : mextDeriv (RoughForm.interior Y σ.1) = fun x ↦ f x • σ.1 x)
    (X_H : (x : M) → TangentSpace I x)
    (hXH : ∀ x : M, ∀ w : TangentSpace I x, σ.eval₂ x (X_H x) w = mvfderiv I H x w) :
    let α : SmoothForm I M ℝ 1 :=
      ⟨RoughForm.interior Y σ.1, (σ.isSmoothForm.interior hY).mem_smoothBundleForms⟩
    IsWeaklyContactForm (SmoothForm.mpullback ι hι α) := by
  intro α
  set η : SmoothForm J N ℝ 1 := SmoothForm.mpullback ι hι α
  have hη_eval : ∀ (s : N) (v : TangentSpace J s),
      η.1 s ![v] = σ.eval₂ (ι s) (Y (ι s)) (mfderiv J I ι s v) := fun s v ↦ by
    rw [SmoothForm.mpullback_apply]
    change (RoughForm.interior Y σ.1) (ι s) (fun i ↦ mfderiv J I ι s (![v] i)) = _
    rw [RoughForm.interior_apply, SmoothBundleForm.eval₂_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hdη_eval : ∀ (s : N) (v w : TangentSpace J s),
      (mextDerivₗ J 1 η).eval₂ s v w =
        f (ι s) * σ.eval₂ (ι s) (mfderiv J I ι s v) (mfderiv J I ι s w) := fun s v w ↦ by
    rw [SmoothForm.mextDerivₗ_mpullback, SmoothForm.eval₂_mpullback,
      SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
    change mextDeriv (RoughForm.interior Y σ.1) (ι s) ![mfderiv J I ι s v, mfderiv J I ι s w] = _
    rw [hdY, ContinuousAlternatingMap.smul_apply, smul_eq_mul, SmoothBundleForm.eval₂_apply]
  have hdHY_ne : ∀ s : N, mvfderiv I H (ι s) (Y (ι s)) ≠ 0 := by
    intro s h0
    have hY_mem : Y (ι s) ∈ LinearMap.range (mfderiv J I ι s).toLinearMap := by
      rw [h_reg s, LinearMap.mem_ker]
      exact h0
    have hY_bot : Y (ι s) ∈ LinearMap.range (mfderiv J I ι s).toLinearMap ⊓ (ℝ ∙ Y (ι s)) :=
      ⟨hY_mem, Submodule.mem_span_singleton_self _⟩
    rw [disjoint_iff.1 (hY_trans s).disjoint] at hY_bot
    have hY0 : Y (ι s) = 0 := hY_bot
    have htop : LinearMap.range (mfderiv J I ι s).toLinearMap = ⊤ := by
      have hsup := (hY_trans s).sup_eq_top
      rw [hY0, Submodule.span_zero_singleton, sup_bot_eq] at hsup
      exact hsup
    rw [h_reg s] at htop
    apply hH_reg s
    ext u
    have hu : u ∈ LinearMap.ker (mvfderiv I H (ι s)).toLinearMap := by rw [htop]; trivial
    exact LinearMap.mem_ker.1 hu
  have hex_ver : ∀ s : N, ∃ x₀ : TangentSpace J s,
      mfderiv J I ι s x₀ = X_H (ι s) ∧
        η.1 s ![x₀] ≠ 0 ∧ x₀ ∈ verticalDist η s := by
    intro s
    have hXH_ker : X_H (ι s) ∈ LinearMap.ker (mvfderiv I H (ι s)).toLinearMap := by
      rw [LinearMap.mem_ker]
      change mvfderiv I H (ι s) (X_H (ι s)) = 0
      rw [← hXH (ι s) (X_H (ι s)), SmoothBundleForm.eval₂_self]
    rw [← h_reg s] at hXH_ker
    obtain ⟨x₀, hx₀⟩ := hXH_ker
    have hx₀' : mfderiv J I ι s x₀ = X_H (ι s) := hx₀
    refine ⟨x₀, hx₀', ?_, ?_⟩
    · rw [hη_eval, hx₀', SmoothBundleForm.eval₂_swap, hXH (ι s) (Y (ι s))]
      exact neg_ne_zero.2 (hdHY_ne s)
    · rw [mem_verticalDist]
      intro w
      rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply, hdη_eval, hx₀',
        hXH (ι s) (mfderiv J I ι s w)]
      have hw_ker : mfderiv J I ι s w ∈ LinearMap.ker (mvfderiv I H (ι s)).toLinearMap := by
        rw [← h_reg s]
        exact ⟨w, rfl⟩
      rw [show mvfderiv I H (ι s) (mfderiv J I ι s w) = 0 from LinearMap.mem_ker.1 hw_ker,
        mul_zero]
  have hdisj : ∀ s : N, horizontalDist η s ⊓ verticalDist η s = ⊥ := by
    intro s
    rw [eq_bot_iff]
    intro v ⟨hvH, hvV⟩
    have hvY : σ.eval₂ (ι s) (mfderiv J I ι s v) (Y (ι s)) = 0 := by
      rw [SmoothBundleForm.eval₂_swap, ← hη_eval, mem_horizontalDist.1 hvH, neg_zero]
    have hvN : ∀ w : TangentSpace J s,
        σ.eval₂ (ι s) (mfderiv J I ι s v) (mfderiv J I ι s w) = 0 := by
      intro w
      have h := (mem_verticalDist.1 hvV) w
      rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply, hdη_eval] at h
      exact (mul_eq_zero.1 h).resolve_left (hf s)
    have hLv0 : mfderiv J I ι s v = 0 :=
      (SmoothTwoForm.isNondegenerate_iff_separatingLeft.1 hσ.isNondegenerate) (ι s) _ fun u ↦ by
        have hu : u ∈ LinearMap.range (mfderiv J I ι s).toLinearMap ⊔ (ℝ ∙ Y (ι s)) := by
          rw [(hY_trans s).sup_eq_top]
          trivial
        obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
        obtain ⟨w, rfl⟩ := hu₁
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu₂
        rw [SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_right]
        change σ.eval₂ (ι s) (mfderiv J I ι s v) (mfderiv J I ι s w) +
          a • σ.eval₂ (ι s) (mfderiv J I ι s v) (Y (ι s)) = 0
        rw [hvN w, hvY, smul_zero, add_zero]
    exact hι_inj s (hLv0.trans (map_zero _).symm)
  refine ⟨?_, ?_⟩
  · rw [isPointwiseDegenerate_iff]
    intro s
    obtain ⟨x₀, -, hx₀_ne, hx₀_ver⟩ := hex_ver s
    refine ⟨x₀, ?_, fun w ↦ ?_⟩
    · intro h0
      rw [h0] at hx₀_ne
      exact hx₀_ne ((η.1 s).map_coord_zero 0 rfl)
    · rw [SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      exact (mem_verticalDist.1 hx₀_ver) w
  · rw [SmoothForm.isContactForm_iff]
    intro s
    obtain ⟨x₀, -, hx₀_ne, hx₀_ver⟩ := hex_ver s
    have hhor_eq : horizontalDist η s = LinearMap.ker (SmoothForm.degreeOneEquiv η s).toLinearMap :=
      by
      ext v
      simp [mem_horizontalDist, LinearMap.mem_ker]
    have hquot_equiv : (TangentSpace J s ⧸ horizontalDist η s) ≃ₗ[ℝ] ℝ :=
      Submodule.quotEquivOfEq _ _ hhor_eq |>.trans <|
        (LinearMap.quotKerEquivOfSurjective (SmoothForm.degreeOneEquiv η s).toLinearMap fun r ↦
          ⟨(r / η.1 s ![x₀]) • x₀, by
            simp only [ContinuousLinearMap.coe_coe, map_smul,
              SmoothForm.degreeOneEquiv_apply_apply_vec, smul_eq_mul,
              div_mul_cancel₀ _ hx₀_ne]⟩)
    have : FiniteDimensional ℝ (TangentSpace J s ⧸ horizontalDist η s) :=
      Module.Finite.equiv hquot_equiv.symm
    have hcodim : fincodim (horizontalDist η s) = 1 := by
      rw [fincodim_def, hquot_equiv.finrank_eq, Module.finrank_self]
    have hle : Module.finrank ℝ (verticalDist η s) ≤ 1 := by
      rw [← hcodim]
      exact codimension_lemma_finrank_le (by rw [inf_comm]; exact hdisj s)
    have hpos : 0 < Module.finrank ℝ (verticalDist η s) := by
      have hne0 : (⟨x₀, hx₀_ver⟩ : verticalDist η s) ≠ 0 := fun h0 ↦
        hx₀_ne (by
          rw [show x₀ = 0 from congrArg Subtype.val h0]
          exact (η.1 s).map_coord_zero 0 rfl)
      have : Nontrivial (verticalDist η s) := ⟨⟨x₀, hx₀_ver⟩, 0, hne0⟩
      have : FiniteDimensional ℝ (verticalDist η s) :=
        Module.Finite.of_injective _ (mkQ_restrict_injective (by rw [inf_comm]; exact hdisj s))
      exact Module.finrank_pos
    have hcompl : IsCompl (verticalDist η s) (horizontalDist η s) :=
      codimension_lemma_isCompl (by rw [inf_comm]; exact hdisj s) (by omega)
    refine ⟨⟨x₀, hx₀_ne⟩, fun v hv hvw ↦ ?_⟩
    have hvV : v ∈ verticalDist η s := by
      rw [mem_verticalDist]
      intro u
      have hu : u ∈ verticalDist η s ⊔ horizontalDist η s := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.1 hu
      rw [← mextDerivₗ_apply, ← SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_add_right,
        SmoothBundleForm.eval₂_swap (mextDerivₗ J 1 η) s v u₁,
        SmoothBundleForm.eval₂_apply, mextDerivₗ_apply, (mem_verticalDist.1 hu₁) v, neg_zero,
        zero_add, SmoothBundleForm.eval₂_apply, mextDerivₗ_apply]
      exact hvw u₂ (mem_horizontalDist.1 hu₂)
    have hvBot : v ∈ horizontalDist η s ⊓ verticalDist η s := ⟨mem_horizontalDist.2 hv, hvV⟩
    rw [hdisj s] at hvBot
    exact hvBot

end ContactTypeLevelSet

end Papers.arxiv_2512_15389
